/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.LICQSCOC
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.ExtendedStrongStability

/-!
# Orientation after adjoining the parameter to a KKT system
-/

open Complementarity.KKT Matrix Set

namespace Constrained

variable {κ π ι : Type*} [Fintype κ] [Fintype π] [Fintype ι]
  [DecidableEq κ] [DecidableEq π] [DecidableEq ι]

/-- The signed KKT Jacobian with the parameter added to the free variables.
Its parameter block has identity rows, and the other rows have general
derivatives in the parameter columns. -/
def liftedSignedKKTJacobian (B : Matrix κ κ ℝ) (a : ι → EuclideanSpace ℝ κ)
    (C : Matrix κ π ℝ) (D : Matrix ι π ℝ) :
    Matrix ((κ ⊕ π) ⊕ ι) ((κ ⊕ π) ⊕ ι) ℝ := fun i j =>
  match i, j with
  | .inl (.inl i), .inl (.inl j) => B i j
  | .inl (.inl i), .inl (.inr j) => C i j
  | .inl (.inl i), .inr j => a j i
  | .inl (.inr i), .inl (.inr j) => (1 : Matrix π π ℝ) i j
  | .inr i, .inl (.inl j) => -a i j
  | .inr i, .inl (.inr j) => D i j
  | _, _ => 0

private def liftedActiveEquiv (J : Finset ι) : ((κ ⊕ J) ⊕ π) ≃ indexSet (κ ⊕ π) J :=
  (Equiv.sumAssoc κ J π).trans ((Equiv.sumCongr (Equiv.refl κ) (Equiv.sumComm J π)).trans
    ((Equiv.sumAssoc κ π J).symm.trans
    { toFun := fun i => match i with
        | .inl i => ⟨.inl i, by simp [indexSet]⟩
        | .inr j => ⟨.inr j, by simp [indexSet]⟩
      invFun := fun i => match hi : i.val with
        | .inl i => .inl i
        | .inr j => .inr ⟨j, by simpa [indexSet, hi] using i.property⟩
      left_inv := by rintro (i | i) <;> rfl
      right_inv := by
        intro i
        apply Subtype.ext
        rcases i with ⟨i, hi⟩
        cases i <;> rfl }))

omit [Fintype ι] in
/-- On any chosen active rows the lifted determinant equals the original
signed KKT determinant. -/
theorem selectedDet_liftedSignedKKTJacobian (B : Matrix κ κ ℝ)
    (a : ι → EuclideanSpace ℝ κ) (C : Matrix κ π ℝ) (D : Matrix ι π ℝ) (J : Finset ι) :
    selectedDet (liftedSignedKKTJacobian B a C D) J = (signedKKTMatrix (J := J) B a).det := by
  classical
  let e := liftedActiveEquiv (κ := κ) (π := π) J
  unfold selectedDet
  rw [← det_submatrix_equiv_self e]
  have he : ((liftedSignedKKTJacobian B a C D).submatrix
      (Subtype.val : indexSet (κ ⊕ π) J → (κ ⊕ π) ⊕ ι) Subtype.val).submatrix e e =
      Matrix.fromBlocks (signedKKTMatrix (J := J) B a)
        (Matrix.fromRows C (D.submatrix Subtype.val id)) 0 (1 : Matrix π π ℝ) := by
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> rfl
  rw [he, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- Under LICQ and SCOC the parameter lift satisfies the extended strong
stability determinant test at a complementary KKT point. -/
theorem hasExtendedStrongStability_liftedSignedKKTJacobian
    (g : ι → ℝ) (a : ι → EuclideanSpace ℝ κ) (f : EuclideanSpace ℝ κ)
    (B : EuclideanSpace ℝ ι → Matrix κ κ ℝ) (C : Matrix κ π ℝ) (D : Matrix ι π ℝ)
    (ell : EuclideanSpace ℝ ι) (hg : ∀ i, g i ≤ 0)
    (hell : ell ∈ inequalityMultiplierSet {i | g i = 0} a f)
    (hind : LinearIndependent ℝ (fun i : {i // g i = 0} => a i))
    (hscoc : HasStrongCoherentOrientation {i | g i = 0} a f B) :
    HasExtendedStrongStability (liftedSignedKKTJacobian (B ell) a C D)
      (positive g ell) (biactive g ell) (residual g ell) := by
  obtain ⟨σ, hσ, hsign⟩ := hscoc
  let S := positive g ell
  let Z := biactive g ell
  let M := liftedSignedKKTJacobian (B ell) a C D
  have hR : residual g ell = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hx := (Finset.mem_sdiff.mp hi).2
    by_cases he : g i = 0
    · by_cases hp : 0 < ell i
      · exact hx (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [positive, he, hp])))
      · have hz : ell i = 0 := le_antisymm (le_of_not_gt hp) (hell.1 i)
        exact hx (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [biactive, he, hz])))
    · have hz := hell.2.1 i he
      exact hx (Finset.mem_union_right _ (by simp [inactive, lt_of_le_of_ne (hg i) he, hz]))
  have hh (J : Finset ι) (hJ : J ⊆ Z) : 0 < σ * selectedDet M (S ∪ J) := by
    have hAkt : (↑(S ∪ J) : Set ι) ⊆ {i | g i = 0} := by
      intro i hi
      rcases Finset.mem_union.mp (show i ∈ S ∪ J from hi) with h | h
      · exact ((Finset.mem_filter.mp h).2 : g i = 0 ∧ 0 < ell i).1
      · exact ((Finset.mem_filter.mp (hJ h)).2 : g i = 0 ∧ ell i = 0).1
    let e : ↥(S ∪ J) → {i // g i = 0} := fun i => ⟨i, hAkt i.property⟩
    have hinj : Function.Injective e := fun i j hij =>
      Subtype.ext (congrArg (fun k : {i // g i = 0} => (k : ι)) hij)
    have hBlock : isSCOCBlock {i | g i = 0} a f (S ∪ J) ell := by
      refine ⟨hAkt, hind.comp e hinj, hell, fun i hi => ?_⟩
      by_cases ha : g i = 0
      · have hn : ¬ 0 < ell i := fun hp =>
          hi (Finset.mem_union_left _ (by simp [S, positive, ha, hp]))
        exact le_antisymm (le_of_not_gt hn) (hell.1 i)
      · exact hell.2.1 i ha
    exact (selectedDet_liftedSignedKKTJacobian (B ell) a C D (S ∪ J)) ▸ hsign _ ell hBlock
  have hprod (J J' : Finset ι) (hJ : J ⊆ Z) (hJ' : J' ⊆ Z) :
      0 < selectedDet M (S ∪ J) * selectedDet M (S ∪ J') := by
    have hpos := mul_pos (hh J hJ) (hh J' hJ')
    have hσ₂ : σ * σ = 1 := by rcases hσ with h | h <;> norm_num [h]
    rwa [mul_mul_mul_comm, hσ₂, one_mul] at hpos
  refine ⟨fun J hJ => ?_, fun J hJ J' hJ' => ?_⟩
  · simpa only [Finset.union_empty] using hprod ∅ J (Finset.empty_subset _) hJ
  · rw [hR, Finset.union_empty] at hJ hJ'
    exact (hprod J J' hJ hJ').le

end Constrained
