/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Mixed
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.KanzowKleinmichelSigns

/-!
# Principal-block nonsingularity for mixed Fischer–Burmeister models
-/

open Matrix Numlib.Optimization Set

namespace Complementarity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "X" => EuclideanSpace ℝ (ι ⊕ κ)
local notation "U" => EuclideanSpace ℝ ι
local notation "V" => EuclideanSpace ℝ κ
local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ

/-- The stacked Jacobian of the free and constrained fields in mixed complementarity. -/
noncomputable def mixedFieldJacobian (G : X → U) (H : X → V) (x : X) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.toEuclideanLin.symm
    (assembleResidualRows (Sum.elim (fun i ↦ (EuclideanSpace.proj i).comp (fderiv ℝ G x))
      (fun i ↦ (EuclideanSpace.proj i).comp (fderiv ℝ H x)))).toLinearMap

private theorem scalarRow_eq (J : Row) (p : Pair) :
    J p = p.1 * J (1, 0) + p.2 * J (0, 1) := by
  conv_lhs =>
    rw [show p = p.1 • ((1, 0) : Pair) + p.2 • ((0, 1) : Pair) by ext <;> simp]
  simp only [map_add, map_smul, smul_eq_mul]

open Classical in
/-- The free rows belong to the block eliminated by the Schur complement.
With Clarke scalar rows and the principal-block hypotheses, the resulting
mixed Fischer–Burmeister model is nonsingular. -/
theorem isUnit_mixedResidualNewtonModel_of_blockRegularity
    {G : X → U} {H : X → V} {x : X} {T : Pair → Set Row} {A : X →L[ℝ] X}
    (hA : A ∈ mixedResidualNewtonModels T G H x)
    (hT : ∀ p, T p ⊆ clarkeJacobianWithin (fun z : Pair ↦ fischerBurmeister z.1 z.2) univ p)
    (hM : let α := Finset.univ.filter (Sum.elim (fun _ : ι ↦ False)
            (fun i ↦ x (Sum.inr i) = 0 ∧ 0 < H x i))
          let β := Finset.univ.filter (Sum.elim (fun _ : ι ↦ False)
            (fun i ↦ x (Sum.inr i) = 0 ∧ H x i = 0))
          let γ := Finset.univ.filter (Sum.elim (fun _ : ι ↦ True)
            (fun i ↦ 0 < x (Sum.inr i) ∧ H x i = 0))
          (mixedFieldJacobian G H x).HasComplementarityBlockRegularity α β γ) :
    IsUnit A := by
  obtain ⟨J, hJ, hFree, hCon⟩ := hA
  have hSigns (i : κ) : HasResidualRowSigns (mixedResidualCoordinate H i x) (J i) := by
    apply hasResidualRowSigns_kanzowKleinmichel (q := 1) (by norm_num) (by norm_num)
    simpa only [kanzowKleinmichel_one] using hT _ (hJ i)
  let a : ι ⊕ κ → ℝ := Sum.elim (fun _ ↦ 0) (fun i ↦ -J i (1, 0))
  let b : ι ⊕ κ → ℝ := Sum.elim (fun _ ↦ 1) (fun i ↦ -J i (0, 1))
  let s : ι ⊕ κ → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  let M := mixedFieldJacobian G H x
  let N := Matrix.diagonal a + Matrix.diagonal b * M
  have hunit : IsUnit N := by
    apply Matrix.HasComplementarityBlockRegularity.isUnit_diagonal_add_diagonal_mul hM
    · rintro (i | i)
      · exact le_rfl
      · exact neg_nonneg.mpr (hSigns i).1
    · rintro (i | i)
      · exact zero_le_one
      · exact neg_nonneg.mpr (hSigns i).2.1
    · rintro (i | i) hi
      · have h := (Finset.mem_filter.mp hi).2
        exact h.elim
      · exact neg_eq_zero.mpr ((hSigns i).2.2.1 (Finset.mem_filter.mp hi).2)
    · rintro (i | i) hi
      · rfl
      · exact neg_eq_zero.mpr ((hSigns i).2.2.2.1 (Finset.mem_filter.mp hi).2)
    · rintro (i | i) hi
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)
      · rcases (hSigns i).2.2.2.2.1 (neg_eq_zero.mp hi) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · have h' : x (Sum.inr i) = 0 ∧ H x i = 0 :=
            ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
    · rintro (i | i)
      · exact Or.inr zero_lt_one
      · exact (hSigns i).2.2.2.2.2.imp neg_pos.mpr neg_pos.mpr
  have hS : IsUnit (Matrix.diagonal s) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    apply Finset.prod_ne_zero_iff.mpr
    rintro (i | i) _ <;> simp [s]
  let B := assembleResidualRows (Sum.elim (fun i ↦ (EuclideanSpace.proj i).comp (fderiv ℝ G x))
    (fun i ↦ (EuclideanSpace.proj i).comp (fderiv ℝ H x)))
  have he (w : X) : M *ᵥ WithLp.ofLp w = WithLp.ofLp (B w) := by
    exact congrArg WithLp.ofLp (LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply _) w)
  have hLin : Matrix.toEuclideanLin (Matrix.diagonal s * N) = A.toLinearMap := by
    ext w j
    change ((Matrix.diagonal s * N) *ᵥ WithLp.ofLp w) j = A w j
    rw [← Matrix.mulVec_mulVec, show N = Matrix.diagonal a + Matrix.diagonal b * M from rfl,
      Matrix.add_mulVec, ← Matrix.mulVec_mulVec, he]
    simp only [Matrix.mulVec_diagonal, Pi.add_apply]
    cases j with
    | inl i => simp [s, a, b, B, hFree]
    | inr i =>
      rw [hCon, scalarRow_eq]
      simp [s, a, b, B]
      ring
  have hAlg : Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (ι ⊕ κ) ℝ).toBasis
      (Matrix.diagonal s * N) = A.toLinearMap := hLin
  have hEnd : IsUnit A.toLinearMap := hAlg ▸ (hS.mul hunit).map
    (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (ι ⊕ κ) ℝ).toBasis).toRingEquiv
  exact ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr hEnd

end Complementarity
