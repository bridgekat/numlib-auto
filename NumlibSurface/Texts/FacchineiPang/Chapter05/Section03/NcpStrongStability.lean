/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.StrongRegularity
import Numlib.Analysis.Variational.Inequality.Complementarity.CriticalCone
import Numlib.LinearAlgebra.Matrix.PrincipalSchurMinors
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.NcpPrincipalSigns

/-!
# Strong stability of the original nonlinear complementarity problem
-/

open Complementarity Complementarity.KKT Matrix Numlib.Optimization Set

namespace FacchineiPang.Chapter05

open FacchineiPang.Chapter01 FacchineiPang.Chapter03

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "X" => EuclideanSpace ℝ (Empty ⊕ Fin n)
local notation "J" => Matrix (Fin n) (Fin n) ℝ

private noncomputable def embedNcp : E ≃ₗᵢ[ℝ] X :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.emptySum Empty (Fin n)).symm

@[simp] private theorem embedNcp_apply (x : E) (i : Fin n) :
    embedNcp x (Sum.inr i) = x i := rfl

private theorem image_nonnegOrthant_embedNcp :
    embedNcp (n := n) '' nonnegOrthant (Fin n) = mixedComplementarityOrthant := by
  ext x
  obtain ⟨y, rfl⟩ := embedNcp.surjective x
  rw [embedNcp.injective.mem_set_image, mem_nonnegOrthant_iff]
  rfl

private theorem mixedComplementarityField_embedNcp (F : E → E) :
    mixedComplementarityField (fun _ : X => 0) (F ∘ embedNcp.symm) =
      fun y => embedNcp (F (embedNcp.symm y)) := by
  funext y
  ext (i | i)
  · exact i.elim
  · rfl

private theorem toEuclideanLin_symm_single {j : Type*} [Fintype j] [DecidableEq j]
    (A : EuclideanSpace ℝ j →ₗ[ℝ] EuclideanSpace ℝ j) (i k : j) :
    Matrix.toEuclideanLin.symm A i k = A (EuclideanSpace.single k 1) i := by
  have h := congrArg (fun v : EuclideanSpace ℝ j => v i)
    (LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply A) (EuclideanSpace.single k 1))
  change ((Matrix.toEuclideanLin.symm A).toEuclideanLin (EuclideanSpace.single k 1)) i = _ at h
  rw [Matrix.toEuclideanLin_apply] at h
  change ((Matrix.toEuclideanLin.symm A) *ᵥ Pi.single k 1) i = _ at h
  rwa [Matrix.mulVec_single_one] at h

private theorem mixedFieldJacobian_embedNcp_inr {F : E → E} {x : E}
    (hF : DifferentiableAt ℝ F x) (i j : Fin n) :
    mixedFieldJacobian (fun _ : X => 0) (F ∘ embedNcp.symm) (embedNcp x)
      (Sum.inr i) (Sum.inr j) = ncpJacobian F x i j := by
  rw [mixedFieldJacobian, ncpJacobian, toEuclideanLin_symm_single, toEuclideanLin_symm_single]
  rw [ContinuousLinearMap.coe_coe, assembleResidualRows_apply, Sum.elim_inr,
    ContinuousLinearMap.comp_apply]
  have he : embedNcp.symm (EuclideanSpace.single (Sum.inr j) 1 : X) =
      EuclideanSpace.single j 1 := by
    rw [← embedNcp.symm_apply_apply (EuclideanSpace.single j 1)]
    congr 1
    exact (EuclideanSpace.piLpCongrLeft_single (Equiv.emptySum Empty (Fin n)).symm j 1).symm
  have hD := (hF.hasFDerivAt.comp (embedNcp x)
    embedNcp.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv
  have hEval := congrArg
    (fun D : X →L[ℝ] E => D (EuclideanSpace.single (Sum.inr j) 1) i) hD
  change fderiv ℝ (F ∘ embedNcp.symm) (embedNcp x)
    (EuclideanSpace.single (Sum.inr j) 1) i =
      fderiv ℝ F x (embedNcp.symm (EuclideanSpace.single (Sum.inr j) 1)) i at hEval
  rw [he] at hEval
  exact hEval

private theorem selectedDet_embedNcp {F : E → E} {x : E} (hF : DifferentiableAt ℝ F x)
    (S : Finset (Fin n)) :
    selectedDet (mixedFieldJacobian (fun _ : X => 0) (F ∘ embedNcp.symm) (embedNcp x)) S =
      ((ncpJacobian F x).submatrix (Subtype.val : S → Fin n) Subtype.val).det := by
  let e : S ≃ indexSet Empty S := Equiv.ofBijective
    (fun i => ⟨Sum.inr i, by simp [indexSet]⟩) ⟨by
      intro i j hij
      exact Subtype.ext (Sum.inr_injective (congrArg Subtype.val hij)), by
      rintro ⟨(i | i), hi⟩
      · exact i.elim
      · exact ⟨⟨i, by simpa [indexSet] using hi⟩, rfl⟩⟩
  unfold selectedDet
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  exact mixedFieldJacobian_embedNcp_inr hF i j

private theorem positive_embedNcp {F : E → E} {x : E} (hx : IsNonlinearSolution F x) :
    positive (fun i => -F x i) (WithLp.ofLp x) = ncpSupport x := by
  ext i
  simp only [positive, ncpSupport, Finset.mem_filter, Finset.mem_univ, true_and, neg_eq_zero]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  exact (mul_eq_zero.mp (isNonlinearSolution_iff.mp hx i).2.2).resolve_left h.ne'

private theorem biactive_embedNcp (F : E → E) (x : E) :
    biactive (fun i => -F x i) (WithLp.ofLp x) = ncpDegenerate F x := by
  ext i
  simp [biactive, ncpDegenerate, neg_eq_zero, and_comm]

private theorem residual_empty_embedNcp {F : E → E} {x : E} (hx : IsNonlinearSolution F x) :
    KKT.residual (fun i => -F x i) (WithLp.ofLp x) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i
  obtain ⟨hn₁, hn₂, hc⟩ := isNonlinearSolution_iff.mp hx i
  rcases hn₂.lt_or_eq' with hF | hF
  · have hz := (mul_eq_zero.mp hc).resolve_right hF.ne'
    simp [KKT.residual, inactive, hF, hz]
  · rcases hn₁.lt_or_eq' with ht | ht
    · simp [KKT.residual, positive, hF, ht]
    · simp [KKT.residual, biactive, hF, ht]

private theorem ncpSupport_disjoint (F : E → E) (x : E) :
    Disjoint (ncpSupport x) (ncpDegenerate F x) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hp : 0 < x i := by simpa [ncpSupport] using hi
  have hz : x i = 0 ∧ F x i = 0 := by simpa [ncpDegenerate] using hj
  exact hp.ne' hz.1

/-- The NCP constant-shift solution map underlying **Corollary 5.3.20**
of [facchinei2003finite]. The populated complementarity coordinates
are exactly those of the original NCP. -/
theorem corollary_5_3_20_stronglyRegular_iff_principal_products
    {F : E → E} {x : E} (hF : ContDiffAt ℝ 1 F x) (hx : IsNonlinearSolution F x) :
    let γ := ncpSupport x
    let β := ncpDegenerate F x
    let A := ncpJacobian F x
    let d (S : Finset (Fin n)) := (A.submatrix (Subtype.val : S → Fin n) Subtype.val).det
    IsVIStronglyRegularSolution (nonnegOrthant (Fin n)) F x ↔
      ∀ S ⊆ β, 0 < d γ * d (γ ∪ S) := by
  dsimp only
  let a : X := embedNcp x
  let G : X → EuclideanSpace ℝ Empty := fun _ => 0
  let H : X → E := F ∘ embedNcp.symm
  have he : IsVIStronglyRegularSolution mixedComplementarityOrthant
      (mixedComplementarityField G H) a ↔
      IsVIStronglyRegularSolution (nonnegOrthant (Fin n)) F x := by
    rw [← image_nonnegOrthant_embedNcp, show mixedComplementarityField G H = _ from
      mixedComplementarityField_embedNcp F]
    exact embedNcp.isVIStronglyRegularSolution_image_iff
  have hD : ContDiffAt ℝ 1 H a := by
    apply ContDiffAt.comp a _ embedNcp.symm.toContinuousLinearEquiv.contDiff.contDiffAt
    change ContDiffAt ℝ 1 F (embedNcp.symm (embedNcp x))
    rwa [embedNcp.symm_apply_apply]
  have hz : mixedFischerBurmeisterResidual G H a = 0 := by
    ext (i | i)
    · exact i.elim
    · exact fischerBurmeister_eq_zero_iff.mpr (isNonlinearSolution_iff.mp hx i)
  rw [← he, isVIStronglyRegularSolution_iff_hasExtendedStrongStabilityAt contDiffAt_const hD hz]
  unfold hasExtendedStrongStabilityAt
  dsimp only
  have hslack : (fun i => -H a i) = fun i => -F x i := by simp [H, a]
  have hmul : (fun i => a (Sum.inr i)) = WithLp.ofLp x := rfl
  rw [hslack, hmul, positive_embedNcp hx, biactive_embedNcp, residual_empty_embedNcp hx]
  unfold HasExtendedStrongStability
  simp only [H, a, selectedDet_embedNcp (hF.differentiableAt one_ne_zero), Finset.union_empty]
  refine ⟨And.left, fun hs => ⟨hs, ?_⟩⟩
  intro S hS T hT
  rcases (mul_pos_iff.mp (hs S hS)) with h | h
  · exact mul_nonneg h.2.le (pos_of_mul_pos_right (hs T hT) h.1.le).le
  · exact mul_nonneg_of_nonpos_of_nonpos h.2.le (neg_of_mul_pos_right (hs T hT) h.1.le).le

/-- **Corollary 5.3.20** of [facchinei2003finite]. For a solution of
the original NCP, strong stability is equivalent to the P Schur
complement test and to the common strict determinant sign. The
printed clause (c) incorrectly fixes the determinant magnitudes. -/
theorem corollary_5_3_20 {F : E → E} {x : E} (hC : Continuous F)
    (hF : ContDiffAt ℝ 1 F x) (hx : IsNonlinearSolution F x) :
    let γ := ncpSupport x
    let β := ncpDegenerate F x
    let A := ncpJacobian F x
    let a := IsVIStronglyStableSolution (nonnegOrthant (Fin n)) F x
    let b := IsUnit (ncpBasicMatrix F x) ∧ ∀ t ⊆ β, 0 < (A.principalSchur γ t).det
    let c := ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s : Finset (Fin n), γ ⊆ s →
      s ⊆ γ ∪ β → 0 < σ * (A.submatrix (Subtype.val : s → Fin n) Subtype.val).det
    (a ↔ b) ∧ (b ↔ c) := by
  dsimp only
  let A := ncpJacobian F x
  let γ := ncpSupport x
  let β := ncpDegenerate F x
  have hreg :
      IsVIStronglyStableSolution (nonnegOrthant (Fin n)) F x ↔
        IsVIStronglyRegularSolution (nonnegOrthant (Fin n)) F x :=
    ⟨fun h => h.isVIStronglyRegularSolution hC, fun h => h.isVIStronglyStableSolution hC⟩
  have hdet := corollary_5_3_20_stronglyRegular_iff_principal_products hF hx
  have hSchur := isUnit_and_hasPositivePrincipalMinors_principalSchur_iff_det_products A γ β
    (ncpSupport_disjoint F x)
  have hc := corollary_5_3_20_b_iff_c F x
  dsimp only at hdet hSchur hc
  refine ⟨hreg.trans (hdet.trans (hSchur.symm.trans ?_)), hc⟩
  have hsign := principalSchur_positive_iff_principalSigns A γ β (ncpSupport_disjoint F x)
  constructor
  · rintro ⟨hun, hp⟩
    refine ⟨hun, fun T hT => ?_⟩
    have hTpos := hSchur.mp ⟨hun, hp⟩ T hT
    have hEq : (γ ∪ T) \ γ = T := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun h => h.1.resolve_left h.2, fun hi => ⟨Or.inr hi, fun hg =>
        Finset.disjoint_left.mp (ncpSupport_disjoint F x) hg (hT hi)⟩⟩
    rw [det_principal_eq_det_mul_det_principalSchur A γ _ Finset.subset_union_left hun,
      hEq, ← mul_assoc] at hTpos
    exact pos_of_mul_pos_right hTpos (mul_self_nonneg _)
  · rintro ⟨hun, hp⟩
    apply hSchur.mpr
    intro T hT
    obtain ⟨σ, hσ, h⟩ := hsign.mp ⟨hun, hp⟩
    have h₁ := h γ Finset.Subset.rfl Finset.subset_union_left
    have h₂ := h (γ ∪ T) Finset.subset_union_left (Finset.union_subset_union
      Finset.Subset.rfl hT)
    rcases hσ with rfl | rfl
    · simpa only [one_mul] using mul_pos h₁ h₂
    · simpa only [neg_one_mul, neg_mul_neg] using mul_pos h₁ h₂

/-- **Proposition 5.3.21** of [facchinei2003finite]. The actual strongly
stable NCP solutions are the strongly b-regular solutions. Under the
P₀ condition on the non-fixed block, b-regularity is equivalent as well. -/
theorem proposition_5_3_21 {F : E → E} {x : E} (hC : Continuous F)
    (hF : ContDiffAt ℝ 1 F x) (hx : definition_1_1_5 F x) :
    let γ := ncpSupport x
    let β := ncpDegenerate F x
    let A := ncpJacobian F x
    let a := IsVIStronglyStableSolution (nonnegOrthant (Fin n)) F x
    let b := ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s : Finset (Fin n), γ ⊆ s →
      s ⊆ γ ∪ β → 0 < σ * (A.submatrix (Subtype.val : s → Fin n) Subtype.val).det
    let c := definition_3_3_10 F x
    (a ↔ b) ∧ (b → c) ∧
      ((A.submatrix (Subtype.val : (γ ∪ β : Finset (Fin n)) → Fin n)
        Subtype.val).HasNonnegPrincipalMinors → (b ↔ c)) := by
  obtain ⟨hab, hbc⟩ := corollary_5_3_20 hC hF hx
  exact ⟨hab.trans hbc, proposition_5_3_21_b_implies_c F x hx,
    proposition_5_3_21_b_iff_c_of_pZero F x hx⟩

end FacchineiPang.Chapter05
