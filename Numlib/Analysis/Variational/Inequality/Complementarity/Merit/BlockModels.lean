/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.RowwiseModels
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Regularity
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Existence
import Numlib.LinearAlgebra.Matrix.PrincipalSchur
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Principal-block nonsingularity of rowwise residual models
-/

open InnerProductSpace Matrix Numlib.Optimization Set

namespace Complementarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ

/-- A scalar derivative has the signs and coordinate zero sets required by
the principal-block nonsingularity test. -/
def HasResidualRowSigns (p : Pair) (J : Row) : Prop :=
  J (1, 0) ≤ 0 ∧ J (0, 1) ≤ 0 ∧
  (p.1 = 0 ∧ 0 < p.2 → J (0, 1) = 0) ∧
  (0 < p.1 ∧ p.2 = 0 → J (1, 0) = 0) ∧
  (J (1, 0) = 0 → (0 < p.1 ∧ p.2 = 0) ∨ p = 0) ∧
  (J (1, 0) < 0 ∨ J (0, 1) < 0)

private theorem scalarRow_eq (J : Row) (p : Pair) :
    J p = p.1 * J (1, 0) + p.2 * J (0, 1) := by
  conv_lhs =>
    rw [show p = p.1 • ((1, 0) : Pair) + p.2 • ((0, 1) : Pair) by ext <;> simp]
  simp only [map_add, map_smul, smul_eq_mul]

/-- If each row has the required signs and coordinate zero sets, the
principal-block assumptions give a nonsingular rowwise Newton model. -/
theorem isUnit_residualNewtonModel_of_blockRegularity {F : E → E} {x : E}
    {T : Pair → Set Row} {H : E →L[ℝ] E}
    (hH : H ∈ residualNewtonModels T F x)
    (hsign : ∀ i J, J ∈ T (residualCoordinate F i x) →
      HasResidualRowSigns (residualCoordinate F i x) J)
    (hM : let α := Finset.univ.filter (fun i ↦ x i = 0 ∧ 0 < F x i)
          let β := Finset.univ.filter (fun i ↦ x i = 0 ∧ F x i = 0)
          let γ := Finset.univ.filter (fun i ↦ 0 < x i ∧ F x i = 0)
          (Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap).HasComplementarityBlockRegularity
            α β γ) : IsUnit H := by
  rcases hH with ⟨J, hJ, hEq⟩
  let a (i : ι) := -J i (1, 0)
  let b (i : ι) := -J i (0, 1)
  let M := Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap
  let N := Matrix.diagonal a + Matrix.diagonal b * M
  have hunit : IsUnit N := by
    apply Matrix.HasComplementarityBlockRegularity.isUnit_diagonal_add_diagonal_mul hM
    · intro i
      exact neg_nonneg.mpr (hsign i _ (hJ i)).1
    · intro i
      exact neg_nonneg.mpr (hsign i _ (hJ i)).2.1
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact neg_eq_zero.mpr ((hsign i _ (hJ i)).2.2.1 h)
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact neg_eq_zero.mpr ((hsign i _ (hJ i)).2.2.2.1 h)
    · intro i hi
      rcases (hsign i _ (hJ i)).2.2.2.2.1 (neg_eq_zero.mp hi) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      · have h' : x i = 0 ∧ F x i = 0 :=
          ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h'⟩)
    · intro i
      exact (hsign i _ (hJ i)).2.2.2.2.2.imp neg_pos.mpr neg_pos.mpr
  have he (v : E) : M *ᵥ WithLp.ofLp v = WithLp.ofLp (fderiv ℝ F x v) := by
    exact congrArg WithLp.ofLp (LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply _) v)
  have hNeg : Matrix.toEuclideanLin N = (-H).toLinearMap := by
    ext v i
    change (N *ᵥ WithLp.ofLp v) i = -H v i
    rw [hEq i v, scalarRow_eq]
    change (N *ᵥ WithLp.ofLp v) i = -(v i * J i (1, 0) + fderiv ℝ F x v i * J i (0, 1))
    rw [show N = Matrix.diagonal a + Matrix.diagonal b * M from rfl, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, he]
    simp [a, b, Matrix.mulVec_diagonal]
    ring
  have hAlg : Matrix.toLinAlgEquiv (EuclideanSpace.basisFun ι ℝ).toBasis N =
      (-H).toLinearMap := hNeg
  have hEnd : IsUnit (-H).toLinearMap := hAlg ▸ hunit.map
    (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun ι ℝ).toBasis).toRingEquiv
  exact (IsUnit.neg_iff H).mp (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr hEnd)

private theorem weighted_sign_of_row {r s c : ℝ}
    (hzero : s = 0 ↔ r = 0) (hneg : s < 0 ↔ r < 0) (hc : r ≠ 0 → c < 0) :
    (0 < c * s ↔ r < 0) ∧ (c * s = 0 ↔ r = 0) ∧ (c * s < 0 ↔ 0 < r) := by
  rcases lt_trichotomy r 0 with hr | hr | hr
  · have hpos := mul_pos_of_neg_of_neg (hc hr.ne) (hneg.mpr hr)
    simp [hr, hr.ne, hpos, hpos.ne', hr.not_gt, hpos.not_gt]
  · simp [hr, hzero.mpr hr]
  · have hs : 0 < s := lt_of_le_of_ne (not_lt.mp fun hs ↦ (hneg.mp hs).not_gt hr)
      (fun he ↦ hr.ne' (hzero.mp he.symm))
    have hn := mul_neg_of_neg_of_pos (hc hr.ne') hs
    simp [hr, hr.ne', hn, hn.ne, hr.not_gt, hn.not_gt]

omit [DecidableEq ι] in
/-- At a stationary point of a residual merit with the Fischer–Burmeister sign
pattern and strictly negative scalar weights off the zero set, FB regularity
characterizes nonlinear complementarity solutions. -/
theorem isNonlinearSolution_iff_isFischerBurmeisterRegular_of_rowSigns
    {F : E → E} {x : E} {ψ : Pair → ℝ}
    (hF : DifferentiableAt ℝ F x) (hLip : LocallyLipschitz ψ) (hC : IsComplementarityFunction ψ)
    (hDiff : ∀ p, ψ p ≠ 0 → ContDiffAt ℝ 1 ψ p)
    (hSign : ∀ p, ψ p < 0 ↔ fischerBurmeister p.1 p.2 < 0)
    (hWeight : ∀ p J, ψ p ≠ 0 → J ∈ clarkeJacobianWithin ψ univ p → J (1, 0) < 0 ∧ J (0, 1) < 0)
    (hS : gradient (euclideanResidualMerit ψ F) x = 0) :
    IsNonlinearSolution F x ↔ IsFischerBurmeisterRegular F x := by
  classical
  rw [isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero]
  let R := fischerBurmeisterResidual F x
  constructor
  · intro h z hz hzC _ _
    exact (hz (by ext i; exact hzC i (congrArg (fun r : E ↦ r i) h))).elim
  · intro h
    by_contra hR
    have hnonempty (i : ι) :
        (clarkeJacobianWithin ψ univ (residualCoordinate F i x)).Nonempty := by
      obtain ⟨L, U, hU, hL⟩ := hLip (residualCoordinate F i x)
      obtain ⟨A, hA⟩ := limitingJacobianWithin_nonempty_of_lipschitzOnWith
        isOpen_univ (mem_univ (residualCoordinate F i x)) hU hL
      exact ⟨A, limitingJacobianWithin_subset_clarkeJacobianWithin hA⟩
    choose J hJ using hnonempty
    let s (i : ι) := ψ (residualCoordinate F i x)
    let v (i : ι) := J i (1, 0) * s i
    let z : E := WithLp.toLp 2 (fun i ↦ J i (0, 1) * s i)
    have hzero (i : ι) : s i = 0 ↔ R i = 0 :=
      (hC _ _).trans fischerBurmeister_eq_zero_iff.symm
    have hneg (i : ι) : s i < 0 ↔ R i < 0 := hSign _
    have hv (i : ι) : (0 < v i ↔ R i < 0) ∧ (v i = 0 ↔ R i = 0) ∧ (v i < 0 ↔ 0 < R i) :=
      weighted_sign_of_row (hzero i) (hneg i) fun h ↦
        (hWeight _ _ (fun he ↦ h ((hzero i).mp he)) (hJ i)).1
    have hz (i : ι) : (0 < z i ↔ R i < 0) ∧ (z i = 0 ↔ R i = 0) ∧ (z i < 0 ↔ 0 < R i) :=
      weighted_sign_of_row (hzero i) (hneg i) fun h ↦
        (hWeight _ _ (fun he ↦ h ((hzero i).mp he)) (hJ i)).2
    have hz₀ : z ≠ 0 := fun he ↦ hR (by
      ext i
      exact (hz i).2.1.mp (congrArg (fun w : E ↦ w i) he))
    obtain ⟨y, hy, hyC, hyP, hyN, hJac⟩ := h z hz₀
      (fun i ↦ (hz i).2.1.mpr) (fun i ↦ (hz i).1.mpr) (fun i ↦ (hz i).2.2.mpr)
    have hy' : ∃ i, y i ≠ 0 := by
      by_contra! hzero
      exact hy (by ext i; exact hzero i)
    obtain ⟨j, hj⟩ := hy'
    have hnonneg (i : ι) : 0 ≤ v i * y i := by
      rcases lt_trichotomy (R i) 0 with hi | hi | hi
      · exact mul_nonneg ((hv i).1.mpr hi).le (hyP i hi)
      · rw [(hv i).2.1.mpr hi, zero_mul]
      · exact mul_nonneg_of_nonpos_of_nonpos ((hv i).2.2.mpr hi).le (hyN i hi)
    have hp : 0 < v j * y j := by
      rcases lt_trichotomy (R j) 0 with hi | hi | hi
      · exact mul_pos ((hv j).1.mpr hi) (lt_of_le_of_ne (hyP j hi) hj.symm)
      · exact (hj (hyC j hi)).elim
      · exact mul_pos_of_neg_of_neg ((hv j).2.2.mpr hi) (lt_of_le_of_ne (hyN j hi) hj)
    have hsum : 0 < ∑ i, v i * y i := hp.trans_le
      (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ j))
    let A := assembleResidualRows fun i ↦ (J i).comp (residualCoordinateModel F i x)
    have hA : IsClarkeResidualModel ψ F x A := ⟨J, hJ, fun _ _ ↦ rfl⟩
    have hg := gradient_euclideanResidualMerit_eq_adjoint_of_model hF hLip hDiff hA
    have hs : inner ℝ (euclideanResidual ψ F x) (A y) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← hg, hS, inner_zero_left]
    rw [PiLp.inner_apply] at hs
    have hrewrite : (∑ i, inner ℝ (euclideanResidual ψ F x i) (A y i)) =
        (∑ i, v i * y i) + ∑ i, z i * fderiv ℝ F x y i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change J i (y i, fderiv ℝ F x y i) * s i =
        (J i (1, 0) * s i) * y i + (J i (0, 1) * s i) * fderiv ℝ F x y i
      rw [scalarRow_eq]
      ring
    rw [hrewrite] at hs
    linarith only [hs, hsum, hJac]

end Complementarity
