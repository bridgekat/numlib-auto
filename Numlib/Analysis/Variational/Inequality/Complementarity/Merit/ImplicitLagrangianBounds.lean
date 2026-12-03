/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.ImplicitLagrangian
import Numlib.Analysis.Variational.Inequality.Complementarity.MinSelection

/-!
# Level-set comparison for the implicit Lagrangian
-/

open Bornology Filter Set

namespace Complementarity.ImplicitLagrangian

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem residualNorm_le_max_ratio_mul {K : Set E} (hne : K.Nonempty)
    (hcl : IsClosed K) (hcv : Convex ℝ K) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (F : E → E) (x : E) :
    DGap.residualNorm K F c x ≤ max 1 (d / c) * DGap.residualNorm K F d x := by
  rcases lt_trichotomy c d with h | rfl | h
  · have hcomp := (DGap.residualNorm_comparison hne hcl hcv hc h F x).2
    have hratio : 1 ≤ d / c := (le_div_iff₀ hc).mpr (by simpa only [one_mul] using h.le)
    rw [max_eq_right hratio, div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
    exact hcomp
  · rw [div_self hc.ne', max_self, one_mul]
  · have hcomp := (DGap.residualNorm_comparison hne hcl hcv hd h F x).1
    exact hcomp.trans ((one_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))

private theorem naturalMap_orthant_eq_minResidual (F : E → E) (x : E) :
    variationalInequalityNaturalMap (nonnegOrthant ι) F x = minResidual id F x := by
  rw [variationalInequalityNaturalMap, bestApprox_nonnegOrthant]
  ext i
  simp only [PiLp.sub_apply, minResidual_apply, id_eq]
  rcases le_total (x i) (F x i) with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), sub_zero, min_eq_left h]
  · rw [max_eq_right (sub_nonneg.mpr h), sub_sub_cancel, min_eq_right h]

/-- The implicit Lagrangian is comparable to the squared minimum residual norm.
It tends to infinity on the cobounded filter exactly when the residual norm does. -/
theorem merit_comparison_sq_minResidual {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (F : E → E) :
    (∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x : E,
      c * ‖minResidual id F x‖ ^ 2 ≤ merit a b F x ∧
        merit a b F x ≤ C * ‖minResidual id F x‖ ^ 2) ∧
    (Tendsto (merit a b F) (cobounded E) atTop ↔
      Tendsto (fun x => ‖minResidual id F x‖) (cobounded E) atTop) := by
  let K := nonnegOrthant ι
  have hne : K.Nonempty := ⟨0, (nonnegOrthantCone ι).zero_mem⟩
  have hcv : Convex ℝ K := (nonnegOrthantCone ι : ConvexCone ℝ E).convex
  have hcl : IsClosed K := by
    have he : K = ⋂ i : ι, {x : E | 0 ≤ x i} := by
      ext x
      simp [K]
    rw [he]
    exact isClosed_iInter fun i => isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  have hb := ha.trans hab
  let A := max 1 (a⁻¹)
  let B := max 1 b
  let m := (b - a) / 2
  have hm : 0 < m := by dsimp only [m]; linarith
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let c := m / B ^ 2
  let C := m * A ^ 2
  have hc : 0 < c := div_pos hm (sq_pos_of_pos hB)
  have hC : 0 < C := mul_pos hm (sq_pos_of_pos hA)
  have hbnd (x : E) : c * ‖minResidual id F x‖ ^ 2 ≤ merit a b F x ∧
      merit a b F x ≤ C * ‖minResidual id F x‖ ^ 2 := by
    have h₁ : DGap.residualNorm K F 1 x = ‖minResidual id F x‖ := by
      simpa only [DGap.residualNorm, inv_one, one_smul] using
        congrArg norm (naturalMap_orthant_eq_minResidual F x)
    have hLower : ‖minResidual id F x‖ ≤ B * DGap.residualNorm K F b x := by
      simpa only [B, div_one, h₁] using
        residualNorm_le_max_ratio_mul hne hcl hcv zero_lt_one hb F x
    have hUpper : DGap.residualNorm K F a x ≤ A * ‖minResidual id F x‖ := by
      simpa only [A, one_div, h₁] using
        residualNorm_le_max_ratio_mul hne hcl hcv ha zero_lt_one F x
    have hₐ : DGap.residualNorm K F a x ^ 2 ≤ (A * ‖minResidual id F x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hUpper 2
    have hᵦ := pow_le_pow_left₀ (norm_nonneg _) hLower 2
    have h := (DGap.value_residualNorm_bounds hne hcl hcv ha hab F x).1
    change m * DGap.residualNorm K F b x ^ 2 ≤ merit a b F x ∧
      merit a b F x ≤ m * DGap.residualNorm K F a x ^ 2 at h
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ h.1
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hB)]
      rw [mul_pow] at hᵦ
      nlinarith only [mul_le_mul_of_nonneg_left hᵦ hm.le]
    · refine h.2.trans ?_
      dsimp only [C]
      rw [mul_assoc]
      rw [mul_pow] at hₐ
      exact mul_le_mul_of_nonneg_left hₐ hm.le
  refine ⟨⟨c, hc, C, hC, hbnd⟩, ⟨?_, ?_⟩⟩
  · intro hθ
    apply Filter.tendsto_atTop.mpr
    intro R
    filter_upwards [hθ.eventually_ge_atTop (C * (max 0 R) ^ 2)] with x hx
    have he := (le_of_mul_le_mul_left (hx.trans (hbnd x).2) hC)
    exact (le_max_right 0 R).trans ((sq_le_sq₀ (le_max_left 0 R) (norm_nonneg _)).mp he)
  · intro hr
    exact tendsto_atTop_mono (fun x => (hbnd x).1)
      ((tendsto_const_mul_atTop_of_pos hc).mpr ((tendsto_pow_atTop two_ne_zero).comp hr))

end Complementarity.ImplicitLagrangian
