/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Convex
import Numlib.Analysis.Variational.Inequality.CriticalCone

/-!
# Normal residual and feasible tangent descent

The projection of a vector onto the tangent cone has length equal to
the distance to the normal cone. Its normalization attains this normal
residual in the inner pairing.
-/

open Metric Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If a vector has positive distance from the normal cone of a convex
set, its pairing with some unit positive tangent direction equals this
distance. -/
theorem exists_unit_posTangent_inner_eq_infDist_normalCone {K : Set E} (hK : Convex ℝ K)
    {x : E} (hx : x ∈ K) {u : E} (hu : 0 < infDist u (normalCone (innerₗ E) K x)) :
    ∃ d ∈ posTangentConeAt K x, ‖d‖ = 1 ∧
      inner ℝ u d = infDist u (normalCone (innerₗ E) K x) := by
  obtain ⟨C, hC, heC⟩ := exists_isClosed_pointedCone_eq_posTangentConeAt hK hx
  let q := bestApprox (C : Set E) u
  let p := u - q
  have hn : normalCone (innerₗ E) K x = polarCone (innerₗ E) (C : Set E) := by
    rw [normalCone_eq_polarCone_posTangentConeAt hK hx, heC]
  have hqe := isBestApprox_bestApprox_of_isClosed ⟨0, C.zero_mem⟩ hC C.convex u
  have hqC : q ∈ C := hqe.1
  have hVI (w : E) (hw : w ∈ C) : inner ℝ p (w - q) ≤ 0 :=
    inner_sub_bestApprox_le_zero ⟨0, C.zero_mem⟩ hC C.convex u w hw
  have hpq : inner ℝ p q = 0 := by
    have h₀ := hVI 0 C.zero_mem
    have h₂ := hVI (q + q) (C.add_mem hqC hqC)
    rw [zero_sub, inner_neg_right, neg_nonpos] at h₀
    rw [add_sub_cancel_right] at h₂
    exact le_antisymm h₂ h₀
  have hpN : p ∈ normalCone (innerₗ E) K x := by
    rw [hn, mem_polarCone]
    intro w hw
    have h := hVI w hw
    rw [inner_sub_right, hpq, sub_zero, real_inner_comm] at h
    exact h
  have hpBest : IsBestApprox (normalCone (innerₗ E) K x) u p := by
    apply (isBestApprox_iff_inner_le_zero
      (hn ▸ convex_polarCone (innerₗ E) (C : Set E)) hpN).mpr
    intro w hw
    rw [show u - p = q by simp [p], inner_sub_right, real_inner_comm p q, hpq, sub_zero]
    rw [hn, mem_polarCone] at hw
    exact hw q hqC
  have he : ‖q‖ = infDist u (normalCone (innerₗ E) K x) := by
    have h := hpBest.norm_sub_eq_infDist
    simpa only [show u - p = q by simp [p]] using h
  have hq : 0 < ‖q‖ := he ▸ hu
  let d := ‖q‖⁻¹ • q
  refine ⟨d, heC.symm ▸ C.smul_mem (inv_nonneg.mpr hq.le) hqC, ?_, ?_⟩
  · change ‖‖q‖⁻¹ • q‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le), inv_mul_cancel₀ hq.ne']
  · have huq : inner ℝ u q = ‖q‖ ^ 2 := by
      rw [show u = p + q by simp [p], inner_add_left, hpq, zero_add, real_inner_self_eq_norm_sq]
    rw [show d = ‖q‖⁻¹ • q from rfl, inner_smul_right, huq, ← he]
    field_simp

end ConvexAnalysis
