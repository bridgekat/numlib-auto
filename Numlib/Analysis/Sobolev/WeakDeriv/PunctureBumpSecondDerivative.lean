/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.SecondOrderChainRule
import Numlib.Analysis.Sobolev.WeakDeriv.RemovableSingularity

/-!
# Second derivatives of the puncture cutoff
-/

open Filter Metric
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]

/-- The second derivative of the centered bump is bounded by a geometric
constant divided by the squared radius. -/
theorem exists_norm_iteratedFDeriv_two_punctureBump_le [FiniteDimensional ℝ E] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∀ x : E,
      ‖iteratedFDeriv ℝ 2 (punctureBump (0 : E) δ) x‖ ≤ K / δ ^ 2 := by
  let b : E → ℝ := unitPunctureBump E
  have hb : ContDiff ℝ ∞ b := (unitPunctureBump E).contDiff
  have hs := (unitPunctureBump E).hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) 2
  obtain ⟨K, hK⟩ := hs.exists_bound_of_continuous
    (hb.continuous_iteratedFDeriv (by simp : (2 : ℕ∞ω) ≤ ∞))
  have hK0 := (norm_nonneg _).trans (hK 0)
  refine ⟨K, hK0, ?_⟩
  intro δ hδ x
  let L : E →L[ℝ] E := δ⁻¹ • ContinuousLinearMap.id ℝ E
  have hder : fderiv ℝ (L : E → E) = fun _ => L :=
    funext fun _ => L.hasFDerivAt.fderiv
  have hLzero : iteratedFDeriv ℝ 2 L x = 0 := by
    ext z
    rw [iteratedFDeriv_two_apply, hder]
    simp
  have hLnorm : ‖L‖ ≤ δ⁻¹ := by
    change ‖δ⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤ δ⁻¹
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have heq : punctureBump (0 : E) δ = b ∘ L := by
    funext y
    simp [punctureBump, b, L]
  rw [heq]
  calc
    _ ≤ ‖iteratedFDeriv ℝ 2 b (L x)‖ * ‖L‖ ^ 2 := by
      simpa only [hder, hLzero, norm_zero, mul_zero, add_zero] using
        norm_iteratedFDeriv_two_comp_le (hb.of_le (by simp)) L.contDiff x
    _ ≤ K * (δ⁻¹) ^ 2 := mul_le_mul (hK _) (pow_le_pow_left₀ (norm_nonneg _) hLnorm 2)
      (sq_nonneg _) hK0
    _ = K / δ ^ 2 := by rw [inv_pow, div_eq_mul_inv]

/-- The centered bump is locally constant strictly inside its inner ball
and strictly outside its outer ball. Its second derivative vanishes there. -/
theorem iteratedFDeriv_two_punctureBump_eq_zero {δ : ℝ} {x : E} (hδ : 0 < δ)
    (hx : ‖x‖ < δ ∨ 2 * δ < ‖x‖) :
    iteratedFDeriv ℝ 2 (punctureBump (0 : E) δ) x = 0 := by
  rcases hx with h | h
  · have hloc : punctureBump (0 : E) δ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [continuous_norm.continuousAt.tendsto (gt_mem_nhds h)] with y hy
      exact punctureBump_eq_one hδ (by simpa using hy.le)
    exact ((hloc.iteratedFDeriv (𝕜 := ℝ) 2).self_of_nhds).trans
      (congrFun (iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0) _) x)
  · have hloc : punctureBump (0 : E) δ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.tendsto (lt_mem_nhds h)] with y hy
      exact punctureBump_eq_zero hδ (by simpa using hy.le)
    exact ((hloc.iteratedFDeriv (𝕜 := ℝ) 2).self_of_nhds).trans
      (congrFun (iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0) _) x)
