/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.LocalExtr

/-!
# Local maxima of analytic convex functions
-/

open Filter Set Topology

namespace ConvexOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex real analytic function on a normed space is constant if it
attains a local maximum. -/
theorem eq_const_of_analyticOnNhd_of_isLocalMax {f : E → ℝ} {a : E}
    (hc : ConvexOn ℝ univ f) (hf : AnalyticOnNhd ℝ f univ)
    (ha : IsLocalMax f a) : f = fun _ ↦ f a := by
  have hcont : ContinuousAt (fun x : E ↦ a + a - x) a :=
    (continuous_const.sub continuous_id).continuousAt
  have hreflect : Tendsto (fun x : E ↦ a + a - x) (𝓝 a) (𝓝 a) := by
    simpa only [add_sub_cancel_right] using hcont.tendsto
  have hnear : ∀ᶠ x in 𝓝 a, f x ≤ f a := ha
  have hnear' : ∀ᶠ x in 𝓝 a, f (a + a - x) ≤ f a := hreflect.eventually hnear
  refine hf.eq_of_eventuallyEq analyticOnNhd_const (z₀ := a) ?_
  filter_upwards [hnear, hnear'] with x hx hy
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (a + a - x) = a := by
    rw [← smul_add, show x + (a + a - x) = a + a by abel, ← two_smul ℝ a, smul_smul]
    norm_num
  have h := hc.2 (mem_univ x) (mem_univ (a + a - x))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  rw [hmid, smul_eq_mul, smul_eq_mul] at h
  exact le_antisymm hx (by linarith only [h, hy])

end ConvexOn
