/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.FiniteCurveWitness

/-!
# Analytic arcs in odd polynomial cusps
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

/-- A punctured semianalytic germ in the curve `y² = x^(2k+1)` admits an
analytic arc. The monomial parametrization is valid also at the singular
point, where the ordinary tangent is repeated for positive `k`. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_odd_cusp {S : Set (ℝ × ℝ)}
    (hS : IsSemianalytic S) (hcl : (0, 0) ∈ closure S) (hmiss : (0, 0) ∉ S)
    (k : ℕ) (hcurve : ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ), z.2 ^ 2 = z.1 ^ (2 * k + 1)) :
    HasAnalyticArcWithinAt S (0, 0) := by
  let γ (t : ℝ) : ℝ × ℝ := (t ^ 2, t ^ (2 * k + 1))
  have hγ : AnalyticAt ℝ γ 0 := (analyticAt_id.pow 2).prod (analyticAt_id.pow (2 * k + 1))
  have hγ₀ : γ 0 = (0, 0) := by simp [γ]
  rw [← hγ₀]
  refine hS.hasAnalyticArcWithinAt_of_closure_preimage hγ ?_ (hγ₀.symm ▸ hmiss)
  rw [eventually_nhdsWithin_iff] at hcurve
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hcurve
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hcl (min (ε ^ 2) η)
    (lt_min (sq_pos_of_pos hε) hη)
  have he : z.2 ^ 2 = z.1 ^ (2 * k + 1) :=
    hball (show z ∈ ball ((0, 0) : ℝ × ℝ) η from
      by rw [mem_ball, dist_comm]; exact hd.trans_le (min_le_right _ _)) hz
  have hx : z.1 ≠ 0 := by
    intro hz₁
    have hz₂ : z.2 = 0 := sq_eq_zero_iff.mp (he.trans (by simp [hz₁]))
    exact hmiss ((Prod.ext hz₁ hz₂ : z = (0, 0)) ▸ hz)
  have hp : z.1 ^ (2 * k + 1) = z.1 * (z.1 ^ k) ^ 2 := by
    rw [show 2 * k + 1 = k * 2 + 1 by omega, pow_succ, pow_mul, mul_comm]
  let t := z.2 / z.1 ^ k
  have ht : t ^ 2 = z.1 := by
    dsimp [t]
    rw [div_pow, he, hp, mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ hx))]
  have hpoint : γ t = z := by
    refine Prod.ext ht ?_
    change t ^ (2 * k + 1) = z.2
    rw [pow_succ, pow_mul, ht]
    change z.1 ^ k * (z.2 / z.1 ^ k) = z.2
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero k hx)]
  have hxclose : |z.1| < ε ^ 2 := by
    rw [Prod.dist_eq, max_lt_iff] at hd
    have hfst := hd.1.trans_le (min_le_left _ _)
    simpa only [Real.dist_eq, zero_sub, abs_neg] using hfst
  have htclose : |t| < ε := (sq_lt_sq₀ (abs_nonneg _) hε.le).mp (by
    rw [sq_abs, ht]
    exact (le_abs_self _).trans_lt hxclose)
  refine ⟨t, ?_, ?_⟩
  · change γ t ∈ S
    rwa [hpoint]
  · simpa only [Real.dist_eq, zero_sub, abs_neg] using htclose

end RealAnalyticGeometry
