/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Optimization.Optimality.LogarithmicExactPenalty

/-!
# Local exact penalization with the logarithmic residual
-/

open Filter Metric Set
open scoped NNReal Topology

namespace FacchineiPang.Chapter06

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin m)

/-- **Exercise 6.9.14** of [facchinei2003finite], with continuity at the
reference point. The logarithmic penalty is zero at feasible points,
using the continuous extension at residual zero. -/
theorem exercise_6_9_14_of_continuousAt {X : Set E} {g : E → V} {θ : E → ℝ} {a : E}
    {L : ℝ≥0} {δ c γ : ℝ} (hδ : 0 < δ) (_hc : 0 < c) (hγ : 0 < γ)
    (hθ : LipschitzOnWith L θ (X ∩ ball a δ)) (hg : ContinuousAt g a) :
    let S := {x ∈ X | ∀ i, g x i ≤ 0}
    let r := fun x => ‖(WithLp.toLp 2 (fun i => max 0 (g x i)) : V)‖
    a ∈ S → IsClosed S →
    (∀ᶠ x in 𝓝[X] a, infDist x S ≤ c * r x ^ γ) →
    (IsLocalMinOn θ S a ↔ IsLocalMinOn (fun x => θ x - (Real.log (r x))⁻¹) X a) := by
  intro S r ha hS hb
  have hr : ContinuousAt r a := by
    apply ContinuousAt.norm
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp ?_
    exact continuousAt_pi.mpr fun i =>
      continuousAt_const.max ((PiLp.continuous_apply 2 _ i).continuousAt.comp hg)
  have hzero (x : E) (hx : x ∈ S) : r x = 0 := by
    apply norm_eq_zero.mpr
    exact PiLp.ext fun i => max_eq_left (hx.2 i)
  exact isLocalMinOn_iff_logarithmicExactPenalty ha hS (fun _ hx => hx.1) hδ hθ
    hr (fun _ _ => norm_nonneg _) hzero hγ hb

/-- The uncut logarithmic penalty of **Exercise 6.9.14** of [facchinei2003finite]
can fail for a discontinuous scalar inequality. The feasible set is closed
and the stated local error bound holds. -/
theorem counterexample_6_9_14_without_continuity :
    let g (x : ℝ) : ℝ := if x = 0 then 0 else 2
    let S := {x | g x ≤ 0}
    let r (x : ℝ) : ℝ := ‖max 0 (g x)‖
    (0 : ℝ) ∈ S ∧ IsClosed S ∧
      (∀ x ∈ ball (0 : ℝ) 1, infDist x S ≤ r x) ∧
      IsLocalMinOn (fun _ => (0 : ℝ)) S 0 ∧
      ¬ IsLocalMinOn (fun x => -(Real.log (r x))⁻¹) univ 0 := by
  intro g S r
  have hS : S = {0} := by
    ext x
    by_cases hx : x = 0 <;> simp [S, g, hx]
  have hzero : r 0 = 0 := by simp [r, g]
  have hnonzero (x : ℝ) (hx : x ≠ 0) : r x = 2 := by norm_num [r, g, hx]
  refine ⟨hS.symm ▸ mem_singleton _, hS.symm ▸ isClosed_singleton, ?_,
    Eventually.of_forall fun _ => le_rfl, ?_⟩
  · intro x hx
    rw [hS, infDist_singleton]
    by_cases h : x = 0
    · simp [h, hzero]
    · exact (mem_ball.mp hx).le.trans (by rw [hnonzero x h]; norm_num)
  · intro h
    change ∀ᶠ x in 𝓝[univ] (0 : ℝ), -(Real.log (r 0))⁻¹ ≤ -(Real.log (r x))⁻¹ at h
    rw [nhdsWithin_univ] at h
    obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff_ball.mp h
    have hmem : ε / 2 ∈ ball (0 : ℝ) ε := by
      rwa [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε), half_lt_self_iff]
    have hbad := he (ε / 2) hmem
    rw [hzero, hnonzero _ (half_pos hε).ne', Real.log_zero, inv_zero, neg_zero] at hbad
    exact (neg_lt_zero.mpr (inv_pos.mpr (Real.log_pos (by norm_num)))).not_ge hbad

end FacchineiPang.Chapter06
