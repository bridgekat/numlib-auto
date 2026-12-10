/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Optimality.ClarkeSteepest
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section01.ClarkeRegular
import NumlibSurface.Texts.FacchineiPang.Chapter08.Section04.RightDerivative

/-!
# Section 8.4. Normalized steepest descent
-/

open Filter Metric Optimization Set
open scoped Topology

namespace FacchineiPang.Chapter08

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Proposition 8.4.6** of [facchinei2003finite]. The normalized steepest direction
minimizes the directional derivative over the unit ball, vanishes exactly at stationary
points, and when nonzero is a unique minimizer and gives strictly decreasing values along
a sufficiently short initial ray. -/
theorem proposition_8_4_6 {a : E → ℝ} (ha : LocallyLipschitz a)
    (hreg : ∀ y, FacchineiPang.Chapter07.definition_7_1_7 a y) :
    let d := clarkeSteepestDirection a (0 : E)
    d ∈ closedBall (0 : E) 1 ∧
    IsMinOn (clarkeDerivative a (0 : E)) (closedBall 0 1) d ∧
    (d = 0 ↔ ∀ v, 0 ≤ clarkeDerivative a (0 : E) v) ∧
    (d ≠ 0 → ∀ v ∈ closedBall (0 : E) 1,
      clarkeDerivative a (0 : E) v ≤ clarkeDerivative a (0 : E) d → v = d) ∧
    (d ≠ 0 → ∃ tbar > 0, StrictAntiOn (fun t : ℝ => a (t • d)) (Icc 0 tbar)) := by
  obtain ⟨L, U, hU, hL⟩ := ha (0 : E)
  let d := clarkeSteepestDirection a (0 : E)
  let ξ := bestApprox (clarkeSubgradient a (0 : E)) (0 : E)
  have hsupport := hasClarkeSupport_of_lipschitzOnWith hU hL
  obtain ⟨hmin, hball, hval, hz, huniq⟩ := hsupport.steepestDirection
  refine ⟨hball, hmin, hz, huniq, fun hd => ?_⟩
  have hξ : ξ ≠ 0 := by
    intro hzero
    exact hd (show d = 0 by simp [d, clarkeSteepestDirection, ← show
      ξ = bestApprox (clarkeSubgradient a (0 : E)) (0 : E) from rfl, hzero])
  have hneg : clarkeDerivative a (0 : E) d < 0 :=
    hval.trans_lt (neg_lt_zero.mpr (norm_pos_iff.mpr hξ))
  obtain ⟨b, hdb, hb⟩ := exists_between hneg
  have hev := eventually_clarkeDerivative_le_of_lt hU hL hdb
  have hpath : Continuous (fun t : ℝ => t • d) := continuous_id.smul continuous_const
  have hpath0 : Tendsto (fun t : ℝ => t • d) (𝓝 0) (𝓝 (0 : E)) := by
    have h := hpath.continuousAt (x := (0 : ℝ)).tendsto
    simpa only [zero_smul] using h
  obtain ⟨r, hr, hballr⟩ := Metric.mem_nhds_iff.mp (hpath0.eventually hev)
  refine ⟨r, hr, lemma_8_4_5 (ha.continuous.comp hpath).continuousOn
    (fun t _ => (hreg (t • d)).hasDerivWithinAt_ray) (fun t ht => ?_)⟩
  have htr : t ∈ ball (0 : ℝ) r := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2
  exact (hballr htr).trans_lt hb

end FacchineiPang.Chapter08
