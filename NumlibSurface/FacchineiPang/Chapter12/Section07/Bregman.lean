/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Bregman
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Bregman functions and divergences

Definitions and basic convergence properties from §12.7.2 of
[facchinei2003finite].
-/

open ConvexAnalysis Filter Set Metric
open scoped Topology

namespace FacchineiPang.Chapter12

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : Set E} {f : E → ℝ}

/-- Definition 12.7.2(a–d) of [facchinei2003finite]. -/
abbrev definition_12_7_2 (f : E → ℝ) (K : Set E) := IsBregmanFunction f K

/-- The full-range condition of Definition 12.7.2(e) of [facchinei2003finite]. -/
abbrev definition_12_7_2_fullRange (f : E → ℝ) (K : Set E) := IsFullRangeBregmanFunction f K

/-- Proposition 12.7.6(a) of [facchinei2003finite], the three-point formula. -/
theorem proposition_12_7_6_a (f : E → ℝ) (x y z : E) :
    bregmanDivergence f x y = bregmanDivergence f x z + bregmanDivergence f z y +
      inner ℝ (gradient f y - gradient f z) (z - x) :=
  bregmanDivergence_threePoint f x y z

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem tendsto_of_dist_zero_of_tendsto {x y : ℕ → E} {a : E}
    (hd : Tendsto (fun k => dist (x k) (y k)) atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 a)) :
    Tendsto x atTop (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := hd.add (tendsto_iff_dist_tendsto_zero.mp hy)
  rw [zero_add] at ht
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => dist_triangle (x k) (y k) a) ht

/-- Proposition 12.7.6(b) of [facchinei2003finite]. Either input sequence
converges to a given point if the other does and the divergence tends to zero. -/
theorem proposition_12_7_6_b [FiniteDimensional ℝ E] (h : definition_12_7_2 f K)
    {x y : ℕ → E} (hx : ∀ k, x k ∈ K) (hy : ∀ k, y k ∈ interior K)
    (hD : Tendsto (fun k => bregmanDivergence f (x k) (y k)) atTop (𝓝 0)) (a : E) :
    Tendsto x atTop (𝓝 a) ↔ Tendsto y atTop (𝓝 a) := by
  constructor
  · intro ht
    have hd := h.tendsto_dist_zero hx hy (Or.inl (isBounded_range_of_tendsto _ ht)) hD
    exact tendsto_of_dist_zero_of_tendsto (by simpa only [dist_comm] using hd) ht
  · intro ht
    exact tendsto_of_dist_zero_of_tendsto
      (h.tendsto_dist_zero hx hy (Or.inr (isBounded_range_of_tendsto _ ht)) hD) ht

/-- Corollary 12.7.7 of [facchinei2003finite]. Vanishing divergence from
a point in the zone characterizes convergence to that point. -/
theorem corollary_12_7_7 [FiniteDimensional ℝ E] (h : definition_12_7_2 f K) {a : E}
    (ha : a ∈ K) {x : ℕ → E} (hx : ∀ k, x k ∈ interior K) :
    Tendsto x atTop (𝓝 a) ↔ Tendsto (fun k => bregmanDivergence f a (x k)) atTop (𝓝 0) :=
  h.tendsto_iff ha hx

end FacchineiPang.Chapter12
