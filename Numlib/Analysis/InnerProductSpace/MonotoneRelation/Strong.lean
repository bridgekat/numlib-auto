/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.Minty

/-!
# Strong monotonicity of a relation and resolvent contraction
-/

open Metric Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T : SetRel E E} {μ c : ℝ}

/-- A relation is strongly monotone with modulus `μ` when its
monotonicity pairing bounds `μ` times the squared point displacement. -/
def IsStronglyMonotoneRelWith (T : SetRel E E) (μ : ℝ) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, μ * ‖p.1 - q.1‖ ^ 2 ≤ ⟪p.1 - q.1, p.2 - q.2⟫_ℝ

/-- A strongly monotone relation with a nonnegative modulus is monotone. -/
theorem IsStronglyMonotoneRelWith.isMonotoneRel
    (h : IsStronglyMonotoneRelWith T μ) (hμ : 0 ≤ μ) : IsMonotoneRel (innerₗ E) T :=
  fun p hp q hq => (mul_nonneg hμ (sq_nonneg _)).trans (h p hp q hq)

/-- Positive strong monotonicity gives at most one zero of a relation. -/
theorem IsStronglyMonotoneRelWith.eq_of_zeros
    (h : IsStronglyMonotoneRelWith T μ) (hμ : 0 < μ)
    {x y : E} (hx : (x, 0) ∈ T) (hy : (y, 0) ∈ T) : x = y := by
  by_contra hxy
  have hd := h (x, 0) hx (y, 0) hy
  simp only [sub_self, inner_zero_right] at hd
  exact (mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))).not_ge hd

/-- The resolvent of a strongly monotone relation contracts distances by
the factor `(1 + c * μ)⁻¹`. -/
theorem IsStronglyMonotoneRelWith.norm_sub_le_of_resolventRel {x y u v : E}
    (h : IsStronglyMonotoneRelWith T μ) (hμ : 0 ≤ μ) (hc : 0 < c)
    (hx : (x, u) ∈ resolventRel T c) (hy : (y, v) ∈ resolventRel T c) :
    ‖u - v‖ ≤ 1 / (1 + c * μ) * ‖x - y‖ := by
  obtain ⟨p, hp, hx⟩ := hx
  obtain ⟨q, hq, hy⟩ := hy
  change x = u + c • p at hx
  change y = v + c • q at hy
  have he : ⟪u - v, x - y⟫_ℝ = ‖u - v‖ ^ 2 + c * ⟪u - v, p - q⟫_ℝ := by
    rw [show x - y = (u - v) + c • (p - q) by rw [hx, hy, smul_sub]; abel,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
  have hs := h (u, p) hp (v, q) hq
  change μ * ‖u - v‖ ^ 2 ≤ ⟪u - v, p - q⟫_ℝ at hs
  have hC := real_inner_le_norm (u - v) (x - y)
  have hden : 0 < 1 + c * μ := by positivity
  rw [one_div, ← div_eq_inv_mul]
  apply (le_div_iff₀ hden).mpr
  rcases eq_or_lt_of_le (norm_nonneg (u - v)) with hzero | hpos
  · rw [← hzero, zero_mul]
    exact norm_nonneg _
  · apply (mul_le_mul_iff_left₀ hpos).mp
    nlinarith only [he, mul_le_mul_of_nonneg_left hs hc.le, hC]

/-- A maximal strongly monotone graph has a unique zero in finite dimension. -/
theorem IsStronglyMonotoneRelWith.existsUnique_zero [FiniteDimensional ℝ E]
    (h : IsStronglyMonotoneRelWith T μ) (hμ : 0 < μ)
    (hT : IsMaximalMonotoneRel (innerₗ E) T) :
    ∃! a, (a, 0) ∈ T := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let R := hT.resolvent (c := (1 : ℝ)) one_pos
  let q : NNReal := ⟨1 / (1 + μ), by positivity⟩
  have hq : q < 1 := by
    have hq' : (1 : ℝ) / (1 + μ) < 1 :=
      (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ hμ)
    exact_mod_cast hq'
  have hcontr : ContractingWith q R := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hx : (x, R x) ∈ resolventRel T 1 := (hT.mem_resolventRel_iff one_pos _ _).mpr rfl
    have hy : (y, R y) ∈ resolventRel T 1 := (hT.mem_resolventRel_iff one_pos _ _).mpr rfl
    change dist (R x) (R y) ≤ (1 / (1 + μ)) * dist x y
    simpa only [dist_eq_norm, one_mul] using
      h.norm_sub_le_of_resolventRel hμ.le one_pos hx hy
  obtain ⟨a, ha, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
  have ha0 := (hT.resolvent_eq_self_iff one_pos a).mp ha
  exact ⟨a, ha0, fun z hz => h.eq_of_zeros hμ hz ha0⟩

/-- Any graph value bounds the distance to a zero of a strongly
monotone graph. -/
theorem IsStronglyMonotoneRelWith.norm_sub_le_of_mem
    (h : IsStronglyMonotoneRelWith T μ) (hμ : 0 < μ)
    {a x v : E} (ha : (a, 0) ∈ T) (hv : (x, v) ∈ T) :
    ‖x - a‖ ≤ μ⁻¹ * ‖v‖ := by
  have hs := h (x, v) hv (a, 0) ha
  change μ * ‖x - a‖ ^ 2 ≤ ⟪x - a, v - 0⟫_ℝ at hs
  rw [sub_zero] at hs
  have hp := hs.trans (real_inner_le_norm _ _)
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ hμ).mpr
  rcases eq_or_lt_of_le (norm_nonneg (x - a)) with hz | hpos
  · rw [← hz, zero_mul]
    exact norm_nonneg _
  · apply (mul_le_mul_iff_left₀ hpos).mp
    nlinarith only [hp]

omit [InnerProductSpace ℝ E] in
/-- In a proper normed space every nonempty closed set has a point of
minimum norm. -/
theorem exists_minimum_norm_of_isClosed [ProperSpace E] {S : Set E}
    (hcl : IsClosed S) (hne : S.Nonempty) :
    ∃ u ∈ S, IsMinOn norm S u := by
  obtain ⟨u, hu, he⟩ := hcl.exists_infDist_eq_dist hne (0 : E)
  refine ⟨u, hu, isMinOn_iff.mpr fun v hv => ?_⟩
  have h := infDist_le_dist_of_mem (x := (0 : E)) hv
  rw [he, dist_zero_left, dist_zero_left] at h
  exact h

end ConvexAnalysis
