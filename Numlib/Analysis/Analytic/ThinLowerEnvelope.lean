/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.LowerEnvelopeComparison
import Numlib.Analysis.Analytic.PreparedCurveSelection

/-!
# Curve selection on the thin lower envelope of a compact comparison
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

/-- A planar set with at most one point in each vertical fiber has empty
interior. -/
theorem interior_eq_empty_of_vertical_unique {A : Set (ℝ × ℝ)}
    (hA : ∀ {p q}, p ∈ A → q ∈ A → p.1 = q.1 → p.2 = q.2) :
    interior A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let q := (p.1, p.2 + r / 2)
  have hq : q ∈ ball p r := by
    rw [mem_ball, Prod.dist_eq]
    change max (dist p.1 p.1) (dist (p.2 + r / 2) p.2) < r
    rw [dist_self, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    exact max_lt hr (half_lt_self hr)
  have he := hA (interior_subset hp) (hball hq) (rfl : p.1 = q.1)
  change p.2 = p.2 + r / 2 at he
  linarith

/-- Restricting the lower envelope to positive first coordinates still gives
a planar set with empty interior. -/
theorem interior_powerComparisonLowerEnvelope_positive_eq_empty {E : Type*}
    [TopologicalSpace E] (S : Set E) (f g : E → ℝ) :
    interior {p : ℝ × ℝ | p ∈ powerComparisonLowerEnvelope S f g ∧ 0 < p.1} = ∅ := by
  apply interior_eq_empty_of_vertical_unique
  rintro p q ⟨⟨x, hx, hxp, hfp, hp⟩, -⟩ ⟨⟨y, hy, hyq, hfq, hq⟩, -⟩ he
  exact le_antisymm ((hp y hy (hyq.trans he.symm)).trans_eq hfq)
    ((hq x hx (hxp.trans he)).trans_eq hfp)

/-- A semianalytic lower envelope gives a uniform power comparison of
two continuous functions on compact data. -/
theorem exists_compact_power_comparison_of_semianalytic_lowerEnvelope
    {E : Type*} [TopologicalSpace E] [T2Space E]
    {S : Set E} {f g : E → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hz : ∀ x ∈ S, f x = 0 → g x = 0)
    (hEnv : IsSemianalytic (powerComparisonLowerEnvelope S f g)) :
    ∃ ρ > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ ∀ x ∈ S, ρ * |g x| ^ n ≤ |f x| := by
  apply exists_compact_power_comparison_of_lowerEnvelope_analyticCurve hS hf hg hz
  intro hcl
  let A := {p : ℝ × ℝ | p ∈ powerComparisonLowerEnvelope S f g ∧ 0 < p.1}
  have hpos : IsSemianalytic {p : ℝ × ℝ | 0 < p.1} :=
    isSemianalytic_setOf_lt analyticOnNhd_const analyticOnNhd_fst
  have hA : IsSemianalytic A := hEnv.inter hpos
  obtain ⟨ε, hε, γ, hγ, hγ₀, hmem⟩ :=
    hA.hasAnalyticArcWithinAt_of_emptyInterior
      (interior_powerComparisonLowerEnvelope_positive_eq_empty S f g) hcl
      (fun hc : (0, 0) ∈ A => (lt_irrefl (0 : ℝ)) hc.2)
  exact ⟨ε, hε, fun t => (γ t).1, fun t => (γ t).2,
    analyticOnNhd_fst.comp hγ (mapsTo_univ _ _), analyticOnNhd_snd.comp hγ (mapsTo_univ _ _),
    congrArg Prod.fst hγ₀, congrArg Prod.snd hγ₀, fun _ ht => hmem ht⟩

end RealAnalyticGeometry
