/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.DiscreteSubset
import Numlib.Analysis.Analytic.SemianalyticArcs

/-!
# Boundary points of real semianalytic sets
-/

open Bornology Filter Metric Set Topology

namespace RealAnalyticGeometry

private theorem no_frontier_on_open_piece {S U : Set ℝ} (hU : IsOpen U)
    (h : U ⊆ S ∨ U ⊆ Sᶜ) : U ⊆ (frontier S)ᶜ := by
  rw [compl_frontier_eq_union_interior]
  rcases h with h | h
  · exact (interior_maximal h hU).trans subset_union_left
  · exact (interior_maximal h hU).trans subset_union_right

private theorem eventually_no_frontier_between {S : Set ℝ} (hS : IsSemianalytic S) (x : ℝ) :
    ∃ r > (0 : ℝ), ∃ s > (0 : ℝ),
      Ioo x (x + r) ⊆ (frontier S)ᶜ ∧ Ioo (x - s) x ⊆ (frontier S)ᶜ := by
  have hp := eventuallyConst_pred.mp (hS.eventuallyConst_mem_analyticAt
    (γ := id) (t₀ := x) analyticAt_id)
  have hm := eventuallyConst_pred.mp (hS.eventuallyConst_mem_analyticAt
    (γ := fun t : ℝ => 2 * x - t) (t₀ := x) (analyticAt_const.sub analyticAt_id))
  have hP : ∃ r > 0, Ioo x (x + r) ⊆ (frontier S)ᶜ := by
    rcases hp with h | h
    · obtain ⟨b, hb, hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
      refine ⟨b - x, sub_pos.mpr hb, no_frontier_on_open_piece isOpen_Ioo (Or.inl ?_)⟩
      intro y hy
      exact hI ⟨hy.1, by linarith [hy.2]⟩
    · obtain ⟨b, hb, hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
      refine ⟨b - x, sub_pos.mpr hb, no_frontier_on_open_piece isOpen_Ioo (Or.inr ?_)⟩
      intro y hy
      exact hI ⟨hy.1, by linarith [hy.2]⟩
  have hM : ∃ s > 0, Ioo (x - s) x ⊆ (frontier S)ᶜ := by
    rcases hm with h | h
    · obtain ⟨b, hb, hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
      refine ⟨b - x, sub_pos.mpr hb, no_frontier_on_open_piece isOpen_Ioo (Or.inl ?_)⟩
      intro y hy
      have ht : 2 * x - y ∈ Ioc x b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hh := hI ht
      change 2 * x - (2 * x - y) ∈ S at hh
      simpa only [show 2 * x - (2 * x - y) = y by ring] using hh
    · obtain ⟨b, hb, hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
      refine ⟨b - x, sub_pos.mpr hb, no_frontier_on_open_piece isOpen_Ioo (Or.inr ?_)⟩
      intro y hy
      have ht : 2 * x - y ∈ Ioc x b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hh := hI ht
      change 2 * x - (2 * x - y) ∉ S at hh
      change y ∉ S
      simpa only [show 2 * x - (2 * x - y) = y by ring] using hh
  obtain ⟨r, hr, hR⟩ := hP
  obtain ⟨s, hs, hL⟩ := hM
  exact ⟨r, hr, s, hs, hR, hL⟩

/-- Boundary points of a real semianalytic set are isolated. -/
theorem IsSemianalytic.isDiscrete_frontier_real {S : Set ℝ} (hS : IsSemianalytic S) :
    IsDiscrete (frontier S) := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => ?_
  obtain ⟨R, hr, L, hs, hR, hL⟩ := eventually_no_frontier_between hS x
  refine ⟨Ioo (x - L) (x + R), isOpen_Ioo, ?_⟩
  ext y
  constructor
  · intro h
    rcases lt_trichotomy y x with hy | hy | hy
    · exact ((hL ⟨h.1.1, hy⟩) h.2).elim
    · exact hy
    · exact ((hR ⟨hy, h.1.2⟩) h.2).elim
  · rintro rfl
    exact ⟨⟨sub_lt_self _ hs, lt_add_of_pos_right _ hr⟩, hx⟩

/-- A bounded semianalytic subset of the real line has finite boundary. -/
theorem IsSemianalytic.finite_frontier_of_isBounded_real {S : Set ℝ}
    (hS : IsSemianalytic S) (hb : IsBounded S) : (frontier S).Finite := by
  have hc := (Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_frontier, hb.closure.subset frontier_subset_closure⟩ : IsCompact (frontier S))
  exact hc.finite hS.isDiscrete_frontier_real

end RealAnalyticGeometry
