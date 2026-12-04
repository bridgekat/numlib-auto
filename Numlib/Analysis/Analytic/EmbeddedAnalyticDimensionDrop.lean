/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.EmbeddedAnalyticDimensionCovers

/-!
# Dimension drop for sets with empty relative interior
-/

open Bornology Filter Set
open scoped Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An embedded analytic subset with empty relative interior has strictly
smaller chart dimension at each of its points. -/
theorem HasEmbeddedAnalyticChartAtWithDimension.dimension_lt_of_interior_eq_empty
    {S T : Set E} {x : E} {m n : ℕ}
    (hs : HasEmbeddedAnalyticChartAtWithDimension S x m)
    (ht : HasEmbeddedAnalyticChartAtWithDimension T x n) (hx : x ∈ S)
    (hST : S ⊆ T) (hEmpty : interior ((Subtype.val : T → E) ⁻¹' S) = ∅) : m < n := by
  refine (hs.dimension_le_of_subset ht hx hST).lt_of_ne fun he => ?_
  have hs' : HasEmbeddedAnalyticChartAtWithDimension S x n := he ▸ hs
  have hN : S ∈ 𝓝[T] x :=
    hs'.mem_nhdsWithin_of_eventually_imp ht hx (Eventually.of_forall fun _ hy => hST hy)
  have hxi : (⟨x, hST hx⟩ : T) ∈ interior ((Subtype.val : T → E) ⁻¹' S) :=
    mem_interior_iff_mem_nhds.mpr (preimage_coe_mem_nhds_subtype.mpr hN)
  rw [hEmpty] at hxi
  exact hxi

/-- A bounded semianalytic subset with empty relative interior inside a
fixed-dimensional embedded analytic set has a finite cover of strictly
smaller dimension. If the containing set has dimension zero, the
subset is empty. -/
theorem IsSemianalytic.hasFiniteEmbeddedAnalyticCoverOfDimensionLE_pred_of_empty_relative_interior
    [FiniteDimensional ℝ E] {S T : Set E} {k : ℕ}
    (hS : IsSemianalytic S) (hb : IsBounded S) (hST : S ⊆ T)
    (hT : ∀ x ∈ T, HasEmbeddedAnalyticChartAtWithDimension T x k)
    (hEmpty : interior ((Subtype.val : T → E) ⁻¹' S) = ∅) :
    S.HasFiniteEmbeddedAnalyticCoverOfDimensionLE (k - 1) ∧ (k = 0 → S = ∅) := by
  obtain ⟨D, hD, he⟩ := hS.hasFiniteEmbeddedAnalyticCover_of_isCompact_closure hb.isCompact_closure
  have hdim (U : Set E) (hU : U ∈ D) :
      ∃ n, (∀ x ∈ U, HasEmbeddedAnalyticChartAtWithDimension U x n) ∧
        (∀ x ∈ U, n < k) := by
    obtain ⟨_, hUp, hUa⟩ := hD U hU
    obtain ⟨n, hn⟩ := hUa.exists_chart_dimension_of_isPreconnected hUp
    have hUS : U ⊆ S := he.symm ▸ subset_iUnion₂_of_subset U hU subset_rfl
    have hUempty : interior ((Subtype.val : T → E) ⁻¹' U) = ∅ := by
      apply subset_antisymm _ (empty_subset _)
      simpa only [hEmpty] using interior_mono (preimage_mono (f := (Subtype.val : T → E)) hUS)
    exact ⟨n, hn, fun x hx => (hn x hx).dimension_lt_of_interior_eq_empty
      (hT x (hST (hUS hx))) hx (hUS.trans hST) hUempty⟩
  constructor
  · refine ⟨D, ?_, he⟩
    intro U hU
    have hU' := hD U hU
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨hU'.1, hU'.2.1, 0, Nat.zero_le _, fun _ hy => (notMem_empty _ hy).elim⟩
    · obtain ⟨n, hn, hlt⟩ := hdim U hU
      exact ⟨hU'.1, hU'.2.1, n, Nat.le_sub_one_of_lt (hlt x hx), hn⟩
  · intro hk
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp (he ▸ hx)
    obtain ⟨n, _, hn⟩ := hdim U hU
    exact (Nat.not_lt_zero n) (hk ▸ hn x hxU)

end RealAnalyticGeometry
