/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.EmbeddedAnalyticDimension
import Numlib.Analysis.Analytic.SemianalyticCellDecomposition

/-!
# Dimension bounds on finite embedded analytic covers

A finite embedded analytic cover has dimension at most a given bound
if each piece admits charts of a fixed dimension within the bound.
Bounded semianalytic subsets inherit the bound by decomposing their
intersections with the pieces of the cover.
-/

open Bornology Filter RealAnalyticGeometry
open scoped Topology

namespace Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite cover by preconnected semianalytic pieces, each of which
admits embedded analytic charts of one dimension at most the bound. -/
def HasFiniteEmbeddedAnalyticCoverOfDimensionLE (S : Set E) (k : ℕ) : Prop :=
  ∃ D : Finset (Set E), (∀ U ∈ D, IsSemianalytic U ∧ IsPreconnected U ∧
    ∃ n ≤ k, ∀ x ∈ U, HasEmbeddedAnalyticChartAtWithDimension U x n) ∧ S = ⋃ U ∈ D, U

/-- One preconnected semianalytic embedded analytic piece gives a
one-piece cover of its dimension. -/
theorem HasFiniteEmbeddedAnalyticCoverOfDimensionLE.of_piece {S : Set E} {k : ℕ}
    (hS : IsSemianalytic S) (hpc : IsPreconnected S)
    (hchart : ∀ x ∈ S, HasEmbeddedAnalyticChartAtWithDimension S x k) :
    S.HasFiniteEmbeddedAnalyticCoverOfDimensionLE k := by
  classical
  refine ⟨{S}, ?_, by simp⟩
  intro U hU
  rw [Finset.mem_singleton.mp hU]
  exact ⟨hS, hpc, k, le_rfl, hchart⟩

/-- The empty set admits a cover of any dimension bound. -/
theorem HasFiniteEmbeddedAnalyticCoverOfDimensionLE.empty (k : ℕ) :
    (∅ : Set E).HasFiniteEmbeddedAnalyticCoverOfDimensionLE k :=
  ⟨∅, by simp, by simp⟩

/-- Increasing the dimension bound preserves a finite cover. -/
theorem HasFiniteEmbeddedAnalyticCoverOfDimensionLE.mono {S : Set E} {k l : ℕ}
    (hS : S.HasFiniteEmbeddedAnalyticCoverOfDimensionLE k) (hkl : k ≤ l) :
    S.HasFiniteEmbeddedAnalyticCoverOfDimensionLE l := by
  obtain ⟨D, hD, he⟩ := hS
  refine ⟨D, ?_, he⟩
  intro U hU
  obtain ⟨hUs, hUp, n, hn, hchart⟩ := hD U hU
  exact ⟨hUs, hUp, n, hn.trans hkl, hchart⟩

/-- Forgetting the dimension bound gives an ordinary finite embedded
analytic cover. -/
theorem HasFiniteEmbeddedAnalyticCoverOfDimensionLE.hasFiniteEmbeddedAnalyticCover
    {S : Set E} {k : ℕ} (hS : S.HasFiniteEmbeddedAnalyticCoverOfDimensionLE k) :
    S.HasFiniteEmbeddedAnalyticCover := by
  obtain ⟨D, hD, he⟩ := hS
  refine ⟨D, ?_, he⟩
  intro U hU
  obtain ⟨hUs, hUp, n, _, hchart⟩ := hD U hU
  exact ⟨hUs, hUp, fun x hx => ⟨n, hchart x hx⟩⟩

/-- The union of two dimension-bounded covers preserves the common bound. -/
theorem HasFiniteEmbeddedAnalyticCoverOfDimensionLE.union {S T : Set E} {k : ℕ}
    (hS : S.HasFiniteEmbeddedAnalyticCoverOfDimensionLE k)
    (hT : T.HasFiniteEmbeddedAnalyticCoverOfDimensionLE k) :
    (S ∪ T).HasFiniteEmbeddedAnalyticCoverOfDimensionLE k := by
  classical
  obtain ⟨D, hD, heD⟩ := hS
  obtain ⟨B, hB, heB⟩ := hT
  refine ⟨D ∪ B, fun U hU => (Finset.mem_union.mp hU).elim (hD U) (hB U), ?_⟩
  rw [heD, heB]
  ext x
  simp only [mem_union, mem_iUnion₂, Finset.mem_union]
  exact ⟨fun h => h.elim (fun ⟨U, hU, hx⟩ => ⟨U, Or.inl hU, hx⟩)
    (fun ⟨U, hU, hx⟩ => ⟨U, Or.inr hU, hx⟩),
    fun ⟨U, hU, hx⟩ => hU.elim (fun h => Or.inl ⟨U, h, hx⟩)
      (fun h => Or.inr ⟨U, h, hx⟩)⟩

/-- A finite union preserves a common dimension bound on covers. -/
theorem HasFiniteEmbeddedAnalyticCoverOfDimensionLE.biUnion_finset
    {ι : Type*} {I : Finset ι} {S : ι → Set E} {k : ℕ}
    (h : ∀ i ∈ I, (S i).HasFiniteEmbeddedAnalyticCoverOfDimensionLE k) :
    (⋃ i ∈ I, S i).HasFiniteEmbeddedAnalyticCoverOfDimensionLE k := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using (HasFiniteEmbeddedAnalyticCoverOfDimensionLE.empty (E := E) k)
  | insert i I hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- An invertible affine coordinate change preserves the dimension bound. -/
theorem HasFiniteEmbeddedAnalyticCoverOfDimensionLE.image_affine {S : Set E} {k : ℕ}
    (hS : S.HasFiniteEmbeddedAnalyticCoverOfDimensionLE k) (e : E ≃L[ℝ] F) (c : F) :
    ((fun x => e x + c) '' S).HasFiniteEmbeddedAnalyticCoverOfDimensionLE k := by
  classical
  obtain ⟨D, hD, he⟩ := hS
  let f (x : E) := e x + c
  let g (y : F) := e.symm y + -e.symm c
  have hfg (y : F) : f (g y) = y := by simp [f, g, map_add]
  have hgf (x : E) : g (f x) = x := by simp [f, g, map_add]
  have hset (U : Set E) : f '' U = g ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [mem_preimage, hgf] using hx
    · intro hy
      exact ⟨g y, hy, hfg y⟩
  have hf : Continuous f := e.continuous.add continuous_const
  have hg : AnalyticOnNhd ℝ g univ :=
    (e.symm.toContinuousLinearMap.analyticOnNhd univ).add analyticOnNhd_const
  refine ⟨D.image (fun U => f '' U), ?_, ?_⟩
  · intro U hU
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨hVs, hVp, n, hn, hchart⟩ := hD V hV
    refine ⟨hset V ▸ hVs.preimage hg, hVp.image f hf.continuousOn, n, hn, ?_⟩
    intro y hy
    have hy' : g y ∈ V := by rwa [hset V] at hy
    rw [hset V]
    exact (hchart (g y) hy').preimage_affine e.symm (-e.symm c)
  · change f '' S = ⋃ U ∈ D.image (fun U => f '' U), U
    rw [Finset.set_biUnion_finset_image, he, image_iUnion₂]

/-- Taking a product with a full finite-dimensional space increases the
bound by that space's dimension. -/
theorem HasFiniteEmbeddedAnalyticCoverOfDimensionLE.prod_univ [FiniteDimensional ℝ F]
    {S : Set E} {k : ℕ} (hS : S.HasFiniteEmbeddedAnalyticCoverOfDimensionLE k) :
    (S ×ˢ (univ : Set F)).HasFiniteEmbeddedAnalyticCoverOfDimensionLE
      (k + Module.finrank ℝ F) := by
  classical
  obtain ⟨D, hD, he⟩ := hS
  have hU : IsSemianalytic (univ : Set F) := by
    simpa using isSemianalytic_setOf_eq
      (analyticOnNhd_const (s := (univ : Set F)) (v := (0 : ℝ)))
      (analyticOnNhd_const (v := (0 : ℝ)))
  let V (U : Set E) := U ×ˢ (univ : Set F)
  refine ⟨D.image V, ?_, ?_⟩
  · intro U hU'
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU'
    obtain ⟨hTs, hTp, n, hn, hchart⟩ := hD T hT
    exact ⟨hTs.prod hU, hTp.prod isPreconnected_univ, n + Module.finrank ℝ F,
      Nat.add_le_add_right hn _, fun z hz => (hchart z.1 hz.1).prod_univ z.2⟩
  · rw [Finset.set_biUnion_finset_image, he]
    ext z
    simp only [V, mem_prod, mem_univ, and_true, mem_iUnion₂]

private theorem exists_bounded_chart_dimension_of_subset [CompleteSpace E]
    {S T : Set E} {k : ℕ} (hS : IsEmbeddedAnalytic S) (hp : IsPreconnected S)
    (hT : ∀ x ∈ T, HasEmbeddedAnalyticChartAtWithDimension T x k) (hST : S ⊆ T) :
    ∃ n ≤ k, ∀ x ∈ S, HasEmbeddedAnalyticChartAtWithDimension S x n := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, Nat.zero_le _, fun _ hy => (notMem_empty _ hy).elim⟩
  · obtain ⟨n, hn⟩ := hS.exists_chart_dimension_of_isPreconnected hp
    exact ⟨n, (hn x hx).dimension_le_of_subset (hT x (hST hx)) hx hST, hn⟩

/-- A bounded semianalytic subset of a set with a dimension-bounded
cover itself admits such a cover. -/
theorem HasFiniteEmbeddedAnalyticCoverOfDimensionLE.of_isSemianalytic_subset
    [FiniteDimensional ℝ E] {S T : Set E} {k : ℕ}
    (hS : S.HasFiniteEmbeddedAnalyticCoverOfDimensionLE k) (hT : IsSemianalytic T)
    (hb : IsBounded T) (hST : T ⊆ S) : T.HasFiniteEmbeddedAnalyticCoverOfDimensionLE k := by
  obtain ⟨D, hD, he⟩ := hS
  have hsub : T = ⋃ U ∈ D, T ∩ U := by
    ext x
    constructor
    · intro hx
      obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp (he ▸ hST hx)
      exact mem_iUnion₂.mpr ⟨U, hU, hx, hxU⟩
    · intro hx
      obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp hx
      exact hxU.1
  refine hsub.symm ▸ HasFiniteEmbeddedAnalyticCoverOfDimensionLE.biUnion_finset ?_
  intro U hU
  obtain ⟨hUs, _, n, hn, hchart⟩ := hD U hU
  obtain ⟨D', hD', he'⟩ := (hT.inter hUs).hasFiniteEmbeddedAnalyticCover_of_isCompact_closure
    (hb.subset (inter_subset_left : T ∩ U ⊆ T)).isCompact_closure
  refine ⟨D', ?_, he'⟩
  intro V hV
  obtain ⟨hVs, hVp, hVa⟩ := hD' V hV
  have hVU : V ⊆ U := by
    have h : V ⊆ T ∩ U := he'.symm ▸ subset_iUnion₂_of_subset V hV subset_rfl
    exact h.trans inter_subset_right
  obtain ⟨m, hm, hmchart⟩ := exists_bounded_chart_dimension_of_subset hVa hVp hchart hVU
  exact ⟨hVs, hVp, m, hm.trans hn, hmchart⟩

/-- In a finite-dimensional ambient space the ambient dimension bounds
any finite embedded analytic cover. -/
theorem HasFiniteEmbeddedAnalyticCover.dimensions_le_finrank [FiniteDimensional ℝ E]
    {S : Set E} (hS : S.HasFiniteEmbeddedAnalyticCover) :
    S.HasFiniteEmbeddedAnalyticCoverOfDimensionLE (Module.finrank ℝ E) := by
  obtain ⟨D, hD, he⟩ := hS
  refine ⟨D, ?_, he⟩
  intro U hU
  obtain ⟨hUs, hUp, hUa⟩ := hD U hU
  exact ⟨hUs, hUp, exists_bounded_chart_dimension_of_subset hUa hUp
    (fun _ hx => isOpen_univ.hasEmbeddedAnalyticChartAtWithDimension hx) (subset_univ U)⟩

/-- A zero-dimensional finite embedded analytic cover is a finite set. -/
theorem HasFiniteEmbeddedAnalyticCoverOfDimensionLE.finite_of_zero {S : Set E}
    (hS : S.HasFiniteEmbeddedAnalyticCoverOfDimensionLE 0) : S.Finite := by
  obtain ⟨D, hD, he⟩ := hS
  rw [he]
  refine D.finite_toSet.biUnion fun U hU => ?_
  obtain ⟨_, hp, n, hn, hchart⟩ := hD U hU
  have hn' : n = 0 := Nat.eq_zero_of_le_zero hn
  subst n
  apply (hp.isDiscrete_iff_subsingleton.mp ?_).finite
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => ?_
  obtain ⟨π, g, _, _, hgraph⟩ := hchart x hx
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.mp hgraph
  have hxg : g (π x) = x := (hW hxW).mp hx
  refine ⟨W, hWo, subset_antisymm (fun y hy => ?_) (singleton_subset_iff.mpr ⟨hxW, hx⟩)⟩
  have hyg : g (π y) = y := (hW hy.1).mp hy.2
  exact mem_singleton_iff.mpr (by rw [← hyg, ← hxg, Subsingleton.elim (π y) (π x)])

end Set
