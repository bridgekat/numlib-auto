/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.AnalyticBoundaryBarrier
import Numlib.Analysis.Analytic.EmbeddedAnalyticDimensionDrop
import Numlib.Analysis.Analytic.EmbeddedAnalyticIdentity
import Numlib.Analysis.Analytic.SemianalyticSetClosure

/-!
# Positive patches of embedded analytic sets

On a preconnected embedded analytic set, a level of an analytic function
has empty relative interior unless the function is constant at that level.
The boundary of a positive patch lies in the boundary of the original
set together with the zero level.
-/

open Bornology Filter Set
open scoped Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A level that does not contain the entire preconnected embedded
analytic set has empty relative interior. -/
theorem IsEmbeddedAnalytic.interior_relative_level_eq_empty
    [CompleteSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {B : Set E} (hB : IsEmbeddedAnalytic B) (hpc : IsPreconnected B)
    {φ : E → F} (hφ : AnalyticOnNhd ℝ φ B) {c : F}
    (hne : ∃ y ∈ B, φ y ≠ c) : interior {x : B | φ x.val = c} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have he : ∀ᶠ y in 𝓝[B] x.val, φ y = c := by
    rw [← map_nhds_subtype_val x]
    exact mem_interior_iff_mem_nhds.mp hx
  obtain ⟨y, hy, hne⟩ := hne
  exact hne (hB.eqOn_const_of_eventuallyEq hpc hφ x.property he hy)

/-- In the closure of a positive patch, points outside the patch lie
outside the base or on the zero level. -/
theorem closureDiff_inter_setOf_pos_subset {X : Type*} [TopologicalSpace X]
    {B : Set X} {φ : X → ℝ} (hφ : ContinuousOn φ (_root_.closure B)) :
    (_root_.closure (B ∩ {x | 0 < φ x}) \ (B ∩ {x | 0 < φ x})) ⊆
      (_root_.closure B \ B) ∪ (B ∩ {x | φ x = 0}) := by
  let P := B ∩ {x | 0 < φ x}
  have hPB : P ⊆ B := inter_subset_left
  have hcl : _root_.closure P ⊆ _root_.closure B := closure_mono hPB
  rintro x ⟨hx, hnot⟩
  by_cases hxB : x ∈ B
  · refine Or.inr ⟨hxB, ?_⟩
    let : NeBot (𝓝[P] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hcont : ContinuousWithinAt φ P x :=
      (hφ x (hcl hx)).mono (hPB.trans subset_closure)
    have hφn : 0 ≤ φ x := isClosed_Ici.mem_of_tendsto hcont.tendsto
      ((eventually_mem_nhdsWithin (a := x) (s := P)).mono fun y hy =>
        (show 0 < φ y from hy.2).le)
    exact le_antisymm (le_of_not_gt fun hy => hnot ⟨hxB, hy⟩) hφn
  · exact Or.inl ⟨hcl hx, hxB⟩

/-- Multiplying the base barrier by the analytic function gives a barrier
for its positive patch. -/
theorem HasAnalyticBoundaryBarrier.inter_setOf_pos {B : Set E}
    (hB : HasAnalyticBoundaryBarrier B) {φ : E → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (_root_.closure B)) :
    HasAnalyticBoundaryBarrier (B ∩ {x | 0 < φ x}) := by
  obtain ⟨g, hg, hpos, hzero⟩ := hB
  have hcl := closure_mono (inter_subset_left : B ∩ {x | 0 < φ x} ⊆ B)
  refine ⟨fun x => g x * φ x, (hg.mono hcl).mul (hφ.mono hcl),
    fun x hx => mul_pos (hpos x hx.1) hx.2, ?_⟩
  intro x hx
  change g x * φ x = 0
  rcases closureDiff_inter_setOf_pos_subset hφ.continuousOn hx with hxB | hxφ
  · rw [hzero x hxB, zero_mul]
  · rw [show φ x = 0 from hxφ.2, mul_zero]

/-- A positive patch is semianalytic if the function is analytic near
the closure of its semianalytic base. -/
theorem IsSemianalytic.inter_setOf_pos_of_analyticOnNhd_closure [FiniteDimensional ℝ E]
    {B : Set E} (hB : IsSemianalytic B) {φ : E → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (_root_.closure B)) :
    IsSemianalytic (B ∩ {x | 0 < φ x}) := by
  have hNonpos := isSemianalytic_closed_inter_setOf_le
    isClosed_closure hB.closure hφ (analyticOnNhd_const (v := (0 : ℝ)))
  convert hB.sdiff hNonpos using 1
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff]
  exact and_congr_right fun hx => by simp only [subset_closure hx, true_and, not_le]

/-- A scalar level inside a semianalytic set is semianalytic if the
function is analytic near the closure. -/
theorem IsSemianalytic.inter_setOf_eq_const_of_analyticOnNhd_closure
    [FiniteDimensional ℝ E] {B : Set E} (hB : IsSemianalytic B)
    {φ : E → ℝ} (hφ : AnalyticOnNhd ℝ φ (_root_.closure B)) (c : ℝ) :
    IsSemianalytic (B ∩ {x | φ x = c}) := by
  have hs := isSemianalytic_closed_inter_setOf_eq isClosed_closure hB.closure
    hφ (analyticOnNhd_const (v := c))
  have h := hB.inter hs
  rw [← inter_assoc, inter_eq_self_of_subset_left subset_closure] at h
  exact h

/-- A proper scalar level of an analytic function on a bounded,
preconnected embedded semianalytic set has smaller dimension. -/
theorem IsSemianalytic.hasFiniteEmbeddedAnalyticCoverOfDimensionLE_inter_level
    [FiniteDimensional ℝ E] {B : Set E} {k : ℕ} (hB : IsSemianalytic B)
    (hb : IsBounded B) (hpc : IsPreconnected B)
    (hChart : ∀ x ∈ B, HasEmbeddedAnalyticChartAtWithDimension B x k)
    {φ : E → ℝ} (hφ : AnalyticOnNhd ℝ φ (_root_.closure B)) {c : ℝ}
    (hne : ∃ y ∈ B, φ y ≠ c) :
    (B ∩ {x | φ x = c}).HasFiniteEmbeddedAnalyticCoverOfDimensionLE (k - 1) := by
  let Z := B ∩ {x | φ x = c}
  have hEmb : IsEmbeddedAnalytic B := fun x hx => ⟨k, hChart x hx⟩
  have hZ : IsSemianalytic Z := hB.inter_setOf_eq_const_of_analyticOnNhd_closure hφ c
  have he : (Subtype.val : B → E) ⁻¹' Z = {x : B | φ x.val = c} := by
    ext x
    simp only [Z, mem_preimage, mem_inter_iff, mem_ofPred_eq, x.property, true_and]
  have hEmpty : interior ((Subtype.val : B → E) ⁻¹' Z) = ∅ := by
    rw [he]
    exact hEmb.interior_relative_level_eq_empty hpc (hφ.mono subset_closure) hne
  exact (hZ.hasFiniteEmbeddedAnalyticCoverOfDimensionLE_pred_of_empty_relative_interior
    (hb.subset inter_subset_left) inter_subset_left hChart hEmpty).1

/-- A positive patch inherits the bound on the dimension of the base's
boundary when that bound is one less than the chart dimension. -/
theorem IsSemianalytic.hasFiniteEmbeddedAnalyticCoverOfDimensionLE_closureDiff_pos
    [FiniteDimensional ℝ E] {B : Set E} {k : ℕ} (hB : IsSemianalytic B)
    (hb : IsBounded B) (hpc : IsPreconnected B)
    (hChart : ∀ x ∈ B, HasEmbeddedAnalyticChartAtWithDimension B x k)
    {φ : E → ℝ} (hφ : AnalyticOnNhd ℝ φ (_root_.closure B))
    (hpos : ∃ x ∈ B, 0 < φ x)
    (hBoundary : (_root_.closure B \ B).HasFiniteEmbeddedAnalyticCoverOfDimensionLE (k - 1)) :
    HasFiniteEmbeddedAnalyticCoverOfDimensionLE
      (_root_.closure (B ∩ {x | 0 < φ x}) \ (B ∩ {x | 0 < φ x})) (k - 1) := by
  let P := B ∩ {x | 0 < φ x}
  have hPs : IsSemianalytic P := hB.inter_setOf_pos_of_analyticOnNhd_closure hφ
  have hD := hPs.closure.sdiff hPs
  have hPb : IsBounded P := hb.subset inter_subset_left
  obtain ⟨x, hx, hxPos⟩ := hpos
  have hZ := hB.hasFiniteEmbeddedAnalyticCoverOfDimensionLE_inter_level hb hpc hChart hφ
    ⟨x, hx, hxPos.ne'⟩
  exact (hBoundary.union hZ).of_isSemianalytic_subset hD (hPb.closure.subset sdiff_subset)
    (closureDiff_inter_setOf_pos_subset hφ.continuousOn)

end RealAnalyticGeometry
