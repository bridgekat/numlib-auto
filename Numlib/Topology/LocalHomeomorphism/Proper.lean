/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Proper local homeomorphisms

A proper local homeomorphism from a Hausdorff space is a covering map. Each fiber is
both compact and discrete, hence finite. Closedness then gives a common neighborhood
for its finitely many sheets. A covering with connected total space over a simply
connected, locally path-connected base lifts the identity to the global inverse.
-/

open Filter Set Topology
open scoped Topology

section Topological

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- A proper local homeomorphism from a Hausdorff space is a covering map. -/
theorem IsProperMap.isCoveringMap_of_isLocalHomeomorph [T2Space X]
    (hp : IsProperMap f) (hl : IsLocalHomeomorph f) : IsCoveringMap f := by
  intro y
  have hlocal : ∀ x ∈ f ⁻¹' {y},
      ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ e = f := by
    intro x _
    obtain ⟨e, hx, he⟩ := hl x
    exact ⟨e, hx, he.symm⟩
  have hfiber : (f ⁻¹' {y}).Finite :=
    (hp.isCompact_preimage isCompact_singleton).finite
      (IsDiscrete.of_openPartialHomeomorph f subset_rfl hlocal)
  exact hp.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph hfiber hlocal

/-- A covering of a simply connected locally path-connected base by a connected space
is a homeomorphism. Lifting the identity gives a right inverse. On the total space the
identity and the composite with this inverse are lifts that agree at the chosen point. -/
theorem IsCoveringMap.isHomeomorph_of_simplyConnected [ConnectedSpace X]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] (hf : IsCoveringMap f) :
    IsHomeomorph f := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨g, ⟨hg₀, hg⟩, _⟩ :=
    hf.existsUnique_continuousMap_lifts (ContinuousMap.id Y) (f x₀) x₀ rfl
  have hr : Function.RightInverse (g : Y → X) f := fun y ↦ congrFun hg y
  have hleft : (g : Y → X) ∘ f = id :=
    hf.eq_of_comp_eq (g.continuous.comp hf.continuous) continuous_id
      (funext fun x ↦ hr (f x)) x₀ hg₀
  have hl : Function.LeftInverse (g : Y → X) f := fun x ↦ congrFun hleft x
  exact ⟨hf.continuous, hf.isOpenMap, hl.injective, hr.surjective⟩

/-- A map from a connected Hausdorff space to a simply connected locally path-connected
space is a homeomorphism exactly when it is proper and a local homeomorphism. -/
theorem isHomeomorph_iff_isProperMap_and_isLocalHomeomorph
    [ConnectedSpace X] [T2Space X] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] :
    IsHomeomorph f ↔ IsProperMap f ∧ IsLocalHomeomorph f := by
  refine ⟨fun h ↦ ⟨h.isProperMap, ?_⟩, fun ⟨hp, hl⟩ ↦ ?_⟩
  · exact (h.homeomorph f).isLocalHomeomorph
  · exact (hp.isCoveringMap_of_isLocalHomeomorph hl).isHomeomorph_of_simplyConnected

end Topological

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [ProperSpace E] [ProperSpace F]
  {f : E → F}

/-- Properness between proper normed spaces is continuity and growth of the output norm
to infinity as the input escapes bounded sets. -/
theorem isProperMap_iff_continuous_tendsto_norm_atTop :
    IsProperMap f ↔ Continuous f ∧ Tendsto (fun x ↦ ‖f x‖) (Bornology.cobounded E) atTop := by
  rw [isProperMap_iff_tendsto_cocompact, tendsto_norm_atTop_iff_cobounded,
    Metric.cobounded_eq_cocompact, Metric.cobounded_eq_cocompact]

/-- A continuous map between proper real normed spaces is a global homeomorphism exactly
when its norm tends to infinity outside bounded sets and it is a local homeomorphism. -/
theorem isHomeomorph_iff_tendsto_norm_atTop_and_isLocalHomeomorph
    [NormedSpace ℝ E] [NormedSpace ℝ F] (hf : Continuous f) :
    IsHomeomorph f ↔
      Tendsto (fun x ↦ ‖f x‖) (Bornology.cobounded E) atTop ∧ IsLocalHomeomorph f := by
  let : LocallyPathConnectedSpace F :=
    LocallyPathConnectedSpace.of_bases (fun _ ↦ Metric.nhds_basis_ball) fun _ _ hr ↦
      Metric.isPathConnected_ball hr
  rw [isHomeomorph_iff_isProperMap_and_isLocalHomeomorph,
    isProperMap_iff_continuous_tendsto_norm_atTop, and_iff_right hf]

end Normed
