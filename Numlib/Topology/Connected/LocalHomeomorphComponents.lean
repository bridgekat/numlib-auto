/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Connected components of local homeomorphisms
-/

open Filter Set Topology
open scoped Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A local homeomorphism into a locally connected space has locally
connected domain. -/
theorem IsLocalHomeomorph.locallyConnectedSpace [LocallyConnectedSpace Y]
    {f : X → Y} (hf : IsLocalHomeomorph f) : LocallyConnectedSpace X := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hU
  obtain ⟨e, hx, _⟩ := hf x
  have he : LocallyConnectedSpace e.source := e.isOpenEmbedding_restrict.locallyConnectedSpace
  let x' : e.source := ⟨x, hx⟩
  have hU' : (Subtype.val : e.source → X) ⁻¹' U ∈ 𝓝 x' :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  obtain ⟨V, hV, hVp, hVU⟩ := locallyConnectedSpace_iff_connected_subsets.mp he x' _ hU'
  exact ⟨Subtype.val '' V, e.open_source.isOpenMap_subtype_val.image_mem_nhds hV,
    hVp.image _ continuous_subtype_val.continuousOn, image_subset_iff.mpr hVU⟩

/-- Each connected component of the domain of a local homeomorphism into a
connected, locally connected, noncompact Hausdorff space is noncompact. -/
theorem IsLocalHomeomorph.not_isCompact_connectedComponent
    [LocallyConnectedSpace Y] [PreconnectedSpace Y] [T2Space Y]
    {f : X → Y} (hf : IsLocalHomeomorph f) (hY : ¬IsCompact (univ : Set Y)) (x : X) :
    ¬IsCompact (connectedComponent x) := by
  intro hC
  let : LocallyConnectedSpace X := hf.locallyConnectedSpace
  have hImage : IsCompact (f '' connectedComponent x) := hC.image hf.continuous
  have he : f '' connectedComponent x = univ :=
    IsClopen.eq_univ ⟨hImage.isClosed, hf.isOpenMap _ isOpen_connectedComponent⟩
      ⟨f x, x, mem_connectedComponent, rfl⟩
  exact hY (he ▸ hImage)

/-- Suppose a closed slice of a relatively compact set admits a local
homeomorphism to a connected, locally connected, noncompact Hausdorff
space. The closure of each component of the slice meets the complement
of the original set. -/
theorem closure_connectedComponentIn_sdiff_nonempty_of_isLocalHomeomorph
    [LocallyConnectedSpace Z] [PreconnectedSpace Z] [T2Space Z]
    {B K : Set X} (hb : IsCompact (closure B)) (hK : IsClosed K)
    {q : ↥(B ∩ K) → Z} (hq : IsLocalHomeomorph q) (hZ : ¬IsCompact (univ : Set Z))
    (x : ↥(B ∩ K)) : (closure (connectedComponentIn (B ∩ K) x.val) \ B).Nonempty := by
  let C : Set X := connectedComponentIn (B ∩ K) x.val
  let A : Set ↥(B ∩ K) := connectedComponent x
  have he : C = (Subtype.val : ↥(B ∩ K) → X) '' A := connectedComponentIn_eq_image x.property
  have hC : C ⊆ B ∩ K := connectedComponentIn_subset _ _
  change (closure C \ B).Nonempty
  by_contra hno
  have hB : closure C ⊆ B := sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hno)
  have hF : closure C ⊆ B ∩ K :=
    subset_inter hB (closure_minimal (hC.trans inter_subset_right) hK)
  have hClosed : closure C = C := by
    refine subset_antisymm (fun z hz => ?_) subset_closure
    let z' : ↥(B ∩ K) := ⟨z, hF hz⟩
    have hpre : closure A = (Subtype.val : ↥(B ∩ K) → X) ⁻¹' closure C := by
      rw [he, ← IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    have hzA : z' ∈ A := by
      have hAcl : closure A = A := isClosed_connectedComponent.closure_eq
      rw [← hAcl, hpre]
      exact hz
    rw [he]
    exact ⟨z', hzA, rfl⟩
  have hCc : IsCompact C := hClosed ▸ hb.of_isClosed_subset isClosed_closure
    (closure_mono (hC.trans inter_subset_left))
  have hAc : IsCompact A := IsEmbedding.subtypeVal.isCompact_iff.mpr (he ▸ hCc)
  exact hq.not_isCompact_connectedComponent hZ x hAc
