/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.IsLocalHomeomorph
import Numlib.Topology.LocalHomeomorphism

/-!
# Local homeomorphisms onto open images

An open local homeomorphism chart restricts to a homeomorphism onto its image in an
open domain. In the other direction, an open neighborhood that is homeomorphic to
its image gives an open chart when the image is open.
-/

open Set Topology
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {D : Set X}

/-- In an open domain an open local chart restricts to a local homeomorphism onto its image. -/
theorem IsLocalHomeomorphOn.isLocalHomeomorphAtOn (h : IsLocalHomeomorphOn f D)
    (hD : IsOpen D) {x : X} (hx : x ∈ D) : IsLocalHomeomorphAtOn D f x := by
  obtain ⟨e, he, rfl⟩ := h x hx
  refine ⟨D ∩ e.source, inter_subset_left, hD.inter e.open_source, ⟨hx, he⟩, ?_⟩
  exact e.isOpenEmbedding_restrict.isEmbedding.comp (.inclusion inter_subset_right)

/-- If open subsets of the domain on which $f$ is injective have open image, the local
homeomorphism onto its image gives the open local chart, and conversely. -/
theorem isLocalHomeomorphOn_iff_isLocalHomeomorphAtOn_of_open_image (hD : IsOpen D)
    (himage : ∀ U ⊆ D, IsOpen U → U.InjOn f → IsOpen (f '' U)) :
    IsLocalHomeomorphOn f D ↔ ∀ x ∈ D, IsLocalHomeomorphAtOn D f x := by
  refine ⟨fun hf x hx ↦ hf.isLocalHomeomorphAtOn hD hx, fun hf ↦ ?_⟩
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict D).2
  intro x hx
  obtain ⟨U, hUD, hU, hxU, he⟩ := hf x hx
  refine ⟨U, hU.mem_nhds hxU, ⟨he, ?_⟩⟩
  rw [Set.range_domRestrict]
  exact himage U hUD hU (Set.injOn_iff_injective.2 he.injective)
