/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Local homeomorphisms proper over part of the target

Properness over a subset gives properness of the restriction to its
preimage. A nonempty proper local homeomorphism into a connected target
is onto, and compact fibers extend surjectivity to relevant boundary points.
-/

open Filter Set Topology
open scoped Topology

section Topological

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {N₀ Z : Set Y}

/-- A map is proper over a set when preimages of compact subsets of that set are compact. -/
def IsProperOver (f : X → Y) (Z : Set Y) : Prop :=
  ∀ K ⊆ Z, IsCompact K → IsCompact (f ⁻¹' K)

/-- Restricting a local homeomorphism to the preimage of any target subset
gives a local homeomorphism between the resulting subspaces. -/
theorem IsLocalHomeomorph.restrictPreimage (hf : IsLocalHomeomorph f) (N₀ : Set Y) :
    IsLocalHomeomorph (N₀.restrictPreimage f) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨U, hU, hx, hi⟩ := hf.isLocallyInjective x.1
  let V : Set (f ⁻¹' N₀) := Subtype.val ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_subtype_val
  refine ⟨V, hV.mem_nhds hx, IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_⟩
  · exact (hf.continuous.restrictPreimage).comp continuous_subtype_val
  · intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact hi a.2 b.2 (congrArg Subtype.val hab)
  · exact (hf.isOpenMap.restrictPreimage N₀).comp hV.isOpenMap_subtype_val

/-- A nonempty proper local homeomorphism onto a connected target is surjective. -/
theorem IsProperMap.surjective_of_isLocalHomeomorph [Nonempty X] [PreconnectedSpace Y]
    (hp : IsProperMap f) (hf : IsLocalHomeomorph f) : Function.Surjective f := by
  rw [← range_eq_univ]
  have hc : IsClopen (range f) := ⟨hp.isClosedMap.isClosed_range, hf.isOpenMap.isOpen_range⟩
  exact hc.eq_univ (range_nonempty _)

end Topological

section Metric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {f : X → Y} {M₀ : Set X} {N₀ Z : Set Y}

/-- Compact preimages over a target set give a proper restricted map. -/
theorem IsProperOver.isProperMap_restrictPreimage (h : IsProperOver f Z)
    (hf : Continuous f) (hsub : N₀ ⊆ Z) : IsProperMap (N₀.restrictPreimage f) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf.restrictPreimage, fun K hK ↦ ?_⟩
  rw [IsEmbedding.subtypeVal.isCompact_iff, image_val_preimage_restrictPreimage]
  exact h _ (fun _ hy ↦ hsub (by obtain ⟨z, -, rfl⟩ := hy; exact z.2))
    (hK.image continuous_subtype_val)

private def preimageSubtypeHomeomorph (hM : f ⁻¹' N₀ ⊆ M₀) :
    (f ⁻¹' N₀) ≃ₜ ((M₀.domRestrict f) ⁻¹' N₀) where
  toFun x := ⟨⟨x.1, hM x.2⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- A restriction to a target whose complete preimage lies in the chart domain
is a proper local homeomorphism when the ambient map is proper over that target. -/
theorem IsProperOver.restrictPreimage_isProperMap_isLocalHomeomorph
    (h : IsProperOver f Z) (hf : Continuous f) (hsub : N₀ ⊆ Z)
    (hM : f ⁻¹' N₀ ⊆ M₀) (hl : IsLocalHomeomorph (M₀.domRestrict f)) :
    IsProperMap (N₀.restrictPreimage f) ∧ IsLocalHomeomorph (N₀.restrictPreimage f) := by
  refine ⟨h.isProperMap_restrictPreimage hf hsub, ?_⟩
  have hh := (hl.restrictPreimage N₀).comp (preimageSubtypeHomeomorph hM).isLocalHomeomorph
  exact hh

/-- Connected target points are attained in the chart domain, and boundary points
of that target in the properness set are attained in the closure of the chart domain. -/
theorem IsProperOver.subset_image_and_inter_closure_subset_image
    (h : IsProperOver f Z) (hf : Continuous f) (hsub : N₀ ⊆ Z)
    (hM : f ⁻¹' N₀ ⊆ M₀) (hne : (f ⁻¹' N₀).Nonempty)
    (hl : IsLocalHomeomorph (M₀.domRestrict f)) (hconn : IsConnected N₀) :
    N₀ ⊆ f '' M₀ ∧ Z ∩ closure N₀ ⊆ f '' closure M₀ := by
  obtain ⟨hp, hlocal⟩ := h.restrictPreimage_isProperMap_isLocalHomeomorph hf hsub hM hl
  let : Nonempty (f ⁻¹' N₀) := nonempty_coe_sort.mpr hne
  let : PreconnectedSpace N₀ := isPreconnected_iff_preconnectedSpace.mp hconn.2
  have honto := hp.surjective_of_isLocalHomeomorph hlocal
  have hforward : N₀ ⊆ f '' M₀ := by
    intro y hy
    obtain ⟨x, hx⟩ := honto ⟨y, hy⟩
    exact ⟨x.1, hM x.2, congrArg Subtype.val hx⟩
  refine ⟨hforward, fun y hy ↦ ?_⟩
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hy.2
  have hsol (k : ℕ) : ∃ x ∈ M₀, f x = v k := hforward (hv k)
  choose x hxM hx using hsol
  let K := insert y (range v)
  have hKZ : K ⊆ Z := by
    rintro z (hz | ⟨k, rfl⟩)
    · exact hz ▸ hy.1
    · exact hsub (hv k)
  have hK := h K hKZ hlim.isCompact_insert_range
  have hmem (k : ℕ) : x k ∈ f ⁻¹' K := by
    change f (x k) ∈ K
    rw [hx]
    exact mem_insert_of_mem _ (mem_range_self k)
  obtain ⟨x', -, φ, hφ, hxlim⟩ := hK.tendsto_subseq hmem
  have hx' : x' ∈ closure M₀ :=
    isClosed_closure.mem_of_tendsto hxlim
      (Eventually.of_forall fun k ↦ subset_closure (hxM (φ k)))
  have him := (hf.tendsto x').comp hxlim
  have htarget := hlim.comp hφ.tendsto_atTop
  have he : (f ∘ (x ∘ φ)) = v ∘ φ := funext fun k ↦ hx (φ k)
  rw [he] at him
  exact ⟨x', hx', tendsto_nhds_unique him htarget⟩

end Metric
