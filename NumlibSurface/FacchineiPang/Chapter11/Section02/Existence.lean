/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology
import Numlib.Topology.LocalHomeomorphism.Proper
import Numlib.Topology.LocalHomeomorphism.RestrictedProper

/-!
# Existence theory for constrained equations
-/

open Set Topology
open scoped Topology

namespace FacchineiPang.Chapter11

/-- **Theorem 11.2.1** of [facchinei2003finite]. The restricted map is
proper and locally a homeomorphism. A connected target is attained,
and boundary points in the properness region are also attained. -/
theorem theorem_11_2_1 {M N : Type*} [MetricSpace M] [MetricSpace N]
    {G : M → N} {M₀ : Set M} {N₀ E : Set N}
    (hG : Continuous G) (hM : IsLocalHomeomorph (M₀.domRestrict G))
    (hne : (G ⁻¹' N₀).Nonempty) (hsubM : G ⁻¹' N₀ ⊆ M₀)
    (hsubE : N₀ ⊆ E) (hp : IsProperOver G E) :
    (IsProperMap (N₀.restrictPreimage G) ∧ IsLocalHomeomorph (N₀.restrictPreimage G)) ∧
    (IsConnected N₀ → N₀ ⊆ G '' M₀ ∧ E ∩ closure N₀ ⊆ G '' closure M₀) :=
  ⟨hp.restrictPreimage_isProperMap_isLocalHomeomorph hG hsubE hsubM hM,
    hp.subset_image_and_inter_closure_subset_image hG hsubE hsubM hne hM⟩

section Constrained

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {X S Z : Set V} {G : X → V}

/-- The interior points of the constraint set that map into the interior target. -/
def interiorPointDomain (G : X → V) (S : Set V) : Set X :=
  (Subtype.val ⁻¹' interior X) ∩ G ⁻¹' interior S

/-- Conditions (IP1)–(IP3) for a constrained equation. The boundary
condition states that all preimages of the interior target belong to
the interior of the constraint set. -/
structure InteriorPointAssumptions (G : X → V) (S : Set V) : Prop where
  closed_domain : IsClosed X
  nonempty_interior_domain : (interior X).Nonempty
  closed_target : IsClosed S
  convex_target : Convex ℝ S
  zero_mem_target : (0 : V) ∈ S
  interior_domain_nonempty : (interiorPointDomain G S).Nonempty
  interior_target_preimage : G ⁻¹' interior S ⊆ (Subtype.val ⁻¹' interior X)
  localHomeomorph : IsLocalHomeomorph ((interiorPointDomain G S).domRestrict G)

private theorem subset_closure_inter_interior (hZ : Convex ℝ Z) (hS : Convex ℝ S)
    (hsub : Z ⊆ S) (hne : (Z ∩ interior S).Nonempty) : Z ⊆ closure (Z ∩ interior S) := by
  obtain ⟨z, hzZ, hzS⟩ := hne
  intro y hy
  have hseg : openSegment ℝ y z ⊆ Z ∩ interior S := by
    intro u hu
    exact ⟨hZ.openSegment_subset hy hzZ hu,
      hS.openSegment_closure_interior_subset_interior (subset_closure (hsub hy)) hzS hu⟩
  exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ y z))

/-- **Theorem 11.2.2** of [facchinei2003finite]. A convex part of the target
properness region is attained if it contains zero and meets the interior
range. The map onto its interior part is a proper local homeomorphism. -/
theorem theorem_11_2_2 (h : InteriorPointAssumptions G S) (hG : Continuous G)
    (hZ : Convex ℝ Z) (hZS : Z ⊆ S) (h0 : (0 : V) ∈ Z)
    (hreach : (Z ∩ G '' interiorPointDomain G S).Nonempty) (hp : IsProperOver G Z) :
    (Z ⊆ range G ∧ ∃ x : X, G x = 0) ∧
      (IsProperMap ((Z ∩ interior S).restrictPreimage G) ∧
        IsLocalHomeomorph ((Z ∩ interior S).restrictPreimage G)) := by
  obtain ⟨y, hyZ, x, hxI, hxy⟩ := hreach
  let N₀ := Z ∩ interior S
  have hxN : G x ∈ N₀ := ⟨hxy ▸ hyZ, hxI.2⟩
  have hn : N₀.Nonempty := ⟨G x, hxN⟩
  have hsub : G ⁻¹' N₀ ⊆ interiorPointDomain G S := fun _ hx ↦
    ⟨h.interior_target_preimage hx.2, hx.2⟩
  have hconn : IsConnected N₀ := (hZ.inter h.convex_target.interior).isConnected hn
  obtain ⟨hpro, hcov⟩ := theorem_11_2_1 (N₀ := N₀) hG h.localHomeomorph
    ⟨x, hxN⟩ hsub inter_subset_left hp
  have hsurj (y : V) (hy : y ∈ Z) : y ∈ range G := by
    obtain ⟨z, -, hz⟩ := (hcov hconn).2 ⟨hy,
      subset_closure_inter_interior hZ h.convex_target hZS hn hy⟩
    exact ⟨z, hz⟩
  exact ⟨⟨hsurj, hsurj 0 h0⟩, hpro⟩

/-- **Theorem 11.2.4** of [facchinei2003finite]. A proper map attains the
whole convex target and restricts to a homeomorphism from every path
component of the interior preimage onto the interior target. -/
theorem theorem_11_2_4 (h : InteriorPointAssumptions G S) (hG : Continuous G)
    (hp : IsProperOver G S) :
    (S ⊆ range G ∧ ∃ x : X, G x = 0) ∧
    ∀ p : G ⁻¹' interior S,
      IsHomeomorph ((pathComponent p).domRestrict ((interior S).restrictPreimage G)) := by
  have hreach : (S ∩ G '' interiorPointDomain G S).Nonempty := by
    obtain ⟨x, hx⟩ := h.interior_domain_nonempty
    exact ⟨G x, interior_subset hx.2, x, hx, rfl⟩
  refine ⟨(theorem_11_2_2 h hG h.convex_target subset_rfl h.zero_mem_target hreach hp).1,
    fun p ↦ ?_⟩
  have hsub : G ⁻¹' interior S ⊆ interiorPointDomain G S := fun _ hx ↦
    ⟨h.interior_target_preimage hx, hx⟩
  have hP := hp.restrictPreimage_isProperMap_isLocalHomeomorph hG interior_subset hsub
    h.localHomeomorph
  have hOpen : IsOpen (G ⁻¹' interior S) := isOpen_interior.preimage hG
  let : LocallyPathConnectedSpace V :=
    LocallyPathConnectedSpace.of_bases (fun _ ↦ Metric.nhds_basis_ball) fun _ _ hr ↦
      Metric.isPathConnected_ball hr
  have hU_exists : ∃ U : Set V, IsOpen U ∧ Subtype.val ⁻¹' U = G ⁻¹' interior S :=
    isOpen_induced_iff.mp hOpen
  obtain ⟨U, hU, he⟩ := hU_exists
  have hto (x : G ⁻¹' interior S) : x.1.1 ∈ U ∩ interior X := by
    constructor
    · change x.1 ∈ Subtype.val ⁻¹' U
      rw [he]
      exact x.2
    · exact h.interior_target_preimage x.2
  have hinv (y : ↥(U ∩ interior X)) :
      (⟨y.1, interior_subset y.2.2⟩ : X) ∈ G ⁻¹' interior S := by
    rw [← he]
    exact y.2.1
  let e : ↥(G ⁻¹' interior S) ≃ₜ ↥(U ∩ interior X) :=
    { toFun x := ⟨x.1.1, hto x⟩
      invFun y := ⟨⟨y.1, interior_subset y.2.2⟩, hinv y⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk hto
      continuous_invFun :=
        (continuous_subtype_val.subtype_mk (fun y ↦ interior_subset y.2.2)).subtype_mk hinv }
  let : LocallyPathConnectedSpace ↥(U ∩ interior X) :=
    (hU.inter isOpen_interior).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (G ⁻¹' interior S) :=
    e.isOpenEmbedding.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (interior S) := isOpen_interior.locallyPathConnectedSpace
  let : ContractibleSpace (interior S) :=
    h.convex_target.interior.contractibleSpace ⟨G p.1, p.2⟩
  let : PathConnectedSpace (pathComponent p) :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  have hC := IsClopen.pathComponent p
  have hpl := hP.1.restrict hC.1
  have hl := hP.2.comp hC.2.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  exact isHomeomorph_iff_isProperMap_and_isLocalHomeomorph.mpr ⟨hpl, hl⟩

end Constrained

end FacchineiPang.Chapter11
