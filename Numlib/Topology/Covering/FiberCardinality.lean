/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Set.Card
import Mathlib.Order.SuccPred.ENat
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.LocallyConstant.Basic
import Numlib.Topology.Connected.FiniteCover

/-!
# Uniform bounds on fibers of local homeomorphisms

The fiber cardinality is locally constant over an evenly covered region.
For an open map from a Hausdorff space, each finite lower bound on the
cardinality persists on a neighborhood of the parameter.
-/

open Filter Set Topology
open scoped ENat

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A finite lower bound for the cardinality of a fiber of an open map
from a Hausdorff space persists on an open neighborhood. -/
theorem IsOpenMap.isOpen_setOf_le_encard_fiber [T2Space X]
    {f : X → Y} (hf : IsOpenMap f) (n : ℕ) :
    IsOpen {y : Y | (n : ℕ∞) ≤ (f ⁻¹' {y}).encard} := by
  classical
  refine isOpen_iff_forall_mem_open.mpr fun y hy => ?_
  obtain ⟨j, hj, hjinj⟩ := (le_encard_iff_exists_fin_injective (f ⁻¹' {y}) n).mp hy
  obtain ⟨V, hV, hdisj⟩ := (finite_range j).t2_separation
  let U : Set Y := ⋂ i : Fin n, f '' V (j i)
  refine ⟨U, ?_, isOpen_iInter_of_finite (fun i => hf _ (hV (j i)).2), ?_⟩
  · intro z hz
    have hex (i : Fin n) : ∃ x, x ∈ V (j i) ∧ f x = z := mem_iInter.mp hz i
    choose k hkV hkf using hex
    refine (le_encard_iff_exists_fin_injective (f ⁻¹' {z}) n).mpr
      ⟨k, hkf, fun i l he => ?_⟩
    by_contra hne
    have hd := hdisj (mem_range_self i) (mem_range_self l) (hjinj.ne hne)
    exact (disjoint_left.mp hd) (hkV i) (he ▸ hkV l)
  · exact mem_iInter.mpr fun i => ⟨j i, (hV (j i)).1, hj i⟩

/-- The extended cardinality of a fiber is locally constant on a region
over which the map is a covering. -/
theorem IsCoveringMapOn.isLocallyConstant_encard_fiber {f : X → Y} {U : Set Y}
    (hf : IsCoveringMapOn f U) :
    IsLocallyConstant (fun y : U => (f ⁻¹' {y.val}).encard) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro y
  obtain ⟨hdisc, V, hyV, hV, hpV, H, hH⟩ := hf y.val y.property
  refine ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, hyV, ?_⟩
  intro z hz
  have hEven : IsEvenlyCovered f z.val (f ⁻¹' {y.val}) :=
    ⟨hdisc, V, hz, hV, hpV, H, hH⟩
  exact (encard_congr hEven.fiberHomeomorph.toEquiv).symm

/-- A locally constant function on a set covered by finitely many
preconnected pieces has finite range. -/
theorem Set.HasFinitePreconnectedCover.finite_range_of_isLocallyConstant
    {S : Set X} (hS : S.HasFinitePreconnectedCover) {M : Type*}
    {g : S → M} (hg : IsLocallyConstant g) : (range g).Finite := by
  let : TopologicalSpace M := ⊥
  let : DiscreteTopology M := ⟨rfl⟩
  let : Finite (ConnectedComponents S) := hS.finite_connectedComponents
  apply (finite_range hg.continuous.connectedComponentsLift).subset
  rintro _ ⟨x, hx⟩
  exact ⟨ConnectedComponents.mk x, hx⟩

/-- A local homeomorphism on a relatively compact locally closed set
has uniformly finite fibers if the closure minus the set maps into a set
with dense complement and the region containing the image outside that
set has a finite preconnected cover. -/
theorem exists_uniform_encard_fiber_bound_of_frontier [T2Space X] [T2Space Y]
    {B : Set X} (hB : IsLocallyClosed B) (hBc : IsCompact (closure B))
    {f : X → Y} (hf : Continuous f) (hloc : IsLocalHomeomorph (B.domRestrict f))
    {C U : Set Y} (hfront : f '' (closure B \ B) ⊆ C)
    (hdense : Dense Cᶜ) (hU : f '' B ⊆ U) (hfin : (U \ C).HasFinitePreconnectedCover) :
    ∃ n : ℕ, ∀ y : Y, (B ∩ f ⁻¹' {y}).encard ≤ n := by
  classical
  let K := closure B
  let p := K.domRestrict f
  let q := B.domRestrict f
  let i : B → K := inclusion subset_closure
  have hi : IsOpenEmbedding i :=
    IsOpenEmbedding.inclusion subset_closure hB.isOpen_preimage_val_closure
  have hp : Continuous p := hf.comp continuous_subtype_val
  have hnot (x : K) (hx : p x ∈ Cᶜ) : x.val ∈ B := by
    by_contra hn
    exact hx (hfront ⟨x.val, ⟨x.property, hn⟩, rfl⟩)
  have hpi : IsLocalHomeomorphOn p (i '' univ) :=
    IsLocalHomeomorphOn.of_comp_right (s := univ)
      hloc.isLocalHomeomorphOn hi.isLocalHomeomorph.isLocalHomeomorphOn
  have hpl : IsLocalHomeomorphOn p (p ⁻¹' Cᶜ) := hpi.mono
    (fun x hx => ⟨⟨x.val, hnot x hx⟩, mem_univ _, Subtype.ext rfl⟩)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hBc
  have hc : IsCoveringMapOn p Cᶜ := IsCoveringMapOn.of_isLocalHomeomorphOn hp hpl
  have hcf (y : ↥(Cᶜ : Set Y)) : ((p ⁻¹' {y.val}) : Set K).Finite :=
    (isClosed_singleton.preimage hp).isCompact.finite ⟨(hc y.val y.property).discreteTopology_fiber⟩
  have he (y : Y) (hy : y ∉ C) : (q ⁻¹' {y}).encard = (p ⁻¹' {y}).encard := by
    apply encard_congr
    refine ⟨fun x => ⟨i x.val, x.property⟩,
      fun x => ⟨⟨x.val.val, hnot x.val (by
        change p x.val ∉ C
        rw [show p x.val = y from x.property]
        exact hy)⟩, x.property⟩,
      fun x => Subtype.ext (Subtype.ext rfl), fun x => Subtype.ext (Subtype.ext rfl)⟩
  let g (y : ↥(Cᶜ : Set Y)) := (p ⁻¹' {y.val}).encard
  have hgl : IsLocallyConstant g := hc.isLocallyConstant_encard_fiber
  let w (y : ↥(U \ C : Set Y)) : ↥(Cᶜ : Set Y) := inclusion (sdiff_subset_compl U C) y
  have hw : Continuous w := continuous_inclusion (sdiff_subset_compl U C)
  have hR := hfin.finite_range_of_isLocallyConstant (hgl.comp_continuous hw)
  let n := hR.toFinset.sup ENat.toNat
  have hbound (y : Y) (hy : y ∉ C) : (q ⁻¹' {y}).encard ≤ n := by
    by_cases hyU : y ∈ U
    · rw [he y hy]
      have hlt : (p ⁻¹' {y}).encard ≠ ⊤ := (hcf ⟨y, hy⟩).encard_lt_top.ne
      rw [← ENat.natCast_toNat_eq_self.mpr hlt]
      exact_mod_cast (Finset.le_sup
        (f := ENat.toNat) (hR.mem_toFinset.mpr ⟨⟨y, hyU, hy⟩, rfl⟩))
    · have ht : q ⁻¹' {y} = ∅ := eq_empty_iff_forall_notMem.mpr
        fun x hx => hyU (hU ⟨x.val, x.property, hx⟩)
      simp [ht]
  have hall (y : Y) : (q ⁻¹' {y}).encard ≤ n := by
    by_contra! hy
    let W := {z : Y | ((n + 1 : ℕ) : ℕ∞) ≤ (q ⁻¹' {z}).encard}
    have hW : IsOpen W := hloc.isOpenMap.isOpen_setOf_le_encard_fiber (n + 1)
    have hyW : y ∈ W := by
      simpa only [W, mem_ofPred_eq, Nat.cast_add, Nat.cast_one, ENat.natCast_add_one_le_iff]
        using hy
    obtain ⟨z, hzW, hzC⟩ := hdense.inter_open_nonempty W hW ⟨y, hyW⟩
    have hbad : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := hzW.trans (hbound z hzC)
    exact (Nat.not_succ_le_self n) (ENat.natCast_le_natCast.mp hbad)
  refine ⟨n, fun y => ?_⟩
  have hE : (B ∩ f ⁻¹' {y}).encard = (q ⁻¹' {y}).encard :=
    encard_congr ⟨fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩,
      fun x => ⟨x.val.val, x.val.property, x.property⟩,
      fun x => Subtype.ext rfl, fun x => Subtype.ext (Subtype.ext rfl)⟩
  exact hE ▸ hall y
