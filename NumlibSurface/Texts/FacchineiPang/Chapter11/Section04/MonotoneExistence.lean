/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.EquiProper
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section04.Monotone
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section02.Existence

/-!
# Relative existence for equi-monotone implicit complementarity

The openness supplied by invariance of domain in [facchinei2003finite]
is an explicit hypothesis of the results here.
-/

open Set Topology
open Complementarity Complementarity.InteriorPoint

namespace FacchineiPang.Chapter11

variable {ι Z W : Type*} [Fintype ι]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup W]
local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z
local notation "D" => domain ι Z
local notation "P" => interior (domain ι Z)

omit [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
private theorem isOpenMap_field_of_interior (H : E → W)
    (ho : IsOpenMap (Set.domRestrict P (interiorMap H))) :
    IsOpenMap (Set.domRestrict P H) :=
  isOpenMap_snd.comp ho

/-- Lemma 11.4.14 of [facchinei2003finite], with the openness furnished
by invariance of domain represented as a hypothesis. -/
theorem lemma_11_4_14_of_isOpenMap {H : E → W}
    (hH : ContinuousOn H D) (hm : IsEquiMonotoneOn H (nonnegPairs ι))
    (hi : IsFreeBlockInjectiveOn H (positivePairs ι))
    (hc : IsFreeBlockCoerciveOn H (nonnegPairs ι))
    (ho : IsOpenMap (Set.domRestrict P (interiorMap H))) :
    InjOn (interiorMap H) P ∧
      IsProperOver (Set.domRestrict D (interiorMap H)) (relativeTarget H) :=
  ⟨hm.injOn_interiorMap hi, hm.isProperOver_of_isOpenMap hc hH (isOpenMap_field_of_interior H ho)⟩

private theorem convexOrthant_monotone : Convex ℝ (nonnegOrthant ι) := by
  intro x hx y hy a b ha hb _ i
  change 0 ≤ a * x i + b * y i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

private theorem positiveOrthant_nonempty_monotone : (interior (nonnegOrthant ι)).Nonempty :=
  ⟨WithLp.toLp 2 fun _ => 1, mem_interior_nonnegOrthant_iff.mpr fun _ => one_pos⟩

omit [FiniteDimensional ℝ Z] in
/-- The relative existence conclusion of Theorem 11.4.16 of [facchinei2003finite]
from continuity, injectivity, openness, and properness directly. -/
theorem theorem_11_4_16_of_isProperOver {H : E → W}
    (hH : ContinuousOn H D) (hinj : InjOn (interiorMap H) P)
    (ho : IsOpenMap (Set.domRestrict P (interiorMap H)))
    (hprop : IsProperOver (Set.domRestrict D (interiorMap H)) (relativeTarget H)) :
    (∃ e : ↥P ≃ₜ ↥(positiveTarget H), ∀ p : ↥P, (e p).1 = interiorMap H p.1) ∧
      relativeTarget H ⊆ interiorMap H '' D ∧
      (0 ∈ positiveFieldRange H → ∀ a ∈ nonnegOrthant ι,
        ∃ p ∈ D, coordProduct p.1 p.2.1 = a ∧ H p = 0) := by
  let G := Set.domRestrict D (interiorMap H)
  let M : Set D := Subtype.val ⁻¹' P
  let N := positiveTarget H
  have hN (p : ↥P) : interiorMap H p.1 ∈ N := by
    refine ⟨?_, ⟨p.1, p.2, rfl⟩⟩
    refine mem_interior_nonnegOrthant_iff.mpr ?_
    exact mem_interior_target_iff.mp
      ((interiorMap_mem_interior_target_iff (H := H) (interior_subset p.2)).mpr p.2)
  have hp : Set.Nonempty P := by
    obtain ⟨a, ha⟩ := positiveOrthant_nonempty_monotone (ι := ι)
    exact ⟨(a, a, 0), mem_interior_domain_iff.mpr
      ⟨mem_interior_nonnegOrthant_iff.mp ha, mem_interior_nonnegOrthant_iff.mp ha⟩⟩
  have hh : ContinuousOn (interiorMap H) P := (continuousOn_interiorMap hH).mono interior_subset
  have hcG : Continuous G := (continuousOn_interiorMap hH).domRestrict
  have hfE : IsOpenEmbedding (Set.domRestrict P (interiorMap H)) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hh.domRestrict
      (fun p q h => Subtype.ext (hinj p.2 q.2 h)) ho
  let e : ↥M ≃ₜ ↥P :=
    { toFun := fun p => ⟨p.1.1, p.2⟩
      invFun := fun p => ⟨⟨p.1, interior_subset p.2⟩, p.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hl : IsLocalHomeomorph (M.domRestrict G) :=
    hfE.isLocalHomeomorph.comp e.isLocalHomeomorph
  have hpre : G ⁻¹' N ⊆ M := by
    intro p hp
    exact (interiorMap_mem_interior_target_iff p.2).mp
      (mem_interior_target_iff.mpr (mem_interior_nonnegOrthant_iff.mp hp.1))
  obtain ⟨p, hp'⟩ := hp
  have hne : (G ⁻¹' N).Nonempty := ⟨⟨p, interior_subset hp'⟩, hN ⟨p, hp'⟩⟩
  have hcD : Convex ℝ D :=
    convexOrthant_monotone.prod (convexOrthant_monotone.prod convex_univ)
  have hnconn : IsConnected N :=
    (convexOrthant_monotone.interior.isConnected positiveOrthant_nonempty_monotone).prod
      ((hcD.interior.isConnected ⟨p, hp'⟩).image H (hH.mono interior_subset))
  have hns : N ⊆ relativeTarget H := prod_mono interior_subset subset_rfl
  have hreach := (theorem_11_2_1 hcG hl hne hpre hns hprop).2 hnconn
  let f (p : ↥P) : ↥N := ⟨interiorMap H p.1, hN p⟩
  have hf : Continuous f := hh.domRestrict.subtype_mk hN
  have hfo : IsOpenMap f := by
    intro S hS
    have he : f '' S = Subtype.val ⁻¹' ((Set.domRestrict P (interiorMap H)) '' S) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, he⟩
        exact ⟨p, hp, Subtype.ext he⟩
    rw [he]
    exact (ho S hS).preimage continuous_subtype_val
  have hfSurj : Function.Surjective f := by
    intro q
    obtain ⟨p, hp, he⟩ := hreach.1 q.2
    exact ⟨⟨p.1, hp⟩, Subtype.ext he⟩
  have hfInj : Function.Injective f := fun p q hp =>
    Subtype.ext (hinj p.2 q.2 (congrArg Subtype.val hp))
  have hfHomeo : IsHomeomorph f := ⟨hf, hfo, hfInj, hfSurj⟩
  have hclosure : relativeTarget H ⊆ closure N := by
    change nonnegOrthant ι ×ˢ positiveFieldRange H ⊆
      closure (interior (nonnegOrthant ι) ×ˢ positiveFieldRange H)
    rw [closure_prod_eq, convexOrthant_monotone.closure_interior_eq_closure_of_nonempty_interior
      positiveOrthant_nonempty_monotone]
    exact prod_mono subset_closure subset_closure
  have hrange : relativeTarget H ⊆ interiorMap H '' D := by
    intro q hq
    obtain ⟨p, _, hp⟩ := hreach.2 ⟨hq, hclosure hq⟩
    exact ⟨p.1, p.2, hp⟩
  refine ⟨⟨hfHomeo.homeomorph f, fun _ => rfl⟩, hrange, fun hzero a ha => ?_⟩
  obtain ⟨p, hp, he⟩ := hrange (show (a, 0) ∈ relativeTarget H from ⟨ha, hzero⟩)
  exact ⟨p, hp, congrArg Prod.fst he, congrArg Prod.snd he⟩

/-- Theorem 11.4.16 of [facchinei2003finite] under the explicit openness
hypothesis. The relative target is attained on the nonnegative domain
and the positive restriction is a homeomorphism. -/
theorem theorem_11_4_16_of_isOpenMap {H : E → W}
    (hH : ContinuousOn H D) (hm : IsEquiMonotoneOn H (nonnegPairs ι))
    (hi : IsFreeBlockInjectiveOn H (positivePairs ι))
    (hc : IsFreeBlockCoerciveOn H (nonnegPairs ι))
    (ho : IsOpenMap (Set.domRestrict P (interiorMap H))) :
    (∃ e : ↥P ≃ₜ ↥(positiveTarget H), ∀ p : ↥P, (e p).1 = interiorMap H p.1) ∧
      relativeTarget H ⊆ interiorMap H '' D ∧
      (0 ∈ positiveFieldRange H → ∀ a ∈ nonnegOrthant ι,
        ∃ p ∈ D, coordProduct p.1 p.2.1 = a ∧ H p = 0) := by
  obtain ⟨hinj, hprop⟩ := lemma_11_4_14_of_isOpenMap hH hm hi hc ho
  exact theorem_11_4_16_of_isProperOver hH hinj ho hprop

end FacchineiPang.Chapter11
