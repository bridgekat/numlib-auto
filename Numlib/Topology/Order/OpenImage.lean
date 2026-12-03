/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Open images of injective maps of ordered lines

A continuous injection defined on an open subset of a dense conditionally complete
linear order maps each small closed interval monotonically. The intermediate value
theorem then gives a neighborhood of the image of its midpoint.
-/

open Set Filter
open scoped Topology

/-- A continuous injection from an open subset of a dense conditionally complete linear
order without endpoints to a linearly ordered space has open image. -/
theorem ContinuousOn.isOpen_image_of_injOn_order {X Y : Type*}
    [ConditionallyCompleteLinearOrder X] [DenselyOrdered X] [NoMinOrder X] [NoMaxOrder X]
    [TopologicalSpace X] [OrderTopology X] [LinearOrder Y] [TopologicalSpace Y]
    [OrderClosedTopology Y] {f : X → Y} {U : Set X} (h : ContinuousOn f U)
    (hU : IsOpen U) (hinj : U.InjOn f) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hU.mem_nhds hx)
  obtain ⟨a, hla, hax⟩ := exists_between hl
  obtain ⟨b, hxb, hbr⟩ := exists_between hr
  have hI : Icc a b ⊆ U := (Icc_subset_Ioo hla hbr).trans hsub
  have hab : a ≤ b := (hax.trans hxb).le
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have hxi : x ∈ Icc a b := ⟨hax.le, hxb.le⟩
  have hc := h.mono hI
  rcases hc.strictMonoOn_of_injOn_Icc' hab (hinj.mono hI) with hm | hm
  · exact mem_of_superset (Ioo_mem_nhds (hm ha hxi hax) (hm hxi hb hxb))
      (Ioo_subset_Icc_self.trans ((intermediate_value_Icc hab hc).trans (image_mono hI)))
  · exact mem_of_superset (Ioo_mem_nhds (hm hxi hb hxb) (hm ha hxi hax))
      (Ioo_subset_Icc_self.trans ((intermediate_value_Icc' hab hc).trans (image_mono hI)))

/-- The open-image property of a continuous injection on an open subset of the real line
also holds after changing coordinates by homeomorphisms on the source and target. -/
theorem ContinuousOn.isOpen_image_of_injOn_of_homeomorph_real {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ ℝ) (d : Y ≃ₜ ℝ)
    {f : X → Y} {U : Set X} (h : ContinuousOn f U) (hU : IsOpen U) (hinj : U.InjOn f) :
    IsOpen (f '' U) := by
  let g : ℝ → ℝ := d ∘ f ∘ e.symm
  have hW : IsOpen (e '' U) := e.isOpen_image.2 hU
  have he : Set.MapsTo e.symm (e '' U) U := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [e.symm_apply_apply] using hx
  have hgc : ContinuousOn g (e '' U) :=
    d.continuous.comp_continuousOn (h.comp e.symm.continuous.continuousOn he)
  have hgi : Set.InjOn g (e '' U) := fun _ hx _ hy hxy ↦
    e.symm.injective (hinj (he hx) (he hy) (d.injective hxy))
  have hopen := hgc.isOpen_image_of_injOn_order hW hgi
  have heq : g '' (e '' U) = d '' (f '' U) := by
    rw [image_image, image_image]
    congr 1
    funext x
    simp [g]
  rw [heq] at hopen
  exact d.isOpen_image.1 hopen
