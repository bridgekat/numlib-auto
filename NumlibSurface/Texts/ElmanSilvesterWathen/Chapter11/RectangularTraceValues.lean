/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.Section01

/-!
# Elman, Silvester and Wathen, Chapter 11: Pointwise values from the physical rectangular trace

This module accompanies Chapter 11 of [elman2014finite]. A continuous function which vanishes
arclength-almost everywhere on a physical rectangle vanishes on its entire boundary.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03

local notation "V" => FlowSpace 2

/-- A continuous function which vanishes arclength-almost everywhere on a
physical rectangle vanishes on its entire boundary. -/
theorem rectangularCavity_eqOn_frontier_of_ae_eq_zero {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {v : V → ℝ} (hv : Continuous v)
    (hz : v =ᵐ[rectangularCavityArclength L H] 0) :
    EqOn v 0 (frontier (rectangularCavity L H : Set V)) := by
  have hwall (w : CavityWall) : EqOn (v ∘ w.param L H) 0 (Icc 0 (w.length L H)) := by
    have he : v =ᵐ[CavityWall.arclength L H w] 0 := by
      have hp : v =ᵐ[(rectangularCavityArclength L H).restrict (w.face L H)] 0 :=
        hz.filter_mono (ae_mono Measure.restrict_le_self)
      rwa [rectangularCavityArclength_restrict_face hL hH] at hp
    have hc := (w.isometry_param L H).continuous
    rw [CavityWall.arclength] at he
    have hm : MeasurableSet {x | v x = (0 : ℝ)} := (isClosed_eq hv continuous_const).measurableSet
    have he' : v ∘ w.param L H =ᵐ[volume.restrict (Ioo 0 (w.length L H))] (0 : ℝ → ℝ) :=
      (ae_map_iff hc.measurable.aemeasurable hm).1 he
    have hp : 0 < w.length L H := by cases w <;> assumption
    have heq := Measure.eqOn_Ioo_of_ae_eq volume he' (hv.comp hc).continuousOn continuousOn_const
    have hcl := heq.of_subset_closure (hv.comp hc).continuousOn continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hp.ne])
    exact hcl
  intro x hx
  rw [frontier, (rectangularCavity L H).isOpen.interior_eq, closure_rectangularCavity hL hH] at hx
  change (x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 H) ∧ ¬ (x 0 ∈ Ioo 0 L ∧ x 1 ∈ Ioo 0 H) at hx
  rcases hx with ⟨⟨hx, hy⟩, hn⟩
  have hcases : x 0 = 0 ∨ x 0 = L ∨ x 1 = 0 ∨ x 1 = H := by
    by_contra! hn'
    exact hn ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hn'.1), lt_of_le_of_ne hx.2 hn'.2.1⟩,
      ⟨lt_of_le_of_ne hy.1 (Ne.symm hn'.2.2.1), lt_of_le_of_ne hy.2 hn'.2.2.2⟩⟩
  have he : planeVector (x 0) (x 1) = x := by
    ext i
    fin_cases i
    · exact planeVector_zero_coord _ _
    · exact planeVector_one_coord _ _
  rcases hcases with h | h | h | h
  · have hvx := hwall .left hy
    change v (planeVector 0 (x 1)) = 0 at hvx
    rwa [show planeVector 0 (x 1) = x from by simpa only [h] using he] at hvx
  · have hvx := hwall .right hy
    change v (planeVector L (x 1)) = 0 at hvx
    rwa [← h, he] at hvx
  · have hvx := hwall .bottom hx
    change v (planeVector (x 0) 0) = 0 at hvx
    rwa [show planeVector (x 0) 0 = x from by simpa only [h] using he] at hvx
  · have hvx := hwall .top hx
    change v (planeVector (x 0) H) = 0 at hvx
    rwa [← h, he] at hvx

end ElmanSilvesterWathen.Chapter11
