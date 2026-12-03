/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue

/-!
# Open injections in one dimension
-/

open Filter Metric Set Topology

/-- A continuous injective map from the real line to itself is open. -/
theorem isOpenMap_of_continuous_injective_real {f : ℝ → ℝ}
    (hf : Continuous f) (hi : Function.Injective f) : IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hx
  let a := x - R / 2
  let b := x + R / 2
  have hax : a < x := by dsimp [a]; linarith
  have hxb : x < b := by dsimp [b]; linarith
  have hab := hax.trans hxb
  have hI : Icc a b ⊆ U := by
    change Icc (x - R / 2) (x + R / 2) ⊆ U
    rw [← Real.closedBall_eq_Icc]
    exact (closedBall_subset_ball (half_lt_self hR)).trans hRU
  have hleft := left_mem_Icc.mpr hab.le
  have hright := right_mem_Icc.mpr hab.le
  have hmid : x ∈ Icc a b := ⟨hax.le, hxb.le⟩
  rcases hf.continuousOn.strictMonoOn_of_injOn_Icc' hab.le hi.injOn with hm | hm
  · refine mem_of_superset (Ioo_mem_nhds (hm hleft hmid hax) (hm hmid hright hxb)) ?_
    exact Ioo_subset_Icc_self.trans <|
      (intermediate_value_Icc hab.le hf.continuousOn).trans (image_mono hI)
  · refine mem_of_superset (Ioo_mem_nhds (hm hmid hright hxb) (hm hleft hmid hax)) ?_
    exact Ioo_subset_Icc_self.trans <|
      (intermediate_value_Icc' hab.le hf.continuousOn).trans (image_mono hI)

/-- A continuous injection of a one-dimensional Euclidean space is an open
embedding. -/
theorem isOpenEmbedding_of_continuous_injective_euclidean_one
    {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hf : Continuous f) (hi : Function.Injective f) : IsOpenEmbedding f := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toHomeomorph
  have hg : IsOpenMap (e ∘ f ∘ e.symm) :=
    isOpenMap_of_continuous_injective_real (e.continuous.comp (hf.comp e.symm.continuous))
      (e.injective.comp (hi.comp e.symm.injective))
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨hf, hi, ?_⟩
  have hc := e.symm.isOpenMap.comp (hg.comp e.isOpenMap)
  convert hc using 1
  ext x
  simp only [Function.comp_apply, e.symm_apply_apply]
