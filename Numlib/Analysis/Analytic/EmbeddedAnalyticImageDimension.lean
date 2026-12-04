/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Numlib.Analysis.Analytic.EmbeddedAnalyticDimension

/-!
# Hausdorff dimension bounds from analytic charts
-/

open Filter MeasureTheory Set Topology

namespace RealAnalyticGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A set with analytic section charts of dimension `n` has Hausdorff dimension at most `n`. -/
theorem dimH_le_of_analytic_charts_dimension {S : Set E} {n : ℕ}
    (hS : ∀ x ∈ S, HasEmbeddedAnalyticChartAtWithDimension S x n) : dimH S ≤ n := by
  classical
  have hloc (x : S) : ∃ U : Set E, IsOpen U ∧ (x : E) ∈ U ∧ dimH (S ∩ U) ≤ n := by
    obtain ⟨π, g, hg, _, hchart⟩ := hS x x.property
    obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hg.eventually_analyticAt
    have hv : ∀ᶠ y in 𝓝 (x : E), π y ∈ V :=
      π.continuous.continuousAt.eventually_mem (hVo.mem_nhds hxV)
    obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.mp (hchart.and hv)
    have hsub : S ∩ U ⊆ g '' V := fun y hy =>
      ⟨π y, (hU hy.2).2, (hU hy.2).1.mp hy.1⟩
    have hgd : DifferentiableOn ℝ g V :=
      fun y hy => (hV hy).differentiableAt.differentiableWithinAt
    refine ⟨U, hUo, hxU, (dimH_mono hsub).trans (hgd.dimH_image_le.trans ?_)⟩
    calc
      dimH V ≤ dimH (univ : Set (EuclideanSpace ℝ (Fin n))) := dimH_mono (subset_univ _)
      _ = n := by simp [Real.dimH_univ_eq_finrank]
  choose U hU hxU hdim using hloc
  have hcover : S ⊆ ⋃ x : S, U x :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨I, hI, hIU⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U hU hcover
  let : Countable I := hI.to_subtype
  have hsub : S ⊆ ⋃ x : I, S ∩ U x.val := by
    intro x hx
    obtain ⟨i, hi, hxU⟩ := mem_iUnion₂.mp (hIU hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx, hxU⟩
  exact (dimH_mono hsub).trans (by rw [dimH_iUnion]; exact iSup_le fun i => hdim i.val)

/-- A linear image of an embedded analytic set with smaller chart dimension
than the target has dense complement. -/
theorem dense_compl_image_of_analytic_charts_dimension_lt [FiniteDimensional ℝ F]
    {S : Set E} {n : ℕ} (hS : ∀ x ∈ S, HasEmbeddedAnalyticChartAtWithDimension S x n)
    (L : E →L[ℝ] F) (hn : n < Module.finrank ℝ F) : Dense (L '' S)ᶜ :=
  dense_compl_of_dimH_lt_finrank ((L.lipschitzWith.dimH_image_le S).trans_lt
    ((dimH_le_of_analytic_charts_dimension hS).trans_lt (Nat.cast_lt.mpr hn)))

end RealAnalyticGeometry
