/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.HausdorffBoundaryMeasure

/-!
# Full support of the physical Lipschitz surface measure
-/

open EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (d + 1))
local notation "U" => EuclideanSpace ℝ (Fin d)

/-- Every ambient open set that meets a bounded Lipschitz boundary has
positive physical surface measure. A graph chart projects the intersection
onto a nonempty open parameter set, with surface density at least one. -/
theorem IsLipschitzDomain.boundaryData_σ_pos_of_isOpen {Ω : Opens V}
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    {O : Set V} (hO : IsOpen O) (hne : (O ∩ frontier (Ω : Set V)).Nonempty) :
    0 < (hΩ.boundaryData hb).σ O := by
  obtain ⟨x, hxO, hxF⟩ := hne
  obtain ⟨r, hr, T, g, ⟨K, hK⟩, hchart⟩ := hΩ.isBoundaryOfClass x hxF
  let S := graphDomain T g x r
  let W : Set U := S ∩ graphParam T g ⁻¹' O
  have hImage : graphParam T g '' S = frontier (Ω : Set V) ∩ Metric.ball x r :=
    IsBoundaryGraphAt.graphParam_image_graphDomain hK.continuous hchart
  obtain ⟨y, hy, hyx⟩ : x ∈ graphParam T g '' S := by
    rw [hImage]
    exact ⟨hxF, Metric.mem_ball_self hr⟩
  have hWne : W.Nonempty := ⟨y, hy, show graphParam T g y ∈ O from hyx.symm ▸ hxO⟩
  have hW : IsOpen W := (isOpen_graphDomain hK.continuous x r).inter
    (hO.preimage (continuous_graphParam hK.continuous))
  have hLocal :
      graphMeasure T g S =
        (μHE[d] : Measure V).restrict (frontier (Ω : Set V) ∩ Metric.ball x r) := by
    rw [graphMeasure_eq_restrict_euclideanHausdorffMeasure hK _
      (measurableSet_graphDomain hK.continuous _ _), hImage]
  calc
    0 < volume W := hW.measure_pos volume hWne
    _ ≤ ∫⁻ y in W, ENNReal.ofReal (graphDensity g y) := by
      rw [← setLIntegral_one]
      refine setLIntegral_mono' hW.measurableSet fun y _ ↦ ?_
      simpa using ENNReal.ofReal_le_ofReal (one_le_graphDensity (g := g) y)
    _ = graphMeasure T g S O := (graphMeasure_apply hK.continuous S hO.measurableSet).symm
    _ ≤ (hΩ.boundaryData hb).σ O := by
      rw [hLocal, hΩ.boundaryData_σ_eq_restrict_euclideanHausdorffMeasure hb]
      exact Measure.restrict_mono inter_subset_left le_rfl O
