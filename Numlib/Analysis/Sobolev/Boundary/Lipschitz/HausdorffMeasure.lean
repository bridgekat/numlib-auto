/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.HausdorffGraphMeasure
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.Atlas

/-!
# Hausdorff measure of a Lipschitz boundary
-/

open Filter MeasureTheory Set TopologicalSpace EuclideanSpace
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (d + 1))

namespace LipschitzGraphAtlas

/-- A chart measure is the restriction of normalized Hausdorff measure to the actual
boundary inside the chart ball. -/
theorem localMeasure_eq_restrict_euclideanHausdorffMeasure {Ω : Set V}
    (a : LipschitzGraphAtlas d Ω) (i : Fin a.n) :
    a.localMeasure i = μHE[d].restrict (frontier Ω ∩ Metric.ball (a.x i) (a.r i)) := by
  rw [localMeasure, graphMeasure_eq_restrict_euclideanHausdorffMeasure (a.lip i) _
    (measurableSet_graphDomain (a.lip i).continuous _ _),
    IsBoundaryGraphAt.graphParam_image_graphDomain (a.lip i).continuous (a.graph i)]

/-- The surface measure constructed by a Lipschitz graph atlas is normalized Hausdorff
measure restricted to the boundary. In particular it is independent of the chosen atlas. -/
theorem measure_eq_restrict_euclideanHausdorffMeasure {Ω : Set V}
    (a : LipschitzGraphAtlas d Ω) :
    a.measure = μHE[d].restrict (frontier Ω) := by
  let μ : Measure V := μHE[d].restrict (frontier Ω)
  let ρ (i : Fin a.n) (x : V) := ENNReal.ofReal (a.θ i x)
  have hm (i : Fin a.n) : Measurable (ρ i) :=
    ENNReal.measurable_ofReal.comp (a.θ_smooth i).continuous.measurable
  have hLocal (i : Fin a.n) :
      (a.localMeasure i).withDensity (ρ i) = μ.withDensity (ρ i) := by
    have hBall : MeasurableSet (Metric.ball (a.x i) (a.r i)) := Metric.isOpen_ball.measurableSet
    rw [a.localMeasure_eq_restrict_euclideanHausdorffMeasure i, inter_comm,
      ← Measure.restrict_restrict hBall, ← restrict_withDensity hBall]
    apply Measure.restrict_eq_self_of_ae_mem
    apply ae_iff.2
    change (μ.withDensity (ρ i)) (Metric.ball (a.x i) (a.r i))ᶜ = 0
    rw [withDensity_apply _ hBall.compl]
    exact setLIntegral_eq_zero hBall.compl fun x hx ↦ by
      have hθ := image_eq_zero_of_notMem_tsupport (f := a.θ i)
        (fun h ↦ hx (a.θ_support i h))
      simp [ρ, hθ]
  have hSum : (∑ i, μ.withDensity (ρ i)) = μ.withDensity (fun x ↦ ∑ i, ρ i x) := by
    ext A hA
    rw [Measure.finsetSum_apply, withDensity_apply _ hA,
      lintegral_finsetSum _ (fun i _ ↦ hm i)]
    exact Finset.sum_congr rfl fun i _ ↦ withDensity_apply _ hA
  have hOne : (fun x ↦ ∑ i, ρ i x) =ᵐ[μ] 1 := by
    filter_upwards [ae_restrict_mem (μ := (μHE[d] : Measure V))
      isClosed_frontier.measurableSet] with x hx
    have hη : a.η x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ disjoint_left.1 a.η_interior h hx
    have hθ : ∑ i, a.θ i x = 1 := by simpa only [hη, zero_add] using a.part x
    dsimp only [ρ, Pi.one_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ a.θ_nonneg i x), hθ, ENNReal.ofReal_one]
  rw [measure]
  change (∑ i, (a.localMeasure i).withDensity (ρ i)) = μ
  simp_rw [hLocal]
  rw [hSum, withDensity_congr_ae hOne, withDensity_one]

end LipschitzGraphAtlas

/-- The physical boundary data of a bounded Lipschitz domain carry normalized Hausdorff
measure on the boundary. -/
theorem IsLipschitzDomain.boundaryData_σ_eq_restrict_euclideanHausdorffMeasure
    {Ω : Opens V} (hΩ : IsLipschitzDomain (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) :
    (hΩ.boundaryData hb).σ = μHE[d].restrict (frontier (Ω : Set V)) :=
  (hΩ.lipschitzGraphAtlas hb).measure_eq_restrict_euclideanHausdorffMeasure

/-- In the plane, the physical boundary data carry ordinary Hausdorff arclength on the
boundary. -/
theorem IsLipschitzDomain.boundaryData_σ_eq_restrict_hausdorffArclength
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsLipschitzDomain (d := 1) (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    (hΩ.boundaryData hb).σ = μH[1].restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [hΩ.boundaryData_σ_eq_restrict_euclideanHausdorffMeasure hb,
    Measure.euclideanHausdorffMeasure_one]
