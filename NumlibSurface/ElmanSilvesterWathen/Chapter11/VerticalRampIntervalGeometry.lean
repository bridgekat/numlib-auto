/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter11.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter11.VerticalRampInterval

/-! # Physical geometry and Rayleigh scaling of the vertical ramp interval -/

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff Topology

noncomputable section

local notation "Y" => FlowSpace 1
local notation "D[" H "]" => verticalCavityRampInterval H
local notation "μ[" H "]" => volume.restrict (D[H] : Set Y)

/-- In one dimension the physical open interval is the Euclidean ball
with its midpoint as center and its half-length as radius. -/
theorem verticalCavityRampInterval_eq_ball (H : ℝ) :
    (D[H] : Set Y) = Metric.ball (EuclideanSpace.single 0 (H / 2)) (H / 2) := by
  ext x
  change x 0 ∈ Ioo 0 H ↔ x ∈ Metric.ball (EuclideanSpace.single 0 (H / 2)) (H / 2)
  rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one,
    Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs, abs_lt, mem_Ioo]
  change (0 < x 0 ∧ x 0 < H) ↔
    -(H / 2) < x 0 - H / 2 ∧ x 0 - H / 2 < H / 2
  constructor
  · intro hx
    exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  · intro hx
    exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

/-- The physical interval has the smooth chart hypothesis of the
positive-time regularity theorem for the Dirichlet heat equation. -/
theorem verticalCavityRampInterval_smooth (H : ℝ) (hH : 0 < H) :
    IsContDiffChartDomain ∞ (D[H] : Set Y) := by
  rw [verticalCavityRampInterval_eq_ball H]
  exact isContDiffChartDomain_ball (⊤ : ℕ∞) _ (half_pos hH)

/-- The coordinate inclusion from the real interval preserves its
Lebesgue measure as a physical one-dimensional Euclidean interval. -/
theorem verticalCavityRampInterval_coordinateMeasure (H : ℝ) :
    MeasurePreserving (fun y : ℝ => (WithLp.toLp 2 (fun _ : Fin 1 => y) : Y))
      ((volume : Measure ℝ).restrict (Ioo 0 H)) μ[H] := by
  have hpoint : MeasurePreserving (fun y : ℝ => (WithLp.toLp 2 (fun _ : Fin 1 => y) : Y))
      volume volume := (PiLp.volume_preserving_toLp (Fin 1)).comp
        ((volume_preserving_funUnique (Fin 1) ℝ).symm _)
  have hpre : (fun y : ℝ => (WithLp.toLp 2 (fun _ : Fin 1 => y) : Y)) ⁻¹'
      (D[H] : Set Y) = Ioo 0 H := rfl
  rw [← hpre]
  exact hpoint.restrict_preimage (D[H]).isOpen.measurableSet

/-- Convert the vertical temperature and rate from Euclidean interval
coordinates to scalar Lebesgue coordinates. -/
def verticalCavityRampInterval_L2Coordinate (H : ℝ) :
    Lp ℝ 2 μ[H] →ₗᵢ[ℝ] Lp ℝ 2 ((volume : Measure ℝ).restrict (Ioo 0 H)) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (verticalCavityRampInterval_coordinateMeasure H)

/-- The dimensionless parameters (11.13) put the prescribed rate ten
below the first antisymmetric vertical frequency at sufficiently
small Rayleigh number, for every positive height and Prandtl number. -/
theorem verticalRampFrequency_smallRayleigh (H : ℝ) {Pr : ℝ} (_hPr : 0 < Pr) :
    ∃ δ > 0, ∀ Ra : ℝ, 0 < Ra → Ra < δ →
      √(10 / (equation_11_13 Ra Pr).2) * (H / 2) < Real.pi := by
  let f (r : ℝ) := √(10 * √(Pr * r)) * (H / 2)
  have hf : Continuous f := by
    dsimp only [f]
    fun_prop
  have hz : f 0 < Real.pi := by simpa only [f, mul_zero, Real.sqrt_zero, zero_mul] using Real.pi_pos
  have hn : {r | f r < Real.pi} ∈ 𝓝 (0 : ℝ) :=
    hf.continuousAt.eventually_lt continuousAt_const hz
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨δ, hδ, fun Ra hRa hRaδ => ?_⟩
  have hm : Ra ∈ Metric.ball (0 : ℝ) δ := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hRa] using hRaδ
  have h := hball hm
  change f Ra < Real.pi at h
  simpa only [f, equation_11_13, div_eq_mul_inv, inv_inv] using h

end

end ElmanSilvesterWathen.Chapter11
