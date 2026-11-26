/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.OutflowAdjointWeight
import NumlibSurface.ElmanSilvesterWathen.Chapter07.OutflowConvectionRegularity

/-! # Primal and adjoint Hessian regularity for a physical coordinate outflow

On the half-square, reflected mixed Poisson regularity supplies the primal
convection–diffusion estimate by a lower-order perturbation. Exponential
conjugation gives the estimate for the transpose on the very same homogeneous
trace space. The transpose has the Robin outlet term in
`rectangularOutflow_adjoint_green`. The constants can depend on the physical
wind speed and the positive diffusivity.
-/

open Filter MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter06 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "D" => rectangularCavity (1 / 2) 1
local notation "μ" => volume.restrict (D : Set V)
private theorem halfSquare_width_pos : (0 : ℝ) < 1 / 2 := by norm_num

local notation "hL" => halfSquare_width_pos
local notation "K" => rectangularOutflowSpace hL zero_lt_one
local notation "T" => rectangularCavity_traceFamily hL zero_lt_one
local notation "B" => rectangularCavityBoundaryData hL zero_lt_one
local notation "Γ" => rectangularOutflowEssential (1 / 2) 1
local notation "H₁" => SobolevEuclidean 2 1 2 D
local notation "H₂" => SobolevEuclidean 2 2 2 D
local notation "V₂" => poissonVolumeValue

private theorem halfSquare_hessian_le_norm (u : H₂) :
    Real.sqrt (poissonHessianSq u) ≤ ‖u‖ := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1
  have h : 0 ≤ poissonHessianSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt h, definition_1_8]
  exact le_add_of_nonneg_left (sq_nonneg _)

set_option maxHeartbeats 1250000 in
-- The backward volume weight cancels the forward Sobolev weight on the rectangle.
/-- For each physical L² load the adjoint has an H² solution on the
half-square. The solution has zero trace on the inlet and horizontal walls
and satisfies the homogeneous physical Robin condition on the right face. -/
theorem outflowHalfSquare_convectionH2_adjoint {ε speed : ℝ}
    (hε : 0 < ε) (hs : 0 ≤ speed) :
    let w := rectangularOutflowWind hL zero_lt_one speed
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : poissonL2 D, ∃ u : H₂, poissonH2ToH1 u ∈ K ∧
      ε • rectangularOutletDerivative hL zero_lt_one u +
        speed • rectangularOutletTrace hL zero_lt_one (poissonH2ToH1 u) = 0 ∧
      (∀ v ∈ K, convectionDiffusionForm D ε w v (poissonH2ToH1 u) = ⟪f, V₂ v⟫_ℝ) ∧
      ‖u‖ ≤ C * ‖f‖ := by
  intro w
  obtain ⟨C, hC, hprimal⟩ := outflowHalfSquare_convectionH2_primal hε hs
  obtain ⟨m, hm, hmexp⟩ := exists_outflowExponentialWeight B (-speed / ε)
  obtain ⟨n, hn, hnexp⟩ := exists_outflowExponentialWeight B (speed / ε)
  have hm₁ := hm.of_le (show 1 ≤ 2 by decide)
  have hn₁ := hn.of_le (show 1 ≤ 2 by decide)
  let M₁ : H₁ →L[ℝ] H₁ := mulConstOffCompactL hm₁
  let M₂ : H₂ →L[ℝ] H₂ := mulConstOffCompactL hm
  let N := outflowL2Multiplier μ hn₁
  have hcompat (u : H₂) : poissonH2ToH1 (M₂ u) = M₁ (poissonH2ToH1 u) :=
    outflowMultiplier_energy hm u
  have htrace (v : H₁) (hv : v ∈ K) : M₁ v ∈ K := by
    change poissonBoundaryTrace T Γ (M₁ v) = 0
    rw [outflowMultiplier_trace T (rectangularCavity_hasSmoothDensity hL zero_lt_one),
      show poissonBoundaryTrace T Γ v = 0 from hv, map_zero]
  have hload (f : poissonL2 D) (v : H₁) : ⟪N f, V₂ (M₁ v)⟫_ℝ = ⟪f, V₂ v⟫_ℝ := by
    rw [poissonL2_inner, poissonL2_inner]
    apply integral_congr_ae
    filter_upwards [outflowL2Multiplier_ae_eq μ hn₁ f, fn_mulConstOffCompactL hm₁ v,
      ae_restrict_mem (D).isOpen.measurableSet] with x hf hv hx
    change N f x * fn (M₁ v) x = f x * fn v x
    rw [hf, hv, hmexp (subset_closure hx), hnexp (subset_closure hx)]
    calc
      _ = (Real.exp ((speed / ε) * x 0) * Real.exp ((-speed / ε) * x 0)) *
          (f x * fn v x) := by ring
      _ = _ := by
        rw [← Real.exp_add, show (speed / ε) * x 0 + (-speed / ε) * x 0 = 0 by ring,
          Real.exp_zero, one_mul]
  refine ⟨‖M₂‖ * C * ‖N‖, by positivity, fun f => ?_⟩
  obtain ⟨u, hu, hnormal, hw, hbound⟩ := hprimal (N f)
  refine ⟨M₂ u, hcompat u ▸ htrace (poissonH2ToH1 u) hu,
    rectangularOutflow_weighted_outlet hL zero_lt_one hε hm hmexp u hnormal, ?_, ?_⟩
  · intro v hv
    rw [hcompat, rectangularOutflow_weighted_symmetry hL zero_lt_one hε hm₁ hmexp,
      hw _ (htrace v hv), hload]
  · calc
      ‖M₂ u‖ ≤ ‖M₂‖ * ‖u‖ := M₂.le_opNorm u
      _ ≤ ‖M₂‖ * (C * ‖N f‖) := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
      _ ≤ ‖M₂‖ * (C * (‖N‖ * ‖f‖)) := by gcongr; exact N.le_opNorm f
      _ = _ := by ring

set_option maxHeartbeats 950000 in
-- Instantiate the two weak forms on the identical physical trace space.
/-- **Section 7.3.4** of [elman2014finite]. A constant horizontal wind
with nonnegative speed and any positive diffusivity on the half-square
has continuous primal and adjoint Hessian regularity for all physical L²
volume loads. The inlet and horizontal walls are essential, and the right
face is the natural outlet of the primal problem. Both weak equations use
the same physical trace space. -/
theorem convectionDiffusionOutflowHessianRegularity {ε speed : ℝ}
    (hε : 0 < ε) (hs : 0 ≤ speed) :
    let w := rectangularOutflowWind hL zero_lt_one speed
    ∃ Cp Ca : ℝ, 0 ≤ Cp ∧ 0 ≤ Ca ∧ GalerkinHessianRegularity
      (ContinuousLinearMap.toLinearMap₁₂ (convectionDiffusionForm D ε w)) K Cp Ca := by
  intro w
  obtain ⟨Cp, hCp, hp⟩ := outflowHalfSquare_convectionH2_primal hε hs
  obtain ⟨Ca, hCa, ha⟩ := outflowHalfSquare_convectionH2_adjoint hε hs
  refine ⟨Cp, Ca, hCp, hCa, ⟨?_, ?_⟩⟩
  · intro f
    obtain ⟨u, hu, _, hw, hbound⟩ := hp f
    exact ⟨u, hu, hw, (halfSquare_hessian_le_norm u).trans hbound⟩
  · intro f
    obtain ⟨u, hu, _, hw, hbound⟩ := ha f
    exact ⟨u, hu, hw, (halfSquare_hessian_le_norm u).trans hbound⟩

end

end ElmanSilvesterWathen.Chapter07
