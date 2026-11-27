/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedRectangularSkewPCD
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterInexact

/-! # Inexact outer residual iteration for fitted rectangular skew PCD -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter08 Chapter10 Matrix MeasureTheory Set SobolevMultiIndex
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)

set_option maxSynthPendingDepth 8 in
set_option maxRecDepth 1000 in
set_option maxHeartbeats 5100000 in
-- Use the same assembled pressure and velocity factors in the residual budget.
/-- Fitted rectangular Taylor–Hood skew PCD admits fixed inexact velocity,
Neumann pressure diffusion and mass solves with an outer weighted GMRES rate
under the explicit tolerance budget. The residual is that of the original
physical saddle system. -/
theorem fittedRectanglePCD_skew_inexact_outerGMRES
    (R : PoissonRectangle) [IsFiniteMeasure μ[R.cell]]
    (E : NavierStokesL4Embedding R.cell) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ Cₚ > 0, ∃ Cᵥ > 0,
      ∀ {I : Type*} [Fintype I] [Nontrivial I] (mesh : PoissonRectangleQ1Mesh R.cell I)
        (_refinement : PoissonRectangleSideRefinement mesh)
        (_hshape : ∀ i, (mesh.cells i).aspect ≤ ρ)
        {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
        (φ : Module.Basis v ℝ (stokesRectangleQ2VelocitySpace mesh))
        (ψ : Module.Basis p ℝ (fittedPCDMeanZeroSobolevPressure mesh))
        (z : stokesRectangleQ2VelocitySpace mesh) {ν M D : ℝ}
        (_hν : 0 < ν) (_hM : 0 ≤ M) (_hD : 0 ≤ D)
        (_hW : ∀ᵐ x ∂μ[R.cell], navierStokesVelocityMagnitude R.cell z x ≤ M)
        (_hv : ∀ᵐ x ∂μ[R.cell], |stokesDivergence R.cell z x| ≤ D),
        let δ := (Cᵥ * M + Cₚ * (M + Cₚ * D / 2)) / ν
        δ ≤ (1 - √(1 - a / 2)) / 8 →
          let ψv := ψ.map (fittedPCDMeanZeroPressureVolumeEquiv mesh)
          let K := stokesMatrixForms R.cell φ ψv 0
          let F := sobolevPCDSkewMomentum E z ν φ
          let ψ₀ := fun i => (ψ i : H[R.cell])
          let Ap := pressureLaplacianMatrix R.cell ψ₀
          let Fp := (sobolevPressureSkewDiffusion E z 0 ν).gramMatrix ψ₀
          let F₀ := ν • K.velocity
          let P₀ := ν⁻¹ • K.pressureMass
          let S := CFC.sqrt P₀
          ∀ (X : Matrix v v ℝ) (Ahat Qhat : Matrix p p ℝ) {ev ea em : ℝ},
            ‖CFC.sqrt F₀ * (X - F⁻¹) * CFC.sqrt F₀‖ ≤ ev →
            ‖S * Ahat * Ap * S⁻¹ - 1‖ ≤ ea →
            ‖S⁻¹ * K.pressureMass * Qhat * S - 1‖ ≤ em →
            (16 + 192 / a) * ev + 16 * (ea + em + ea * em) ≤ a / 8 →
            PCDInexactOuterGMRESBound (navierStokesSystemMatrix F K.divergence 0)
              (pcdOuterNumericalRangeScaling F₀ P₀ a)
              (pcdInexactTriangularApply K.divergence X (Ahat * Fp * Qhat))
              (√(1 - a ^ 2 / 4096)) := by
  obtain ⟨a, ha, Cₚ, hCₚ, Cᵥ, hCᵥ, hmesh⟩ :=
    fittedRectanglePCD_skew_smallWind_outerInputs R E hρ
  refine ⟨a, ha, Cₚ, hCₚ, Cᵥ, hCᵥ, ?_⟩
  intro I _ _ mesh ref hshape v p _ _ _ _ φ ψ z ν M D hν hM hD hW hv δ hδ
    ψv K F ψ₀ Ap Fp F₀ P₀ S X Ahat Qhat ev ea em hvel hdiff hmass htol
  exact (hmesh mesh ref hshape φ ψ z hν hM hD hW hv hδ).inexactPressureFactors
    X Ahat Qhat hvel hdiff hmass htol

end

end ElmanSilvesterWathen.Chapter09
