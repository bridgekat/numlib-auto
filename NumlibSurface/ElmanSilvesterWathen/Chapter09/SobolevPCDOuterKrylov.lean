/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterNumericalRange
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterPressureNormalization
import NumlibSurface.ElmanSilvesterWathen.Chapter09.SobolevPCDSkewSpectrum

/-! # Weighted outer GMRES for an enclosed skew Sobolev wind -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter03 Chapter08 Chapter10 Matrix MeasureTheory TopologicalSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)}
local notation "μ" => volume.restrict (Ω : Set (FlowSpace d))
local macro "energy" ppSpace A:term:max ppSpace x:term:max : term => `($x ⬝ᵥ ($A *ᵥ $x))
local macro "energyNorm" ppSpace A:term:max ppSpace x:term:max : term => `(√(energy $A $x))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Submodule ℝ (StokesVelocity Ω)}

set_option maxSynthPendingDepth 8 in
set_option maxRecDepth 1000 in
set_option maxHeartbeats 3200000 in
-- The zero-viscosity skew block is the exact difference from the viscous form.
/-- The viscous stiffness coordinates bound the relative momentum defect by
the product of the velocity Poincaré constant and the essential wind size,
divided by the viscosity. -/
theorem sobolevPCDSkewMomentum_normalized_sub_one_norm_le
    (E : NavierStokesL4Embedding Ω) (z : StokesVelocity Ω) (φ : Module.Basis ι ℝ X)
    {ν C M : ℝ} (hν : 0 < ν) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hW : ∀ᵐ x ∂μ, navierStokesVelocityMagnitude Ω z x ≤ M)
    (hV : ∀ u : X, ‖velocityToL2 Ω u‖ ≤ C * √(stokesVelocityForm Ω u u))
    (hA : (mixedStokesStiffness Ω φ).PosDef) :
    let F₀ : Matrix ι ι ℝ := ν • mixedStokesStiffness Ω φ
    let U₀ : Matrix ι ι ℝ := (CFC.sqrt F₀)⁻¹
    ‖U₀ * sobolevPCDSkewMomentum E z ν φ * U₀ - (1 : Matrix ι ι ℝ)‖ ≤ C * M / ν := by
  intro F₀ U₀
  let A := mixedStokesStiffness Ω φ
  let N := sobolevPCDSkewMomentum E z 0 φ
  have hF₀ : F₀.PosDef := hA.smul hν
  have hU₀ : U₀ * F₀ * U₀ = 1 := (pcdOuterInverseSqrt_spec hF₀).2.2.1
  have hsplit : sobolevPCDSkewMomentum E z ν φ = F₀ + N := by
    ext i j
    change ν * stokesVelocityForm Ω (φ j : StokesVelocity Ω) (φ i : StokesVelocity Ω) +
      navierStokesSkewConvection Ω E z (φ j : StokesVelocity Ω) (φ i : StokesVelocity Ω) =
      ν * stokesVelocityForm Ω (φ j : StokesVelocity Ω) (φ i : StokesVelocity Ω) +
        (0 * stokesVelocityForm Ω (φ j : StokesVelocity Ω) (φ i : StokesVelocity Ω) +
          navierStokesSkewConvection Ω E z (φ j : StokesVelocity Ω) (φ i : StokesVelocity Ω))
    rw [zero_mul, zero_add]
  rw [hsplit, Matrix.mul_add, Matrix.add_mul, hU₀, add_sub_cancel_left]
  apply pcdOuterNormalizedForm_norm_le hF₀ N (by positivity : 0 ≤ C * M / ν)
  intro x y
  have hn (w : ι → ℝ) : 0 ≤ energy A w := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg w
  have hv := sobolevPCDSkewMomentum_continuity E z φ (ν := 0) le_rfl hM hW hV hA x y
  change (y ⬝ᵥ (N *ᵥ x)) ^ 2 ≤ (0 + C * M) ^ 2 * energy A x * energy A y at hv
  rw [zero_add] at hv
  have hb : |y ⬝ᵥ (N *ᵥ x)| ≤ C * M * energyNorm A x * energyNorm A y := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (hn x), Real.sq_sqrt (hn y)]
    exact hv
  calc
    _ ≤ C * M * energyNorm A x * energyNorm A y := hb
    _ = C * M / ν * energyNorm F₀ x * energyNorm F₀ y := by
      change _ = C * M / ν * energyNorm (ν • A) x * energyNorm (ν • A) y
      rw [pcdOuterEnergyNorm_smul A x hν.le, pcdOuterEnergyNorm_smul A y hν.le]
      calc
        _ = (C * M / ν * (√ν * √ν)) * energyNorm A x * energyNorm A y := by
          rw [Real.mul_self_sqrt hν.le, div_mul_cancel₀ _ hν.ne']
        _ = _ := by ring

open Chapter01 SobolevMultiIndex

variable {BD : BoundaryData Ω}
local notation "H" => SobolevEuclidean d 1 2 Ω

set_option maxSynthPendingDepth 8 in
set_option maxRecDepth 1000 in
set_option maxHeartbeats 5100000 in
-- The exact mixed finite-element pressure and velocity estimates feed the common GMRES theorem.
/-- An enclosed skew Sobolev wind gives the weighted outer PCD GMRES and
numerical range certificate in the small relative wind regime. The two
defects use both physical Poincaré constants and the weak divergence bound. -/
theorem sobolevPCD_smallWind_outerInputs
    (T : BD.TraceFamily) (E : NavierStokesL4Embedding Ω)
    (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (z : StokesVelocity Ω) (hz : stokesBoundaryTrace Ω T Set.univ z = 0) (j : Fin d)
    {ν Cₚ Cᵥ M D a : ℝ} (hν : 0 < ν) (hCₚ : 0 ≤ Cₚ) (hCᵥ : 0 ≤ Cᵥ)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hW : ∀ᵐ x ∂μ, navierStokesVelocityMagnitude Ω z x ≤ M)
    (hv : ∀ᵐ x ∂μ, |stokesDivergence Ω z x| ≤ D)
    (φ : Module.Basis ι ℝ X)
    (hV : ∀ u : X, ‖velocityToL2 Ω u‖ ≤ Cᵥ * √(stokesVelocityForm Ω u u))
    (hA : (mixedStokesStiffness Ω φ).PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Submodule ℝ H}
    (ψ : Module.Basis κ ℝ P)
    (hP : ∀ p : P, ‖poissonVolumeValue (p : H)‖ ≤ Cₚ * gradNorm (p : H))
    (B : Matrix κ ι ℝ)
    (hS : ∀ p, a * energy (pcdPressureMass Ω ψ) p ≤
      energy (stokesPressureSchur (mixedStokesStiffness Ω φ) B) p ∧
        energy (stokesPressureSchur (mixedStokesStiffness Ω φ) B) p ≤
          2 * energy (pcdPressureMass Ω ψ) p) :
    let Q := pcdPressureMass Ω ψ
    let basis := fun i => (ψ i : H)
    let Ap := pressureLaplacianMatrix Ω basis
    let Fp := (sobolevPressureSkewDiffusion E z j ν).gramMatrix basis
    let K := M + Cₚ * D / 2
    let δ := (Cᵥ * M + Cₚ * K) / ν
    δ ≤ (1 - √(1 - a / 2)) / 8 →
      PCDOseenOuterInputs (ν • mixedStokesStiffness Ω φ) (sobolevPCDSkewMomentum E z ν φ)
        B (ν⁻¹ • Q) (pressureConvectionDiffusionPreconditioner Q Fp Ap) a δ := by
  intro Q basis Ap Fp K δ hδ
  have hQ : Q.PosDef := pcdPressureMass_posDef ψ
  obtain ⟨hAp, hFp, _⟩ :=
    sobolevPCD_pressure_transport_massBounds T E hd z hz j hν hCₚ hM hD hW hv ψ hP
  have hp := (hQ.isUnit.mul (isUnit_nonsing_inv_iff.mpr hFp)).mul hAp.isUnit
  have hT := sobolevPCD_pressure_transport_sub_viscosity_massBound T E hd z hz j
    (ν := ν) hCₚ hM hD hW hv ψ hP
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hm := sobolevPCDSkewMomentum_normalized_sub_one_norm_le E z φ hν hCᵥ hM hW hV hA
  have hr := pcdOuterNormalizedPressure_inv_sub_one_norm_le hQ hAp.isUnit hFp hν
    (mul_nonneg hCₚ hK) hT
  refine ⟨hA.smul hν, hQ.smul (inv_pos.mpr hν), hp, ha, ha₁, hδ,
    pcdOuter_viscousRayleighBounds hA B hν hS, hm.trans ?_, hr.trans ?_⟩
  · exact div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hCₚ hK)) hν.le
  · exact div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg hCᵥ hM)) hν.le

end

end ElmanSilvesterWathen.Chapter09
