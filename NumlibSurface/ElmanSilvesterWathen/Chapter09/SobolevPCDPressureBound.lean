/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.EnclosedPCDPressureBound
import NumlibSurface.ElmanSilvesterWathen.Chapter09.SobolevPressureTransport

/-! # Mass bounds for the PCD pressure factor with Sobolev skew transport -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter08 Chapter10 Matrix MeasureTheory SobolevMultiIndex TopologicalSpace

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {BD : BoundaryData Ω}
local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "μ" => volume.restrict (Ω : Set (FlowSpace d))
local macro "energy" ppSpace A:term:max ppSpace x:term:max : term => `($x ⬝ᵥ ($A *ᵥ $x))
local macro "energyNorm" ppSpace A:term:max ppSpace x:term:max : term => `(√(energy $A $x))

set_option maxSynthPendingDepth 6 in
set_option maxRecDepth 850 in
set_option maxHeartbeats 2200000 in
-- The skew form reverses the trial and test roles in the physical mixed estimate.
private theorem sobolevPCD_pressure_transport_mixedBound
    (T : BD.TraceFamily) (E : NavierStokesL4Embedding Ω)
    (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (z : StokesVelocity Ω) (hz : stokesBoundaryTrace Ω T Set.univ z = 0)
    (a : Fin d) (ν : ℝ) {C M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hW : ∀ᵐ x ∂μ, navierStokesVelocityMagnitude Ω z x ≤ M)
    (hv : ∀ᵐ x ∂μ, |stokesDivergence Ω z x| ≤ D)
    {ι : Type*} [Fintype ι] {P : Submodule ℝ H}
    (φ : Module.Basis ι ℝ P) (hP : ∀ p : P, ‖poissonVolumeValue (p : H)‖ ≤ C * gradNorm (p : H)) :
    let ψ := fun i => (φ i : H)
    let Q := pcdPressureMass Ω φ
    let A := pressureLaplacianMatrix Ω ψ
    let F := (sobolevPressureSkewDiffusion E z a ν).gramMatrix ψ
    let K := M + C * D / 2
    ∀ x y, |x ⬝ᵥ ((F - ν • A) *ᵥ y)| ≤ K * energyNorm A x * energyNorm Q y := by
  intro ψ Q A F K x y
  have hN : F - ν • A = (sobolevPressureSkewTransport E z a).gramMatrix ψ := by
    ext i j
    change sobolevPressureSkewDiffusion E z a ν (ψ j) (ψ i) -
      ν * Elliptic.dirichletForm Ω (ψ j) (ψ i) =
      sobolevPressureSkewTransport E z a (ψ j) (ψ i)
    simp only [sobolevPressureSkewDiffusion, add_apply, smul_apply, smul_eq_mul]
    ring
  let q : P := ∑ i, x i • φ i
  let r : P := ∑ i, y i • φ i
  have hq : (q : H) = ∑ i, x i • ψ i := by
    simp only [q, ψ, Submodule.coe_sum, Submodule.coe_smul]
  have hr : (r : H) = ∑ i, y i • ψ i := by
    simp only [r, ψ, Submodule.coe_sum, Submodule.coe_smul]
  have hA : energyNorm A x = gradNorm (q : H) := by
    rw [show A = poissonStiffness φ from rfl, poissonStiffness_quadratic, hq,
      Real.sqrt_sq (gradNorm_nonneg _)]
  have hQ : energyNorm Q y = ‖poissonVolumeValue (r : H)‖ := by
    rw [show Q = poissonMassMatrix φ from pcdPressureMass_eq_poissonMassMatrix Ω φ,
      poissonMassMatrix_quadratic, hr, Real.sqrt_sq (norm_nonneg _)]
  have hskew :
      sobolevPressureSkewTransport E z a r q = -sobolevPressureSkewTransport E z a q r := by
    rw [sobolevPressureSkewTransport_apply, sobolevPressureSkewTransport_apply]
    ring
  rw [hN, SesqForm.dotProduct_gramMatrix_mulVec_real, ← hq, ← hr, hskew, abs_neg, hA, hQ]
  refine (sobolevPressureSkewTransport_mass_bound T E hd z hz a q r hM hD hW hv).trans ?_
  change (M * gradNorm (q : H) + D / 2 * ‖poissonVolumeValue (q : H)‖) *
    ‖poissonVolumeValue (r : H)‖ ≤ K * gradNorm (q : H) * ‖poissonVolumeValue (r : H)‖
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ M * gradNorm (q : H) + D / 2 * (C * gradNorm (q : H)) := by
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hP q) (by positivity))
    _ = _ := by dsimp only [K]; ring

set_option maxSynthPendingDepth 6 in
set_option maxRecDepth 850 in
set_option maxHeartbeats 2200000 in
-- The skew form reverses the trial and test roles in the physical mixed estimate.
/-- The PCD pressure factor formed with Sobolev skew transport has two-sided
physical mass bounds on a conforming pressure gauge. The wind and its weak
divergence enter through the mixed bound $M+C D/2$. -/
theorem sobolevPCD_pressure_transport_massBounds
    (T : BD.TraceFamily) (E : NavierStokesL4Embedding Ω)
    (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (z : StokesVelocity Ω) (hz : stokesBoundaryTrace Ω T Set.univ z = 0)
    (a : Fin d) {ν C M D : ℝ} (hν : 0 < ν) (hC : 0 ≤ C) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hW : ∀ᵐ x ∂μ, navierStokesVelocityMagnitude Ω z x ≤ M)
    (hv : ∀ᵐ x ∂μ, |stokesDivergence Ω z x| ≤ D)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Submodule ℝ H}
    (φ : Module.Basis ι ℝ P) (hP : ∀ p : P, ‖poissonVolumeValue (p : H)‖ ≤ C * gradNorm (p : H)) :
    let ψ := fun i => (φ i : H)
    let Q := pcdPressureMass Ω φ
    let A := pressureLaplacianMatrix Ω ψ
    let F := (sobolevPressureSkewDiffusion E z a ν).gramMatrix ψ
    let K := M + C * D / 2
    A.PosDef ∧ IsUnit F ∧ ∀ x,
      (ν / (1 + C * K / ν)) * energyNorm Q x ≤ energyNorm Q (A⁻¹ *ᵥ (F *ᵥ x)) ∧
        energyNorm Q (A⁻¹ *ᵥ (F *ᵥ x)) ≤ (ν + C * K) * energyNorm Q x := by
  intro ψ Q A F K
  apply pcdPressure_transport_massBounds_of_mixed_bound Ω φ hν hC
    (show 0 ≤ K by dsimp only [K]; positivity) hP F
  · intro x
    change energy F x = ν * energy A x
    rw [show A = poissonStiffness φ from rfl, poissonStiffness_quadratic]
    rw [show F = (sobolevPressureSkewDiffusion E z a ν).gramMatrix ψ from rfl,
      SesqForm.dotProduct_gramMatrix_mulVec_real, sobolevPressureSkewDiffusion_self]
  · exact sobolevPCD_pressure_transport_mixedBound T E hd z hz a ν hM hD hW hv φ hP

set_option maxSynthPendingDepth 6 in
set_option maxRecDepth 850 in
set_option maxHeartbeats 2200000 in
-- Apply the mixed pressure bound to the actual Neumann stiffness inverse.
/-- The gauged Sobolev skew pressure transport is a physical mass-norm
perturbation of the scalar viscous transport. -/
theorem sobolevPCD_pressure_transport_sub_viscosity_massBound
    (T : BD.TraceFamily) (E : NavierStokesL4Embedding Ω)
    (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (z : StokesVelocity Ω) (hz : stokesBoundaryTrace Ω T Set.univ z = 0)
    (a : Fin d) {ν C M D : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hW : ∀ᵐ x ∂μ, navierStokesVelocityMagnitude Ω z x ≤ M)
    (hv : ∀ᵐ x ∂μ, |stokesDivergence Ω z x| ≤ D)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Submodule ℝ H}
    (φ : Module.Basis ι ℝ P) (hP : ∀ p : P, ‖poissonVolumeValue (p : H)‖ ≤ C * gradNorm (p : H)) :
    let ψ := fun i => (φ i : H)
    let Q := pcdPressureMass Ω φ
    let A := pressureLaplacianMatrix Ω ψ
    let F := (sobolevPressureSkewDiffusion E z a ν).gramMatrix ψ
    let K := M + C * D / 2
    ∀ x, energyNorm Q ((A⁻¹ * F - ν • 1) *ᵥ x) ≤ (C * K) * energyNorm Q x := by
  intro ψ Q A F K x
  have hA : A.PosDef := poissonStiffness_posDef_of_poincare φ C hP
  have h : A⁻¹ * F - ν • 1 = A⁻¹ * (F - ν • A) := by
    rw [Matrix.mul_sub, Matrix.mul_smul,
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hA.isUnit)]
  rw [h, ← mulVec_mulVec]
  exact pcdPressure_advection_massBound_of_mixed_bound Ω φ hC
    (show 0 ≤ K by dsimp only [K]; positivity) hP (F - ν • A)
    (sobolevPCD_pressure_transport_mixedBound T E hd z hz a ν hM hD hW hv φ hP) x

end

end ElmanSilvesterWathen.Chapter09
