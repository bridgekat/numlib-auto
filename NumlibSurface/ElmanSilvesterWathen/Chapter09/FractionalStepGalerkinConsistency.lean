/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FractionalStepEnergyPhysical
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PressureGradient
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PerturbationConvectionBound

/-! # Galerkin convection and consistency loads for the fractional step -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter03 Chapter08 Chapter10 Matrix MeasureTheory Module SobolevMultiIndex TopologicalSpace

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {n : Type*} [Fintype n]
variable {X : Submodule ℝ (StokesVelocity Ω)}
variable (φ : Basis n ℝ X)
local notation "vel[" x "]" => (φ.equivFun.symm x : StokesVelocity Ω)
local notation "a" => stokesVelocityForm Ω
local notation "μ" => volume.restrict (Ω : Set (FlowSpace d))

private theorem velocity_coefficients_sum (x : n → ℝ) :
    vel[x] = ∑ i, x i • (φ i : StokesVelocity Ω) := by
  change X.subtype (φ.equivFun.symm x) = _
  rw [φ.equivFun_symm_apply, map_sum]
  simp

set_option maxHeartbeats 1400000 in
-- Compare the actual test and trial reconstructions with the assembled finite sums.
/-- The Galerkin convection matrix uses the actual weak transported velocity
and the actual reconstructed velocity test. -/
theorem fractionalStepVectorConvection_pairing (E : NavierStokesL4Embedding Ω)
    (w : StokesVelocity Ω) (x y : n → ℝ) :
    y ⬝ᵥ (vectorConvectionMatrix Ω E φ w *ᵥ x) =
      navierStokesConvection Ω E w vel[x] vel[y] := by
  change y ⬝ᵥ (SesqForm.gramMatrix (navierStokesConvection Ω E w)
    (fun i => (φ i : StokesVelocity Ω)) *ᵥ x) = _
  rw [SesqForm.dotProduct_gramMatrix_mulVec_real, ← velocity_coefficients_sum φ x,
    ← velocity_coefficients_sum φ y]

set_option maxHeartbeats 1800000 in
-- Transfer the physical convection bound to the actual Galerkin coefficient load.
/-- On homogeneous velocity test spaces the exact lagged convection matrix
satisfies the dual-stiffness bound in the physical time-error estimate. -/
theorem fractionalStepVectorConvection_difference_le
    (E : NavierStokesL4Embedding Ω) (hX : X ≤ stokesZeroBoundaryVelocity Ω)
    (x s y : n → ℝ) {M J G C : ℝ}
    (hM : 0 ≤ M) (hJ : 0 ≤ J) (hG : 0 ≤ G)
    (hw : ∀ᵐ z ∂μ, navierStokesVelocityMagnitude Ω vel[x] z ≤ M)
    (hdiv : ∀ᵐ z ∂μ, |stokesDivergence Ω vel[x] z| ≤ J)
    (hs : ∀ᵐ z ∂μ, navierStokesVelocityGradientMagnitude Ω vel[s] z ≤ G)
    (hp : ‖velocityToL2 Ω vel[y]‖ ≤ C * √(a vel[y] vel[y])) :
    |y ⬝ᵥ (vectorConvectionMatrix Ω E φ vel[x] *ᵥ x -
      vectorConvectionMatrix Ω E φ vel[s] *ᵥ s)| ≤
      (M + C * (J + G)) * ‖velocityToL2 Ω vel[x - s]‖ * √(a vel[y] vel[y]) := by
  rw [dotProduct_sub, fractionalStepVectorConvection_pairing,
    fractionalStepVectorConvection_pairing]
  have h := navierStokesLaggedConvectionDifference_le Ω E vel[x] vel[s]
    ⟨vel[y], hX (φ.equivFun.symm y).property⟩ hM hJ hG hw hdiv hs hp
  have hs' : vel[x - s] = vel[x] - vel[s] := congrArg X.subtype (map_sub φ.equivFun.symm x s)
  rw [hs']
  exact h

set_option maxHeartbeats 1400000 in
-- Relate the exact Gram matrix to its scalar Dirichlet integrals.
/-- The physical velocity stiffness pairing satisfies Cauchy–Schwarz for
the two velocity gradient seminorms. -/
theorem fractionalStepVelocityStiffness_pairing_le (x y : n → ℝ) :
    |y ⬝ᵥ (mixedStokesStiffness Ω φ *ᵥ x)| ≤ √(a vel[x] vel[x]) * √(a vel[y] vel[y]) := by
  have hp : y ⬝ᵥ (mixedStokesStiffness Ω φ *ᵥ x) = a vel[x] vel[y] := by
    change y ⬝ᵥ (SesqForm.gramMatrix a (fun i => (φ i : StokesVelocity Ω)) *ᵥ x) = _
    rw [SesqForm.dotProduct_gramMatrix_mulVec_real, ← velocity_coefficients_sum φ x,
      ← velocity_coefficients_sum φ y]
  rw [hp, stokesVelocityForm_apply, stokesVelocityForm_apply, stokesVelocityForm_apply]
  simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    Elliptic.abs_dirichletForm_le Ω (vel[x] i) (vel[y] i)).trans ?_)
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

set_option maxHeartbeats 1400000 in
-- The exact physical stiffness pairing is used in the pressure consistency estimate.
/-- A dual-stiffness time residual and a bound on the projected pressure
gradient's stiffness seminorm give the shifted defect bound. -/
theorem fractionalStepShiftedDefect_le (j e y : n → ℝ) {k ν R P : ℝ}
    (hk : 0 ≤ k) (hν : 0 ≤ ν)
    (hj : √(a vel[j] vel[j]) ≤ P)
    (he : |y ⬝ᵥ e| ≤ k * R * √(a vel[y] vel[y])) :
    |y ⬝ᵥ ((k * ν) • (mixedStokesStiffness Ω φ *ᵥ j) - e)| ≤
      k * (ν * P + R) * √(a vel[y] vel[y]) := by
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (mul_nonneg hk hν)]
  have h := (fractionalStepVelocityStiffness_pairing_le φ j y).trans
    (mul_le_mul_of_nonneg_right hj (Real.sqrt_nonneg _))
  exact (add_le_add (mul_le_mul_of_nonneg_left h (mul_nonneg hk hν)) he).trans_eq (by ring)

set_option maxHeartbeats 1900000 in
-- Apply Cauchy–Schwarz to the physical weak derivatives and velocity components.
/-- The physical weak pressure gradient is bounded by its scalar Dirichlet
seminorm in the velocity mass dual norm. -/
theorem fractionalStepPressureGradient_pairing_le (p : SobolevEuclidean d 1 2 Ω)
    (v : StokesVelocity Ω) :
    |pressureGradientForm Ω p v| ≤
      √(Elliptic.dirichletForm Ω p p) * ‖velocityToL2 Ω v‖ := by
  rw [pressureGradientForm_apply, Elliptic.dirichletForm_self_eq]
  let f (i : Fin d) := ‖weakDeriv p (MultiIndexLE.single i)‖
  let g (i : Fin d) := ‖velocityL2Component Ω i v‖
  have hvel : ∑ i, g i ^ 2 = ‖velocityToL2 Ω v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ =>
    show _ ≤ f i * g i from abs_real_inner_le_norm _ _)).trans ?_
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g
  rwa [hvel, Real.sqrt_sq (norm_nonneg _)] at h

set_option maxHeartbeats 2100000 in
-- Identify the divergence-transpose pressure work with the weak gradient.
/-- For a physically conforming pressure and impermeable velocity tests,
the comparison pressure load obeys the mass-dual bound with the physical
pressure gradient seminorm. -/
theorem fractionalStepMassDualPressure_le
    {m : Type*} [Fintype m] {P : Submodule ℝ (StokesPressure Ω)}
    (ψ : Basis m ℝ P) {D : BoundaryData Ω} (T : D.TraceFamily) (p : m → ℝ)
    (pH : SobolevEuclidean d 1 2 Ω)
    (hp : weakDeriv pH 0 = (ψ.equivFun.symm p : StokesPressure Ω))
    (y : n → ℝ) (hN : pressureGradientNormalTrace T Set.univ vel[y] = 0) :
    |y ⬝ᵥ ((stokesMatrixForms Ω φ ψ 0).divergenceᵀ *ᵥ p)| ≤
      √(Elliptic.dirichletForm Ω pH pH) * √(y ⬝ᵥ (unsteadyVelocityMass Ω φ *ᵥ y)) := by
  have hD : pressureGradientNormalTrace T (∅ : Set (FlowSpace d))ᶜ vel[y] = 0 :=
    Eq.mpr (congrArg (fun Γ : Set (FlowSpace d) => pressureGradientNormalTrace T Γ vel[y] = 0)
      (Set.compl_empty : (∅ : Set (FlowSpace d))ᶜ = Set.univ)) hN
  have h := pressureGradientForm_green T MeasurableSet.empty pH vel[y] hD
  change pressureGradientForm Ω pH vel[y] = -stokesPressureForm Ω (weakDeriv pH 0) vel[y] +
    pressureGradientBoundaryForm T ∅ pH vel[y] at h
  rw [hp, pressureGradientBoundaryForm_apply, setIntegral_empty, add_zero] at h
  rw [dotProduct_transpose_mulVec, stokesMatrixForms_divergence_pairing, ← h,
    fractionalStepVelocityMass_eq φ, Real.sqrt_sq (norm_nonneg _)]
  exact fractionalStepPressureGradient_pairing_le pH vel[y]

end

end ElmanSilvesterWathen.Chapter09
