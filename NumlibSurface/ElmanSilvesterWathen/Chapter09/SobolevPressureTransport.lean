/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PerturbationConvectionBound
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevConvectionFlux
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FractionalStepWeakNeumann
import Numlib.LinearAlgebra.Matrix.HermitianPart

/-! # Pressure transport by an enclosed Sobolev wind -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter03 Chapter08 Chapter10 ContinuousLinearMap Filter Matrix MeasureTheory Module Set
  SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {BD : BoundaryData Ω}
local notation "V" => FlowSpace d
local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "U" => StokesVelocity Ω
local notation "μ" => volume.restrict (Ω : Set V)
local notation "𝔟" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin d) ℝ)
local notation "val" => fnL ℝ 𝔟 1 2 Ω volume

private def pressureInComponent (a : Fin d) : H →L[ℝ] U :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => if i = a then ContinuousLinearMap.id ℝ H else 0)

private theorem pressureInComponent_apply (a i : Fin d) (q : H) :
    pressureInComponent a q i = if i = a then q else 0 := by
  change (if i = a then ContinuousLinearMap.id ℝ H else 0) q = _
  split <;> rfl

private theorem pressureInComponent_mass (a : Fin d) (q : H) :
    ‖velocityToL2 Ω (pressureInComponent a q)‖ = ‖val q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single a]
  · change ‖val (pressureInComponent a q a)‖ ^ 2 = _
    rw [pressureInComponent_apply, ite_eq_left rfl]
  · intro i _ hi
    change ‖val (pressureInComponent a q i)‖ ^ 2 = 0
    rw [pressureInComponent_apply, ite_eq_right hi, map_zero, norm_zero, zero_pow (by decide)]
  · simp

private theorem pressureInComponent_energy (a : Fin d) (q : H) :
    Real.sqrt (stokesVelocityForm Ω (pressureInComponent a q) (pressureInComponent a q)) =
      gradNorm q := by
  rw [stokesVelocityForm_apply, Finset.sum_eq_single a]
  · rw [pressureInComponent_apply, ite_eq_left rfl,
      Elliptic.dirichletForm_self_eq_gradNorm_sq, Real.sqrt_sq (gradNorm_nonneg _)]
  · intro i _ hi
    rw [pressureInComponent_apply, ite_eq_right hi, map_zero]
  · simp

/-- The advective pressure form for an $H^1$ wind, using the physical
$H^1	o L^4$ embedding for the scalar transported and test functions. -/
def sobolevPressureTransport (E : NavierStokesL4Embedding Ω) (z : U) (a : Fin d) :
    H →L[ℝ] H →L[ℝ] ℝ :=
  (navierStokesConvection Ω E z).bilinearComp (pressureInComponent a) (pressureInComponent a)

set_option maxHeartbeats 2100000 in
-- Only the chosen transported and test component contributes to the integrals.
/-- Each scalar pressure transport term is the actual weak directional
derivative paired against the wind and the test pressure. -/
theorem sobolevPressureTransport_apply (E : NavierStokesL4Embedding Ω) (z : U)
    (a : Fin d) (q r : H) :
    sobolevPressureTransport E z a q r =
      ∑ j : Fin d, ∫ x, fn (z j) x *
        weakDeriv q (MultiIndexLE.single j) x * fn r x ∂μ := by
  change navierStokesConvection Ω E z (pressureInComponent a q) (pressureInComponent a r) = _
  rw [navierStokesConvection_apply, Finset.sum_eq_single a]
  · simp [pressureInComponent_apply]
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    rw [show pressureInComponent a r i = 0 from
      (pressureInComponent_apply a i r).trans (ite_eq_right hi)]
    apply integral_eq_zero_of_ae
    filter_upwards [(SobolevMultiIndex.fn_zero : fn (0 : H) =ᵐ[μ] (0 : V → ℝ))]
      with x hx
    simp only [hx, Pi.zero_apply, mul_zero]
  · simp

private theorem pressureInComponent_divergencePairing (E : NavierStokesL4Embedding Ω)
    (z : U) (a : Fin d) (q r : H) :
    navierStokesDivergencePairing E z (pressureInComponent a q) (pressureInComponent a r) =
      ∫ x, fn q x * fn r x * stokesDivergence Ω z x ∂μ := by
  rw [navierStokesDivergencePairing_apply, Finset.sum_eq_single a]
  · simp [pressureInComponent_apply]
  · intro i _ hi
    rw [show pressureInComponent a q i = 0 from
      (pressureInComponent_apply a i q).trans (ite_eq_right hi)]
    apply integral_eq_zero_of_ae
    filter_upwards [(SobolevMultiIndex.fn_zero : fn (0 : H) =ᵐ[μ] (0 : V → ℝ))]
      with x hx
    simp only [hx, Pi.zero_apply, zero_mul]
  · simp

set_option maxHeartbeats 2400000 in
-- The wind trace is the first factor in each boundary term.
/-- A no-slip wind gives the scalar transport Green identity for arbitrary
$H^1$ pressures, including pressures with a nonzero boundary trace. -/
theorem sobolevPressureTransport_green (T : BD.TraceFamily)
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (z : U) (hz : stokesBoundaryTrace Ω T univ z = 0)
    (a : Fin d) (q r : H) :
    sobolevPressureTransport E z a q r + sobolevPressureTransport E z a r q +
      (∫ x, fn q x * fn r x * stokesDivergence Ω z x ∂μ) = 0 := by
  let u := pressureInComponent a q
  let v := pressureInComponent a r
  have h := navierStokesConvection_green_sobolev T E hd z u v
  have ht := (stokesFullTrace_eq_zero_iff Ω T z).mp hz
  have hflux : navierStokesConvectionBoundaryFlux T z u v = 0 := by
    unfold navierStokesConvectionBoundaryFlux
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [ht j]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 BD.σ] with x hx
    simp only [hx, Pi.zero_apply, zero_mul]
  have hdiv := pressureInComponent_divergencePairing E z a q r
  rw [hflux, hdiv] at h
  exact h

/-- The skew form transports pressure with a Sobolev wind while keeping the
same scalar trial and test spaces. -/
def sobolevPressureSkewTransport (E : NavierStokesL4Embedding Ω) (z : U) (a : Fin d) :
    SesqForm ℝ H :=
  (navierStokesSkewConvection Ω E z).bilinearComp (pressureInComponent a) (pressureInComponent a)

/-- The scalar skew form antisymmetrizes the physical advective pressure pairing. -/
theorem sobolevPressureSkewTransport_apply (E : NavierStokesL4Embedding Ω) (z : U)
    (a : Fin d) (q r : H) :
    sobolevPressureSkewTransport E z a q r =
      (sobolevPressureTransport E z a q r - sobolevPressureTransport E z a r q) / 2 :=
  navierStokesSkewConvection_apply Ω E z (pressureInComponent a q) (pressureInComponent a r)

set_option maxHeartbeats 1500000 in
-- The volume divergence term is zero as an actual L² class.
/-- For an exactly divergence-free no-slip Sobolev wind, the scalar
advective form is skew on the full pressure space. -/
theorem sobolevPressureTransport_eq_skew_of_divergence_zero (T : BD.TraceFamily)
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (z : U) (hz : stokesBoundaryTrace Ω T univ z = 0) (hdiv : stokesDivergence Ω z = 0)
    (a : Fin d) (q r : H) :
    sobolevPressureTransport E z a q r = sobolevPressureSkewTransport E z a q r := by
  have h := sobolevPressureTransport_green T E hd z hz a q r
  rw [hdiv] at h
  have hzero : (∫ x, fn q x * fn r x * (↑↑(0 : StokesPressure Ω) : V → ℝ) x ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    simp only [hx, Pi.zero_apply, mul_zero]
  rw [hzero, add_zero] at h
  rw [sobolevPressureSkewTransport_apply]
  linarith only [h]

set_option maxHeartbeats 2200000 in
-- For a constant and a tested pressure, the volume product is just the tested divergence.
/-- Pressure-tested incompressibility suffices for the constant mode to
decouple in the scalar skew transport. -/
theorem sobolevPressureSkewTransport_constant_of_pressureTest (T : BD.TraceFamily)
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (z : U) (hz : stokesBoundaryTrace Ω T univ z = 0)
    (a : Fin d) (c q : H) (hc : fn c =ᵐ[μ] (fun _ => 1))
    (hq : stokesPressureForm Ω (weakDeriv q 0) z = 0) :
    sobolevPressureSkewTransport E z a c q = 0 ∧
      sobolevPressureSkewTransport E z a q c = 0 := by
  have hdc (j : Fin d) : weakDeriv c (MultiIndexLE.single j) = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have h := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω contDiffOn_const hc j
    filter_upwards [h] with x hx
    simpa using hx
  have ha : sobolevPressureTransport E z a c q = 0 := by
    rw [sobolevPressureTransport_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [hdc j]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    simp only [hx, Pi.zero_apply, mul_zero, zero_mul]
  have hp : (∫ x, fn c x * fn q x * stokesDivergence Ω z x ∂μ) = 0 := by
    change ⟪weakDeriv q 0, stokesDivergence Ω z⟫_ℝ = 0 at hq
    rw [L2.inner_eq_integral_mul] at hq
    refine (integral_congr_ae (hc.mono fun x hx => ?_)).trans hq
    rw [hx, one_mul, ← fnL_eq_weakDeriv_zero q, fnL_apply]
  have hb := sobolevPressureTransport_green T E hd z hz a c q
  rw [ha, hp, zero_add, add_zero] at hb
  simp only [sobolevPressureSkewTransport_apply, ha, hb, sub_self, zero_div, and_self]

set_option maxHeartbeats 2600000 in
-- The physical wind and divergence bounds enter with different pressure norms.
/-- With essentially bounded velocity and divergence, the scalar skew
form has a one-sided pressure mass bound. Zero trace of the wind removes
the boundary flux even when the transported pressure has nonzero trace. -/
theorem sobolevPressureSkewTransport_mass_bound (T : BD.TraceFamily)
    (E : NavierStokesL4Embedding Ω) (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    (z : U) (hz : stokesBoundaryTrace Ω T univ z = 0)
    (a : Fin d) (q r : H) {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hW : ∀ᵐ x ∂μ, navierStokesVelocityMagnitude Ω z x ≤ M)
    (hv : ∀ᵐ x ∂μ, |stokesDivergence Ω z x| ≤ D) :
    |sobolevPressureSkewTransport E z a q r| ≤
      (M * gradNorm q + D / 2 * ‖val q‖) * ‖val r‖ := by
  let u := pressureInComponent a q
  let v := pressureInComponent a r
  let C := navierStokesDivergencePairing E z u v
  have hs := sobolevPressureTransport_green T E hd z hz a q r
  change _ + _ + (∫ x, fn q x * fn r x * stokesDivergence Ω z x ∂μ) = 0 at hs
  rw [← pressureInComponent_divergencePairing E z a q r] at hs
  have hs' : sobolevPressureSkewTransport E z a q r =
      sobolevPressureTransport E z a q r + C / 2 := by
    rw [sobolevPressureSkewTransport_apply]
    linarith only [hs]
  have hAdv := navierStokesConvection_le_of_ae_wind_bound Ω E z u v hM hW
  change |sobolevPressureTransport E z a q r| ≤
    M * ‖velocityToL2 Ω v‖ * Real.sqrt (stokesVelocityForm Ω u u) at hAdv
  have hDiv := navierStokesDivergencePairing_le_of_ae_bound Ω E z u v hD hv
  change |C| ≤ D * ‖velocityToL2 Ω u‖ * ‖velocityToL2 Ω v‖ at hDiv
  rw [show u = pressureInComponent a q from rfl, show v = pressureInComponent a r from rfl,
    pressureInComponent_mass, pressureInComponent_mass] at hDiv
  rw [show u = pressureInComponent a q from rfl, show v = pressureInComponent a r from rfl,
    pressureInComponent_mass, pressureInComponent_energy] at hAdv
  rw [hs']
  calc
    _ ≤ |sobolevPressureTransport E z a q r| + |C / 2| := abs_add_le _ _
    _ ≤ M * ‖val r‖ * gradNorm q + (D * ‖val q‖ * ‖val r‖) / 2 := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact add_le_add hAdv (div_le_div_of_nonneg_right hDiv (by norm_num))
    _ = _ := by ring

/-- The scalar diffusion and skew Sobolev transport form on the full
conforming pressure space. -/
def sobolevPressureSkewDiffusion (E : NavierStokesL4Embedding Ω)
    (z : U) (a : Fin d) (ν : ℝ) : SesqForm ℝ H :=
  (ν • Elliptic.dirichletForm Ω : SesqForm ℝ H) + sobolevPressureSkewTransport E z a

/-- The skew transport adds no quadratic energy to the pressure diffusion. -/
theorem sobolevPressureSkewDiffusion_self (E : NavierStokesL4Embedding Ω)
    (z : U) (a : Fin d) (ν : ℝ) (q : H) :
    sobolevPressureSkewDiffusion E z a ν q q = ν * gradNorm q ^ 2 := by
  simp only [sobolevPressureSkewDiffusion, add_apply, smul_apply, smul_eq_mul,
    sobolevPressureSkewTransport_apply, sub_self, zero_div, add_zero,
    Elliptic.dirichletForm_self_eq_gradNorm_sq]

set_option maxHeartbeats 2400000 in
-- Physical Poincaré coercivity holds on every subspace of the connected mean-zero gauge.
/-- On a connected Sobolev extension domain, the physical mean-zero pressure
block with positive diffusion and skew Sobolev transport is invertible on
every finite conforming space in that gauge. -/
theorem sobolevPressureSkewDiffusionMatrix_isUnit [IsFiniteMeasure μ]
    (hΩ : IsConnected (Ω : Set V)) (hExt : IsSobolevExtensionDomain d 2 Ω)
    (E : NavierStokesL4Embedding Ω) (z : U) (a : Fin d) {ν : ℝ} (hν : 0 < ν)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Submodule ℝ (SobolevEuclidean d 1 2 Ω)}
    (hQ : Q ≤ fractionalStepMeanZeroPressure Ω) (ψ : Basis ι ℝ Q) :
    IsUnit (SesqForm.gramMatrix (sobolevPressureSkewDiffusion E z a ν)
      (fun i => (ψ i : H))) := by
  obtain ⟨C, hC, hP⟩ := fractionalStepMeanZeroPressure_poincare Ω hΩ hExt
  apply isUnit_of_posDef_hermitianPart
  apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos _).mpr
  intro x hx
  let q : Q := ψ.equivFun.symm x
  have hq : (q : H) ≠ 0 := by
    intro hq
    apply hx
    apply ψ.equivFun.symm.injective
    rw [map_zero]
    exact Subtype.ext hq
  have hsum : ∑ i, x i • (ψ i : H) = q := by
    have hcoe : ψ.equivFun q = x := ψ.equivFun.apply_symm_apply x
    simpa only [map_sum, map_smul, Submodule.subtype_apply,
      hcoe] using congrArg Q.subtype (ψ.sum_equivFun q)
  have hg : 0 < gradNorm (q : H) := by
    have h0 : weakDeriv (q : H) 0 ≠ 0 := by
      intro h
      apply hq
      apply fnL_injective (p := 2)
      rw [fnL_eq_weakDeriv_zero, h, map_zero]
    have hn := (norm_pos_iff.mpr h0).trans_le (hP q (hQ q.property))
    exact (mul_pos_iff_of_pos_left hC).mp hn
  simp only [star_trivial, RCLike.re_to_real]
  rw [SesqForm.dotProduct_gramMatrix_mulVec_real, hsum, sobolevPressureSkewDiffusion_self]
  exact mul_pos hν (sq_pos_of_pos hg)

end

end ElmanSilvesterWathen.Chapter09
