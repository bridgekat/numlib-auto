/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityRampEnergy

/-!
# The physical weak vertical conductive equilibrium

The affine temperature profile satisfies the mixed weak heat equation with zero
side-wall flux, and its quadratic hydrostatic pressure supplies the weak momentum
balance. The wall data and weak forms follow (11.8), (11.10)–(11.12) and (11.16)
of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter08 Chapter10 EuclideanSpace MeasureTheory
open Set SobolevMultiIndex TopologicalSpace VectorField
open scoped ContDiff ENNReal InnerProductSpace Laplacian

noncomputable section

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity L H
local notation "T" => rectangularCavity_traceFamily hL hH
local notation "B" => rectangularCavityBoundaryData hL hH
local notation "Y" => BoussinesqTemperature G
local notation "P" => StokesPressure G
local notation "φ" => cavityTemperatureLiftLimit hL hH CavityHeating.vertical
local notation "μ" => volume.restrict (G : Set V)

private theorem verticalProfile_fderiv (x : V) :
    fderiv ℝ (conductiveTemperature 1 H) x =
      (-H⁻¹) • (EuclideanSpace.proj 1 : V →L[ℝ] ℝ) := by
  let y : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h := (hasFDerivAt_const (1 / 2 : ℝ) x).sub (y.hasFDerivAt.mul_const H⁻¹)
  change HasFDerivAt (conductiveTemperature 1 H) _ x at h
  simpa [y, neg_smul] using h.fderiv

/-- A differential parallel to the vertical coordinate gives zero Sobolev
normal trace on the two insulated side walls. -/
theorem verticalCavity_normalTrace_zero_of_vertical_fderiv
    (U : SobolevEuclidean 2 2 2 G) {g : V → ℝ}
    (hN : (T).normalTrace U =ᵐ[(B).σ] fun x =>
      (g x • (EuclideanSpace.proj 1 : V →L[ℝ] ℝ)) ((B).ν x)) :
    (T).normalTrace U =ᵐ[(B).σ.restrict (CavityHeating.vertical.insulatedFaces L H)] 0 := by
  have hfaces : MeasurableSet (CavityHeating.vertical.insulatedFaces L H) :=
    (CavityWall.left.measurableSet_face L H).union (CavityWall.right.measurableSet_face L H)
  filter_upwards [ae_mono Measure.restrict_le_self hN, ae_restrict_mem hfaces] with x hnx hx
  change (T).normalTrace U x = 0
  rw [hnx]
  change (g x • (EuclideanSpace.proj 1 : V →L[ℝ] ℝ))
    (rectangularCavityNormal L H x) = 0
  rcases hx with hx | hx
  · rw [rectangularCavityNormal_eq_wall hL hH CavityWall.left hx]
    simp [CavityWall.normal]
  · rw [rectangularCavityNormal_eq_wall hL hH CavityWall.right hx]
    simp [CavityWall.normal]

set_option maxHeartbeats 1800000 in
-- Relate the affine volume derivative and physical normal trace to the same Sobolev lift.
/-- The limiting vertical thermal lift solves the weak insulated-wall heat
balance. Its diffusion term vanishes on every homogeneous thermal test. -/
theorem verticalCavity_conductive_weakHeat
    (s : cavityTemperatureTests hL hH .vertical) :
    Elliptic.dirichletForm G φ s = 0 := by
  let U := cavityTemperatureProfileH2 hL hH .vertical
  have hU : fn U =ᵐ[μ] conductiveTemperature 1 H := cavityTemperatureProfileH2_ae_eq hL hH .vertical
  have hs : ContDiff ℝ 2 (conductiveTemperature 1 H) := by unfold conductiveTemperature; fun_prop
  have hΔ : sobolevLaplacianL G U = 0 := by
    apply Lp.ext
    filter_upwards [poissonLaplacian_ae_eq hs.contDiffOn hU, Lp.coeFn_zero ℝ 2 μ,
      ae_restrict_mem (G).isOpen.measurableSet] with x hx hz hxG
    have he := (cavity_conductive_state L hH 1 1).2.1 0 (mem_univ 0) x hxG
    have hd : Δ (conductiveTemperature 1 H) x = 0 := by
      simpa [transportDeriv] using he
    exact hx.trans (hd.trans hz.symm)
  have hN := poissonNormalTrace_ae_eq T (hs.contDiffOn.of_le (by norm_num)) hU
    (D := fun _ => (-H⁻¹) • EuclideanSpace.proj 1) continuousOn_const
    (fun x _ => (verticalProfile_fderiv x).symm)
  have hzero := verticalCavity_normalTrace_zero_of_vertical_fderiv hL hH U hN
  have h := cavityBoussinesqMixedGreenIdentity hL hH .vertical U hzero s
  rw [hΔ, neg_zero, Elliptic.load_apply_inner, inner_zero_left] at h
  exact h

private theorem conductivePressure_partial (i : Fin 2) (x : V) :
    fderiv ℝ (conductivePressure H) x (EuclideanSpace.single i 1) =
      if i = 1 then conductiveTemperature 1 H x else 0 := by
  let y : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hy := y.hasFDerivAt (x := x)
  have h := (hy.const_mul (1 / 2 : ℝ)).sub ((hy.pow 2).const_mul (1 / (2 * H)))
  change HasFDerivAt (conductivePressure H) _ x at h
  rw [h.fderiv]
  fin_cases i <;> simp [y, conductiveTemperature, div_eq_mul_inv]; ring

/-- The weak hydrostatic pressure derivative cancels vertical buoyancy on
every physical no-slip momentum test. -/
theorem verticalCavity_weakMomentum_of_pressureDeriv
    (θ : Y) (p : Y)
    (hderiv : ∀ i : Fin 2, weakDeriv p (MultiIndexLE.single i) =
      if i = 1 then temperatureToL2 G θ else 0)
    (v : cavityVelocityTests hL hH) :
    -stokesPressureForm G (temperatureToL2 G p) v.val = cavityVerticalBuoyancy θ v.val := by
  have h := cavityBoussinesqMomentumGreen hL hH 0 (fun _ => 0) p v
  simp only [zero_mul, zero_sub, zero_smul, zero_add, hderiv, Fin.sum_univ_two] at h
  have hm : cavityVerticalBuoyancy θ v.val = Elliptic.load G (temperatureToL2 G θ) (v.val 1) := by
    rw [cavityVerticalBuoyancy, boussinesqBuoyancy_apply, Elliptic.load_apply]
    simp [Fin.sum_univ_two, planeVector_zero_coord, planeVector_one_coord]
    rfl
  rw [hm]
  simp only [show (0 : Fin 2) ≠ 1 by decide, ite_false, ite_true] at h
  rw [Elliptic.load_apply_inner, inner_zero_left, zero_add] at h
  exact h

set_option maxHeartbeats 2400000 in
-- Identify the two weak pressure derivatives by their smooth hydrostatic representative.
/-- The hydrostatic pressure balances the entire buoyancy load of the
limiting vertical conductive profile in the physical no-slip momentum tests. -/
theorem verticalCavity_conductive_weakMomentum :
    ∃ p : P, ∀ v : cavityVelocityTests hL hH,
      -stokesPressureForm G p v.val = cavityVerticalBuoyancy φ v.val := by
  have hP : ContDiff ℝ ∞ (conductivePressure H) := by unfold conductivePressure; fun_prop
  obtain ⟨p, hp⟩ := SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 1) (p := 2) (B).isBounded hP
  refine ⟨temperatureToL2 G p, fun v => ?_⟩
  have hφ : fn φ =ᵐ[μ] conductiveTemperature 1 H :=
    cavityTemperatureProfileH2_ae_eq hL hH .vertical
  have hderiv (i : Fin 2) : weakDeriv p (MultiIndexLE.single i) =
      if i = 1 then temperatureToL2 G φ else 0 := by
    apply Lp.ext
    have hp' := SobolevEuclidean.weakDeriv_single_ae_eq_fderiv p (hP.of_le (by simp)) hp i
    split_ifs with hi
    · filter_upwards [hp', hφ] with x hx hpφ
      change _ = fn φ x
      rw [hx, conductivePressure_partial, ite_eq_left hi, hpφ]
    · filter_upwards [hp', Lp.coeFn_zero ℝ 2 μ] with x hx hz
      rw [hx, conductivePressure_partial, ite_eq_right hi, hz]
      rfl
  exact verticalCavity_weakMomentum_of_pressureDeriv hL hH φ p hderiv v

end
end ElmanSilvesterWathen.Chapter11
