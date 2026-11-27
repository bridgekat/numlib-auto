/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.ContDiffMapIcc
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityRampStability

/-!
# A stratified ramped cavity slice

A height-dependent temperature, its scalar heat rate, and its hydrostatic
primitive give the exact physical weak balance for a motionless vertically
heated cavity. The hot bottom and cold top carry the ramp from (11.8).
The left and right walls are insulated. The spatial weak forms are those
used in (11.16)–(11.18) of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter08 Chapter10 EuclideanSpace Filter MeasureTheory
open Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Laplacian

noncomputable section

local notation "V" => FlowSpace 2

/-- Extrude a scalar height profile across the width of the physical rectangle. -/
def cavityVerticalExtension (f : ℝ → ℝ) (x : V) : ℝ := f (x 1)

private theorem contDiff_cavityVerticalExtension {n : ℕ∞ω} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (cavityVerticalExtension f) :=
  hf.comp (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).contDiff

private theorem hasFDerivAt_cavityVerticalExtension {f : ℝ → ℝ} {f' : ℝ} {x : V}
    (hf : HasDerivAt f f' (x 1)) :
    HasFDerivAt (cavityVerticalExtension f) (f' • (EuclideanSpace.proj 1 : V →L[ℝ] ℝ)) x :=
  hf.comp_hasFDerivAt x (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).hasFDerivAt

private theorem laplacian_cavityVerticalExtension {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x : V) :
    Δ (cavityVerticalExtension f) x = deriv (deriv f) (x 1) := by
  let y : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  have hD : fderiv ℝ (cavityVerticalExtension f) =
      fun x => cavityVerticalExtension (deriv f) x • y :=
    funext fun x => (hasFDerivAt_cavityVerticalExtension
      ((hf.differentiable (by norm_num) (x 1)).hasDerivAt)).fderiv
  have h := (hasFDerivAt_cavityVerticalExtension
    ((hf'.differentiable (by norm_num) (x 1)).hasDerivAt)).smul_const y
  rw [EuclideanSpace.laplacian_eq_sum_fderiv_fderiv_single, hD, h.fderiv]
  simp [Fin.sum_univ_two, y, PiLp.single_apply]

/-- Hydrostatic primitive with its additive constant fixed at height zero. -/
def cavityHydrostaticPrimitive (f : ℝ → ℝ) (y : ℝ) : ℝ := ∫ s in (0 : ℝ)..y, f s

/-- The hydrostatic primitive uses zero pressure at height zero. -/
@[simp]
theorem cavityHydrostaticPrimitive_zero (f : ℝ → ℝ) : cavityHydrostaticPrimitive f 0 = 0 := by
  simp [cavityHydrostaticPrimitive]

/-- The derivative of the hydrostatic primitive is the scalar temperature. -/
theorem hasDerivAt_cavityHydrostaticPrimitive {f : ℝ → ℝ} (hf : Continuous f) (y : ℝ) :
    HasDerivAt (cavityHydrostaticPrimitive f) (f y) y :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem contDiff_cavityHydrostaticPrimitive {f : ℝ → ℝ} (hf : Continuous f) :
    ContDiff ℝ 1 (cavityHydrostaticPrimitive f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y => (hasDerivAt_cavityHydrostaticPrimitive hf y).differentiableAt, ?_⟩
  have heq : deriv (cavityHydrostaticPrimitive f) = f :=
    funext fun y => (hasDerivAt_cavityHydrostaticPrimitive hf y).deriv
  rwa [heq]

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "G" => rectangularCavity L H
local notation "T" => rectangularCavity_traceFamily hL hH
local notation "B" => rectangularCavityBoundaryData hL hH
local notation "U₂" => SobolevEuclidean 2 2 2 G
local notation "Y" => BoussinesqTemperature G
local notation "P" => StokesPressure G
local notation "μ" => volume.restrict (G : Set V)
local notation "lower" => SobolevMultiIndex.toLowerOrderL ℝ
  (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)) 2 G volume
    (by decide : (1 : ℕ) ≤ 2)

include hL hH in
private theorem exists_cavitySobolev_of_contDiff {k : ℕ} {f : V → ℝ}
    (hf : ContDiff ℝ k f) : ∃ u : SobolevEuclidean 2 k 2 G, fn u =ᵐ[μ] f := by
  have hc : IsCompact (closure (G : Set V)) := (B).isBounded.isCompact_closure
  obtain ⟨χ, hχ, hχ₁, hχc, -⟩ :=
    hc.exists_contDiff_eqOn_one_hasCompactSupport isOpen_univ (subset_univ _)
  have hs : ContDiff ℝ k (χ * f) := (hχ.of_le (by simp)).mul hf
  have hrep : ∃ u : SobolevEuclidean 2 k 2 G, fn u =ᵐ[μ] χ * f :=
    hs.exists_sobolevMultiIndex_of_hasCompactSupport' (HasCompactSupport.mul_right hχc)
  obtain ⟨u, hu⟩ := hrep
  refine ⟨u, hu.trans ?_⟩
  filter_upwards [ae_restrict_mem (G).isOpen.measurableSet] with x hx
  change χ x * f x = f x
  rw [hχ₁ (subset_closure hx), Pi.one_apply, one_mul]

/-- The actual $H^2$ representative of a twice continuously differentiable height profile. -/
def cavityVerticalSliceH2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : U₂ :=
  (exists_cavitySobolev_of_contDiff hL hH (contDiff_cavityVerticalExtension hf)).choose

/-- The $H^2$ slice agrees almost everywhere with the extruded pointwise temperature. -/
theorem cavityVerticalSliceH2_ae_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    fn (cavityVerticalSliceH2 hL hH hf) =ᵐ[μ] cavityVerticalExtension f :=
  (exists_cavitySobolev_of_contDiff hL hH (contDiff_cavityVerticalExtension hf)).choose_spec

/-- The extruded temperature as an element of the physical weak trial space. -/
abbrev cavityVerticalTemperature {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Y :=
  lower (cavityVerticalSliceH2 hL hH hf)

/-- The $L^2$ temperature in the weak equations is the same extruded scalar slice. -/
theorem cavityVerticalTemperature_ae_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (temperatureToL2 G (cavityVerticalTemperature hL hH hf) : V → ℝ)
      =ᵐ[μ] cavityVerticalExtension f :=
  cavityVerticalSliceH2_ae_eq hL hH hf

/-- The physical weak Laplacian of the extruded temperature is its scalar second derivative. -/
theorem cavityVerticalSlice_laplacian_ae_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (sobolevLaplacianL G (cavityVerticalSliceH2 hL hH hf) : V → ℝ)
      =ᵐ[μ] cavityVerticalExtension (deriv (deriv f)) := by
  have h := poissonLaplacian_ae_eq (contDiff_cavityVerticalExtension hf).contDiffOn
    (cavityVerticalSliceH2_ae_eq hL hH hf)
  exact h.mono fun x hx => hx.trans (laplacian_cavityVerticalExtension hf x)

/-- The physical heat rate determined by scalar second differentiation and diffusivity. -/
def cavityVerticalSliceRate {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (ε : ℝ) : P :=
  ε • sobolevLaplacianL G (cavityVerticalSliceH2 hL hH hf)

/-- A scalar heat rate satisfying the one-dimensional heat equation has an exact
$L^2$ representative on the whole physical cavity. -/
theorem cavityVerticalSliceRate_ae_eq {f b : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (ε : ℝ)
    (hheat : ∀ y ∈ Ioo 0 H, b y = ε * deriv (deriv f) y) :
    (cavityVerticalSliceRate hL hH hf ε : V → ℝ) =ᵐ[μ] cavityVerticalExtension b := by
  let Δu := sobolevLaplacianL G (cavityVerticalSliceH2 hL hH hf)
  filter_upwards [Lp.coeFn_smul ε Δu, cavityVerticalSlice_laplacian_ae_eq hL hH hf,
    ae_restrict_mem (G).isOpen.measurableSet] with x hsx hΔx hx
  have hy : x 1 ∈ Ioo 0 H := hx.2
  change (ε • Δu) x = b (x 1)
  change Δu x = deriv (deriv f) (x 1) at hΔx
  rw [hsx, Pi.smul_apply, smul_eq_mul, hΔx, hheat (x 1) hy]

/-- The normal trace of the extruded temperature vanishes on the left and right walls. -/
theorem cavityVerticalSlice_normalTrace_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (T).normalTrace (cavityVerticalSliceH2 hL hH hf)
      =ᵐ[(B).σ.restrict (CavityHeating.vertical.insulatedFaces L H)] 0 := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  apply verticalCavity_normalTrace_zero_of_vertical_fderiv hL hH
    (g := cavityVerticalExtension (deriv f))
  exact poissonNormalTrace_ae_eq T
    ((contDiff_cavityVerticalExtension hf).contDiffOn.of_le (by norm_num))
    (cavityVerticalSliceH2_ae_eq hL hH hf)
    ((hf'.comp (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).continuous).smul
      continuous_const).continuousOn
    (fun x _ => (hasFDerivAt_cavityVerticalExtension
      ((hf.differentiable (by norm_num) (x 1)).hasDerivAt)).fderiv.symm)

/-- Scalar endpoint values give the exact prescribed mixed Sobolev trace. -/
theorem cavityVerticalSlice_mem_trial {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ)
    (hhot : f 0 = temperatureWallAmplitude t) (hcold : f H = -temperatureWallAmplitude t) :
    cavityVerticalTemperature hL hH hf ∈
      cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH .vertical t) := by
  let Γ := cavityThermalDirichlet L H .vertical
  let θ : Y := cavityVerticalTemperature hL hH hf
  have htrace : ((T).traceL 2 ENNReal.ofNat_ne_top θ : V → ℝ)
      =ᵐ[(B).σ.restrict Γ] cavityVerticalExtension f :=
    ae_mono Measure.restrict_le_self
      ((T).traceL_ae_eq 2 ENNReal.ofNat_ne_top θ (cavityVerticalExtension f)
        (cavityVerticalSliceH2_ae_eq hL hH hf)
        (contDiff_cavityVerticalExtension hf).continuous.continuousOn)
  apply Lp.ext
  refine (poissonBoundaryTrace_ae_eq T Γ θ).trans (htrace.trans ?_)
  change ∀ᵐ x ∂(B).σ.restrict (CavityWall.bottom.face L H ∪ CavityWall.top.face L H),
    cavityVerticalExtension f x = cavityTemperatureDatum hL hH .vertical t x
  rw [ae_restrict_union_eq]
  obtain ⟨hB, hT⟩ := cavityTemperatureDatum_wall_values hL hH .vertical t
  constructor
  · filter_upwards [hB, ae_restrict_mem (CavityWall.bottom.measurableSet_face L H)]
      with x hd hx
    exact ((congrArg f hx.1).trans hhot).trans hd.symm
  · filter_upwards [hT, ae_restrict_mem (CavityWall.top.measurableSet_face L H)]
      with x hd hx
    exact ((congrArg f hx.1).trans hcold).trans hd.symm

/-- The physical $H^1$ pressure representative of the stratified hydrostatic primitive. -/
def cavityVerticalHydrostaticH1 {f : ℝ → ℝ} (hf : Continuous f) : Y :=
  (exists_cavitySobolev_of_contDiff hL hH
    (contDiff_cavityVerticalExtension (contDiff_cavityHydrostaticPrimitive hf))).choose

/-- The Sobolev pressure has the primitive with reference level zero as its representative. -/
theorem cavityVerticalHydrostatic_ae_eq {f : ℝ → ℝ} (hf : Continuous f) :
    fn (cavityVerticalHydrostaticH1 hL hH hf) =ᵐ[μ]
      cavityVerticalExtension (cavityHydrostaticPrimitive f) :=
  (exists_cavitySobolev_of_contDiff hL hH
    (contDiff_cavityVerticalExtension (contDiff_cavityHydrostaticPrimitive hf))).choose_spec

/-- The physical hydrostatic pressure has zero horizontal derivative and the
actual extruded temperature as vertical derivative. -/
theorem cavityVerticalHydrostatic_weakDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 2) :
    weakDeriv (cavityVerticalHydrostaticH1 hL hH hf.continuous) (MultiIndexLE.single i) =
      if i = 1 then temperatureToL2 G (cavityVerticalTemperature hL hH hf) else 0 := by
  let p := cavityVerticalHydrostaticH1 hL hH hf.continuous
  have hp := SobolevEuclidean.weakDeriv_single_ae_eq_fderiv p
    (contDiff_cavityVerticalExtension (contDiff_cavityHydrostaticPrimitive hf.continuous))
    (cavityVerticalHydrostatic_ae_eq hL hH hf.continuous) i
  have hpoint (x : V) :
      fderiv ℝ (cavityVerticalExtension (cavityHydrostaticPrimitive f)) x
        (EuclideanSpace.single i 1) = if i = 1 then f (x 1) else 0 := by
    rw [(hasFDerivAt_cavityVerticalExtension
      (hasDerivAt_cavityHydrostaticPrimitive hf.continuous (x 1))).fderiv]
    fin_cases i <;> simp
  apply Lp.ext
  split_ifs with hi
  · filter_upwards [hp, cavityVerticalSliceH2_ae_eq hL hH hf] with x hpx hθx
    exact hpx.trans ((hpoint x).trans (by rw [ite_eq_left hi]; exact hθx.symm))
  · filter_upwards [hp, Lp.coeFn_zero ℝ 2 μ] with x hpx hz
    exact hpx.trans ((hpoint x).trans (by rw [ite_eq_right hi]; exact hz.symm))

/-- The Sobolev weak heat equation for a stratified slice and its scalar heat rate. -/
theorem cavityVerticalSlice_weakHeat {f b : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (ε : ℝ)
    (hheat : ∀ y ∈ Ioo 0 H, b y = ε * deriv (deriv f) y)
    (rate : P) (hrate : (rate : V → ℝ) =ᵐ[μ] cavityVerticalExtension b)
    (s : cavityTemperatureTests hL hH .vertical) :
    ⟪rate, temperatureToL2 G s⟫_ℝ +
      ε * Elliptic.dirichletForm G (cavityVerticalTemperature hL hH hf) s = 0 := by
  let U := cavityVerticalSliceH2 hL hH hf
  have hr : rate = cavityVerticalSliceRate hL hH hf ε :=
    Lp.ext (hrate.trans (cavityVerticalSliceRate_ae_eq hL hH hf ε hheat).symm)
  rw [cavityBoussinesqMixedGreenIdentity hL hH .vertical U
    (cavityVerticalSlice_normalTrace_zero hL hH hf) s, Elliptic.load_apply_inner, hr,
    cavityVerticalSliceRate, inner_smul_left, RCLike.conj_to_real, inner_neg_left, mul_neg,
    temperatureToL2, fnL_eq_weakDeriv_zero, add_neg_cancel]

/-- A scalar heat slice with the ramped endpoints gives a zero-velocity physical
weak Boussinesq slice. The supplied $L^2$ rate represents the scalar heat rate. -/
theorem cavityVerticalSlice_isWeakCavityRamped {f b : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (ν ε t : ℝ)
    (hhot : f 0 = temperatureWallAmplitude t) (hcold : f H = -temperatureWallAmplitude t)
    (hheat : ∀ y ∈ Ioo 0 H, b y = ε * deriv (deriv f) y)
    (rate : P) (hrate : (rate : V → ℝ) =ᵐ[μ] cavityVerticalExtension b) :
    IsWeakCavityRamped hL hH .vertical ν ε t 0
      (temperatureToL2 G (cavityVerticalHydrostaticH1 hL hH hf.continuous))
      (cavityVerticalTemperature hL hH hf) 0 rate := by
  refine ⟨Submodule.zero_mem _, map_zero _, cavityVerticalSlice_mem_trial hL hH hf t hhot hcold,
    fun v => ?_, fun s => ?_⟩
  · have hm := verticalCavity_weakMomentum_of_pressureDeriv hL hH
      (cavityVerticalTemperature hL hH hf)
      (cavityVerticalHydrostaticH1 hL hH hf.continuous)
      (cavityVerticalHydrostatic_weakDeriv hL hH hf) v
    simpa [navierStokesLoad, Elliptic.load_apply_inner] using hm
  · let θ : Y := cavityVerticalTemperature hL hH hf
    have hz : boussinesqTemperatureConvection G (cavityL4Embedding hL hH) 0 θ s = 0 := by
      simpa using (boussinesqVelocityConvection_single (cavityL4Embedding hL hH)
        0 1 1 θ s).symm
    rw [hz, add_zero]
    exact cavityVerticalSlice_weakHeat hL hH hf ε hheat rate hrate s

/-- The extruded scalar heat slice, with its constructed $L^2$ rate, satisfies
the physical weak ramped equations at the given time. -/
theorem cavityVerticalSlice_isWeak_of_scalarHeat {f b : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (ν ε t : ℝ) (hhot : f 0 = temperatureWallAmplitude t)
    (hcold : f H = -temperatureWallAmplitude t)
    (hheat : ∀ y ∈ Ioo 0 H, b y = ε * deriv (deriv f) y) :
    IsWeakCavityRamped hL hH .vertical ν ε t 0
      (temperatureToL2 G (cavityVerticalHydrostaticH1 hL hH hf.continuous))
      (cavityVerticalTemperature hL hH hf) 0 (cavityVerticalSliceRate hL hH hf ε) :=
  cavityVerticalSlice_isWeakCavityRamped hL hH hf ν ε t hhot hcold hheat _
    (cavityVerticalSliceRate_ae_eq hL hH hf ε hheat)

section L2Extrusion

local notation "μH" => Measure.restrict (volume : Measure ℝ) (Ioo 0 H)

private theorem map_cavity_verticalCoordinate :
    Measure.map (fun x : V => x 1) μ = ENNReal.ofReal L • μH := by
  let e := EuclideanSpace.planeMeasurableEquiv
  have hpre : e ⁻¹' (Ioo 0 L ×ˢ Ioo 0 H) = (G : Set V) := rfl
  have hpair := EuclideanSpace.measurePreserving_planeMeasurableEquiv.restrict_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo : MeasurableSet (Ioo 0 L ×ˢ Ioo 0 H))
  rw [hpre] at hpair
  rw [show (fun x : V => x 1) = Prod.snd ∘ e from rfl,
    ← Measure.map_map measurable_snd e.measurable, hpair.map_eq,
    Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.map_snd_prod,
    Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]

private theorem cavity_verticalCoordinate_quasiMeasurePreserving :
    QuasiMeasurePreserving (fun x : V => x 1) μ μH :=
  ⟨(EuclideanSpace.proj 1 : V →L[ℝ] ℝ).continuous.measurable,
    map_cavity_verticalCoordinate (L := L) (H := H) ▸ Measure.smul_absolutelyContinuous⟩

private theorem eLpNorm_cavityVerticalExtension {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μH) :
    eLpNorm (cavityVerticalExtension f) 2 μ =
      ENNReal.ofReal L ^ (1 / 2 : ℝ) * eLpNorm f 2 μH := by
  have hmap := map_cavity_verticalCoordinate (L := L) (H := H)
  have hm : AEStronglyMeasurable f (Measure.map (fun x : V => x 1) μ) := by
    rw [hmap]
    exact hf.mono_ac Measure.smul_absolutelyContinuous
  have hnorm := eLpNorm_map_measure (p := 2) hm
    (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).continuous.measurable.aemeasurable
  rw [hmap, eLpNorm_smul_measure_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) _ _ hf,
    show ((1 : ℝ≥0∞) / 2).toReal = (1 / 2 : ℝ) by norm_num, smul_eq_mul] at hnorm
  exact hnorm.symm

private abbrev verticalQuasiMeasurePreserving := cavity_verticalCoordinate_quasiMeasurePreserving
  (L := L) (H := H)

private def cavityVerticalExtrusionₗ : Lp ℝ 2 μH →ₗ[ℝ] P where
  toFun f := ⟨f.1.compQuasiMeasurePreserving _ verticalQuasiMeasurePreserving, by
    rw [Lp.mem_Lp_iff_eLpNorm_lt_top,
      eLpNorm_congr_ae (AEEqFun.coeFn_compQuasiMeasurePreserving _ _)]
    change eLpNorm (cavityVerticalExtension (f : ℝ → ℝ)) 2 μ < ⊤
    rw [eLpNorm_cavityVerticalExtension (Lp.aestronglyMeasurable f)]
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) (Lp.eLpNorm_lt_top f)⟩
  map_add' := by rintro ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _⟩; rfl
  map_smul' := by rintro r ⟨⟨_⟩, _⟩; rfl

private theorem cavityVerticalExtrusionₗ_ae_eq (f : Lp ℝ 2 μH) :
    (cavityVerticalExtrusionₗ (L := L) f : V → ℝ) =ᵐ[μ] cavityVerticalExtension f :=
  AEEqFun.coeFn_compQuasiMeasurePreserving f.1 verticalQuasiMeasurePreserving

include hL in
private theorem norm_cavityVerticalExtrusionₗ (f : Lp ℝ 2 μH) :
    ‖cavityVerticalExtrusionₗ (L := L) f‖ = Real.sqrt L * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (cavityVerticalExtrusionₗ_ae_eq f),
    eLpNorm_cavityVerticalExtension (Lp.aestronglyMeasurable f), ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hL.le, Real.sqrt_eq_rpow]

/-- The continuous linear extrusion from height $L^2$ to physical cavity $L^2$. -/
def cavityVerticalExtrusionL2 (H : ℝ) : Lp ℝ 2 ((volume : Measure ℝ).restrict (Ioo 0 H))
    →L[ℝ] StokesPressure (rectangularCavity L H) :=
  cavityVerticalExtrusionₗ.mkContinuous (Real.sqrt L)
    (fun f => le_of_eq (norm_cavityVerticalExtrusionₗ hL f))

/-- The physical $L^2$ extrusion is constant in the horizontal coordinate. -/
theorem cavityVerticalExtrusionL2_ae_eq (f : Lp ℝ 2 μH) :
    (cavityVerticalExtrusionL2 hL H f : V → ℝ) =ᵐ[μ] cavityVerticalExtension f :=
  cavityVerticalExtrusionₗ_ae_eq f

/-- The exact physical $L^2$ norm factor is the square root of the cavity width. -/
theorem norm_cavityVerticalExtrusionL2 (f : Lp ℝ 2 μH) :
    ‖cavityVerticalExtrusionL2 hL H f‖ = Real.sqrt L * ‖f‖ :=
  norm_cavityVerticalExtrusionₗ hL f

/-- A scalar almost-everywhere equality may be extruded to the physical cavity. -/
theorem cavityVerticalExtension_ae_eq {f g : ℝ → ℝ} (h : f =ᵐ[μH] g) :
    cavityVerticalExtension f =ᵐ[μ] cavityVerticalExtension g :=
  h.comp_tendsto verticalQuasiMeasurePreserving.tendsto_ae

/-- The $L^2$ extrusion agrees with the physical weak temperature of a smooth slice. -/
theorem cavityVerticalExtrusionL2_eq_temperature {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (u : Lp ℝ 2 μH) (hu : (u : ℝ → ℝ) =ᵐ[μH] f) :
    cavityVerticalExtrusionL2 hL H u = temperatureToL2 G (cavityVerticalTemperature hL hH hf) :=
  Lp.ext ((cavityVerticalExtrusionL2_ae_eq hL u).trans
    ((cavityVerticalExtension_ae_eq hu).trans (cavityVerticalTemperature_ae_eq hL hH hf).symm))

/-- A supplied one-dimensional $L^2$ time derivative is carried to the physical temperature. -/
theorem cavityVerticalTemperature_hasDerivAt
    {f : ℝ → ℝ → ℝ} {u : ℝ → Lp ℝ 2 μH} {b : Lp ℝ 2 μH} {t : ℝ}
    (hf : ∀ s, ContDiff ℝ 2 (f s)) (hu : ∀ s, (u s : ℝ → ℝ) =ᵐ[μH] f s)
    (hb : HasDerivAt u b t) :
    HasDerivAt (fun s => temperatureToL2 G (cavityVerticalTemperature hL hH (hf s)))
      (cavityVerticalExtrusionL2 hL H b) t := by
  convert (cavityVerticalExtrusionL2 hL H).hasFDerivAt.comp_hasDerivAt t hb using 1
  funext s
  exact (cavityVerticalExtrusionL2_eq_temperature hL hH (hf s) (u s) (hu s)).symm

/-- A one-dimensional $L^2$ heat rate gives the exact physical weak ramped
slice when it equals the diffusivity times the scalar second derivative. -/
theorem cavityVerticalSlice_isWeak_of_L2HeatRate {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (ν ε t : ℝ) (hhot : f 0 = temperatureWallAmplitude t)
    (hcold : f H = -temperatureWallAmplitude t) (b : Lp ℝ 2 μH)
    (hb : (b : ℝ → ℝ) =ᵐ[μH] fun y => ε * deriv (deriv f) y) :
    IsWeakCavityRamped hL hH .vertical ν ε t 0
      (temperatureToL2 G (cavityVerticalHydrostaticH1 hL hH hf.continuous))
      (cavityVerticalTemperature hL hH hf) 0 (cavityVerticalExtrusionL2 hL H b) :=
  cavityVerticalSlice_isWeakCavityRamped hL hH hf ν ε t hhot hcold (fun _ _ => rfl) _
    ((cavityVerticalExtrusionL2_ae_eq hL b).trans (cavityVerticalExtension_ae_eq hb))

end L2Extrusion

private theorem exists_global_contDiff_of_Icc {a b : ℝ} (hab : a ≤ b) :
    ∀ {k : ℕ} (u : ContDiffMapIcc hab k), ∃ f : ℝ → ℝ, ContDiff ℝ k f ∧
      ∀ x : Icc a b, f x = u x := by
  intro k
  induction k with
  | zero =>
    intro u
    exact ⟨u.extend, contDiff_zero.2 u.extend.continuous, u.extend_val⟩
  | succ k ih =>
    intro u
    obtain ⟨g, hg, heq⟩ := ih u.shift
    let c := u ⟨a, left_mem_Icc.2 hab⟩
    let f (x : ℝ) := c + ∫ s in a..x, g s
    have hderiv (x : ℝ) : HasDerivAt f (g x) x :=
      ((hg.continuous.integral_hasStrictDerivAt a x).hasDerivAt).const_add c
    have hf : ContDiff ℝ (k + 1 : ℕ) f := by
      rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by push_cast; ring,
        contDiff_succ_iff_deriv]
      refine ⟨fun x => (hderiv x).differentiableAt, by simp, ?_⟩
      rwa [show deriv f = g from funext fun x => (hderiv x).deriv]
    refine ⟨f, hf, fun x => ?_⟩
    have hsub : uIcc a (x : ℝ) ⊆ Icc a b := by
      rw [uIcc_of_le x.2.1]
      exact Icc_subset_Icc le_rfl x.2.2
    have hchain : ContinuousMap.HasDerivIcc hab (u.deriv 0) (u.deriv 1) := u.hasDerivIcc 0
    have hgEq : EqOn g (ContinuousMap.IccExtend hab (u.deriv 1)) (Icc a b) := by
      intro y hy
      rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem hab _ hy]
      exact heq ⟨y, hy⟩
    change c + (∫ s in a..(x : ℝ), g s) = u x
    rw [intervalIntegral.integral_congr fun y hy => hgEq (hsub hy), hchain.integral_eq x]
    change c + (u x - c) = u x
    ring

/-- A scalar profile $C^2$ on the closed physical height interval suffices for
the weak ramped slice. The temperature, pressure and rate representatives use
only values on the physical interval. -/
theorem cavityVerticalSlice_exists_isWeak_of_interval {f b : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 H)) (ν ε t : ℝ)
    (hhot : f 0 = temperatureWallAmplitude t) (hcold : f H = -temperatureWallAmplitude t)
    (hheat : ∀ y ∈ Ioo 0 H, b y = ε * iteratedDerivWithin 2 f (Icc 0 H) y) :
    ∃ (θ : Y) (p rate : P),
      ((temperatureToL2 G θ : V → ℝ) =ᵐ[μ] cavityVerticalExtension f) ∧
      ((p : V → ℝ) =ᵐ[μ] cavityVerticalExtension (cavityHydrostaticPrimitive f)) ∧
      ((rate : V → ℝ) =ᵐ[μ] cavityVerticalExtension b) ∧
      IsWeakCavityRamped hL hH .vertical ν ε t 0 p θ 0 rate := by
  let u : ContDiffMapIcc hH.le 2 := ContDiffMapIcc.ofContDiffOn hH.le hH hf
  obtain ⟨g, hg, hgu⟩ := exists_global_contDiff_of_Icc hH.le u
  have heq : EqOn g f (Icc 0 H) := fun y hy => hgu ⟨y, hy⟩
  have hmap : ContDiffMapIcc.ofContDiff hH.le hg = u := by
    apply ContDiffMapIcc.coe_injective hH
    exact funext hgu
  have hgheat : ∀ y ∈ Ioo 0 H, b y = ε * deriv (deriv g) y := by
    intro y hy
    have hdd := congrArg (fun w : ContDiffMapIcc hH.le 2 => w.deriv 2 ⟨y, Ioo_subset_Icc_self hy⟩)
      hmap
    change iteratedDeriv 2 g y = iteratedDerivWithin 2 f (Icc 0 H) y at hdd
    rw [hheat y hy, ← hdd, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  refine ⟨cavityVerticalTemperature hL hH hg,
    temperatureToL2 G (cavityVerticalHydrostaticH1 hL hH hg.continuous),
    cavityVerticalSliceRate hL hH hg ε,
    (cavityVerticalTemperature_ae_eq hL hH hg).trans ?_,
    (cavityVerticalHydrostatic_ae_eq hL hH hg.continuous).trans ?_,
    cavityVerticalSliceRate_ae_eq hL hH hg ε hgheat,
    cavityVerticalSlice_isWeak_of_scalarHeat hL hH hg ν ε t
      ((heq (left_mem_Icc.2 hH.le)).trans hhot)
      ((heq (right_mem_Icc.2 hH.le)).trans hcold) hgheat⟩
  · filter_upwards [ae_restrict_mem (G).isOpen.measurableSet] with x hx
    exact heq (Ioo_subset_Icc_self hx.2)
  · filter_upwards [ae_restrict_mem (G).isOpen.measurableSet] with x hx
    have hx' : x 1 ∈ Ioo 0 H := hx.2
    change (∫ s in (0 : ℝ)..(x 1), g s) = ∫ s in (0 : ℝ)..(x 1), f s
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx'.1.le]
    exact heq.mono (Icc_subset_Icc le_rfl hx'.2.le)

end

end ElmanSilvesterWathen.Chapter11
