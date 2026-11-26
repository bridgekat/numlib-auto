/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedMixedPCDPressureTransport
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedMixedPCDVelocityTransport
import NumlibSurface.ElmanSilvesterWathen.Chapter09.SmallWindPCDAnnulus

/-!
# Bounded-wind spectral annulus for fitted mixed PCD

The full rectangular Taylor–Hood pressure is paired with the completed
auxiliary outlet-zero pressure operators. Opposite signs of the physical
advective energy on the velocity and auxiliary pressure trace kernels give
viscous accretivity in both metrics. With the fitted Stokes inf-sup
constant this gives a modulus annulus in the complex spectrum.

This is a fixed-outlet extension of the enclosed setting of Theorem 9.9
of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 EuclideanSpace Matrix MeasureTheory Module Set
  SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" R "]" => SobolevEuclidean 2 1 2 (PoissonRectangle.cell R)
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

local instance mixedAnnulusMeasureFinite (R : PoissonRectangle) : IsFiniteMeasure μ[R] :=
  (B[R]).isFiniteMeasure_volume_restrict

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

section Coefficients

variable {R : PoissonRectangle} {I : Type*} [Fintype I]
  {M : PoissonRectangleQ1Mesh R.cell I} {Γ : Set V}

local instance mixedAnnulusFreeDecidable :
    DecidablePred (fun i : M.Vertex => i.val ∉ closure Γ) := Classical.decPred _

local instance mixedAnnulusVertexDecEq : DecidableEq M.Vertex := Classical.decEq _

local notation "W" => Lp V ⊤ μ[R]

/-- The right triangular operator on the actual fitted velocity and full
pressure coefficients, with explicit radii in the physical data. -/
def FittedMixedPCDAnnulus (hfit : FittedPCDOutlet M Γ) (ν : ℝ) (w : W)
    (β Cv Cp : ℝ) (windBound : ℝ := ‖w‖) (η : ℝ := ν) : Prop :=
  let K := fittedOutletTaylorHoodMatrices M Γᶜ
  let F := ν • K.velocity + fittedMixedPCDVelocityConvection M Γᶜ w
  let P := fittedMixedPCDFullPreconditioner hfit ν w
  let a := ν / (1 + 3 * Cp * windBound / ν)
  let b := ν + 3 * Cp * windBound
  let L := ν + Cv * windBound
  let lower := min 1 (a * (η * β ^ 2 / L ^ 2))
  let upper := max 1 (b * (2 / η))
  IsUnit F ∧ IsUnit P ∧ 0 < lower ∧
    ∀ z ∈ spectrum ℂ (complexify (navierStokesSystemMatrix F K.divergence 0 *
      (navierStokesBlockTriangular F K.divergence P)⁻¹)), lower ≤ ‖z‖ ∧ ‖z‖ ≤ upper

/-- An a priori speed bound gives common annulus radii for winds with that
bound, on the same fitted mesh family. -/
theorem FittedMixedPCDAnnulus.of_wind_norm_le {hfit : FittedPCDOutlet M Γ}
    {ν β Cv Cp windBound η : ℝ} {w : W} (h : FittedMixedPCDAnnulus hfit ν w β Cv Cp (η := η))
    (hν : 0 < ν) (hη : 0 < η) (hβ : 0 < β) (hCv : 0 ≤ Cv) (hCp : 0 ≤ Cp) (hw : ‖w‖ ≤ windBound) :
    FittedMixedPCDAnnulus hfit ν w β Cv Cp windBound η := by
  have hW₀ : 0 ≤ windBound := (norm_nonneg w).trans hw
  have hCp' : 3 * Cp * ‖w‖ ≤ 3 * Cp * windBound :=
    mul_le_mul_of_nonneg_left hw (by positivity)
  have hCv' : ν + Cv * ‖w‖ ≤ ν + Cv * windBound :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hw hCv)
  have ha : ν / (1 + 3 * Cp * windBound / ν) ≤ ν / (1 + 3 * Cp * ‖w‖ / ν) :=
    div_le_div_of_nonneg_left hν.le (by positivity)
      (add_le_add le_rfl (div_le_div_of_nonneg_right hCp' hν.le))
  have hL : η * β ^ 2 / (ν + Cv * windBound) ^ 2 ≤ η * β ^ 2 / (ν + Cv * ‖w‖) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hCv' 2)
  have hl : min 1 ((ν / (1 + 3 * Cp * windBound / ν)) *
        (η * β ^ 2 / (ν + Cv * windBound) ^ 2)) ≤
      min 1 ((ν / (1 + 3 * Cp * ‖w‖ / ν)) * (η * β ^ 2 / (ν + Cv * ‖w‖) ^ 2)) :=
    min_le_min le_rfl (mul_le_mul ha hL (by positivity) (by positivity))
  have hu : max 1 ((ν + 3 * Cp * ‖w‖) * (2 / η)) ≤
      max 1 ((ν + 3 * Cp * windBound) * (2 / η)) :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_right (add_le_add le_rfl hCp') (by positivity))
  obtain ⟨hF, hP, _, hspec⟩ := h
  refine ⟨hF, hP, lt_min zero_lt_one (by positivity), fun z hz => ?_⟩
  exact ⟨hl.trans (hspec z hz).1, (hspec z hz).2.trans hu⟩

set_option maxHeartbeats 4900000 in
-- Apply the physical pressure and velocity bounds in the one shared full pressure basis.
/-- The fitted annulus follows from viscosity-relative auxiliary pressure
accretivity and a positive coercivity bound for the assembled velocity block
in its physical stiffness metric. -/
theorem fittedMixedPCDAnnulus_of_coercivity (hfit : FittedPCDOutlet M Γ)
    {ν β Cv Cp η : ℝ} (hν : 0 < ν) (hη : 0 < η) (hβ : 0 < β) (hCv₀ : 0 ≤ Cv) (hCp₀ : 0 ≤ Cp)
    (hCv : ∀ u ∈ pcdPressureTestSpace T[R] Γᶜ, ‖u‖ ≤ Cv * gradNorm u)
    (hCp : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ Cp * gradNorm u)
    (w : W)
    (hp : ∀ u ∈ pcdPressureTestSpace T[R] Γ, Chapter06.convectionForm R.cell w u u ≤ 0)
    (hA : (fittedOutletTaylorHoodMatrices M Γᶜ).velocity.PosDef)
    (hS : let K := fittedOutletTaylorHoodMatrices M Γᶜ
      let S := Chapter03.stokesPressureSchur K.velocity K.divergence
      ∀ p : M.Vertex → ℝ, β ^ 2 * energy K.pressureMass p ≤ energy S p ∧
        energy S p ≤ 2 * energy K.pressureMass p)
    (hcoer : let A := (fittedOutletTaylorHoodMatrices M Γᶜ).velocity
      let F := ν • A + fittedMixedPCDVelocityConvection M Γᶜ w
      ∀ x, η * energy A x ≤ energy F x) :
    FittedMixedPCDAnnulus hfit ν w β Cv Cp (η := η) := by
  unfold FittedMixedPCDAnnulus
  intro K F P a b L lower upper
  let Q := pcdPressureMass R.cell (poissonQ1MassBasis M)
  let Ap := fittedMixedPCDComplete M Γ (fittedMixedPCDLaplacian hfit) 1
  let Fp := fittedMixedPCDComplete M Γ (fittedMixedPCDOseen hfit ν w) ν
  have hQ : Q.PosDef := pcdPressureMass_posDef (poissonQ1MassBasis M)
  have hmass : K.pressureMass = Q :=
    (fittedOutletTaylorHood_pressureMass M Γᶜ).trans (fittedPCD_pressure_mass_eq_stokes M).symm
  have hLp : 0 < L := by dsimp only [L]; positivity
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hF : IsUnit F := by
    apply isUnit_of_forall_dotProduct_mulVec_pos
    intro x hx
    have hxA : 0 < energy K.velocity x := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx
    exact (mul_pos hη hxA).trans_le (hcoer x)
  obtain ⟨hAp, hFp, hT⟩ :=
    fittedMixedPCDPressureTransport_boundedWind_massBounds hfit hCp₀ hν hCp w hp
  have hP : IsUnit P := (hQ.isUnit.mul (isUnit_nonsing_inv_iff.mpr hFp)).mul hAp
  refine ⟨hF, hP, lt_min zero_lt_one (mul_pos ha (by positivity)), ?_⟩
  intro z hz
  have hsqrt : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hSchur (p : M.Vertex → ℝ) :
      β ^ 2 * energy Q p ≤ energy (Chapter03.stokesPressureSchur K.velocity K.divergence) p ∧
        energy (Chapter03.stokesPressureSchur K.velocity K.divergence) p ≤
          (√2 : ℝ) ^ 2 * energy Q p := by
    rw [← hmass, hsqrt]
    exact hS p
  have hc := fittedMixedPCDVelocityOseen_continuity M Γᶜ hCv₀ hCv hν.le w hA
  have hpcd := pcd_triangular_spectrum_annulus hA hQ K.divergence hη hLp
    (Real.sqrt_nonneg 2) hcoer hc hSchur Ap Fp hAp hFp ha hb hβ hT hz
  simpa only [upper, hsqrt] using hpcd.2


set_option maxHeartbeats 2000000 in
-- The positive velocity transport sign allows the viscosity as coercivity constant.
/-- Opposite scalar physical convection signs on the two trace kernels
give the fitted annulus with viscosity as the velocity coercivity constant. -/
theorem fittedMixedPCDAnnulus_of_energySigns (hfit : FittedPCDOutlet M Γ)
    {ν β Cv Cp : ℝ} (hν : 0 < ν) (hβ : 0 < β) (hCv₀ : 0 ≤ Cv) (hCp₀ : 0 ≤ Cp)
    (hCv : ∀ u ∈ pcdPressureTestSpace T[R] Γᶜ, ‖u‖ ≤ Cv * gradNorm u)
    (hCp : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ Cp * gradNorm u)
    (w : W)
    (hv : ∀ u ∈ pcdPressureTestSpace T[R] Γᶜ, 0 ≤ Chapter06.convectionForm R.cell w u u)
    (hp : ∀ u ∈ pcdPressureTestSpace T[R] Γ, Chapter06.convectionForm R.cell w u u ≤ 0)
    (hA : (fittedOutletTaylorHoodMatrices M Γᶜ).velocity.PosDef)
    (hS : let K := fittedOutletTaylorHoodMatrices M Γᶜ
      let S := Chapter03.stokesPressureSchur K.velocity K.divergence
      ∀ p : M.Vertex → ℝ, β ^ 2 * energy K.pressureMass p ≤ energy S p ∧
        energy S p ≤ 2 * energy K.pressureMass p) :
    FittedMixedPCDAnnulus hfit ν w β Cv Cp := by
  apply fittedMixedPCDAnnulus_of_coercivity hfit hν hν hβ hCv₀ hCp₀ hCv hCp w hp hA hS
  intro A F x
  dsimp only [F]
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact le_add_of_nonneg_right (fittedMixedPCDVelocityConvection_nonneg M Γᶜ w hv x)

end Coefficients

set_option maxHeartbeats 3000000 in
-- The mixed Schur interval and both trace Poincaré constants precede the mesh choice.
/-- For a fixed fitted side outlet, physical signed scalar convection on the
two trace kernels gives a full modulus annulus uniform over the admissible
rectangular Taylor–Hood meshes at positive viscosity. -/
theorem fittedMixedPCD_boundedWind_spectrum_annulus
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := stokesRectangleOutletSubinterval R k upper a b
    ∃ ε > 0, ∃ β > 0, ∃ Cv > 0, ∃ Cp > 0,
      ∀ {I : Type*} [Fintype I] [Nontrivial I]
        (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
        (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γᶜ →
        M.meshSize ≤ ε → ∀ (hfit : FittedPCDOutlet M Γ) {ν : ℝ}, 0 < ν →
        ∀ w : Lp V ⊤ μ[R],
          (∀ u ∈ pcdPressureTestSpace T[R] Γᶜ, 0 ≤ Chapter06.convectionForm R.cell w u u) →
          (∀ u ∈ pcdPressureTestSpace T[R] Γ, Chapter06.convectionForm R.cell w u u ≤ 0) →
          FittedMixedPCDAnnulus hfit ν w β Cv Cp := by
  intro Γ
  obtain ⟨ε, hε, β, hβ, hmesh⟩ := fittedOutletTaylorHood_uniformSchur R k upper ha hab hb hρ
  obtain ⟨_, hΓ, _⟩ := stokesRectangleOutletSubinterval_surfaceFitting R k upper ha hab hb
  have hΓc : 0 < (B[R]).σ Γᶜ :=
    (stokesRectangleOutlet_compl_measure_pos R k upper).trans_le
      (measure_mono (compl_subset_compl.mpr inter_subset_left))
  obtain ⟨Cv, hCv, cv⟩ := exists_fittedMixedPCD_pressure_poincare R hΓc.ne'
  obtain ⟨Cp, hCp, cp⟩ := exists_fittedMixedPCD_pressure_poincare R hΓ.ne'
  refine ⟨ε, hε, β, hβ, Cv, hCv, Cp, hCp, ?_⟩
  intro I _ _ M S hshape hD hsize hfit ν hν w hv hp
  obtain ⟨hA, _, _, hB⟩ := hmesh M S hshape hD hsize
  exact fittedMixedPCDAnnulus_of_energySigns hfit hν hβ hCv.le hCp.le cv cp w hv hp hA hB

/-- With solenoidal wind and a homogeneous scalar trace, twice the advective
energy is the outward normal-wind pairing of the squared physical trace on
the complementary boundary. -/
theorem fittedMixedPCD_scalarConvection_boundary (R : PoissonRectangle) {W : V → V}
    (hW₀ : ContinuousOn W (closure (R.cell : Set V)))
    (hW : ContDiffOnClosure ℝ 1 W (R.cell : Set V))
    (hdiv : div W =ᵐ[μ[R]] 0) {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    {u : H[R]} (hu : u ∈ pcdPressureTestSpace T[R] ΓD) :
    let w := Chapter06.closureWindLp (B[R]) hW₀
    let t := (T[R]).traceL 2 ENNReal.ofNat_ne_top u
    2 * Chapter06.convectionForm R.cell w u u =
      ∫ x in frontier (R.cell : Set V) \ ΓD, t x * t x * ⟪W x, (B[R]).ν x⟫_ℝ ∂(B[R]).σ := by
  intro w t
  have hd : SobolevEuclidean.HasSmoothDensity 2 2 R.cell :=
    (R.isSobolevExtensionDomainAll.isSobolevExtensionDomain 2).hasSmoothDensity ENNReal.ofNat_ne_top
  simpa only [two_mul] using Chapter06.convectionForm_symm T[R] hd hW₀ hW hdiv hΓD u u hu

set_option maxHeartbeats 3500000 in
-- The actual smooth solenoidal wind supplies both signs through its physical normal trace.
/-- A bounded smooth solenoidal wind with nonnegative outward normal speed
on the fixed velocity outlet and nonpositive outward speed on its
complementary auxiliary boundary gives the fitted mixed PCD annulus.
The radii depend on the wind norm and viscosity through the explicit
physical comparison constants. -/
theorem fittedMixedPCD_solenoidal_spectrum_annulus
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := stokesRectangleOutletSubinterval R k upper a b
    ∃ ε > 0, ∃ β > 0, ∃ Cv > 0, ∃ Cp > 0,
      ∀ {I : Type*} [Fintype I] [Nontrivial I]
        (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
        (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γᶜ →
        M.meshSize ≤ ε → ∀ (hfit : FittedPCDOutlet M Γ) {ν : ℝ}, 0 < ν →
        ∀ (W : V → V) (hW₀ : ContinuousOn W (closure (R.cell : Set V))),
        ContDiffOnClosure ℝ 1 W (R.cell : Set V) → div W =ᵐ[μ[R]] 0 →
        (∀ᵐ x ∂(B[R]).σ.restrict (frontier (R.cell : Set V) \ Γᶜ),
          0 ≤ ⟪W x, (B[R]).ν x⟫_ℝ) →
        (∀ᵐ x ∂(B[R]).σ.restrict (frontier (R.cell : Set V) \ Γ),
          ⟪W x, (B[R]).ν x⟫_ℝ ≤ 0) →
        FittedMixedPCDAnnulus hfit ν (Chapter06.closureWindLp (B[R]) hW₀) β Cv Cp := by
  intro Γ
  obtain ⟨ε, hε, β, hβ, Cv, hCv, Cp, hCp, hm⟩ :=
    fittedMixedPCD_boundedWind_spectrum_annulus R k upper ha hab hb hρ
  refine ⟨ε, hε, β, hβ, Cv, hCv, Cp, hCp, ?_⟩
  intro I _ _ M S hshape hD hsize hfit ν hν W hW₀ hW hdiv hout hin
  apply hm M S hshape hD hsize hfit hν (Chapter06.closureWindLp (B[R]) hW₀)
  · intro u hu
    have h := fittedMixedPCD_scalarConvection_boundary R hW₀ hW hdiv hfit.measurable.compl hu
    have hnonneg :
        0 ≤ 2 * Chapter06.convectionForm R.cell (Chapter06.closureWindLp (B[R]) hW₀) u u := by
      rw [h]
      apply integral_nonneg_of_ae
      filter_upwards [hout] with x hx
      exact mul_nonneg (mul_self_nonneg _) hx
    linarith only [hnonneg]
  · intro u hu
    have h := fittedMixedPCD_scalarConvection_boundary R hW₀ hW hdiv hfit.measurable hu
    have hnonpos :
        2 * Chapter06.convectionForm R.cell (Chapter06.closureWindLp (B[R]) hW₀) u u ≤ 0 := by
      rw [h]
      apply integral_nonpos_of_ae
      filter_upwards [hin] with x hx
      exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hx
    linarith only [hnonpos]

end
end ElmanSilvesterWathen.Chapter09
