/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.LeastSquaresCommutatorSpectrum
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityPCDSpectrum

/-!
# Mass-based LSC for the fitted rectangular cavity

The velocity weight is the diagonal of the physical velocity mass in the
cavity's assembled coefficient basis. The pressure space has the same physical
mean-zero gauge as the increment matrix. The full preconditioner keeps the
exact momentum, heat and buoyancy blocks.

## Deviations from the source

* **Section 11.3** (reading). The pressure candidate is the diagonal-mass
  formula (9.45). The boundary reweighting of (9.46)–(9.47) in the experiments
  requires a separate analysis and a choice of tagged velocity degrees of
  freedom. The spectral comparison here uses stated mass and stiffness
  comparisons in the diagonal metric.
-/

open ContinuousLinearMap Matrix MeasureTheory Module SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter04 Chapter08 Chapter09 Chapter10

noncomputable section

set_option backward.isDefEq.respectTransparency false

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

section Velocity

variable {G : Opens (FlowSpace 2)} {BD : BoundaryData G}

/-- The Chapter 10 velocity mass is the physical mass term used in the
Chapter 11 momentum block. -/
theorem boussinesqVelocityMass_eq_unsteady (u v : StokesVelocity G) :
    boussinesqVelocityMass G u v = unsteadyVelocityMassForm G u v := by
  change ⟪velocityToL2 G u, velocityToL2 G v⟫_ℝ = _
  rw [unsteadyVelocityMassForm_apply, PiLp.inner_apply]
  rfl

set_option maxHeartbeats 1500000 in
-- The physical Sobolev forms and coefficient energies use different spaces.
/-- The time-discrete momentum block is coercive and continuous in a
velocity weight comparable to physical mass. The step-dependent part of the
continuity constant uses the physical stiffness-to-weight comparison. -/
theorem boussinesqVelocityMatrix_enclosed_mass_energy {ι : Type*} [Fintype ι]
    {X : Submodule ℝ (StokesVelocity G)} (φ : Basis ι ℝ X)
    (E : NavierStokesL4Embedding G) (D : BoussinesqStepData G)
    (tr : BD.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity 2 2 G) (W : EnclosedPCDWind BD)
    (hw : ∀ j, fn (D.wind j) =ᵐ[volume.restrict (G : Set (FlowSpace 2))] fun x => W.field x j)
    {T : Matrix ι ι ℝ} (hT : T.PosDef) (hA : (mixedStokesStiffness G φ).PosDef)
    {m M a : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity)
    (hmass : ∀ x, m * energy T x ≤ energy (unsteadyVelocityMass G φ) x ∧
      energy (unsteadyVelocityMass G φ) x ≤ M * energy T x)
    (hstiff : ∀ x, energy (mixedStokesStiffness G φ) x ≤ a * energy T x) :
    let F := boussinesqVelocityMatrix E D X φ
    let Λ := 2 * M + D.step * (D.viscosity * a + ‖W.toLp‖ * (√a * √M))
    (∀ x, (2 * m) * energy T x ≤ energy F x) ∧
      (∀ x y, (y ⬝ᵥ (F *ᵥ x)) ^ 2 ≤ Λ ^ 2 * energy T x * energy T y) := by
  intro F Λ
  let A := mixedStokesStiffness G φ
  let Q := unsteadyVelocityMass G φ
  let u (x : ι → ℝ) : X := φ.equivFun.symm x
  have hQ (x : ι → ℝ) : energy Q x = ‖velocityToL2 G (u x)‖ ^ 2 := by
    rw [show Q = unsteadyVelocityMass G φ from rfl, unsteadyVelocityMass_quadratic,
      PiLp.norm_sq_eq_of_L2]
    rfl
  have hA' (x : ι → ℝ) : energy A x = stokesVelocityForm G (u x) (u x) :=
    boussinesq_basis_form_pair φ (stokesVelocityForm G) x x
  have hmassSelf (x : ι → ℝ) : boussinesqVelocityMass G (u x) (u x) = energy Q x := by
    rw [boussinesqVelocityMass_eq_unsteady]
    exact (boussinesq_basis_form_pair φ (unsteadyVelocityMassForm G) x x).symm
  have hF (x y : ι → ℝ) : y ⬝ᵥ (F *ᵥ x) =
      2 * boussinesqVelocityMass G (u x) (u y) +
        (D.viscosity * D.step) * (y ⬝ᵥ (A *ᵥ x)) +
        D.step * navierStokesConvection G E D.wind (u x) (u y) := by
    change _ = _ + (D.viscosity * D.step) *
      (y ⬝ᵥ (Matrix.of (fun i j => stokesVelocityForm G (φ j) (φ i)) *ᵥ x)) + _
    rw [show F = Matrix.of (fun i j => D.velocityOperator E (φ j) (φ i)) from rfl,
      boussinesq_basis_form_pair φ (D.velocityOperator E) x y,
      boussinesq_basis_form_pair φ (stokesVelocityForm G) x y]
    rfl
  have hnT (x : ι → ℝ) : 0 ≤ energy T x := by
    simpa only [star_trivial] using hT.posSemidef.dotProduct_mulVec_nonneg x
  have hnA (x : ι → ℝ) : 0 ≤ energy A x := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rw [hF, boussinesqVelocityConvection_enclosed_self E D.wind W tr hd hw, mul_zero,
      add_zero, hmassSelf, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hmass x).1 (by norm_num)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hν hk) (hnA x)))
  · let g (z : ι → ℝ) := √(energy T z)
    have hg (z : ι → ℝ) : 0 ≤ g z := Real.sqrt_nonneg _
    have hs (z : ι → ℝ) : g z ^ 2 = energy T z := Real.sq_sqrt (hnT z)
    have hm (z : ι → ℝ) : ‖velocityToL2 G (u z)‖ ≤ √M * g z := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [← hQ, mul_pow, Real.sq_sqrt hM.le, hs]
      exact (hmass z).2
    have hd' (z : ι → ℝ) : √(stokesVelocityForm G (u z) (u z)) ≤ √a * g z := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [← hA', Real.sq_sqrt (hnA z), mul_pow, Real.sq_sqrt ha, hs]
      exact hstiff z
    have hmassPair : |boussinesqVelocityMass G (u x) (u y)| ≤ M * (g x * g y) := by
      calc
        _ ≤ ‖velocityToL2 G (u x)‖ * ‖velocityToL2 G (u y)‖ := abs_real_inner_le_norm _ _
        _ ≤ (√M * g x) * (√M * g y) :=
          mul_le_mul (hm x) (hm y) (norm_nonneg _) (by positivity)
        _ = (√M) ^ 2 * (g x * g y) := by ring
        _ = _ := by rw [Real.sq_sqrt hM.le]
    have hstiffPair : |y ⬝ᵥ (A *ᵥ x)| ≤ a * (g x * g y) := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs, mul_pow, mul_pow, hs, hs]
      have hcs : (y ⬝ᵥ (A *ᵥ x)) ^ 2 ≤ energy A y * energy A x := by
        simpa only [star_trivial, pow_two] using hA.star_dotProduct_mulVec_mul_le y x
      refine hcs.trans ((mul_le_mul (hstiff y) (hstiff x) (hnA x)
        (mul_nonneg ha (hnT y))).trans_eq ?_)
      ring
    have hconvPair : |navierStokesConvection G E D.wind (u x) (u y)| ≤
        (‖W.toLp‖ * (√a * √M)) * (g x * g y) := by
      refine (boussinesqVelocityConvection_enclosed_bound E D.wind W hw (u x) (u y)).trans ?_
      convert mul_le_mul_of_nonneg_left
        (mul_le_mul (hd' x) (hm y) (norm_nonneg _) (by positivity)) (norm_nonneg W.toLp) using 1
      ring
    have hsum : |y ⬝ᵥ (F *ᵥ x)| ≤ Λ * (g x * g y) := by
      rw [hF]
      refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
      simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
        abs_of_nonneg (mul_nonneg hν hk), abs_of_nonneg hk]
      convert add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hmassPair (show (0 : ℝ) ≤ 2 by norm_num))
        (mul_le_mul_of_nonneg_left hstiffPair (mul_nonneg hν hk)))
        (mul_le_mul_of_nonneg_left hconvPair hk) using 1
      dsimp only [Λ]
      ring
    have hor := pow_le_pow_left₀ (abs_nonneg _) hsum 2
    rw [sq_abs, mul_pow, mul_pow, hs, hs, ← mul_assoc] at hor
    exact hor

end Velocity

section Fitted

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity L H
local notation "BD" => rectangularCavityBoundaryData hL hH

private theorem cavityLSC_bounded (L H : ℝ) : Bornology.IsBounded (rectangularCavity L H : Set V) :=
  (rectangularCavityBoundaryData
    (lt_max_of_lt_right zero_lt_one : 0 < max L 1)
    (lt_max_of_lt_right zero_lt_one : 0 < max H 1)).isBounded.subset
    (fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans_le (le_max_left _ _)⟩,
      ⟨hx.2.1, hx.2.2.trans_le (le_max_left _ _)⟩⟩)

local instance cavityLSCMeasureFinite :
    IsFiniteMeasure (volume.restrict (rectangularCavity L H : Set V)) :=
  isFiniteMeasure_restrict.mpr (cavityLSC_bounded L H).measure_lt_top.ne

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance cavityLSCVertexDecidableEq {I : Type*}
    (mesh : PoissonRectangleQ1Mesh (rectangularCavity L H) I) : DecidableEq mesh.Vertex :=
  Classical.decEq _

variable {I : Type} [Finite I] (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I)
  (heating : CavityHeating) (anchor : M.Vertex)

local notation "Xh" => stokesRectangleQ2VelocitySpace M
local notation "Sh" => cavityFittedTemperatureSpace M hL hH heating
local notation "φ" => stokesFittedTaylorHoodVelocityBasis M
local notation "ψ" => stokesFittedTaylorHoodPressureBasis M anchor
local notation "χ" => cavityFittedTemperatureBasis M hL hH heating
local notation "E" => cavityL4Embedding hL hH
local notation "PIndex" => {v : M.Vertex // v ≠ anchor}
local notation "υ" => Fin (finrank ℝ Xh)
local notation "τ" => Fin (finrank ℝ Sh)
local notation "B" => mixedStokesDivergence G φ ψ

/-- The (9.45) weight is the diagonal of the physical velocity mass in the
assembled cavity coefficient basis. -/
def cavityFittedLSCWeight : Matrix υ υ ℝ :=
  diagonal (unsteadyVelocityMass G φ).diag

/-- Each diagonal entry is positive because the corresponding basis velocity
has nonzero physical mass. -/
theorem cavityFittedLSCWeight_posDef : (cavityFittedLSCWeight M).PosDef :=
  posDef_diagonal_iff.mpr fun i => (unsteadyVelocityMass_posDef G φ).diag_pos (i := i)

/-- The practical mass-based pressure stage (9.45) uses the physical gauged
divergence and the actual time-shifted assembled momentum matrix. -/
def cavityFittedLSCPressureBlock (D : BoussinesqStepData (rectangularCavity L H)) :
    Matrix PIndex PIndex ℝ :=
  leastSquaresCommutatorPreconditioner (cavityFittedLSCWeight M)
    (boussinesqVelocityMatrix E D Xh φ) B

/-- The full §11.3 triangular LSC preconditioner keeps the exact momentum,
heat and buoyancy blocks in the increment system. -/
def cavityFittedLSCPreconditioner (D : BoussinesqStepData (rectangularCavity L H)) :
    Matrix ((υ ⊕ PIndex) ⊕ τ) ((υ ⊕ PIndex) ⊕ τ) ℝ :=
  boussinesqTriangularApproximation (boussinesqVelocityMatrix E D Xh φ) B
    ((D.step / 2) • equation_11_29 Xh Sh φ χ D) (boussinesqTemperatureMatrix E D Sh χ)
    (cavityFittedLSCPressureBlock hL hH M anchor D)

variable [Nontrivial I]

set_option synthInstance.maxHeartbeats 250000 in
-- The pressure and heat coefficient types are inferred from their bases.
set_option maxHeartbeats 2500000 in
-- The factors depend on three distinct Galerkin spaces and the physical wind.
/-- On the fitted mean-zero pressure gauge the diagonal-mass LSC auxiliary
factors are positive in their quadratic forms. The pressure block and the
full exact-block preconditioner are invertible. -/
theorem fittedCavityLSC_factors
    (R : PoissonRectangleSideRefinement M) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (D : BoussinesqStepData (rectangularCavity L H))
    (W : EnclosedPCDWind (rectangularCavityBoundaryData hL hH))
    (hw : ∀ j, fn (D.wind j) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x j)
    (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity) :
    let T := cavityFittedLSCWeight M
    let F := boussinesqVelocityMatrix E D Xh φ
    let Ht := boussinesqTemperatureMatrix E D Sh χ
    IsUnit F ∧ IsUnit Ht ∧ (pressureDivergenceLaplacian T B).PosDef ∧
      (pressureCommutatorCompressed T F B).hermitianPart.PosDef ∧
      IsUnit (cavityFittedLSCPressureBlock hL hH M anchor D) ∧
      IsUnit (cavityFittedLSCPreconditioner hL hH M heating anchor D) := by
  intro T F Ht
  let tr := rectangularCavity_traceFamily hL hH
  have hd := rectangularCavity_hasSmoothDensity hL hH
  have hFpos (x : υ → ℝ) (hx : x ≠ 0) : 0 < energy F x :=
    boussinesqVelocityMatrix_quadratic_pos_of_convection_self_eq_zero φ E D hk hν
      (fun u => boussinesqVelocityConvection_enclosed_self E D.wind W tr hd hw u) hx
  have hF : IsUnit F := by
    apply isUnit_of_posDef_hermitianPart
    apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos _).mpr
    simpa only [star_trivial, RCLike.re_to_real] using hFpos
  have hHeat : IsUnit Ht := boussinesqTemperatureMatrix_isUnit Sh χ E D hε hk (fun x => by
    change 0 ≤ x ⬝ᵥ (Matrix.of (fun i j =>
      boussinesqTemperatureConvection G E D.wind (χ j) (χ i)) *ᵥ x)
    rw [boussinesq_basis_form_pair χ (boussinesqTemperatureConvection G E D.wind) x x,
      boussinesqTemperatureConvection_enclosed_self E D.wind W tr hd hw])
  have hB := cavityFittedTaylorHood_transpose_injective hL hH M R hρ hshape anchor
  obtain ⟨hG, hC, hP⟩ :=
    leastSquaresCommutator_factors_of_injective (cavityFittedLSCWeight_posDef M) B hB hFpos
  exact ⟨hF, hHeat, hG, hC, hP,
    boussinesqTriangularApproximation_isUnit F B _ Ht _ hF hP hHeat⟩

set_option synthInstance.maxHeartbeats 300000 in
-- The three physical Galerkin blocks have different coefficient spaces.
set_option maxHeartbeats 6000000 in
-- Apply the pressure compression bound and the exact thermal block factor.
/-- **Section 11.3** of [elman2014finite]. The diagonal-mass LSC candidate
has a quantitative full-matrix spectral annulus under physical mass and
stiffness comparisons in the diagonal weight. The diffusion and transport
contribution to the radius bounds is proportional to the time step at fixed
mesh. The two constants comparing the physical and diagonal masses remain
in the bounds even at vanishing time step. -/
theorem fittedCavityLSC_spectrum_annulus
    (R : PoissonRectangleSideRefinement M) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (D : BoussinesqStepData (rectangularCavity L H))
    (W : EnclosedPCDWind (rectangularCavityBoundaryData hL hH))
    (hw : ∀ j, fn (D.wind j) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x j)
    (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity)
    {m₀ m₁ a : ℝ} (h₀ : 0 < m₀) (h₁ : 0 < m₁) (ha : 0 ≤ a)
    (hmass : ∀ x, m₀ * energy (cavityFittedLSCWeight M) x ≤
        energy (unsteadyVelocityMass G φ) x ∧
      energy (unsteadyVelocityMass G φ) x ≤ m₁ * energy (cavityFittedLSCWeight M) x)
    (hstiff : ∀ x, energy (mixedStokesStiffness G φ) x ≤ a * energy (cavityFittedLSCWeight M) x) :
    let η := 2 * m₀
    let Λ := 2 * m₁ + D.step * (D.viscosity * a + ‖W.toLp‖ * (√a * √m₁))
    let lower := min 1 (η * (η / Λ ^ 2))
    let upper := max 1 (Λ / η)
    0 < lower ∧ ∀ z ∈ spectrum ℂ (complexify
      (cavityFittedBoussinesqMatrix hL hH M heating anchor D *
        (cavityFittedLSCPreconditioner hL hH M heating anchor D)⁻¹)),
      lower ≤ ‖z‖ ∧ ‖z‖ ≤ upper := by
  intro η Λ lower upper
  let T := cavityFittedLSCWeight M
  let F := boussinesqVelocityMatrix E D Xh φ
  let Ht := boussinesqTemperatureMatrix E D Sh χ
  let U := (D.step / 2) • equation_11_29 Xh Sh φ χ D
  let P := cavityFittedLSCPressureBlock hL hH M anchor D
  let tr := rectangularCavity_traceFamily hL hH
  have hd := rectangularCavity_hasSmoothDensity hL hH
  have hT := cavityFittedLSCWeight_posDef M
  have hA : (mixedStokesStiffness G φ).PosDef :=
    stokesMatrixForms_velocity_posDef_of_zeroTrace G (cavityLSC_bounded L H) φ ψ 0
      (fun u i => (u.property i).2)
  obtain ⟨hcoer, hcont⟩ :=
    boussinesqVelocityMatrix_enclosed_mass_energy φ E D tr hd W hw hT hA h₁ ha hk hν hmass hstiff
  have hB := cavityFittedTaylorHood_transpose_injective hL hH M R hρ hshape anchor
  obtain ⟨hF, hHt, _, _, hP, _⟩ := fittedCavityLSC_factors hL hH M heating anchor R hρ hshape
    D W hw hk hν hε
  have hη : 0 < η := by dsimp only [η]; positivity
  have hΛ : 0 < Λ := by dsimp only [Λ]; positivity
  refine ⟨lt_min zero_lt_one (by positivity), fun z hz => ?_⟩
  change z ∈ spectrum ℂ (complexify (boussinesqBlockMatrix E D Xh _ Sh φ ψ χ *
    (boussinesqTriangularApproximation F B U Ht P)⁻¹)) at hz
  rw [boussinesqBlockMatrix_eq_systemMatrix] at hz
  change z ∈ spectrum ℂ (complexify
    (boussinesqSystemMatrix F B U Ht * (boussinesqTriangularApproximation F B U Ht P)⁻¹)) at hz
  have hroot := (mem_spectrum_complexify_iff _ z).mp hz
  rw [boussinesq_rightPreconditioned_charpoly F B U Ht P hF hP hHt,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, Polynomial.IsRoot.def, Polynomial.eval_mul] at hroot
  rcases mul_eq_zero.mp hroot with hf | ht
  · have hzFluid : z ∈ spectrum ℂ (complexify
        (navierStokesSystemMatrix F B 0 * (navierStokesBlockTriangular F B P)⁻¹)) :=
      (mem_spectrum_complexify_iff _ z).mpr hf
    exact leastSquaresCommutator_spectrum_annulus hT B hB hη hΛ hcoer hcont hzFluid
  · rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at ht
    have hz₁ : z = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ht)
    rw [hz₁, norm_one]
    exact ⟨min_le_left _ _, le_max_left _ _⟩

set_option maxHeartbeats 2500000 in
-- Choose the mass comparisons on the fixed coefficient spaces before the time step.
/-- On each fixed fitted mesh the diagonal-mass comparison assumptions
are satisfied by finite constants, common to all steps on that mesh.
The annulus is positive for the full exact-block LSC matrix. -/
theorem fittedCavityLSC_finite_spectrum_annulus
    (R : PoissonRectangleSideRefinement M) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hshape : ∀ i, (M.cells i).aspect ≤ ρ) :
    ∃ m₀ > 0, ∃ m₁ > 0, ∃ a ≥ 0,
      ∀ (D : BoussinesqStepData (rectangularCavity L H))
        (W : EnclosedPCDWind (rectangularCavityBoundaryData hL hH))
        (_hw : ∀ j, fn (D.wind j) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x j)
        (_hk : 0 ≤ D.step) (_hν : 0 ≤ D.viscosity) (_hε : 0 ≤ D.diffusivity),
        let η := 2 * m₀
        let Λ := 2 * m₁ + D.step * (D.viscosity * a + ‖W.toLp‖ * (√a * √m₁))
        let lower := min 1 (η * (η / Λ ^ 2))
        let upper := max 1 (Λ / η)
        0 < lower ∧ ∀ z ∈ spectrum ℂ (complexify
          (cavityFittedBoussinesqMatrix hL hH M heating anchor D *
            (cavityFittedLSCPreconditioner hL hH M heating anchor D)⁻¹)),
          lower ≤ ‖z‖ ∧ ‖z‖ ≤ upper := by
  obtain ⟨m₀, h₀, m₁, h₁, a, ha, hmass, hstiff⟩ := lsc_weight_energy_comparisons
    (cavityFittedLSCWeight_posDef M) (unsteadyVelocityMass_posDef G φ)
    (mixedStokesStiffness G φ)
  refine ⟨m₀, h₀, m₁, h₁, a, ha, fun D W hw hk hν hε => ?_⟩
  exact fittedCavityLSC_spectrum_annulus hL hH M heating anchor R hρ hshape D W hw hk hν hε
    h₀ h₁ ha hmass hstiff

set_option maxHeartbeats 2500000 in
-- The comparison reuses the full-matrix result on the three coefficient spaces.
/-- A step with a prescribed upper bound on the ratio of mass-metric
continuity to accretivity has the corresponding fixed full-spectrum annulus.
At fixed mesh the step condition compares the diffusion and convection
contribution with the allowance between the mass comparison constants. -/
theorem fittedCavityLSC_massDominated_spectrum_annulus
    (R : PoissonRectangleSideRefinement M) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (D : BoussinesqStepData (rectangularCavity L H))
    (W : EnclosedPCDWind (rectangularCavityBoundaryData hL hH))
    (hw : ∀ j, fn (D.wind j) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x j)
    (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity)
    {m₀ m₁ a κ : ℝ} (h₀ : 0 < m₀) (h₁ : 0 < m₁) (ha : 0 ≤ a) (hκ : 1 ≤ κ)
    (hmass : ∀ x, m₀ * energy (cavityFittedLSCWeight M) x ≤
        energy (unsteadyVelocityMass G φ) x ∧
      energy (unsteadyVelocityMass G φ) x ≤ m₁ * energy (cavityFittedLSCWeight M) x)
    (hstiff : ∀ x, energy (mixedStokesStiffness G φ) x ≤ a * energy (cavityFittedLSCWeight M) x)
    (hstep : D.step * (D.viscosity * a + ‖W.toLp‖ * (√a * √m₁)) ≤ 2 * (m₀ * κ - m₁))
    {z : ℂ} (hz : z ∈ spectrum ℂ (complexify
      (cavityFittedBoussinesqMatrix hL hH M heating anchor D *
        (cavityFittedLSCPreconditioner hL hH M heating anchor D)⁻¹))) :
    κ⁻¹ ^ 2 ≤ ‖z‖ ∧ ‖z‖ ≤ κ := by
  let η := 2 * m₀
  let Λ := 2 * m₁ + D.step * (D.viscosity * a + ‖W.toLp‖ * (√a * √m₁))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hΛ : 0 < Λ := by dsimp only [Λ]; positivity
  have hκ' : 0 < κ := zero_lt_one.trans_le hκ
  have hratio : Λ ≤ η * κ := by dsimp only [η, Λ]; linarith only [hstep]
  have hquot : κ⁻¹ ≤ η / Λ := by
    apply (le_div_iff₀ hΛ).mpr
    exact (inv_mul_le_iff₀ hκ').mpr (by simpa only [mul_comm] using hratio)
  have hunit : κ⁻¹ ^ 2 ≤ 1 := by
    have hκinv : κ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hκ
    simpa only [one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr hκ'.le) hκinv 2
  have hinner : κ⁻¹ ^ 2 ≤ η * (η / Λ ^ 2) := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr hκ'.le) hquot 2
    calc
      _ ≤ (η / Λ) ^ 2 := h
      _ = _ := by rw [div_pow]; ring
  have houter : Λ / η ≤ κ := (div_le_iff₀ hη).mpr (by simpa only [mul_comm] using hratio)
  obtain ⟨hl, hu⟩ :=
    (fittedCavityLSC_spectrum_annulus hL hH M heating anchor R hρ hshape D W hw hk hν hε
      h₀ h₁ ha hmass hstiff).2 z hz
  exact ⟨(le_min hunit hinner).trans hl, hu.trans (max_le hκ houter)⟩

end Fitted

end

end ElmanSilvesterWathen.Chapter11
