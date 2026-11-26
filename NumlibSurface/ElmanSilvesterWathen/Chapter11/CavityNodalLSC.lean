/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityLSCSpectrum
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityNodalVelocity

/-!
# Mesh-scaled LSC spectrum in physical cavity nodal coordinates

The momentum and divergence blocks use the conforming Cartesian nodal
velocities. Pressure uses the anchored mean-zero Q₁ gauge. The preconditioner
retains the exact heat and buoyancy blocks.

## Deviations from the source

* **Sections 9.2.3 and 11.3** (reading). The analysis is for (9.45) in the
  stated mesh-scaled time-step regime. The analysis of boundary-reweighted
  and inexact iterative solvers is separate.
-/

open Matrix MeasureTheory Module SobolevMultiIndex TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter04 Chapter08 Chapter09 Chapter10

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "V" => FlowSpace 2
local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
local notation "G" => rectangularCavity L H
local notation "BD" => rectangularCavityBoundaryData hL hH

private theorem cavityNodalLSC_bounded (L H : ℝ) :
    Bornology.IsBounded (rectangularCavity L H : Set V) :=
  (rectangularCavityBoundaryData
    (lt_max_of_lt_right zero_lt_one : 0 < max L 1)
    (lt_max_of_lt_right zero_lt_one : 0 < max H 1)).isBounded.subset
    (fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans_le (le_max_left _ _)⟩,
      ⟨hx.2.1, hx.2.2.trans_le (le_max_left _ _)⟩⟩)

local instance cavityNodalLSCMeasureFinite :
    IsFiniteMeasure (volume.restrict (rectangularCavity L H : Set V)) :=
  isFiniteMeasure_restrict.mpr (cavityNodalLSC_bounded L H).measure_lt_top.ne

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
  PoissonRectangleQ1Mesh.tensorNodeFintype

attribute [local instance] cavityQ2FreeNodeFintype cavityQ2FreeNodeDecidableEq

local instance cavityNodalLSCVertexDecidableEq {I : Type*}
    (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I) : DecidableEq M.Vertex :=
  Classical.decEq _

section Assembled

variable {I : Type} [Finite I] (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I)
  (R : PoissonRectangleSideRefinement M) (heating : CavityHeating) (anchor : M.Vertex)

local notation "Xh" => stokesRectangleQ2VelocitySpace M
local notation "Ph" => stokesRectangleQ1MeanZero M
local notation "Sh" => cavityFittedTemperatureSpace M hL hH heating
local notation "φ" => cavityQ2NodalVelocityBasis hL hH M R
local notation "ψ" => stokesFittedTaylorHoodPressureBasis M anchor
local notation "χ" => cavityFittedTemperatureBasis M hL hH heating
local notation "E" => cavityL4Embedding hL hH
local notation "υ" => CavityQ2FreeNode M × Fin 2
local notation "p" => {v : M.Vertex // v ≠ anchor}
local notation "τ" => Fin (finrank ℝ Sh)
local notation "B" => mixedStokesDivergence G φ ψ

/-- The diagonal of the actual conforming nodal velocity mass is the
velocity weight in the practical LSC pressure stage. -/
def cavityQ2NodalLSCWeight : Matrix υ υ ℝ :=
  diagonal (unsteadyVelocityMass G φ).diag

/-- The assembled cavity increment matrix in the physical nodal
velocity coordinates and the given mean-zero pressure gauge. -/
def cavityQ2NodalBoussinesqMatrix (D : BoussinesqStepData (rectangularCavity L H)) :
    Matrix ((υ ⊕ p) ⊕ τ) ((υ ⊕ p) ⊕ τ) ℝ :=
  boussinesqBlockMatrix E D Xh Ph Sh φ ψ χ

/-- The triangular cavity preconditioner with diagonal-mass LSC in
the same physical nodal velocity coordinates as the increment matrix. -/
def cavityQ2NodalLSCPreconditioner (D : BoussinesqStepData (rectangularCavity L H)) :
    Matrix ((υ ⊕ p) ⊕ τ) ((υ ⊕ p) ⊕ τ) ℝ :=
  let F := boussinesqVelocityMatrix E D Xh φ
  boussinesqTriangularApproximation F B ((D.step / 2) • equation_11_29 Xh Sh φ χ D)
    (boussinesqTemperatureMatrix E D Sh χ)
    (leastSquaresCommutatorPreconditioner (cavityQ2NodalLSCWeight hL hH M R) F B)

variable [Nontrivial I]

set_option synthInstance.maxHeartbeats 200000 in
-- The two change-of-basis tests share the same physical pressure carrier.
/-- The pressure transpose retains full rank on the physical mean-zero
gauge after choosing the conforming nodal velocity basis. -/
theorem cavityQ2NodalDivergence_transpose_injective {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hshape : ∀ i, (M.cells i).aspect ≤ ρ) :
    Function.Injective Bᵀ.mulVec := by
  let φ₀ := stokesFittedTaylorHoodVelocityBasis M
  let B₀ := mixedStokesDivergence G φ₀ ψ
  have hB₀ : Function.Injective B₀ᵀ.mulVec :=
    cavityFittedTaylorHood_transpose_injective hL hH M R hρ hshape anchor
  apply (Matrix.mulVecLin Bᵀ).ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro q hq
  have hker := (discretePressureKernel_iff_transpose_mulVec G φ ψ q).mpr hq
  have hz := (discretePressureKernel_iff_transpose_mulVec G φ₀ ψ q).mp hker
  exact hB₀ (hz.trans (mulVec_zero _).symm)

set_option synthInstance.maxHeartbeats 300000 in
-- The assembled fields carry three independent coefficient types.
set_option maxHeartbeats 4200000 in
-- Apply the physical momentum and exact thermal block estimates.
/-- A stiffness bound in the nodal diagonal metric gives the explicit
step criterion for the full exact-block cavity LSC spectrum. -/
theorem cavityQ2NodalLSC_spectrum_of_stiffness_le
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (D : BoussinesqStepData (rectangularCavity L H)) (W : EnclosedPCDWind BD)
    (hw : ∀ i, fn (D.wind i) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x i)
    (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity)
    {a κ : ℝ} (ha : 0 ≤ a) (hκ : 1 ≤ κ)
    (hstiff : ∀ x, energy (mixedStokesStiffness G φ) x ≤
      a * energy (cavityQ2NodalLSCWeight hL hH M R) x)
    (hstep : D.step * (D.viscosity * a + ‖W.toLp‖ * (√a * √(25 / 16))) ≤ κ / 2 - 25 / 8) :
    IsUnit (cavityQ2NodalLSCPreconditioner hL hH M R heating anchor D) ∧
      ∀ z ∈ spectrum ℂ (complexify (cavityQ2NodalBoussinesqMatrix hL hH M R heating anchor D *
        (cavityQ2NodalLSCPreconditioner hL hH M R heating anchor D)⁻¹)),
        κ⁻¹ ^ 2 ≤ ‖z‖ ∧ ‖z‖ ≤ κ := by
  let T := cavityQ2NodalLSCWeight hL hH M R
  let F := boussinesqVelocityMatrix E D Xh φ
  let U := (D.step / 2) • equation_11_29 Xh Sh φ χ D
  let Ht := boussinesqTemperatureMatrix E D Sh χ
  let P := leastSquaresCommutatorPreconditioner T F B
  let tr := rectangularCavity_traceFamily hL hH
  have hd := rectangularCavity_hasSmoothDensity hL hH
  have hT : T.PosDef := posDef_diagonal_iff.mpr fun i =>
    (unsteadyVelocityMass_posDef G φ).diag_pos (i := i)
  have hA : (mixedStokesStiffness G φ).PosDef :=
    stokesMatrixForms_velocity_posDef_of_zeroTrace G (cavityNodalLSC_bounded L H) φ ψ 0
      (fun u i => (u.property i).2)
  have hm := cavityQ2NodalVelocityMass_diagonalBounds hL hH M R
  obtain ⟨hcoer, hcont⟩ := boussinesqVelocityMatrix_enclosed_mass_energy φ E D tr hd W hw hT hA
    (m := 1 / 4) (M := 25 / 16) (by norm_num) ha hk hν hm hstiff
  let η := 2 * (1 / 4 : ℝ)
  let Λ := 2 * (25 / 16 : ℝ) +
    D.step * (D.viscosity * a + ‖W.toLp‖ * (√a * √(25 / 16)))
  have hη : 0 < η := by norm_num [η]
  have hΛ : 0 < Λ := by dsimp only [Λ]; positivity
  have hκ' : 0 < κ := zero_lt_one.trans_le hκ
  have hratio : Λ ≤ η * κ := by dsimp only [η, Λ]; linarith only [hstep]
  have hquot : κ⁻¹ ≤ η / Λ := by
    apply (le_div_iff₀ hΛ).mpr
    exact (inv_mul_le_iff₀ hκ').mpr (by simpa only [mul_comm] using hratio)
  have hunit : κ⁻¹ ^ 2 ≤ 1 := by
    simpa only [one_pow] using
      pow_le_pow_left₀ (inv_nonneg.mpr hκ'.le) (inv_le_one_of_one_le₀ hκ) 2
  have hinner : κ⁻¹ ^ 2 ≤ η * (η / Λ ^ 2) := by
    calc
      _ ≤ (η / Λ) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hκ'.le) hquot 2
      _ = _ := by rw [div_pow]; ring
  have houter : Λ / η ≤ κ := (div_le_iff₀ hη).mpr (by simpa only [mul_comm] using hratio)
  have hFpos (x : υ → ℝ) (hx : x ≠ 0) : 0 < energy F x := by
    have hTx : 0 < energy T x := by simpa only [star_trivial] using hT.dotProduct_mulVec_pos hx
    exact (mul_pos hη hTx).trans_le (hcoer x)
  have hF : IsUnit F := by
    apply isUnit_of_posDef_hermitianPart
    apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos _).mpr
    simpa only [star_trivial, RCLike.re_to_real] using hFpos
  have hB := cavityQ2NodalDivergence_transpose_injective hL hH M R anchor hρ hshape
  have hP : IsUnit P := (leastSquaresCommutator_factors_of_injective hT B hB hFpos).2.2
  have hHeat : IsUnit Ht := boussinesqTemperatureMatrix_isUnit Sh χ E D hε hk (fun x => by
    change 0 ≤ x ⬝ᵥ (Matrix.of (fun i j =>
      boussinesqTemperatureConvection G E D.wind (χ j) (χ i)) *ᵥ x)
    rw [boussinesq_basis_form_pair χ (boussinesqTemperatureConvection G E D.wind) x x,
      boussinesqTemperatureConvection_enclosed_self E D.wind W tr hd hw])
  refine ⟨boussinesqTriangularApproximation_isUnit F B U Ht P hF hP hHeat, fun z hz => ?_⟩
  change z ∈ spectrum ℂ (complexify (boussinesqBlockMatrix E D Xh Ph Sh φ ψ χ *
    (boussinesqTriangularApproximation F B U Ht P)⁻¹)) at hz
  rw [boussinesqBlockMatrix_eq_systemMatrix] at hz
  change z ∈ spectrum ℂ (complexify
    (boussinesqSystemMatrix F B U Ht * (boussinesqTriangularApproximation F B U Ht P)⁻¹)) at hz
  have hroot := (mem_spectrum_complexify_iff _ z).mp hz
  rw [boussinesq_rightPreconditioned_charpoly F B U Ht P hF hP hHeat,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, Polynomial.IsRoot.def, Polynomial.eval_mul] at hroot
  rcases mul_eq_zero.mp hroot with hf | ht
  · have hzFluid : z ∈ spectrum ℂ (complexify
        (navierStokesSystemMatrix F B 0 * (navierStokesBlockTriangular F B P)⁻¹)) :=
      (mem_spectrum_complexify_iff _ z).mpr hf
    obtain ⟨hl, hu⟩ := leastSquaresCommutator_spectrum_annulus hT B hB hη hΛ hcoer hcont hzFluid
    exact ⟨(le_min hunit hinner).trans hl, hu.trans (max_le hκ houter)⟩
  · rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at ht
    have hz₁ : z = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ht)
    rw [hz₁, norm_one]
    exact ⟨hunit, hκ⟩

end Assembled

set_option synthInstance.maxHeartbeats 300000 in
-- The physical nodal index type varies with the fitted mesh.
set_option maxHeartbeats 2800000 in
-- Choose the common inverse constant before selecting a mesh and a time step.
/-- For a shape-regular quasi-uniform fitted family the full exact-block
nodal LSC spectrum has a common annulus under the displayed physical
time-step condition. The diffusion term scales as $k
u/h^2$ and the
transport term as $k|w|_infty/h$. -/
theorem cavityQ2NodalLSC_spectrum_family
    {J : Type*} {K : J → Type} [∀ j, Fintype (K j)] [∀ j, Nontrivial (K j)]
    (N : ∀ j, PoissonRectangleQ1Mesh (rectangularCavity L H) (K j))
    (S : ∀ j, PoissonRectangleSideRefinement (N j))
    (hshape : definition_1_18 (fun j => (N j).cells)) {δ : ℝ} (hδ : 0 < δ)
    (hquasi : ∀ j i, δ * (N j).meshSize ≤ ((N j).cells i).size) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : ℝ), 1 ≤ κ → ∀ j
      (heating : CavityHeating) (anchor : (N j).Vertex)
      (D : BoussinesqStepData (rectangularCavity L H)) (W : EnclosedPCDWind BD),
      (∀ i, fn (D.wind i) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x i) →
      0 ≤ D.step → 0 ≤ D.viscosity → 0 ≤ D.diffusivity →
      let r := C / (N j).meshSize
      (25 / 16) * D.step * (D.viscosity * r ^ 2 + ‖W.toLp‖ * r) ≤ κ / 2 - 25 / 8 →
      IsUnit (cavityQ2NodalLSCPreconditioner hL hH (N j) (S j) heating anchor D) ∧
        ∀ z ∈ spectrum ℂ
          (complexify (cavityQ2NodalBoussinesqMatrix hL hH (N j) (S j) heating anchor D *
            (cavityQ2NodalLSCPreconditioner hL hH (N j) (S j) heating anchor D)⁻¹)),
          κ⁻¹ ^ 2 ≤ ‖z‖ ∧ ‖z‖ ≤ κ := by
  obtain ⟨C, hC, hinv⟩ := cavityQ2NodalVelocity_inverse_family hL hH N S hshape hδ hquasi
  obtain ⟨ρ₀, hρ₀⟩ := hshape
  let ρ := max 1 ρ₀
  have hρ : 1 ≤ ρ := le_max_left _ _
  refine ⟨C, hC, fun κ hκ j heating anchor D W hw hk hν hε => ?_⟩
  intro r hstep
  let a := (25 / 16) * r ^ 2
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hr : 0 ≤ r := div_nonneg hC (poissonRectangleMeshSize_pos (N j)).le
  have hsqrt : √a * √(25 / 16) = (25 / 16) * r := by
    dsimp only [a]
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 25 / 16 by norm_num), Real.sqrt_sq hr]
    calc
      _ = (√(25 / 16 : ℝ)) ^ 2 * r := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 25 / 16)]
  have hstep' : D.step * (D.viscosity * a + ‖W.toLp‖ * (√a * √(25 / 16))) ≤
      κ / 2 - 25 / 8 := by
    rw [hsqrt]
    calc
      _ = (25 / 16) * D.step * (D.viscosity * r ^ 2 + ‖W.toLp‖ * r) := by dsimp only [a]; ring
      _ ≤ _ := hstep
  exact cavityQ2NodalLSC_spectrum_of_stiffness_le hL hH (N j) (S j) heating anchor hρ
    (fun i => (hρ₀ j i).2.trans (le_max_right _ _)) D W hw hk hν hε ha hκ
    (fun x => (hinv j x).2) hstep'

set_option maxHeartbeats 3500000 in
-- The physical step condition is obtained from the common cell-size bound.
/-- With a common bound on viscosity and wind magnitude, steps no larger
than a common multiple of $h^2$ give a uniform full-matrix spectral annulus
for the exact-block nodal LSC candidate. -/
theorem cavityQ2NodalLSC_spectrum_quadraticStep
    {J : Type*} {K : J → Type} [∀ j, Fintype (K j)] [∀ j, Nontrivial (K j)]
    (N : ∀ j, PoissonRectangleQ1Mesh (rectangularCavity L H) (K j))
    (S : ∀ j, PoissonRectangleSideRefinement (N j))
    (hshape : definition_1_18 (fun j => (N j).cells)) {δ : ℝ} (hδ : 0 < δ)
    (hquasi : ∀ j i, δ * (N j).meshSize ≤ ((N j).cells i).size)
    {νmax Wmax σ : ℝ} (hνmax : 0 ≤ νmax) (hWmax : 0 ≤ Wmax) (hσ : 0 ≤ σ) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ j (heating : CavityHeating) (anchor : (N j).Vertex)
      (D : BoussinesqStepData (rectangularCavity L H)) (W : EnclosedPCDWind BD),
      (∀ i, fn (D.wind i) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x i) →
      0 ≤ D.step → D.step ≤ σ * (N j).meshSize ^ 2 →
      0 ≤ D.viscosity → D.viscosity ≤ νmax → 0 ≤ D.diffusivity → ‖W.toLp‖ ≤ Wmax →
      IsUnit (cavityQ2NodalLSCPreconditioner hL hH (N j) (S j) heating anchor D) ∧
        ∀ z ∈ spectrum ℂ
          (complexify (cavityQ2NodalBoussinesqMatrix hL hH (N j) (S j) heating anchor D *
            (cavityQ2NodalLSCPreconditioner hL hH (N j) (S j) heating anchor D)⁻¹)),
          κ⁻¹ ^ 2 ≤ ‖z‖ ∧ ‖z‖ ≤ κ := by
  obtain ⟨C, hC, hspec⟩ := cavityQ2NodalLSC_spectrum_family hL hH N S hshape hδ hquasi
  let b := νmax * C ^ 2 + Wmax * C * max L H
  let κ := 25 / 4 + (25 / 8) * (σ * b)
  have hκ : 1 ≤ κ := by
    dsimp only [κ, b]
    exact (show (1 : ℝ) ≤ 25 / 4 by norm_num).trans
      (le_add_of_nonneg_right (by positivity))
  refine ⟨κ, hκ, fun j heating anchor D W hw hk hkMesh hν hνb hε hWb => ?_⟩
  let h := (N j).meshSize
  let r := C / h
  have hh : 0 < h := poissonRectangleMeshSize_pos (N j)
  have hhmax : h ≤ max L H := cavityQ2_meshSize_le hL hH (N j)
  have hr : 0 ≤ r := div_nonneg hC hh.le
  have hrSq : h ^ 2 * r ^ 2 = C ^ 2 := by dsimp only [r]; field_simp
  have hrL : h ^ 2 * r = C * h := by dsimp only [r]; field_simp
  have hcoeff : D.viscosity * r ^ 2 + ‖W.toLp‖ * r ≤ νmax * r ^ 2 + Wmax * r :=
    add_le_add (mul_le_mul_of_nonneg_right hνb (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hWb hr)
  have hprod : D.step * (D.viscosity * r ^ 2 + ‖W.toLp‖ * r) ≤ σ * b := by
    calc
      _ ≤ (σ * h ^ 2) * (νmax * r ^ 2 + Wmax * r) :=
        mul_le_mul hkMesh hcoeff (by positivity) (mul_nonneg hσ (sq_nonneg _))
      _ = σ * (νmax * (h ^ 2 * r ^ 2) + Wmax * (h ^ 2 * r)) := by ring
      _ = σ * (νmax * C ^ 2 + Wmax * C * h) := by rw [hrSq, hrL, mul_assoc Wmax C h]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hhmax (mul_nonneg hWmax hC))) hσ
  have hstep : (25 / 16) * D.step * (D.viscosity * r ^ 2 + ‖W.toLp‖ * r) ≤
      κ / 2 - 25 / 8 := by
    calc
      _ = (25 / 16) * (D.step * (D.viscosity * r ^ 2 + ‖W.toLp‖ * r)) := by ring
      _ ≤ (25 / 16) * (σ * b) := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = _ := by dsimp only [κ]; ring
  exact hspec κ hκ j heating anchor D W hw hk hν hε hstep

end

end ElmanSilvesterWathen.Chapter11
