/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonRectangleRefinement
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedTaylorHoodSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityConductiveEnergy

/-! # The fitted rectangular Boussinesq mass–Oseen step -/

open ContinuousLinearMap MeasureTheory Set SobolevMultiIndex TopologicalSpace Matrix Module
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter04 Chapter10
open Chapter08 (NavierStokesL4Embedding navierStokesConvection navierStokesConvection_apply)

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "V" => FlowSpace 2
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

variable {L H : ℝ}

local notation "G" => rectangularCavity L H

private theorem cavity_bounded : Bornology.IsBounded (G : Set V) :=
  (rectangularCavityBoundaryData
    (lt_max_of_lt_right zero_lt_one : 0 < max L 1)
    (lt_max_of_lt_right zero_lt_one : 0 < max H 1)).isBounded.subset
    (fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans_le (le_max_left _ _)⟩,
      ⟨hx.2.1, hx.2.2.trans_le (le_max_left _ _)⟩⟩)

local instance : IsFiniteMeasure (volume.restrict (G : Set V)) :=
  isFiniteMeasure_restrict.mpr (cavity_bounded (L := L) (H := H)).measure_lt_top.ne

private theorem cavity_convex : Convex ℝ (G : Set V) :=
  ((convex_Ioo 0 L).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
    ((convex_Ioo 0 H).linear_preimage (EuclideanSpace.proj 1).toLinearMap)

private theorem cavity_center_mem (hL : 0 < L) (hH : 0 < H) :
    planeVector (L / 2) (H / 2) ∈ (G : Set V) := by
  change planeVector _ _ 0 ∈ Ioo 0 L ∧ planeVector _ _ 1 ∈ Ioo 0 H
  simp only [planeVector_zero_coord, planeVector_one_coord, mem_Ioo]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem cavity_nonempty (hL : 0 < L) (hH : 0 < H) : (G : Set V).Nonempty :=
  ⟨_, cavity_center_mem hL hH⟩

private theorem cavity_regularOpen (hL : 0 < L) (hH : 0 < H) :
    interior (closure (G : Set V)) = (G : Set V) := by
  have hi := (rectangularCavity L H).isOpen.interior_eq
  exact (cavity_convex.interior_closure_eq_interior_of_nonempty_interior
    (hi.symm ▸ cavity_nonempty hL hH)).trans hi

variable {I : Type*}
variable (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
  PoissonRectangleQ1Mesh.tensorNodeFintype

local instance (mesh : PoissonRectangleQ1Mesh G I) : DecidableEq mesh.Vertex :=
  Classical.decEq _

/-- The assembled biquadratic heat space on the velocity mesh, with homogeneous
physical trace on the hot and cold walls. The insulated walls have free trace. -/
def cavityFittedTemperatureSpace (M : PoissonRectangleQ1Mesh G I) (hL : 0 < L) (hH : 0 < H)
    (heating : CavityHeating) : Submodule ℝ (BoussinesqTemperature G) :=
  M.tensorSpace G₂ ⊓ cavityTemperatureTests hL hH heating

/-- A fitted temperature increment has homogeneous trace on the essential walls. -/
theorem mem_cavityFittedTemperatureSpace (hL : 0 < L) (hH : 0 < H) (heating : CavityHeating)
    (θ : BoussinesqTemperature G) :
    θ ∈ cavityFittedTemperatureSpace M hL hH heating ↔
      θ ∈ M.tensorSpace G₂ ∧ cavityTemperatureTrace hL hH heating θ = 0 :=
  Iff.rfl

/-- A basis of the fitted $Q_2$ space subject to the thermal Dirichlet condition. -/
def cavityFittedTemperatureBasis [Finite I] (hL : 0 < L) (hH : 0 < H) (heating : CavityHeating) :
    Basis (Fin (finrank ℝ (cavityFittedTemperatureSpace M hL hH heating))) ℝ
      (cavityFittedTemperatureSpace M hL hH heating) := by
  let : FiniteDimensional ℝ (M.tensorSpace G₂) := (M.tensorNodalInterpolation G₂).finiteDimensional
  let : FiniteDimensional ℝ (cavityFittedTemperatureSpace M hL hH heating) :=
    Submodule.finiteDimensional_of_le inf_le_left
  exact Module.finBasis ℝ _

private theorem tensorInterpolate_coordinateAffine (T : PoissonRectangle) (i : Fin 2)
    (c a : ℝ) :
    T.tensorInterpolate (G₂).axis (fun x => c + a * x i) = fun x => c + a * x i := by
  let d := (![T.width / 2, T.height / 2] : Fin 2 → ℝ) i
  let q : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (c + a * T.center i) + MvPolynomial.C (a * d) * MvPolynomial.X i
  have hq : q.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simpa only [MvPolynomial.totalDegree_C] using (show 0 ≤ (2 : ℕ) from Nat.zero_le _)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
        decide)
  have he : T.pullback (fun x => c + a * x i) =
      fun x => MvPolynomial.eval (fun j => x j) q := by
    funext x
    simp only [PoissonRectangle.pullback, PiLp.add_apply, PoissonRectangle.linearPart_apply,
      q, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    dsimp only [d]
    ring
  funext x
  change poissonReferenceTensor (G₂).axis (T.pullback (fun y => c + a * y i))
    (T.linearPart.symm (x - T.center)) = _
  rw [he, poissonReferenceTensor_reproduces (G₂).injective q hq]
  have hp := congrFun he (T.linearPart.symm (x - T.center))
  rw [← hp]
  simp [PoissonRectangle.pullback]

private theorem cavityTemperatureProfile_tensorInterpolate (L H : ℝ)
    (T : PoissonRectangle) (heating : CavityHeating) :
    T.tensorInterpolate (G₂).axis (cavityTemperatureProfile L H heating) =
      cavityTemperatureProfile L H heating := by
  have eq (i : Fin 2) (l : ℝ) :
      conductiveTemperature i l = fun x => 1 / 2 + (-l⁻¹) * x i := by
    funext x
    unfold conductiveTemperature
    ring
  cases heating
  · rw [cavityTemperatureProfile, eq]
    exact tensorInterpolate_coordinateAffine T 1 (1 / 2) (-H⁻¹)
  · rw [cavityTemperatureProfile, eq]
    exact tensorInterpolate_coordinateAffine T 0 (1 / 2) (-L⁻¹)

/-- The physical ramp lift belongs exactly to the assembled biquadratic space. -/
theorem cavityFittedTemperatureLift_mem_tensorSpace (M : PoissonRectangleQ1Mesh G I)
    (hL : 0 < L) (hH : 0 < H) (heating : CavityHeating) (t : ℝ) :
    cavityTemperatureLift hL hH heating t ∈ M.tensorSpace G₂ := by
  let g := cavityTemperatureProfile L H heating
  let lower := SobolevMultiIndex.toLowerOrderL ℝ
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 G volume (by decide : (1 : ℕ) ≤ 2)
  have he : M.tensorInterp G₂ g = lower (cavityTemperatureProfileH2 hL hH heating) := by
    apply ext_of_fn_ae_eq
    have hg : M.tensorGlued G₂ g =ᵐ[volume.restrict (G : Set V)] g := by
      filter_upwards [ae_restrict_mem (rectangularCavity L H).isOpen.measurableSet] with x hx
      obtain ⟨K, hK⟩ := mem_iUnion.mp
        (M.triangulation.closure_eq_iUnion_closedK ▸ subset_closure hx)
      rw [M.tensorGlued_on_cell G₂ g (M.owner K) (M.triangle_in_cell K hK)]
      exact congrFun (cavityTemperatureProfile_tensorInterpolate L H (M.cells (M.owner K))
        heating) x
    exact (M.fn_tensorInterp G₂ g).trans
      (hg.trans (cavityTemperatureProfileH2_ae_eq hL hH heating).symm)
  change boundaryRamp 10 t • lower (cavityTemperatureProfileH2 hL hH heating) ∈ _
  rw [← he]
  exact (M.tensorSpace G₂).smul_mem _ (M.tensorInterp_mem G₂ g)

/-- The modes of the gauged fitted pressure basis have zero physical volume integral. -/
theorem cavityFittedPressureBasis_integral_zero [Finite I] (anchor : M.Vertex)
    (j : {v : M.Vertex // v ≠ anchor}) :
    (∫ x in (G : Set V), (stokesFittedTaylorHoodPressureBasis M anchor j : StokesPressure G) x) =
      0 :=
  (mem_stokesMeanZeroPressure G _).mp (stokesFittedTaylorHoodPressureBasis M anchor j).property.2

/-- The fitted velocity space has zero trace on the entire cavity boundary. -/
theorem cavityFittedVelocity_le_tests (hL : 0 < L) (hH : 0 < H) :
    stokesRectangleQ2VelocitySpace M ≤ cavityVelocityTests hL hH :=
  fun u hu => cavityVelocity_mem_tests_of_components_mem_zero hL hH u (fun i => (hu i).2)

variable (hL : 0 < L) (hH : 0 < H)

/-- The Taylor–Hood pressure inf–sup bound holds uniformly over whole-side
fitted meshes with at least two cells and a common bound on aspect ratios. -/
theorem cavityFittedTaylorHood_infSup (hL : 0 < L) (hH : 0 < H) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ β > 0, ∀ {J : Type} [Fintype J] [Nontrivial J]
      (A : PoissonRectangleQ1Mesh G J) (_R : PoissonRectangleSideRefinement A),
      (∀ i, (A.cells i).aspect ≤ ρ) → ∀ p : stokesRectangleQ1MeanZero A,
      β * ‖p‖ ≤ ‖(stokesPressureForm G (p : StokesPressure G)).comp
        (stokesRectangleQ2VelocitySpace A).subtypeL‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (rectangularCavity L H).isOpen _
    (cavity_center_mem hL hH)
  exact stokesRectQ2Q1UniformInfSup_starShapedBall G cavity_bounded (cavity_regularOpen hL hH)
    hr hball (fun y hy => cavity_convex.starConvex (hball hy)) hρ

set_option synthInstance.maxHeartbeats 200000 in
-- The synthesized normed structure lives on the fitted velocity subtype.
/-- The actual assembled transpose divergence is injective in the mean-zero gauge. -/
theorem cavityFittedTaylorHood_transpose_injective (hL : 0 < L) (hH : 0 < H)
    {I : Type} [Finite I] [Nontrivial I]
    (M : PoissonRectangleQ1Mesh G I) (R : PoissonRectangleSideRefinement M)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ) (anchor : M.Vertex) :
    Function.Injective (mixedStokesDivergence G (stokesFittedTaylorHoodVelocityBasis M)
      (stokesFittedTaylorHoodPressureBasis M anchor))ᵀ.mulVec := by
  let : Fintype I := Fintype.ofFinite I
  let X := stokesRectangleQ2VelocitySpace M
  let φ := stokesFittedTaylorHoodVelocityBasis M
  let ψ := stokesFittedTaylorHoodPressureBasis M anchor
  let B := mixedStokesDivergence G φ ψ
  obtain ⟨β, hβ, hstable⟩ := cavityFittedTaylorHood_infSup hL hH hρ
  change Function.Injective Bᵀ.mulVec
  apply (Matrix.mulVecLin Bᵀ).ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro q hq
  have hker := (discretePressureKernel_iff_transpose_mulVec G φ ψ q).mpr hq
  have hann := (mem_discretePressureKernel_iff G _).mp hker
  have hz : (stokesPressureForm G (ψ.equivFun.symm q : StokesPressure G)).comp X.subtypeL = 0 := by
    ext v
    exact hann v
  have h : β * ‖ψ.equivFun.symm q‖ ≤ 0 := by
    calc
      _ ≤ ‖(stokesPressureForm G (ψ.equivFun.symm q : StokesPressure G)).comp X.subtypeL‖ :=
        hstable M R ha (ψ.equivFun.symm q)
      _ = 0 := by
        rw [hz]
        exact ContinuousLinearMap.opNorm_zero
  have hp : ψ.equivFun.symm q = 0 :=
    norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hβ) (norm_nonneg _))
  exact ψ.equivFun.symm.injective (hp.trans (map_zero _).symm)

/-- Exact weak solenoidality and the full no-slip trace cancel both convection
diagonals on the physical rectangle. The scalar cancellation holds on all of
$H^1$, so the temperature may have nonzero traces on insulated walls. -/
theorem cavityFrozenConvection_self_eq_zero (w : StokesVelocity G)
    (hdiv : stokesDivergence G w = 0) (hw : w ∈ cavityVelocityTests hL hH) :
    (∀ θ, boussinesqTemperatureConvection G (cavityL4Embedding hL hH) w θ θ = 0) ∧
    (∀ u, navierStokesConvection G (cavityL4Embedding hL hH) w u u = 0) := by
  have hd := Convex.hasSmoothDensity (rectangularCavityBoundaryData hL hH).isBounded
    ((cavity_convex (L := L) (H := H))) (cavity_nonempty hL hH)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hθ := fun θ => boussinesqTemperatureConvection_self_of_zeroTrace
    (rectangularCavity_traceFamily hL hH) (cavityL4Embedding hL hH) hd w θ hdiv hw
  refine ⟨hθ, fun u => ?_⟩
  rw [navierStokesConvection_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [← boussinesqTemperatureConvection_apply]
    exact hθ (u i)

private theorem basis_gram_quadratic {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {W : Submodule ℝ Y} {n : Type*} [Fintype n] (φ : Basis n ℝ W)
    (a : Y →L[ℝ] Y →L[ℝ] ℝ) (x : n → ℝ) :
    x ⬝ᵥ (Matrix.of (fun i j => a (φ j) (φ i)) *ᵥ x) =
      a (φ.equivFun.symm x) (φ.equivFun.symm x) := by
  have hx : (φ.equivFun.symm x : Y) = ∑ i, x i • (φ i : Y) := by
    change W.subtype (φ.equivFun.symm x) = _
    rw [φ.equivFun_symm_apply, map_sum]
    simp
  rw [hx]
  simp only [dotProduct, mulVec, Matrix.of_apply, map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

set_option synthInstance.maxHeartbeats 200000 in
-- Infer the normed Sobolev space across the coefficient and weak forms.
/-- The assembled mass–Oseen momentum block is quadratically positive. The
mass gives strict positivity even at zero viscosity. -/
theorem boussinesqVelocityMatrix_quadratic_pos_of_convection_self_eq_zero
    {Ω : Opens V} {n : Type*} [Fintype n] {X : Submodule ℝ (StokesVelocity Ω)}
    (φ : Basis n ℝ X) (E : NavierStokesL4Embedding Ω) (D : BoussinesqStepData Ω)
    (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity)
    (hw : ∀ u : X, navierStokesConvection Ω E D.wind u u = 0) {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (boussinesqVelocityMatrix E D X φ *ᵥ x) := by
  change 0 < x ⬝ᵥ (Matrix.of (fun i j => D.velocityOperator E (φ j) (φ i)) *ᵥ x)
  rw [basis_gram_quadratic φ (D.velocityOperator E) x]
  let u := φ.equivFun.symm x
  have hu : (u : StokesVelocity Ω) ≠ 0 := by
    intro he
    have hu0 : φ.equivFun.symm x = 0 := Subtype.ext he
    exact hx (φ.equivFun.symm.injective (hu0.trans (map_zero _).symm))
  have hm : 0 < boussinesqVelocityMass Ω u u := by
    change 0 < ⟪velocityToL2 Ω u, velocityToL2 Ω u⟫_ℝ
    exact real_inner_self_pos.mpr (fun he => hu ((Chapter10.velocityToL2_injective Ω)
      (he.trans (map_zero _).symm)))
  have hd := stokesVelocityForm_self_nonneg Ω (u : StokesVelocity Ω)
  change 0 < D.velocityOperator E u u
  simp only [BoussinesqStepData.velocityOperator, add_apply,
    smul_apply, smul_eq_mul, hw u, mul_zero, add_zero]
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hm) (mul_nonneg (mul_nonneg hν hk) hd)

section System

variable {J : Type} [Finite J] (A : PoissonRectangleQ1Mesh (rectangularCavity L H) J)
variable (heating : CavityHeating) (anchor : A.Vertex)
variable (D : BoussinesqStepData (rectangularCavity L H))

local notation "Xh" => stokesRectangleQ2VelocitySpace A
local notation "Ph" => stokesRectangleQ1MeanZero A
local notation "Sh" => cavityFittedTemperatureSpace A hL hH heating
local notation "φ" => stokesFittedTaylorHoodVelocityBasis A
local notation "ψ" => stokesFittedTaylorHoodPressureBasis A anchor
local notation "χ" => cavityFittedTemperatureBasis A hL hH heating
local notation "E" => cavityL4Embedding hL hH
local notation "UIndex" => Fin (finrank ℝ Xh)
local notation "PIndex" => {v : A.Vertex // v ≠ anchor}
local notation "TIndex" => Fin (finrank ℝ Sh)

/-- The matrix in (11.27) on the physical enclosed $Q_2$–$Q_1$–$Q_2$ spaces,
using the mean-zero volume gauge and the two selected thermal Dirichlet walls. -/
def cavityFittedBoussinesqMatrix (D : BoussinesqStepData G) :
    Matrix ((UIndex ⊕ PIndex) ⊕ TIndex) ((UIndex ⊕ PIndex) ⊕ TIndex) ℝ :=
  boussinesqBlockMatrix E D Xh Ph Sh φ ψ χ

variable [nontriv : Nontrivial J]

include nontriv

set_option synthInstance.maxHeartbeats 200000 in
-- Infer the coefficient instances from the three fitted spaces.
set_option maxHeartbeats 1200000 in
-- The three assembled blocks carry distinct Sobolev and coordinate types.
/-- **Equations (11.27)–(11.29)** of [elman2014finite] in the fitted rectangular
cavity. For an exactly divergence-free no-slip frozen wind, the actual
mean-zero pressure increment matrix is nonsingular, with the buoyancy block
present. The heat block is independent of the velocity and pressure increments. -/
theorem boussinesqCavityDiscreteStability (R : PoissonRectangleSideRefinement A)
    {ρ : ℝ} (hρ : 1 ≤ ρ)
    (ha : ∀ i, (A.cells i).aspect ≤ ρ)
    (hk : 0 < D.step) (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity)
    (hdiv : stokesDivergence G D.wind = 0) (hw : D.wind ∈ cavityVelocityTests hL hH) :
    IsUnit (cavityFittedBoussinesqMatrix hL hH A heating anchor D) := by
  classical
  let F := boussinesqVelocityMatrix E D Xh φ
  obtain ⟨ht, hv⟩ := cavityFrozenConvection_self_eq_zero hL hH D.wind hdiv hw
  have hFpos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (F *ᵥ x) :=
    fun _ hx => boussinesqVelocityMatrix_quadratic_pos_of_convection_self_eq_zero φ E D
      hk.le hν (fun u => hv u) hx
  have hF : IsUnit F := by
    apply isUnit_of_posDef_hermitianPart
    apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos _).mpr
    simpa only [star_trivial, RCLike.re_to_real] using hFpos
  have hS := boussinesqSchur_isUnit hF hFpos
    (cavityFittedTaylorHood_transpose_injective hL hH A R hρ ha anchor)
  have hHeat := boussinesqTemperatureMatrix_isUnit Sh χ E D hε hk.le (fun x => by
    change 0 ≤ x ⬝ᵥ (Matrix.of (fun i j =>
      boussinesqTemperatureConvection G E D.wind (χ j) (χ i)) *ᵥ x)
    rw [basis_gram_quadratic χ (boussinesqTemperatureConvection G E D.wind) x, ht])
  unfold cavityFittedBoussinesqMatrix
  rw [boussinesqBlockMatrix_eq_systemMatrix]
  exact boussinesqSystemMatrix_isUnit _ _ _ _ hF hS hHeat

/-- In particular the actual mass–diffusion step with zero wind is nonsingular
for every positive time step and nonnegative viscosity and diffusivity. -/
theorem boussinesqCavityDiscreteStability_zeroWind (R : PoissonRectangleSideRefinement A)
    {ρ : ℝ} (hρ : 1 ≤ ρ)
    (ha : ∀ i, (A.cells i).aspect ≤ ρ)
    (hk : 0 < D.step) (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity)
    (hw : D.wind = 0) : IsUnit (cavityFittedBoussinesqMatrix hL hH A heating anchor D) :=
  boussinesqCavityDiscreteStability hL hH A heating anchor D R hρ ha hk hν hε
    (by rw [hw, map_zero]) (by rw [hw]; exact Submodule.zero_mem _)

set_option synthInstance.maxHeartbeats 200000 in
-- Infer the coefficient instances from the three fitted spaces.
set_option maxHeartbeats 1200000 in
-- The coordinate system and endpoint equations use two different trace measures.
omit nontriv in
/-- Invertibility of the physical coefficient matrix gives a unique fitted
weak endpoint with the prescribed new-time thermal wall trace. -/
theorem cavityFittedBoussinesqStep_existsUnique_of_isUnit
    (hk : 0 < D.step) (hK : IsUnit (cavityFittedBoussinesqMatrix hL hH A heating anchor D))
    (t₀ t₁ : ℝ) (hu : D.velocity ∈ Xh)
    (hθ : D.temperature ∈ A.tensorSpace G₂)
    (hθ₀ : D.temperature ∈ cavityTemperatureTrial hL hH
      (cavityTemperatureDatum hL hH heating t₀)) :
    let lt := (2 / D.step) •
      (cavityTemperatureLift hL hH heating t₁ - cavityTemperatureLift hL hH heating t₀)
    ∃! a : (UIndex → ℝ) × (PIndex → ℝ) × (TIndex → ℝ),
      let z := boussinesqIncrementCoordinates Xh Ph Sh φ ψ χ 0 lt a.1 a.2.1 a.2.2
      let u := D.velocity + D.step • z.1
      let θ := D.temperature + (D.step / 2) • z.2.2
      IsBoussinesqEndpoint E D Xh Ph Sh (cavityVelocityTests hL hH : Set (StokesVelocity G))
        (cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH heating t₁)) u z.2.1 θ ∧
        u ∈ Xh ∧ θ ∈ A.tensorSpace G₂ := by
  classical
  let lt := (2 / D.step) •
    (cavityTemperatureLift hL hH heating t₁ - cavityTemperatureLift hL hH heating t₀)
  let K := cavityFittedBoussinesqMatrix hL hH A heating anchor D
  let f := boussinesqBlockLoad E D Xh Ph Sh φ ψ χ 0 lt
  have hX := cavityFittedVelocity_le_tests A hL hH
  have hS : Sh ≤ cavityTemperatureTests hL hH heating := inf_le_right
  have hlt : lt ∈ A.tensorSpace G₂ :=
    (A.tensorSpace G₂).smul_mem _ ((A.tensorSpace G₂).sub_mem
      (cavityFittedTemperatureLift_mem_tensorSpace A hL hH heating t₁)
      (cavityFittedTemperatureLift_mem_tensorSpace A hL hH heating t₀))
  have hstep (a b c) :
      let z := boussinesqIncrementCoordinates Xh Ph Sh φ ψ χ 0 lt a b c
      let u := D.velocity + D.step • z.1
      let θ := D.temperature + (D.step / 2) • z.2.2
      (IsBoussinesqEndpoint E D Xh Ph Sh (cavityVelocityTests hL hH : Set (StokesVelocity G))
        (cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH heating t₁)) u z.2.1 θ ∧
        u ∈ Xh ∧ θ ∈ A.tensorSpace G₂) ↔
        K *ᵥ Sum.elim (Sum.elim a b) c = f := by
    have he := equation_11_27_cavity hL hH heating t₀ t₁ D hk (hX hu) hθ₀ Xh Ph Sh hX hS
      φ ψ χ a b c
    have huu : D.velocity + D.step • (0 + ((φ).equivFun.symm a : StokesVelocity G)) ∈ Xh :=
      (Xh).add_mem hu ((Xh).smul_mem _
        ((Xh).add_mem (Xh).zero_mem ((φ).equivFun.symm a).property))
    have htt : D.temperature + (D.step / 2) •
        (lt + ((χ).equivFun.symm c : BoussinesqTemperature G)) ∈ A.tensorSpace G₂ :=
      (A.tensorSpace G₂).add_mem hθ ((A.tensorSpace G₂).smul_mem _
        ((A.tensorSpace G₂).add_mem hlt ((χ).equivFun.symm c).property.1))
    constructor
    · intro h
      simpa only [K, f, cavityFittedBoussinesqMatrix, boussinesqBlockMatrix_eq_systemMatrix]
        using he.mp h.1
    · intro h
      refine ⟨he.mpr ?_, huu, htt⟩
      simpa only [K, f, cavityFittedBoussinesqMatrix, boussinesqBlockMatrix_eq_systemMatrix]
        using h
  let x := K⁻¹ *ᵥ f
  have hx : K *ᵥ x = f := mulVec_nonsing_inv_mulVec hK f
  let a := fun i => x (Sum.inl (Sum.inl i))
  let b := fun j => x (Sum.inl (Sum.inr j))
  let c := fun l => x (Sum.inr l)
  have hsplit : Sum.elim (Sum.elim a b) c = x := by
    funext i
    rcases i with (i | j) | l <;> rfl
  refine ⟨(a, b, c), (hstep a b c).mpr (hsplit.symm ▸ hx), ?_⟩
  rintro ⟨a', b', c'⟩ hy
  have hy' := (hstep a' b' c').mp hy
  have he := (mulVec_injective_iff_isUnit.mpr hK) (hy'.trans hx.symm)
  exact Prod.ext (funext fun i => congrFun he (Sum.inl (Sum.inl i)))
    (Prod.ext (funext fun j => congrFun he (Sum.inl (Sum.inr j)))
      (funext fun l => congrFun he (Sum.inr l)))

set_option synthInstance.maxHeartbeats 200000 in
-- Infer the coefficient instances from the three fitted spaces.
set_option maxHeartbeats 1200000 in
-- The coordinate system and endpoint equations use two different trace measures.
/-- The nonsingular increment system supplies a unique fitted step with the
ramped physical thermal trace at the new time. The weak momentum, continuity,
and heat rows are tested on the three fitted spaces. -/
theorem cavityFittedBoussinesqStep_existsUnique (R : PoissonRectangleSideRefinement A)
    {ρ : ℝ} (hρ : 1 ≤ ρ)
    (ha : ∀ i, (A.cells i).aspect ≤ ρ)
    (hk : 0 < D.step) (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity)
    (hdiv : stokesDivergence G D.wind = 0) (hw : D.wind ∈ cavityVelocityTests hL hH)
    (t₀ t₁ : ℝ) (hu : D.velocity ∈ Xh)
    (hθ : D.temperature ∈ A.tensorSpace G₂)
    (hθ₀ : D.temperature ∈ cavityTemperatureTrial hL hH
      (cavityTemperatureDatum hL hH heating t₀)) :
    let lt := (2 / D.step) •
      (cavityTemperatureLift hL hH heating t₁ - cavityTemperatureLift hL hH heating t₀)
    ∃! a : (UIndex → ℝ) × (PIndex → ℝ) × (TIndex → ℝ),
      let z := boussinesqIncrementCoordinates Xh Ph Sh φ ψ χ 0 lt a.1 a.2.1 a.2.2
      let u := D.velocity + D.step • z.1
      let θ := D.temperature + (D.step / 2) • z.2.2
      IsBoussinesqEndpoint E D Xh Ph Sh (cavityVelocityTests hL hH : Set (StokesVelocity G))
        (cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH heating t₁)) u z.2.1 θ ∧
        u ∈ Xh ∧ θ ∈ A.tensorSpace G₂ :=
  cavityFittedBoussinesqStep_existsUnique_of_isUnit hL hH A heating anchor D hk
    (boussinesqCavityDiscreteStability hL hH A heating anchor D R hρ ha hk hν hε hdiv hw)
    t₀ t₁ hu hθ hθ₀

end System

section TwoSquares

private def cavityTwoSquareCell (right : Bool) : PoissonRectangle :=
  ⟨planeVector (if right then 3 / 2 else 1 / 2) (1 / 2), 1, 1, by norm_num, by norm_num⟩

private theorem cavityTwoSquare_left (x : V) :
    x ∈ closure ((cavityTwoSquareCell false).cell : Set V) ↔
      x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1 := by
  rw [PoissonRectangle.mem_closure_cell_iff_coords, Fin.forall_fin_two]
  norm_num [cavityTwoSquareCell, PoissonRectangle.coordLower, PoissonRectangle.coordUpper,
    planeVector_zero_coord, planeVector_one_coord]

private theorem cavityTwoSquare_right (x : V) :
    x ∈ closure ((cavityTwoSquareCell true).cell : Set V) ↔
      x 0 ∈ Icc 1 2 ∧ x 1 ∈ Icc 0 1 := by
  rw [PoissonRectangle.mem_closure_cell_iff_coords, Fin.forall_fin_two]
  norm_num [cavityTwoSquareCell, PoissonRectangle.coordLower, PoissonRectangle.coordUpper,
    planeVector_zero_coord, planeVector_one_coord]

private def cavityTwoSquarePartition : PoissonRectanglePartition (rectangularCavity 2 1) Bool :=
  PoissonRectanglePartition.ofFitted cavityTwoSquareCell (by
    have h : Disjoint ((cavityTwoSquareCell false).cell : Set V)
        ((cavityTwoSquareCell true).cell : Set V) := by
      rw [Set.disjoint_left]
      intro x hx hy
      rw [PoissonRectangle.cell, EuclideanSpace.mem_rect] at hx hy
      norm_num [cavityTwoSquareCell, planeVector_zero_coord, planeVector_one_coord] at hx hy
      exact (not_lt_of_ge hy.1.le) hx.2.1
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact h
    · exact h.symm
    · exact (hij rfl).elim) (by
    have hc : (⋃ i, closure ((cavityTwoSquareCell i).cell : Set V)) =
        closure (rectangularCavity 2 1 : Set V) := by
      ext x
      rw [closure_rectangularCavity (by norm_num) (by norm_num)]
      simp only [mem_iUnion, Bool.exists_bool, cavityTwoSquare_left, cavityTwoSquare_right,
        Set.mem_ofPred_eq, mem_Icc]
      constructor
      · rintro (⟨⟨h₀, h₁⟩, hy⟩ | ⟨⟨h₁, h₂⟩, hy⟩)
        · exact ⟨⟨h₀, h₁.trans (by norm_num)⟩, hy⟩
        · exact ⟨⟨(by norm_num : (0 : ℝ) ≤ 1).trans h₁, h₂⟩, hy⟩
      · rintro ⟨⟨h₀, h₂⟩, hy⟩
        rcases le_total (x 0) 1 with h | h
        · exact Or.inl ⟨⟨h₀, h⟩, hy⟩
        · exact Or.inr ⟨⟨h, h₂⟩, hy⟩
    rw [hc, cavity_regularOpen (by norm_num) (by norm_num)])

private theorem cavityTwoSquare_edge_vertices :
    (cavityTwoSquareCell false).vertex (PoissonRectangle.edgeStart 1) = planeVector 1 0 ∧
    (cavityTwoSquareCell false).vertex (PoissonRectangle.edgeEnd 1) = planeVector 1 1 ∧
    (cavityTwoSquareCell true).vertex (PoissonRectangle.edgeStart 3) = planeVector 1 0 ∧
    (cavityTwoSquareCell true).vertex (PoissonRectangle.edgeEnd 3) = planeVector 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    norm_num [cavityTwoSquareCell, PoissonRectangle.vertex, PoissonRectangle.refVertex,
      PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd, PoissonRectangle.linearPart_apply,
      PiLp.add_apply, poissonReferenceTensorNode, Approximation.TensorLagrange.node,
      quadrilateralVertexIndex, q1Axis, planeVector_zero_coord, planeVector_one_coord]

private theorem cavityTwoSquare_faceToFace : cavityTwoSquarePartition.FaceToFace := by
  have h₀ := cavityTwoSquare_edge_vertices.1
  have h₁ := cavityTwoSquare_edge_vertices.2.1
  have h₂ := cavityTwoSquare_edge_vertices.2.2.1
  have h₃ := cavityTwoSquare_edge_vertices.2.2.2
  have hmeet x
      (hl : x ∈ closure ((cavityTwoSquareCell false).cell : Set V))
      (hr : x ∈ closure ((cavityTwoSquareCell true).cell : Set V)) :
      x ∈ segment ℝ (planeVector 1 0) (planeVector 1 1) := by
    have hx := le_antisymm ((cavityTwoSquare_left x).mp hl).1.2
      ((cavityTwoSquare_right x).mp hr).1.1
    rw [segment_eq_image_lineMap]
    refine ⟨x 1, (cavityTwoSquare_left x).mp hl |>.2, ?_⟩
    ext i
    rw [AffineMap.lineMap_apply_module]
    fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, planeVector_zero_coord,
      planeVector_one_coord, hx]
  intro i j hij x hi hj
  change x ∈ closure ((cavityTwoSquareCell i).cell : Set V) at hi
  change x ∈ closure ((cavityTwoSquareCell j).cell : Set V) at hj
  cases i <;> cases j
  · exact (hij rfl).elim
  · refine Or.inr ⟨1, 3, h₀.trans h₂.symm, h₁.trans h₃.symm, ?_⟩
    change x ∈ (cavityTwoSquareCell false).edge 1
    rw [PoissonRectangle.edge, h₀, h₁]
    exact hmeet x hi hj
  · refine Or.inr ⟨3, 1, h₂.trans h₀.symm, h₃.trans h₁.symm, ?_⟩
    change x ∈ (cavityTwoSquareCell true).edge 3
    rw [PoissonRectangle.edge, h₂, h₃]
    exact hmeet x hj hi
  · exact (hij rfl).elim

/-- The fitted mesh of two unit squares sharing the vertical edge at $x=1$. -/
def cavityTwoSquareMesh : PoissonRectangleQ1Mesh (rectangularCavity 2 1) Bool :=
  cavityTwoSquarePartition.diagonalMesh cavityTwoSquare_faceToFace

/-- The whole-side triangular refinement of the two-square cavity mesh. -/
def cavityTwoSquareRefinement : PoissonRectangleSideRefinement cavityTwoSquareMesh :=
  cavityTwoSquarePartition.diagonalSideRefinement cavityTwoSquare_faceToFace

/-- The bottom-left pressure vertex, used to index the gauged pressure basis. -/
def cavityTwoSquarePressureAnchor : cavityTwoSquareMesh.Vertex :=
  ⟨(cavityTwoSquareMesh.cells false).vertex 0, ⟨(false, 0), rfl⟩⟩

/-- The two-square cavity step with a resting old velocity, zero wind, and
vertical buoyancy is nonsingular for either selection of the heated walls. -/
theorem cavityTwoSquare_step_isUnit (heating : CavityHeating) {k ν ε : ℝ}
    (hk : 0 < k) (hν : 0 ≤ ν) (hε : 0 ≤ ε) :
    let D : BoussinesqStepData (rectangularCavity 2 1) :=
      ⟨k, ν, ε, planeVector 0 1, 0, 0, 0, 0, 0⟩
    IsUnit (cavityFittedBoussinesqMatrix (by norm_num) (by norm_num) cavityTwoSquareMesh
      heating cavityTwoSquarePressureAnchor D) := by
  intro D
  refine boussinesqCavityDiscreteStability_zeroWind (by norm_num) (by norm_num) cavityTwoSquareMesh
    heating cavityTwoSquarePressureAnchor D cavityTwoSquareRefinement (ρ := 1) le_rfl
    (fun i => ?_) hk hν hε rfl
  change (cavityTwoSquareCell i).aspect ≤ 1
  simp [PoissonRectangle.aspect, cavityTwoSquareCell]

end TwoSquares

end
end ElmanSilvesterWathen.Chapter11
