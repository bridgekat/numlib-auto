/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.BoundedWindPCDAnnulus
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityDiscreteStability
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavitySteadyEnergy

/-!
# A PCD spectral annulus for the fitted rectangular cavity

The time-discrete momentum block includes the velocity mass term and uses the
actual positive viscosity. The same conservative tangential wind is used in
the velocity, heat, and auxiliary pressure convection forms.

## Deviations from the source

* **Section 11.3** (reading). The pressure approximation uses the matched
  enclosed spatial PCD operators of Chapter 9 in the physical mean-zero gauge.
  The preconditioner retains the exact velocity, heat, and buoyancy blocks.
-/

open ContinuousLinearMap Matrix MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter04 Chapter08 Chapter09 Chapter10

noncomputable section

set_option backward.isDefEq.respectTransparency false

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

section Wind

variable {G : Opens (FlowSpace 2)} {BD : BoundaryData G}
variable (E : NavierStokesL4Embedding G) (w : StokesVelocity G) (W : EnclosedPCDWind BD)
local notation "μ" => volume.restrict (G : Set (FlowSpace 2))

/-- The cavity heat form uses the same physical transport as the enclosed PCD
operators when the wind representatives agree in the volume measure. -/
theorem boussinesqTemperatureConvection_eq_enclosed
    (hw : ∀ j, fn (w j) =ᵐ[μ] fun x => W.field x j)
    (u v : BoussinesqTemperature G) :
    boussinesqTemperatureConvection G E w u v = Chapter06.convectionForm G W.toLp u v := by
  let f (j : Fin 2) (x : FlowSpace 2) :=
    fn (w j) x * weakDeriv u (MultiIndexLE.single j) x * fn v x
  have hf (j : Fin 2) : Integrable (f j) μ := by
    have h₁ : MemLp (fn (w j)) 4 μ := (Lp.memLp (E.toL4 (w j))).ae_eq (E.ae_eq (w j))
    have h₂ : MemLp (fn v) 4 μ := (Lp.memLp (E.toL4 v)).ae_eq (E.ae_eq v)
    have hp : MemLp (fun x => fn (w j) x * fn v x) 2 μ := h₁.fun_mul h₂
    exact (hp.integrable_mul (Lp.memLp (weakDeriv u (MultiIndexLE.single j)))).congr
      (.of_forall fun x => mul_right_comm _ _ _)
  rw [boussinesqTemperatureConvection_apply, Chapter06.convectionForm_apply]
  change (∑ j, ∫ x, f j x ∂μ) = _
  rw [← integral_finsetSum Finset.univ (fun j _ => hf j)]
  apply integral_congr_ae
  filter_upwards [Chapter06.coeFn_closureWindLp BD W.continuousOn, ae_all_iff.2 hw]
    with x hW hx
  change W.toLp x = W.field x at hW
  rw [hW, PiLp.inner_apply, Finset.sum_mul]
  simp only [f, RCLike.inner_apply, starRingEnd_apply, star_trivial, gradFn_apply, hx, mul_comm]

private theorem boussinesqVelocityConvection_eq_sum
    (hw : ∀ j, fn (w j) =ᵐ[μ] fun x => W.field x j) (u v : StokesVelocity G) :
    navierStokesConvection G E w u v = ∑ i, Chapter06.convectionForm G W.toLp (u i) (v i) := by
  simp_rw [← boussinesqTemperatureConvection_eq_enclosed E w W hw,
    navierStokesConvection_apply, boussinesqTemperatureConvection_apply]

/-- The actual vector convection has the physical Euclidean wind bound. -/
theorem boussinesqVelocityConvection_enclosed_bound
    (hw : ∀ j, fn (w j) =ᵐ[μ] fun x => W.field x j) (u v : StokesVelocity G) :
    |navierStokesConvection G E w u v| ≤
      ‖W.toLp‖ * (√(stokesVelocityForm G u u) * ‖velocityToL2 G v‖) := by
  rw [boussinesqVelocityConvection_eq_sum E w W hw]
  have hu : stokesVelocityForm G u u = ∑ i, gradNorm (u i) ^ 2 := by
    simp only [stokesVelocityForm_apply, Elliptic.dirichletForm_self_eq_gradNorm_sq]
  have hv : ‖velocityToL2 G v‖ ^ 2 = ∑ i, ‖poissonVolumeValue (v i)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  calc
    _ ≤ ∑ i, |Chapter06.convectionForm G W.toLp (u i) (v i)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i, ‖W.toLp‖ * (gradNorm (u i) * ‖poissonVolumeValue (v i)‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [← mul_assoc] using Chapter06.abs_convectionForm_le G W.toLp (u i) (v i)
    _ ≤ _ := by
      rw [← Finset.mul_sum, hu]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [← hv, Real.sqrt_sq (norm_nonneg _)] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i => gradNorm (u i)) (fun i => ‖poissonVolumeValue (v i)‖)

/-- The conservative tangential representative makes the heat convection
quadratic vanish on the full scalar Sobolev space. -/
theorem boussinesqTemperatureConvection_enclosed_self
    (tr : BD.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity 2 2 G)
    (hw : ∀ j, fn (w j) =ᵐ[μ] fun x => W.field x j) (u : BoussinesqTemperature G) :
    boussinesqTemperatureConvection G E w u u = 0 := by
  rw [boussinesqTemperatureConvection_eq_enclosed E w W hw]
  linarith [enclosedPCD_convection_skew tr hd W u u]

/-- The conservative tangential representative cancels the momentum convection
quadratic componentwise. -/
theorem boussinesqVelocityConvection_enclosed_self
    (tr : BD.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity 2 2 G)
    (hw : ∀ j, fn (w j) =ᵐ[μ] fun x => W.field x j) (u : StokesVelocity G) :
    navierStokesConvection G E w u u = 0 := by
  rw [boussinesqVelocityConvection_eq_sum E w W hw]
  apply Finset.sum_eq_zero
  intro j _
  linarith [enclosedPCD_convection_skew tr hd W (u j) (u j)]

end Wind

section Block

variable {v p t : Type*} [Fintype v] [Fintype p] [Fintype t]
  [DecidableEq v] [DecidableEq p] [DecidableEq t]
variable (F : Matrix v v ℝ) (B : Matrix p v ℝ) (T : Matrix v t ℝ) (H : Matrix t t ℝ)
  (P : Matrix p p ℝ)

/-- Exact retention of the heat and buoyancy blocks adds the temperature unit
factor to the fluid right-preconditioned characteristic polynomial. -/
theorem boussinesq_rightPreconditioned_charpoly
    (hF : IsUnit F) (hP : IsUnit P) (hH : IsUnit H) :
    (boussinesqSystemMatrix F B T H * (boussinesqTriangularApproximation F B T H P)⁻¹).charpoly =
      (navierStokesSystemMatrix F B 0 * (navierStokesBlockTriangular F B P)⁻¹).charpoly *
        (Polynomial.X - 1) ^ Fintype.card t := by
  rw [boussinesq_rightPreconditioned F B T H P hF hP hH, boussinesqRightFactor,
    charpoly_fromBlocks_zero₂₁, charpoly_one,
    navierStokes_rightPreconditioned_blockTriangular hF hP]
  simp [navierStokesSchurComplement]

end Block

section Velocity

variable {G : Opens (FlowSpace 2)} {BD : BoundaryData G}

/-- A physical no-slip velocity Poincaré constant can be fixed before choosing
any mesh or basis. -/
theorem boussinesqVelocity_poincare (hb : Bornology.IsBounded (G : Set (FlowSpace 2))) :
    ∃ C > 0, ∀ v ∈ stokesZeroBoundaryVelocity G,
      ‖velocityToL2 G v‖ ≤ C * √(stokesVelocityForm G v v) := by
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt (0 : ℝ) (0 : FlowSpace 2)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hball
  refine ⟨√α⁻¹, by positivity, fun v hv => ?_⟩
  have hm : ‖velocityToL2 G v‖ ≤ ‖v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_weakDeriv_le (v i) 0) 2
  refine hm.trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_)
  rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hα.le),
    Real.sq_sqrt (stokesVelocityForm_self_nonneg G v)]
  exact (le_inv_mul_iff₀ hα).2 (by simpa only [mul_comm] using hcoer v hv)

/-- The coefficient pairing of an assembled form evaluates the form on
the reconstructed trial and test functions. -/
theorem boussinesq_basis_form_pair {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {ι : Type*} [Fintype ι] {X : Submodule ℝ U} (φ : Basis ι ℝ X)
    (a : SesqForm ℝ U) (x y : ι → ℝ) :
    y ⬝ᵥ (Matrix.of (fun i j => a (φ j) (φ i)) *ᵥ x) =
      a (φ.equivFun.symm x) (φ.equivFun.symm y) := by
  have h (z : ι → ℝ) :
      ((φ.equivFun.symm z : X) : U) = ∑ i, z i • (φ i : U) := by
    change X.subtype (φ.equivFun.symm z) = _
    rw [Basis.equivFun_symm_apply, map_sum]
    simp
  rw [h x, h y]
  exact a.dotProduct_gramMatrix_mulVec_real (fun i => (φ i : U)) x y

set_option maxHeartbeats 1000000 in
-- The assembled forms use different Sobolev and coefficient spaces.
/-- The mass–Oseen momentum block has accretivity `ν k` and continuity
`2 C² + ν k + k ‖w‖∞ C` in the physical stiffness metric. -/
theorem boussinesqVelocityMatrix_enclosed_energy {ι : Type*} [Fintype ι]
    {X : Submodule ℝ (StokesVelocity G)} (φ : Basis ι ℝ X)
    (E : NavierStokesL4Embedding G) (D : BoussinesqStepData G)
    (tr : BD.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity 2 2 G)
    (W : EnclosedPCDWind BD)
    (hw : ∀ j, fn (D.wind j) =ᵐ[volume.restrict (G : Set (FlowSpace 2))] fun x => W.field x j)
    {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ u : X, ‖velocityToL2 G u‖ ≤ C * √(stokesVelocityForm G u u))
    (hk : 0 < D.step) (hν : 0 < D.viscosity)
    (hA : (mixedStokesStiffness G φ).PosDef) :
    let A := mixedStokesStiffness G φ
    let F := boussinesqVelocityMatrix E D X φ
    let η := D.viscosity * D.step
    let Λ := 2 * C ^ 2 + η + D.step * ‖W.toLp‖ * C
    (∀ x, η * energy A x ≤ energy F x) ∧
      (∀ x y, (y ⬝ᵥ (F *ᵥ x)) ^ 2 ≤ Λ ^ 2 * energy A x * energy A y) := by
  intro A F η Λ
  have hη : 0 < η := mul_pos hν hk
  let u (x : ι → ℝ) : X := φ.equivFun.symm x
  have hF (x y : ι → ℝ) : y ⬝ᵥ (F *ᵥ x) =
      2 * boussinesqVelocityMass G (u x) (u y) +
      η * (y ⬝ᵥ (A *ᵥ x)) + D.step * navierStokesConvection G E D.wind (u x) (u y) := by
    change _ = _ + η * (y ⬝ᵥ (Matrix.of (fun i j =>
      stokesVelocityForm G (φ j) (φ i)) *ᵥ x)) + _
    rw [show F = Matrix.of (fun i j => D.velocityOperator E (φ j) (φ i)) from rfl,
      boussinesq_basis_form_pair φ (D.velocityOperator E) x y,
      boussinesq_basis_form_pair φ (stokesVelocityForm G) x y]
    rfl
  have henergy (x : ι → ℝ) : energy A x = stokesVelocityForm G (u x) (u x) :=
    boussinesq_basis_form_pair φ (stokesVelocityForm G) x x
  have hnonneg (x : ι → ℝ) : 0 ≤ energy A x :=
    by rw [henergy]; exact stokesVelocityForm_self_nonneg G (u x)
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · have hN := boussinesqVelocityConvection_enclosed_self E D.wind W tr hd hw (u x)
    have hm : 0 ≤ boussinesqVelocityMass G (u x) (u x) := by
      change 0 ≤ ⟪velocityToL2 G (u x), velocityToL2 G (u x)⟫_ℝ
      exact real_inner_self_nonneg
    rw [hF, hN, mul_zero, add_zero]
    linarith
  · let g (z : ι → ℝ) := √(energy A z)
    have hg (z : ι → ℝ) : 0 ≤ g z := Real.sqrt_nonneg _
    have hg₂ (z : ι → ℝ) : g z ^ 2 = energy A z := Real.sq_sqrt (hnonneg z)
    have hPu (z : ι → ℝ) : ‖velocityToL2 G (u z)‖ ≤ C * g z := by
      rw [show g z = √(energy A z) from rfl, henergy]
      exact hP (u z)
    have hm : |boussinesqVelocityMass G (u x) (u y)| ≤ C ^ 2 * (g x * g y) := by
      refine (abs_real_inner_le_norm (velocityToL2 G (u x)) (velocityToL2 G (u y))).trans ?_
      convert mul_le_mul (hPu x) (hPu y) (norm_nonneg _) (mul_nonneg hC (hg x)) using 1
      ring
    have hd' : |y ⬝ᵥ (A *ᵥ x)| ≤ g x * g y := by
      apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (hg x) (hg y))).mp
      rw [sq_abs, mul_pow, hg₂, hg₂, mul_comm]
      simpa only [star_trivial, pow_two] using hA.star_dotProduct_mulVec_mul_le y x
    have hc : |navierStokesConvection G E D.wind (u x) (u y)| ≤
        (‖W.toLp‖ * C) * (g x * g y) := by
      apply (boussinesqVelocityConvection_enclosed_bound E D.wind W hw (u x) (u y)).trans
      rw [← henergy, ← show g x = √(energy A x) from rfl]
      convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hPu y) (hg x))
        (norm_nonneg W.toLp) using 1
      ring
    have hsum : |y ⬝ᵥ (F *ᵥ x)| ≤ Λ * (g x * g y) := by
      rw [hF]
      refine (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _ |>.trans ?_)
      simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
        abs_of_pos hη, abs_of_pos hk]
      convert add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 2 by norm_num))
          (mul_le_mul_of_nonneg_left hd' hη.le))
        (mul_le_mul_of_nonneg_left hc hk.le) using 1
      dsimp only [Λ]
      ring
    have hs := pow_le_pow_left₀ (abs_nonneg _) hsum 2
    rw [sq_abs, mul_pow, mul_pow, hg₂, hg₂, ← mul_assoc] at hs
    exact hs

end Velocity

section Fitted

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity L H
local notation "BD" => rectangularCavityBoundaryData hL hH

private def cavityRectangle : PoissonRectangle := ⟨planeVector (L / 2) (H / 2), L, H, hL, hH⟩

private theorem cavityRectangle_cell : (cavityRectangle hL hH).cell = G := by
  ext x
  change x ∈ ((cavityRectangle hL hH).cell : Set V) ↔ x 0 ∈ Ioo 0 L ∧ x 1 ∈ Ioo 0 H
  rw [(cavityRectangle hL hH).mem_cell_iff_coords, Fin.forall_fin_two]
  dsimp only [cavityRectangle, PoissonRectangle.coordLower, PoissonRectangle.coordUpper]
  simp only [Fin.isValue, planeVector_zero_coord, planeVector_one_coord,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show L / 2 - L / 2 = 0 by ring, show H / 2 - H / 2 = 0 by ring,
    show L / 2 + L / 2 = L by ring, show H / 2 + H / 2 = H by ring]

include hL hH in
private theorem cavityPCD_pressure_poincare :
    ∃ C > 0, ∀ u : SobolevEuclidean 2 1 2 G,
      (∫ x in (G : Set V), fn u x) = 0 → ‖poissonVolumeValue u‖ ≤ C * gradNorm u := by
  obtain ⟨C, hC, hP⟩ := poissonRectangle_poincare_mean_zero
  let R := cavityRectangle hL hH
  have hs : 0 < R.size := R.width_pos.trans_le (le_max_left _ _)
  have hc : ∀ u : SobolevEuclidean 2 1 2 G,
      (∫ x in (G : Set V), fn u x) = 0 → ‖weakDeriv u 0‖ ≤ C * R.size * gradNorm u := by
    have h := hP R
    rwa [cavityRectangle_cell hL hH] at h
  exact ⟨C * R.size, mul_pos hC hs, hc⟩

include hL hH in
private theorem cavityPCD_geometry :
    IsLipschitzDomain (G : Set V) ∧ interior (closure (G : Set V)) = (G : Set V) ∧
      IsConnected (G : Set V) := by
  rw [← cavityRectangle_cell hL hH]
  let R := cavityRectangle hL hH
  have hc : R.center ∈ (R.cell : Set V) := by
    rw [R.mem_cell_iff_coords]
    intro i
    fin_cases i <;>
      dsimp [PoissonRectangle.coordLower, PoissonRectangle.coordUpper, Set.mem_Ioo] <;>
      constructor <;> linarith [R.width_pos, R.height_pos]
  exact ⟨R.isLipschitzDomain_cell, R.regularOpen_cell, R.convex_cell.isConnected ⟨R.center, hc⟩⟩

private theorem cavityPCD_bounded (L H : ℝ) :
    Bornology.IsBounded (rectangularCavity L H : Set V) :=
  (rectangularCavityBoundaryData
    (lt_max_of_lt_right zero_lt_one : 0 < max L 1)
    (lt_max_of_lt_right zero_lt_one : 0 < max H 1)).isBounded.subset
    (fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans_le (le_max_left _ _)⟩,
      ⟨hx.2.1, hx.2.2.trans_le (le_max_left _ _)⟩⟩)

local instance : IsFiniteMeasure (volume.restrict (rectangularCavity L H : Set V)) :=
  isFiniteMeasure_restrict.mpr (cavityPCD_bounded L H).measure_lt_top.ne

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance cavityPCDVertexDecidableEq {I : Type*}
    (mesh : PoissonRectangleQ1Mesh (rectangularCavity L H) I) : DecidableEq mesh.Vertex :=
  Classical.decEq _

section Candidate

variable {I : Type} [Fintype I] (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I)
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

private def cavityPCDAuxiliaryBasis :
    Basis PIndex ℝ (fittedPCDMeanZeroSobolevPressure M) :=
  (ψ).map (fittedPCDMeanZeroPressureVolumeEquiv M).symm

local notation "ζ" => cavityPCDAuxiliaryBasis M anchor
local notation "ζval" => (fun i => (ζ i : SobolevEuclidean 2 1 2 G))

/-- The cavity pressure approximation in the actual mean-zero gauge. The
auxiliary pressure diffusion uses the viscosity of the assembled time step. -/
def cavityFittedPCDPressureBlock
    (D : BoussinesqStepData (rectangularCavity L H))
    (W : EnclosedPCDWind (rectangularCavityBoundaryData hL hH)) :
    Matrix PIndex PIndex ℝ :=
  pressureConvectionDiffusionPreconditioner (pcdPressureMass G ζ)
    (pressureConvectionDiffusionMatrix G D.viscosity W.toLp ζval)
    (pressureLaplacianMatrix G ζval)

private theorem cavityPCD_pressureMass_eq :
    pcdPressureMass G ζ = (stokesMatrixForms G φ ψ 0).pressureMass := by
  rw [pcdPressureMass_eq_poissonMassMatrix]
  ext i j
  change inner ℝ (poissonVolumeValue (ζ j : SobolevEuclidean 2 1 2 G))
      (poissonVolumeValue (ζ i : SobolevEuclidean 2 1 2 G)) =
    inner ℝ (ψ i : StokesPressure G) (ψ j : StokesPressure G)
  have h (i : PIndex) : poissonVolumeValue (ζ i : SobolevEuclidean 2 1 2 G) =
      (ψ i : StokesPressure G) := by
    rw [← fittedPCDMeanZeroPressureVolumeEquiv_apply]
    simp only [cavityPCDAuxiliaryBasis, Basis.map_apply, LinearEquiv.apply_symm_apply]
  rw [h i, h j, real_inner_comm]

/-- The §11.3 triangular preconditioner with matched enclosed PCD on the
mean-zero pressure and the actual momentum, heat and buoyancy blocks. -/
def cavityFittedPCDPreconditioner
    (D : BoussinesqStepData (rectangularCavity L H))
    (W : EnclosedPCDWind (rectangularCavityBoundaryData hL hH)) :
    Matrix ((υ ⊕ PIndex) ⊕ τ) ((υ ⊕ PIndex) ⊕ τ) ℝ :=
  boussinesqTriangularApproximation (boussinesqVelocityMatrix E D Xh φ)
    (mixedStokesDivergence G φ ψ) ((D.step / 2) • equation_11_29 Xh Sh φ χ D)
    (boussinesqTemperatureMatrix E D Sh χ) (cavityFittedPCDPressureBlock hL hH M anchor D W)

end Candidate

set_option synthInstance.maxHeartbeats 300000 in
-- The assembled factors use the physical coefficient types of all three fields.
set_option maxHeartbeats 6000000 in
-- The fluid annulus and exact thermal block factor use different index types.
/-- **Section 11.3** of [elman2014finite]. For a rectangular cavity and a fixed
aspect bound there are positive Stokes and Poincaré constants common to the
fitted meshes. With positive step and viscosity, nonnegative thermal
diffusivity, and a conservative tangential wind, the full right-preconditioned
increment matrix has a positive spectral annulus for the specified exact-block
PCD preconditioner. -/
theorem fittedCavityPCD_spectrum_annulus {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ γ > 0, ∃ Cᵤ > 0, ∃ Cₚ > 0,
      ∀ {J : Type} [Fintype J] [Nontrivial J] (N : PoissonRectangleQ1Mesh G J)
        (_refinement : PoissonRectangleSideRefinement N)
        (_shape : ∀ i, (N.cells i).aspect ≤ ρ) (heat : CavityHeating) (a : N.Vertex)
        (d : BoussinesqStepData G) (w : EnclosedPCDWind BD)
        (_hw : ∀ j, fn (d.wind j) =ᵐ[volume.restrict (G : Set V)] fun x => w.field x j)
        (_hk : 0 < d.step) (_hν : 0 < d.viscosity) (_hε : 0 ≤ d.diffusivity),
        let η := d.viscosity * d.step
        let Λ := 2 * Cᵤ ^ 2 + η + d.step * ‖w.toLp‖ * Cᵤ
        let lower := min 1 ((d.viscosity / (1 + Cₚ * ‖w.toLp‖ / d.viscosity)) *
          (η * γ ^ 2 / Λ ^ 2))
        let upper := max 1 ((d.viscosity + Cₚ * ‖w.toLp‖) * (1 / η))
        IsUnit (cavityFittedPCDPreconditioner hL hH N heat a d w) ∧
          0 < lower ∧ ∀ z ∈ spectrum ℂ (complexify
            (cavityFittedBoussinesqMatrix hL hH N heat a d *
              (cavityFittedPCDPreconditioner hL hH N heat a d w)⁻¹)),
            lower ≤ ‖z‖ ∧ ‖z‖ ≤ upper := by
  classical
  have hb := (rectangularCavityBoundaryData hL hH).isBounded
  obtain ⟨hLip, hreg, hconn⟩ := cavityPCD_geometry hL hH
  obtain ⟨γ, hγ, hSchur⟩ := stokesFittedTaylorHoodSchur G hLip hb hreg hconn hρ
  obtain ⟨Cᵤ, hCᵤ, huP⟩ := boussinesqVelocity_poincare hb
  obtain ⟨Cₚ, hCₚ, hpP⟩ := cavityPCD_pressure_poincare hL hH
  refine ⟨γ, hγ, Cᵤ, hCᵤ, Cₚ, hCₚ, ?_⟩
  intro I _ _ M ref hshape heating anchor D W hw hk hν hε η Λ lower upper
  let Xh := stokesRectangleQ2VelocitySpace M
  let Sh := cavityFittedTemperatureSpace M hL hH heating
  let φ := stokesFittedTaylorHoodVelocityBasis M
  let ψ := stokesFittedTaylorHoodPressureBasis M anchor
  let χ := cavityFittedTemperatureBasis M hL hH heating
  let E := cavityL4Embedding hL hH
  let ζ := cavityPCDAuxiliaryBasis M anchor
  let K := stokesMatrixForms G φ ψ 0
  let A := K.velocity
  let F := boussinesqVelocityMatrix E D Xh φ
  let B := K.divergence
  let T := (D.step / 2) • equation_11_29 Xh Sh φ χ D
  let Ht := boussinesqTemperatureMatrix E D Sh χ
  let P := cavityFittedPCDPressureBlock hL hH M anchor D W
  let Q := pcdPressureMass G ζ
  have hStokes := hSchur M ref hshape φ ψ
  have hA : A.PosDef := hStokes.1
  have hS (q : {v : M.Vertex // v ≠ anchor} → ℝ) :
      γ ^ 2 * energy Q q ≤ energy (Chapter03.stokesPressureSchur A B) q ∧
      energy (Chapter03.stokesPressureSchur A B) q ≤ (1 : ℝ) ^ 2 * energy Q q := by
    change γ ^ 2 * energy (pcdPressureMass G ζ) q ≤ _ ∧
      _ ≤ (1 : ℝ) ^ 2 * energy (pcdPressureMass G ζ) q
    rw [show pcdPressureMass G ζ = K.pressureMass from cavityPCD_pressureMass_eq M anchor]
    simpa only [A, B, K, Chapter04.stokesPressureSchur, Chapter03.stokesPressureSchur, add_zero,
      one_pow, one_mul] using hStokes.2.2 q
  let tr := rectangularCavity_traceFamily hL hH
  have hd := rectangularCavity_hasSmoothDensity hL hH
  have hP (p : fittedPCDMeanZeroSobolevPressure M) :
      ‖poissonVolumeValue (p : SobolevEuclidean 2 1 2 G)‖ ≤ Cₚ * gradNorm p.val :=
    hpP p.val ((mem_stokesMeanZeroPressure _ _).mp p.property.2)
  obtain ⟨hcoer, hcont⟩ := boussinesqVelocityMatrix_enclosed_energy φ E D tr hd W hw hCᵤ.le
    (fun u => huP u (fun i => (u.property i).2)) hk hν hA
  have hη : 0 < η := mul_pos hν hk
  have hΛ : 0 < Λ := by dsimp only [Λ]; positivity
  have hF : IsUnit F := by
    apply isUnit_of_posDef_hermitianPart
    apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos _).mpr
    intro x hx
    have hAx : 0 < energy A x := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx
    simpa only [star_trivial, RCLike.re_to_real] using
      (mul_pos hη hAx).trans_le (hcoer x)
  obtain ⟨hAp, hFp, _⟩ :=
    enclosedPCD_pressure_transport_boundedWind_massBounds G tr hd W ζ hν hCₚ.le hP
  have hPress : IsUnit P :=
    (pcdPressureMass_posDef ζ).isUnit.mul (isUnit_nonsing_inv_iff.mpr hFp) |>.mul hAp.isUnit
  have hHeat : IsUnit Ht := boussinesqTemperatureMatrix_isUnit Sh χ E D hε hk.le (fun x => by
    change 0 ≤ x ⬝ᵥ (Matrix.of (fun i j =>
      boussinesqTemperatureConvection G E D.wind (χ j) (χ i)) *ᵥ x)
    rw [boussinesq_basis_form_pair χ (boussinesqTemperatureConvection G E D.wind) x x,
      boussinesqTemperatureConvection_enclosed_self E D.wind W tr hd hw])
  have hFluid := enclosedPCD_boundedWind_spectrum_annulus G tr hd W ζ hCₚ.le hP hν hA B
    hη hΛ hγ zero_le_one hcoer hcont hS
  refine ⟨boussinesqTriangularApproximation_isUnit F B T Ht P hF hPress hHeat,
    hFluid.1, fun z hz => ?_⟩
  change z ∈ spectrum ℂ (complexify (boussinesqBlockMatrix E D Xh _ Sh φ ψ χ *
    (boussinesqTriangularApproximation F B T Ht P)⁻¹)) at hz
  rw [boussinesqBlockMatrix_eq_systemMatrix] at hz
  change z ∈ spectrum ℂ (complexify
    (boussinesqSystemMatrix F B T Ht * (boussinesqTriangularApproximation F B T Ht P)⁻¹)) at hz
  have hroot := (mem_spectrum_complexify_iff _ z).mp hz
  rw [boussinesq_rightPreconditioned_charpoly F B T Ht P hF hPress hHeat,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, Polynomial.IsRoot.def, Polynomial.eval_mul] at hroot
  rcases mul_eq_zero.mp hroot with hf | ht
  · have hzFluid : z ∈ spectrum ℂ (complexify
        (navierStokesSystemMatrix F B 0 * (navierStokesBlockTriangular F B P)⁻¹)) :=
      (mem_spectrum_complexify_iff _ z).mpr hf
    have hh := hFluid.2 z hzFluid
    change lower ≤ ‖z‖ ∧ ‖z‖ ≤ max 1 ((D.viscosity + Cₚ * ‖W.toLp‖) * (1 ^ 2 / η)) at hh
    simpa only [one_pow] using hh
  · rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at ht
    have hz₁ : z = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ht)
    rw [hz₁, norm_one]
    exact ⟨min_le_left _ _, le_max_left _ _⟩

end Fitted

end

end ElmanSilvesterWathen.Chapter11
