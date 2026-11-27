/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.RectangularDiscreteWindBounds
import NumlibSurface.ElmanSilvesterWathen.Chapter09.SobolevPCDSkewSpectrum

/-! # Physical enclosed rectangular Taylor–Hood PCD with skew Sobolev transport -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 Chapter08 Chapter10 EuclideanSpace Matrix MeasureTheory
  Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local macro "energy" ppSpace A:term:max ppSpace x:term:max : term => `($x ⬝ᵥ ($A *ᵥ $x))

set_option maxSynthPendingDepth 7 in
set_option maxHeartbeats 2400000 in
-- The full saddle matrix and the pressure auxiliaries use the same gauge.
/-- The physically assembled right-preconditioned rectangular Taylor–Hood
saddle operator with matched Sobolev skew velocity and pressure transport. -/
def fittedRectanglePCDSkewOperator (R : PoissonRectangle) [IsFiniteMeasure μ[R.cell]]
    {I : Type*} [Fintype I] (mesh : PoissonRectangleQ1Mesh R.cell I)
    (E : NavierStokesL4Embedding R.cell)
    {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
    (φ : Module.Basis v ℝ (stokesRectangleQ2VelocitySpace mesh))
    (ψ : Module.Basis p ℝ (fittedPCDMeanZeroSobolevPressure mesh))
    (z : stokesRectangleQ2VelocitySpace mesh) (ν : ℝ) : Matrix (v ⊕ p) (v ⊕ p) ℝ :=
  let ψv := ψ.map (fittedPCDMeanZeroPressureVolumeEquiv mesh)
  let K := stokesMatrixForms R.cell φ ψv 0
  let F := sobolevPCDSkewMomentum E z ν φ
  let ψ₀ := fun i => (ψ i : H[R.cell])
  let Ap := pressureLaplacianMatrix R.cell ψ₀
  let Fp := (sobolevPressureSkewDiffusion E z 0 ν).gramMatrix ψ₀
  navierStokesSystemMatrix F K.divergence 0 *
    (navierStokesBlockTriangular F K.divergence
      (pressureConvectionDiffusionPreconditioner K.pressureMass Fp Ap))⁻¹

set_option maxSynthPendingDepth 7 in
set_option maxRecDepth 900 in
set_option maxHeartbeats 5300000 in
-- The pressure gauge, the mass matrix and the divergence all use the same physical coordinates.
/-- On a rectangular enclosure, the matched skew PCD spectrum has a
mesh-uniform annulus for fitted Taylor–Hood meshes with bounded aspect
ratio and common bounds on the discrete wind and its weak divergence. -/
theorem fittedRectanglePCD_skew_spectrum_annulus (R : PoissonRectangle)
    [IsFiniteMeasure μ[R.cell]] (E : NavierStokesL4Embedding R.cell) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ γ > 0, ∃ Cₚ > 0, ∃ Cᵥ > 0,
      ∀ {I : Type*} [Fintype I] [Nontrivial I] (mesh : PoissonRectangleQ1Mesh R.cell I)
        (_refinement : PoissonRectangleSideRefinement mesh)
        (_hshape : ∀ i, (mesh.cells i).aspect ≤ ρ)
        {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
        (φ : Module.Basis v ℝ (stokesRectangleQ2VelocitySpace mesh))
        (ψ : Module.Basis p ℝ (fittedPCDMeanZeroSobolevPressure mesh))
        (z : stokesRectangleQ2VelocitySpace mesh) {ν M D : ℝ}
        (_hν : 0 < ν) (_hM : 0 ≤ M) (_hD : 0 ≤ D)
        (_hW : ∀ᵐ x ∂μ[R.cell], navierStokesVelocityMagnitude R.cell z x ≤ M)
        (_hv : ∀ᵐ x ∂μ[R.cell], |stokesDivergence R.cell z x| ≤ D),
        let W := M + Cₚ * D / 2
        let L := ν + Cᵥ * M
        let lower := min 1 ((ν / (1 + Cₚ * W / ν)) * (ν * γ ^ 2 / L ^ 2))
        let upper := max 1 ((ν + Cₚ * W) * (1 / ν))
        0 < lower ∧ ∀ ζ ∈ spectrum ℂ (complexify
          (fittedRectanglePCDSkewOperator R mesh E φ ψ z ν)),
          lower ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ upper := by
  have hcenter : R.center ∈ (R.cell : Set V) := by
    rw [R.mem_cell_iff_coords]
    intro i
    fin_cases i <;>
      dsimp [PoissonRectangle.coordLower, PoissonRectangle.coordUpper, Set.mem_Ioo] <;>
      constructor <;> linarith [R.width_pos, R.height_pos]
  have hbounded : Bornology.IsBounded (R.cell : Set V) :=
    Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)
  have hconnected := R.convex_cell.isConnected ⟨R.center, hcenter⟩
  let T := R.isLipschitzDomain_cell.traceFamily hbounded
  have hd := R.isLipschitzDomain_cell.hasSmoothDensity hbounded
    (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨γ, hγ, hSchur⟩ := stokesFittedTaylorHoodSchur R.cell
    R.isLipschitzDomain_cell hbounded R.regularOpen_cell hconnected hρ
  obtain ⟨C, hC, hP⟩ := poissonRectangle_poincare_mean_zero
  have hsize : 0 < R.size := R.width_pos.trans_le (le_max_left _ _)
  obtain ⟨α, hα, hV⟩ := stokesVelocityForm_coercive_of_zeroTraceComponents hbounded
    (stokesZeroBoundaryVelocity R.cell) (fun u a => u.property a)
  let N := ‖velocityToL2 R.cell‖ + 1
  let Cᵥ := N / √α
  have hN : 0 < N := by dsimp only [N]; positivity
  have hroot : 0 < √α := Real.sqrt_pos.2 hα
  have hCᵥ : 0 < Cᵥ := div_pos hN hroot
  refine ⟨γ, hγ, C * R.size, mul_pos hC hsize, Cᵥ, hCᵥ, ?_⟩
  intro I _ _ mesh ref hshape v p _ _ _ _ φ ψ z ν M D hν hM hD hW hv
    W L lower upper
  let ψv := ψ.map (fittedPCDMeanZeroPressureVolumeEquiv mesh)
  let K := stokesMatrixForms R.cell φ ψv 0
  have hMass : pcdPressureMass R.cell ψ = K.pressureMass := by
    rw [pcdPressureMass_eq_poissonMassMatrix]
    ext i j
    change inner ℝ (poissonVolumeValue (ψ j : H[R.cell]))
        (poissonVolumeValue (ψ i : H[R.cell])) =
      inner ℝ (ψv i : StokesPressure R.cell) (ψv j : StokesPressure R.cell)
    simp only [ψv, Module.Basis.map_apply, fittedPCDMeanZeroPressureVolumeEquiv_apply]
    exact real_inner_comm _ _
  have hStokes := hSchur mesh ref hshape φ ψv
  have hA : K.velocity.PosDef := hStokes.1
  have hS (x : p → ℝ) :
      γ ^ 2 * energy (pcdPressureMass R.cell ψ) x ≤
        energy (Chapter03.stokesPressureSchur K.velocity K.divergence) x ∧
      energy (Chapter03.stokesPressureSchur K.velocity K.divergence) x ≤
        (1 : ℝ) ^ 2 * energy (pcdPressureMass R.cell ψ) x := by
    simpa only [hMass, Chapter04.stokesPressureSchur, Chapter03.stokesPressureSchur, add_zero,
      one_pow, one_mul] using hStokes.2.2 x
  have hP' (q : fittedPCDMeanZeroSobolevPressure mesh) :
      ‖poissonVolumeValue (q : H[R.cell])‖ ≤ C * R.size * gradNorm q.val := by
    have hmean : poissonVolumeValue q.val ∈ stokesMeanZeroPressure R.cell := q.property.2
    exact hP R q.val ((mem_stokesMeanZeroPressure _ _).mp hmean)
  have hV' (u : stokesRectangleQ2VelocitySpace mesh) :
      ‖velocityToL2 R.cell u‖ ≤ Cᵥ * √(stokesVelocityForm R.cell u u) := by
    let u₀ : stokesZeroBoundaryVelocity R.cell := ⟨u.val, fun a => (u.property a).2⟩
    have hgrad := Real.sqrt_le_sqrt (hV u₀)
    rw [Real.sqrt_mul hα.le, Real.sqrt_sq (norm_nonneg _)] at hgrad
    change √α * ‖u.val‖ ≤ √(stokesVelocityForm R.cell u u) at hgrad
    calc
      _ ≤ ‖velocityToL2 R.cell‖ * ‖u.val‖ := (velocityToL2 R.cell).le_opNorm _
      _ ≤ N * ‖u.val‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ ≤ _ := by
        rw [show Cᵥ = N / √α from rfl, div_mul_eq_mul_div, le_div_iff₀ hroot]
        calc
          _ = N * (√α * ‖u.val‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hgrad hN.le
  have hz : stokesBoundaryTrace R.cell T univ z = 0 := by
    apply (stokesFullTrace_eq_zero_iff R.cell T z).2
    intro a
    exact T.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top (z.property a).2
  have h := sobolevPCD_skew_spectrum_annulus T E hd z hz 0 hν
    (mul_nonneg hC.le hsize.le) hCᵥ.le hM hD hγ zero_le_one hW hv φ hV' hA ψ hP'
    K.divergence hS
  simpa only [fittedRectanglePCDSkewOperator, hMass, one_pow] using h

set_option maxSynthPendingDepth 7 in
set_option maxHeartbeats 2700000 in
-- The two essential bounds exist for each physical discrete velocity on its finite mesh.
/-- The physical skew PCD spectrum of every fitted rectangular Taylor–Hood
iterate is contained in a positive modulus annulus at positive viscosity. -/
theorem fittedRectanglePCD_skew_spectrum_bounded (R : PoissonRectangle)
    [IsFiniteMeasure μ[R.cell]] (E : NavierStokesL4Embedding R.cell) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {I : Type*} [Fintype I] [Nontrivial I] (mesh : PoissonRectangleQ1Mesh R.cell I)
    (ref : PoissonRectangleSideRefinement mesh) (hshape : ∀ i, (mesh.cells i).aspect ≤ ρ)
    {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
    (φ : Module.Basis v ℝ (stokesRectangleQ2VelocitySpace mesh))
    (ψ : Module.Basis p ℝ (fittedPCDMeanZeroSobolevPressure mesh))
    (z : stokesRectangleQ2VelocitySpace mesh) {ν : ℝ} (hν : 0 < ν) :
    ∃ lower > 0, ∃ upper, ∀ ζ ∈ spectrum ℂ (complexify
      (fittedRectanglePCDSkewOperator R mesh E φ ψ z ν)),
      lower ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ upper := by
  obtain ⟨_, _, _, _, _, _, hAnnulus⟩ := fittedRectanglePCD_skew_spectrum_annulus R E hρ
  obtain ⟨_, _, hM, hD, hW, hv⟩ := stokesRectangleQ2Velocity_essentialWindBounds mesh z
  obtain ⟨hlower, hbound⟩ := hAnnulus mesh ref hshape φ ψ z hν hM hD hW hv
  exact ⟨_, hlower, _, hbound⟩

end

end ElmanSilvesterWathen.Chapter09
