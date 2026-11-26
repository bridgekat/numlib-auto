/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.SmallWindPCDAnnulus

/-!
# Enclosed PCD spectral bounds for bounded conservative pressure winds

An inverse mass bound on the pressure transport gives an annulus for the
right-preconditioned block triangular operator for every bounded conservative
tangential pressure wind and positive viscosity. The fitted specialization uses
the same physical pressure space for the Galerkin and auxiliary PCD blocks.

## Deviations from the source

* **Theorem 9.9** (reading). This result uses matched conforming enclosed pressure
  operators with a physical pressure Poincaré constant, and explicit continuity
  and accretivity of the velocity block in its stiffness metric.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Matrix MeasureTheory SobolevMultiIndex TopologicalSpace

noncomputable section

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Theorem 9.9** of [elman2014finite] for matched conforming pressure
operators, positive viscosity and conservative tangential pressure wind.
The finite right-preconditioned PCD matrix has a positive spectral annulus
under the stated stiffness-metric velocity and Stokes Schur estimates. -/
theorem enclosedPCD_boundedWind_spectrum_annulus
    {d : ℕ} (D : Opens (FlowSpace d)) {P : Submodule ℝ (SobolevEuclidean d 1 2 D)}
    {BD : BoundaryData D} (tr : BD.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity d 2 D)
    (W : EnclosedPCDWind BD) (φ : Module.Basis m ℝ P)
    {ν Cₚ : ℝ} (hCₚ : 0 ≤ Cₚ)
    (hP : ∀ p : P, ‖poissonVolumeValue (p : SobolevEuclidean d 1 2 D)‖ ≤
      Cₚ * gradNorm (p : SobolevEuclidean d 1 2 D))
    (hν : 0 < ν)
    {A F : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ)
    {η L γ Γ : ℝ} (hη : 0 < η) (hL : 0 < L) (hγ : 0 < γ) (hΓ : 0 ≤ Γ)
    (hcoer : ∀ u, η * energy A u ≤ energy F u)
    (hcont : ∀ u v, (v ⬝ᵥ (F *ᵥ u)) ^ 2 ≤ L ^ 2 * energy A u * energy A v)
    (hS : ∀ p, γ ^ 2 * energy (pcdPressureMass D φ) p ≤
      energy (Chapter03.stokesPressureSchur A B) p ∧
        energy (Chapter03.stokesPressureSchur A B) p ≤ Γ ^ 2 * energy (pcdPressureMass D φ) p) :
    let ψ := fun i => (φ i : SobolevEuclidean d 1 2 D)
    let Q := pcdPressureMass D φ
    let Ap := pressureLaplacianMatrix D ψ
    let Fp := pressureConvectionDiffusionMatrix D ν W.toLp ψ
    let lower := min 1 ((ν / (1 + Cₚ * ‖W.toLp‖ / ν)) * (η * γ ^ 2 / L ^ 2))
    let upper := max 1 ((ν + Cₚ * ‖W.toLp‖) * (Γ ^ 2 / η))
    0 < lower ∧ ∀ μ ∈ spectrum ℂ (complexify
      (navierStokesSystemMatrix F B 0 *
        (navierStokesBlockTriangular F B (pressureConvectionDiffusionPreconditioner Q Fp Ap))⁻¹)),
      lower ≤ ‖μ‖ ∧ ‖μ‖ ≤ upper := by
  intro ψ Q Ap Fp lower upper
  have hQ : Q.PosDef := pcdPressureMass_posDef φ
  obtain ⟨hAp, hFp, hT⟩ :=
    enclosedPCD_pressure_transport_boundedWind_massBounds D tr hd W φ hν hCₚ hP
  have ha : 0 < ν / (1 + Cₚ * ‖W.toLp‖ / ν) := by positivity
  have hb := add_nonneg hν.le (mul_nonneg hCₚ (norm_nonneg W.toLp))
  refine ⟨lt_min zero_lt_one (by positivity), fun μ hμ => ?_⟩
  apply (pcd_triangular_spectrum_annulus hA hQ B hη hL hΓ hcoer hcont hS Ap Fp hAp.isUnit hFp
    ha hb hγ (fun x => ?_) hμ).2
  simpa only [← mulVec_mulVec] using hT x

/-- On a fixed rectangular enclosure, the pressure Poincaré constant can be
taken to be a universal constant times the enclosure's longest side. The
Stokes lower constant is uniform for fitted Taylor–Hood meshes with the
given aspect bound, and the Stokes upper constant is one. The pressure
mass, discrete divergence, and auxiliary PCD matrices act in the same
mean-zero pressure coordinates. The pressure wind can have any bounded size. -/
theorem fittedRectanglePCD_boundedWind_spectrum_annulus
    (R : PoissonRectangle) [IsFiniteMeasure (volume.restrict (R.cell : Set (FlowSpace 2)))]
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ γ > 0, ∃ C > 0,
      ∀ {I : Type*} [Fintype I] [Nontrivial I] (M : PoissonRectangleQ1Mesh R.cell I)
        (_refinement : PoissonRectangleSideRefinement M) (_hshape : ∀ i, (M.cells i).aspect ≤ ρ)
        {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
        (φ : Module.Basis v ℝ (Chapter03.stokesRectangleQ2VelocitySpace M))
        (ψ : Module.Basis p ℝ (fittedPCDMeanZeroSobolevPressure M))
        {BD : BoundaryData R.cell} (_tr : BD.TraceFamily)
        (_hd : SobolevEuclidean.HasSmoothDensity 2 2 R.cell) (W : EnclosedPCDWind BD)
        {ν η L : ℝ} (_hν : 0 < ν) (_hη : 0 < η) (_hL : 0 < L) (F : Matrix v v ℝ)
        (_hcoer : ∀ u, η * energy (Chapter03.mixedStokesStiffness R.cell φ) u ≤ energy F u)
        (_hcont : ∀ u v, (v ⬝ᵥ (F *ᵥ u)) ^ 2 ≤ L ^ 2 *
          energy (Chapter03.mixedStokesStiffness R.cell φ) u *
          energy (Chapter03.mixedStokesStiffness R.cell φ) v),
        let ψv := ψ.map (fittedPCDMeanZeroPressureVolumeEquiv M)
        let K := Chapter03.stokesMatrixForms R.cell φ ψv 0
        let Ap := pressureLaplacianMatrix R.cell (fun i => (ψ i : SobolevEuclidean 2 1 2 R.cell))
        let Fp := pressureConvectionDiffusionMatrix R.cell ν W.toLp
          (fun i => (ψ i : SobolevEuclidean 2 1 2 R.cell))
        let lower := min 1 ((ν / (1 + (C * R.size) * ‖W.toLp‖ / ν)) * (η * γ ^ 2 / L ^ 2))
        let upper := max 1 ((ν + (C * R.size) * ‖W.toLp‖) * (1 / η))
        0 < lower ∧ ∀ μ ∈ spectrum ℂ (complexify
          (navierStokesSystemMatrix F K.divergence 0 *
            (navierStokesBlockTriangular F K.divergence
              (pressureConvectionDiffusionPreconditioner K.pressureMass Fp Ap))⁻¹)),
          lower ≤ ‖μ‖ ∧ ‖μ‖ ≤ upper := by
  have hcenter : R.center ∈ (R.cell : Set (FlowSpace 2)) := by
    rw [R.mem_cell_iff_coords]
    intro i
    fin_cases i <;>
      dsimp [PoissonRectangle.coordLower, PoissonRectangle.coordUpper, Set.mem_Ioo] <;>
      constructor <;> linarith [R.width_pos, R.height_pos]
  have hbounded : Bornology.IsBounded (R.cell : Set (FlowSpace 2)) :=
    Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)
  have hconnected := R.convex_cell.isConnected ⟨R.center, hcenter⟩
  obtain ⟨γ, hγ, hSchur⟩ := Chapter04.stokesFittedTaylorHoodSchur R.cell
    R.isLipschitzDomain_cell hbounded R.regularOpen_cell hconnected hρ
  obtain ⟨C, hC, hP⟩ := poissonRectangle_poincare_mean_zero
  refine ⟨γ, hγ, C, hC, ?_⟩
  intro I _ _ M ref hshape v p _ _ _ _ φ ψ BD tr hd W ν η L hν hη hL F hcoer hcont
    ψv K Ap Fp lower upper
  have hMass : pcdPressureMass R.cell ψ = K.pressureMass := by
    rw [pcdPressureMass_eq_poissonMassMatrix]
    ext i j
    change inner ℝ (poissonVolumeValue (ψ j : SobolevEuclidean 2 1 2 R.cell))
        (poissonVolumeValue (ψ i : SobolevEuclidean 2 1 2 R.cell)) =
      inner ℝ (ψv i : Chapter03.StokesPressure R.cell) (ψv j : Chapter03.StokesPressure R.cell)
    simp only [ψv, Module.Basis.map_apply, fittedPCDMeanZeroPressureVolumeEquiv_apply]
    exact real_inner_comm _ _
  have hStokes := hSchur M ref hshape φ ψv
  have hA : K.velocity.PosDef := hStokes.1
  have hS (x : p → ℝ) :
      γ ^ 2 * energy (pcdPressureMass R.cell ψ) x ≤
        energy (Chapter03.stokesPressureSchur K.velocity K.divergence) x ∧
      energy (Chapter03.stokesPressureSchur K.velocity K.divergence) x ≤
        (1 : ℝ) ^ 2 * energy (pcdPressureMass R.cell ψ) x := by
    simpa only [hMass, Chapter04.stokesPressureSchur, Chapter03.stokesPressureSchur, add_zero,
      one_pow, one_mul] using hStokes.2.2 x
  have hsize : 0 ≤ R.size := R.width_pos.le.trans (le_max_left _ _)
  have hP' (q : fittedPCDMeanZeroSobolevPressure M) :
      ‖poissonVolumeValue (q : SobolevEuclidean 2 1 2 R.cell)‖ ≤ C * R.size * gradNorm q.val := by
    have hmean : poissonVolumeValue q.val ∈ Chapter03.stokesMeanZeroPressure R.cell := q.property.2
    exact hP R q.val ((Chapter03.mem_stokesMeanZeroPressure _ _).mp hmean)
  have h := enclosedPCD_boundedWind_spectrum_annulus R.cell tr hd W ψ (mul_nonneg hC.le hsize)
    hP' hν hA K.divergence hη hL hγ zero_le_one hcoer hcont hS
  simpa only [hMass, one_pow] using h

end

end ElmanSilvesterWathen.Chapter09
