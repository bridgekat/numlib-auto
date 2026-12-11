import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Numlib.Galerkin.Basic
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section04
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.Section02

/-!
# Elman, Silvester and Wathen §11.3: solvers for the linearized Boussinesq step

The incremental Galerkin system solves for temperature before velocity and pressure. On a pressure
space with a nonsingular Schur block, right triangular preconditioning uses independent heat and
pressure solves followed by a velocity solve. This material accompanies Chapter 11 of
[elman2014finite].

## Deviations from the source

* The scalar coefficients in (11.27) represent the scaled temperature increment of (11.19). The
  known affine temperature lift contributes to both loads.
* The zero continuity load in (11.27) uses a discretely divergence-free old velocity and zero
  velocity lift. The general continuity load is retained.
* Quadratic positivity of the Oseen blocks does not require symmetry.
* The no-slip trace puts the constant pressure in the kernel. The claim that this is the entire
  kernel also uses discrete inf–sup on the mean-zero space.

## Not formalized

* **Section 11.3, geometry-dependent PCD and LSC convergence.** Uniform rates for the physical
  cavity require auxiliary wall-weight, transport, and inexact block-solve estimates.
-/

noncomputable section

namespace ElmanSilvesterWathen.Chapter11

open Chapter03 Chapter08 Chapter09 Chapter10 Matrix Module
open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

section TemperatureSpaces

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {ι κ η : Type*}

/-- **Equation (11.26)** of [elman2014finite]. The span of the supplied
temperature shape functions. The essential trace is imposed on the generators. -/
def equation_11_26 (shape : η → BoussinesqTemperature Ω) :
    Submodule ℝ (BoussinesqTemperature Ω) :=
  Submodule.span ℝ (Set.range shape)

/-- Homogeneous essential trace of each shape function passes to the span. -/
theorem equation_11_26_le_ker {σ : Measure (FlowSpace d)}
    (traceT : BoussinesqTemperature Ω →L[ℝ] Lp ℝ 2 σ)
    {shape : η → BoussinesqTemperature Ω} (hshape : ∀ j, traceT (shape j) = 0) :
    equation_11_26 shape ≤ traceT.ker := by
  rw [equation_11_26, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact hshape j

/-- A basis of the chosen homogeneous temperature space gives exactly the span in (11.26). -/
theorem equation_11_26_basis {S : Submodule ℝ (BoussinesqTemperature Ω)} (χ : Basis η ℝ S) :
    equation_11_26 (fun j => (χ j : BoussinesqTemperature Ω)) = S := by
  change Submodule.span ℝ (Set.range (S.subtype ∘ χ)) = S
  rw [Set.range_comp, Submodule.span_image, χ.span_eq, Submodule.map_subtype_top]

variable (X : Submodule ℝ (StokesVelocity Ω)) (P : Submodule ℝ (StokesPressure Ω))
variable (S : Submodule ℝ (BoussinesqTemperature Ω))
variable (φ : Basis ι ℝ X) (ψ : Basis κ ℝ P) (χ : Basis η ℝ S)

/-- The expansions preceding (11.27), in ambient spaces. The thermal and velocity
vectors are coefficients of free increments, with the prescribed lifts added. -/
def boussinesqIncrementCoordinates [Fintype ι] [Fintype κ] [Fintype η]
    (lu : StokesVelocity Ω) (lt : BoussinesqTemperature Ω)
    (a : ι → ℝ) (b : κ → ℝ) (c : η → ℝ) :
    StokesVelocity Ω × StokesPressure Ω × BoussinesqTemperature Ω :=
  (lu + (φ.equivFun.symm a : StokesVelocity Ω), ψ.equivFun.symm b,
    lt + (χ.equivFun.symm c : BoussinesqTemperature Ω))

/-- **Equation (11.28)** of [elman2014finite]. Mass, diffusion and convection
blocks of the scalar incremental heat solve. -/
def equation_11_28 (Q A N : Matrix η η ℝ) (ε k : ℝ) : Matrix η η ℝ :=
  Q + (ε * k / 2) • A + (k / 2) • N

/-- The temperature block assembled from the weak form has precisely the mass,
diffusion and convection coefficients of (11.28). -/
theorem boussinesqTemperatureMatrix_eq_equation_11_28
    (E : NavierStokesL4Embedding Ω) (D : BoussinesqStepData Ω) :
    boussinesqTemperatureMatrix E D S χ =
      equation_11_28
        (fun i j => boussinesqTemperatureMass Ω (χ j) (χ i))
        (fun i j => Elliptic.dirichletForm Ω (χ j) (χ i))
        (fun i j => boussinesqTemperatureConvection Ω E D.wind (χ j) (χ i))
        D.diffusivity D.step := by
  ext i j
  exact boussinesqTemperatureMatrix_apply E D S χ i j

/-- **Equation (11.29)** of [elman2014finite]. Rectangular cross-mass matrix
from a temperature coefficient vector to momentum test loads. -/
abbrev equation_11_29 (D : BoussinesqStepData Ω) : Matrix ι η ℝ :=
  boussinesqBuoyancyMatrix D X S φ χ

/-- The buoyancy entry of a component-supported velocity test is that component
of the buoyancy direction times the scalar cross mass. -/
theorem equation_11_29_component (D : BoussinesqStepData Ω) (i : ι) (j : η)
    (a : Fin d) (f : BoussinesqTemperature Ω)
    (hφ : (φ i : StokesVelocity Ω) = PiLp.single 2 a f) :
    equation_11_29 X S φ χ D i j =
      D.up a * boussinesqTemperatureMass Ω (χ j) f := by
  change boussinesqBuoyancy Ω D.up (χ j) (φ i) = _
  rw [hφ, boussinesqBuoyancy_single]

end TemperatureSpaces

section Algebra

variable {v p t : Type*}

/-- The matrix of (11.27), with velocity, pressure, and temperature indices.
The parameter `T` includes the positive time-step factor $k/2$. -/
def boussinesqSystemMatrix (F : Matrix v v ℝ) (B : Matrix p v ℝ)
    (T : Matrix v t ℝ) (H : Matrix t t ℝ) : Matrix ((v ⊕ p) ⊕ t) ((v ⊕ p) ⊕ t) ℝ :=
  fromBlocks (fromBlocks F Bᵀ B 0) (fromRows (-T) 0) 0 H

variable [Fintype v] [Fintype p] [Fintype t]
variable (F : Matrix v v ℝ) (B : Matrix p v ℝ) (T : Matrix v t ℝ) (H : Matrix t t ℝ)

/-- The assembled system separates into the heat equation, the corrected
momentum load with positive buoyancy, and the divergence equation. -/
theorem boussinesqSystemMatrix_solve_iff
    (u : v → ℝ) (q : p → ℝ) (θ : t → ℝ) (f : v → ℝ) (g : p → ℝ) (h : t → ℝ) :
    boussinesqSystemMatrix F B T H *ᵥ Sum.elim (Sum.elim u q) θ =
      Sum.elim (Sum.elim f g) h ↔
        H *ᵥ θ = h ∧ F *ᵥ u + Bᵀ *ᵥ q = f + T *ᵥ θ ∧ B *ᵥ u = g := by
  rw [boussinesqSystemMatrix, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, fromRows_mulVec]
  simp only [zero_mulVec, add_zero, zero_add, neg_mulVec]
  have hrows (a b c : v → ℝ) (e f : p → ℝ) :
      Sum.elim a e + Sum.elim (-b) 0 = Sum.elim c f ↔ a = c + b ∧ e = f := by
    have hsum : Sum.elim a e + Sum.elim (-b) (0 : p → ℝ) = Sum.elim (a - b) e := by
      funext i
      cases i <;> simp [sub_eq_add_neg]
    rw [hsum, Sum.elim_eq_iff, sub_eq_iff_eq_add]
  rw [Sum.elim_eq_iff, hrows]
  tauto

variable [DecidableEq v] [DecidableEq p] [DecidableEq t]

/-- Positive-sign pressure Schur operator in §11.3. -/
abbrev boussinesqSchur : Matrix p p ℝ := B * F⁻¹ * Bᵀ

omit [DecidableEq p] [DecidableEq t] in
/-- Once the heat increment is solved, eliminating velocity gives the
positive-sign Schur equation and primal back-substitution. -/
theorem boussinesq_schur_solve_iff (hF : IsUnit F)
    (u : v → ℝ) (q : p → ℝ) (θ : t → ℝ) (f : v → ℝ) (g : p → ℝ) (h : t → ℝ) :
    boussinesqSystemMatrix F B T H *ᵥ Sum.elim (Sum.elim u q) θ =
      Sum.elim (Sum.elim f g) h ↔
      H *ᵥ θ = h ∧
      boussinesqSchur F B *ᵥ q = (B * F⁻¹) *ᵥ (f + T *ᵥ θ) - g ∧
      F *ᵥ u = f + T *ᵥ θ - Bᵀ *ᵥ q := by
  rw [boussinesqSystemMatrix_solve_iff]
  refine and_congr_right fun _ => ?_
  have hrows : fromBlocks F Bᵀ B (0 : Matrix p p ℝ) *ᵥ Sum.elim u q =
      Sum.elim (f + T *ᵥ θ) g ↔
        F *ᵥ u + Bᵀ *ᵥ q = f + T *ᵥ θ ∧ B *ᵥ u = g := by
    simp [fromBlocks_mulVec, Sum.elim_eq_iff]
  rw [← hrows, fromBlocks_mulVec_eq_iff_schur Bᵀ B 0 hF,
    schurComplement_fromBlocks, zero_sub, neg_mulVec, neg_eq_iff_eq_neg, neg_sub]

/-- The upper factor with a supplied pressure approximation. -/
def boussinesqTriangularApproximation (F : Matrix v v ℝ) (B : Matrix p v ℝ)
    (T : Matrix v t ℝ) (H : Matrix t t ℝ) (S : Matrix p p ℝ) :
    Matrix ((v ⊕ p) ⊕ t) ((v ⊕ p) ⊕ t) ℝ :=
  fromBlocks (fromBlocks F Bᵀ 0 (-S)) (fromRows (-T) 0) 0 H

/-- **Equation (11.30)** of [elman2014finite]. The ideal triangular preconditioner
with pressure diagonal equal to the negative of the exact pressure Schur operator. -/
abbrev equation_11_30 : Matrix ((v ⊕ p) ⊕ t) ((v ⊕ p) ⊕ t) ℝ :=
  boussinesqTriangularApproximation F B T H (boussinesqSchur F B)

omit [DecidableEq v] [DecidableEq p] [DecidableEq t] in
/-- The triangular preconditioner performs the independent heat and pressure
solves before back-substitution into momentum. -/
theorem boussinesqTriangularApproximation_solve_iff (S : Matrix p p ℝ)
    (u : v → ℝ) (q : p → ℝ) (θ : t → ℝ) (f : v → ℝ) (g : p → ℝ) (h : t → ℝ) :
    boussinesqTriangularApproximation F B T H S *ᵥ Sum.elim (Sum.elim u q) θ =
      Sum.elim (Sum.elim f g) h ↔
      H *ᵥ θ = h ∧ S *ᵥ q = -g ∧ F *ᵥ u = f - Bᵀ *ᵥ q + T *ᵥ θ := by
  rw [boussinesqTriangularApproximation, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, fromRows_mulVec]
  simp only [zero_mulVec, zero_add, neg_mulVec]
  have hsum : Sum.elim (F *ᵥ u + Bᵀ *ᵥ q) (-(S *ᵥ q)) + Sum.elim (-(T *ᵥ θ)) 0 =
      Sum.elim (F *ᵥ u + Bᵀ *ᵥ q - T *ᵥ θ) (-(S *ᵥ q)) := by
    funext i
    cases i <;> simp [sub_eq_add_neg]
  rw [hsum, Sum.elim_eq_iff, Sum.elim_eq_iff, neg_eq_iff_eq_neg,
    sub_eq_iff_eq_add, ← eq_sub_iff_add_eq]
  have hcomm : f + T *ᵥ θ - Bᵀ *ᵥ q = f - Bᵀ *ᵥ q + T *ᵥ θ := by abel
  rw [hcomm]
  tauto

private theorem isUnit_upper {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    {A : Matrix i i ℝ} {D : Matrix j j ℝ} (C : Matrix i j ℝ)
    (hA : IsUnit A) (hD : IsUnit D) : IsUnit (fromBlocks A C 0 D) := by
  apply isUnit_of_isUnit_schurComplement (show IsUnit (fromBlocks A C 0 D).toBlocks₁₁ from hA)
  simpa [schurComplement_fromBlocks] using hD

/-- Invertibility of the three diagonal blocks suffices for applying the
triangular preconditioner. -/
theorem boussinesqTriangularApproximation_isUnit (S : Matrix p p ℝ)
    (hF : IsUnit F) (hS : IsUnit S) (hH : IsUnit H) :
    IsUnit (boussinesqTriangularApproximation F B T H S) :=
  isUnit_upper _ (isUnit_upper _ hF hS.neg) hH

/-- The inverse action of the upper factor. This also permits an invertible
pressure approximation in place of the exact Schur matrix. -/
theorem boussinesqTriangularApproximation_inv_mulVec (S : Matrix p p ℝ)
    (hF : IsUnit F) (hS : IsUnit S) (hH : IsUnit H)
    (f : v → ℝ) (g : p → ℝ) (h : t → ℝ) :
    let θ := H⁻¹ *ᵥ h
    let q := -(S⁻¹ *ᵥ g)
    let u := F⁻¹ *ᵥ (f - Bᵀ *ᵥ q + T *ᵥ θ)
    (boussinesqTriangularApproximation F B T H S)⁻¹ *ᵥ Sum.elim (Sum.elim f g) h =
      Sum.elim (Sum.elim u q) θ := by
  intro θ q u
  let M := boussinesqTriangularApproximation F B T H S
  have hM : IsUnit M := boussinesqTriangularApproximation_isUnit F B T H S hF hS hH
  apply (mulVec_injective_iff_isUnit.mpr hM)
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hM), one_mulVec]
  symm
  exact (boussinesqTriangularApproximation_solve_iff F B T H S u q θ f g h).mpr
    ⟨mulVec_nonsing_inv_mulVec hH h,
      by rw [show q = _ from rfl, mulVec_neg, mulVec_nonsing_inv_mulVec hS],
      mulVec_nonsing_inv_mulVec hF _⟩

/-- The three independent stages for the ideal preconditioner (11.30). -/
theorem boussinesq_triangular_preconditioner_solve
    (hF : IsUnit F) (hS : IsUnit (boussinesqSchur F B)) (hH : IsUnit H)
    (f : v → ℝ) (g : p → ℝ) (h : t → ℝ) :
    let θ := H⁻¹ *ᵥ h
    let q := -((boussinesqSchur F B)⁻¹ *ᵥ g)
    let u := F⁻¹ *ᵥ (f - Bᵀ *ᵥ q + T *ᵥ θ)
    (equation_11_30 F B T H)⁻¹ *ᵥ Sum.elim (Sum.elim f g) h =
      Sum.elim (Sum.elim u q) θ :=
  boussinesqTriangularApproximation_inv_mulVec F B T H _ hF hS hH f g h

/-- With an invertible heat block and an invertible velocity-pressure Schur
factorization, the full increment matrix is nonsingular. -/
theorem boussinesqSystemMatrix_isUnit
    (hF : IsUnit F) (hS : IsUnit (boussinesqSchur F B)) (hH : IsUnit H) :
    IsUnit (boussinesqSystemMatrix F B T H) := by
  have hs : IsUnit (navierStokesSchurComplement F B 0) := by
    simpa [navierStokesSchurComplement] using hS
  have hk := (navierStokesSchurComplement_isUnit_iff (C := 0) hF).mp hs
  exact isUnit_upper _ (by simpa [navierStokesSystemMatrix] using hk) hH

/-- The pressure stage of the Boussinesq triangular solve with a PCD block
uses one pressure mass solve, multiplication by the pressure Oseen block,
and one pressure Laplacian solve. All pressure blocks are on the chosen gauge. -/
theorem boussinesq_pcd_solve (Q Fp Ap : Matrix p p ℝ)
    (hF : IsUnit F) (hH : IsUnit H) (hQ : IsUnit Q) (hFp : IsUnit Fp) (hAp : IsUnit Ap)
    (f : v → ℝ) (g : p → ℝ) (h : t → ℝ) :
    let θ := H⁻¹ *ᵥ h
    let q := -((Ap⁻¹ * Fp * Q⁻¹) *ᵥ g)
    let u := F⁻¹ *ᵥ (f - Bᵀ *ᵥ q + T *ᵥ θ)
    (boussinesqTriangularApproximation F B T H
      (pressureConvectionDiffusionPreconditioner Q Fp Ap))⁻¹ *ᵥ Sum.elim (Sum.elim f g) h =
        Sum.elim (Sum.elim u q) θ := by
  have hS : IsUnit (pressureConvectionDiffusionPreconditioner Q Fp Ap) :=
    (hQ.mul (isUnit_nonsing_inv_iff.mpr hFp)).mul hAp
  simpa only [pressureConvectionDiffusionPreconditioner_inv Q Fp Ap hQ hFp hAp] using
    boussinesqTriangularApproximation_inv_mulVec F B T H _ hF hS hH f g h

/-- The LSC pressure stage uses two divergence Laplacian solves and one
compressed velocity multiplication. All pressure blocks are on the chosen gauge. -/
theorem boussinesq_lsc_solve (W : Matrix v v ℝ)
    (hF : IsUnit F) (hH : IsUnit H) (hG : IsUnit (pressureDivergenceLaplacian W B))
    (hC : IsUnit (pressureCommutatorCompressed W F B))
    (f : v → ℝ) (g : p → ℝ) (h : t → ℝ) :
    let G := pressureDivergenceLaplacian W B
    let C := pressureCommutatorCompressed W F B
    let θ := H⁻¹ *ᵥ h
    let q := -((G⁻¹ * C * G⁻¹) *ᵥ g)
    let u := F⁻¹ *ᵥ (f - Bᵀ *ᵥ q + T *ᵥ θ)
    (boussinesqTriangularApproximation F B T H
      (leastSquaresCommutatorPreconditioner W F B))⁻¹ *ᵥ Sum.elim (Sum.elim f g) h =
        Sum.elim (Sum.elim u q) θ := by
  have hS : IsUnit (leastSquaresCommutatorPreconditioner W F B) :=
    (hG.mul (isUnit_nonsing_inv_iff.mpr hC)).mul hG
  simpa only [leastSquaresCommutatorPreconditioner_inv W F B hG hC] using
    boussinesqTriangularApproximation_inv_mulVec F B T H _ hF hS hH f g h

/-- The right-preconditioned operator has exact velocity and temperature
diagonals, a preconditioned pressure diagonal, and two pressure-row corrections. -/
def boussinesqRightFactor (S : Matrix p p ℝ) :
    Matrix ((v ⊕ p) ⊕ t) ((v ⊕ p) ⊕ t) ℝ :=
  fromBlocks (fromBlocks 1 0 (B * F⁻¹) (boussinesqSchur F B * S⁻¹))
    (fromRows 0 (B * F⁻¹ * T * H⁻¹)) 0 1

private theorem boussinesqRightFactor_mul
    (S : Matrix p p ℝ) (hF : IsUnit F) (hS : IsUnit S) (hH : IsUnit H) :
    boussinesqRightFactor F B T H S * boussinesqTriangularApproximation F B T H S =
      boussinesqSystemMatrix F B T H := by
  have hF' := nonsing_inv_mul F ((isUnit_iff_isUnit_det _).mp hF)
  have hS' := nonsing_inv_mul S ((isUnit_iff_isUnit_det _).mp hS)
  have hH' := nonsing_inv_mul H ((isUnit_iff_isUnit_det _).mp hH)
  simp only [boussinesqRightFactor, boussinesqTriangularApproximation, boussinesqSystemMatrix,
    fromBlocks_multiply, fromBlocks_mul_fromRows, fromRows_mul, Matrix.one_mul,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg,
    zero_add, add_zero]
  have h₁ : B * F⁻¹ * F = B := by rw [Matrix.mul_assoc, hF', Matrix.mul_one]
  have h₂ : boussinesqSchur F B * S⁻¹ * S = boussinesqSchur F B := by
    rw [Matrix.mul_assoc, hS', Matrix.mul_one]
  have h₃ : B * F⁻¹ * T * H⁻¹ * H = B * F⁻¹ * T := by
    rw [Matrix.mul_assoc, hH', Matrix.mul_one]
  rw [h₁, h₂, add_neg_cancel, h₃]
  have hc : fromRows (-T) (-(B * F⁻¹ * T)) + fromRows 0 (B * F⁻¹ * T) =
      fromRows (-T) (0 : Matrix p t ℝ) := by
    ext i j
    rcases i with i | i <;>
      simp only [Matrix.add_apply, fromRows_apply_inl, fromRows_apply_inr, Matrix.zero_apply,
        Matrix.neg_apply, add_zero, neg_add_cancel]
  rw [hc, neg_zero, add_zero]

/-- Right preconditioning leaves the sole approximate diagonal block
$S\widetilde S^{-1}$ on the pressure variables. -/
theorem boussinesq_rightPreconditioned
    (S : Matrix p p ℝ) (hF : IsUnit F) (hS : IsUnit S) (hH : IsUnit H) :
    boussinesqSystemMatrix F B T H * (boussinesqTriangularApproximation F B T H S)⁻¹ =
      boussinesqRightFactor F B T H S := by
  have hM := boussinesqTriangularApproximation_isUnit F B T H S hF hS hH
  rw [← boussinesqRightFactor_mul F B T H S hF hS hH, Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hM), Matrix.mul_one]

/-- The off-diagonal pressure corrections for the ideal right factor. -/
def boussinesqPressureCorrection :
    Matrix ((v ⊕ p) ⊕ t) ((v ⊕ p) ⊕ t) ℝ :=
  fromBlocks (fromBlocks 0 0 (B * F⁻¹) 0) (fromRows 0 (B * F⁻¹ * T * H⁻¹)) 0 0

/-- The correction maps into the pressure coordinates, on which it vanishes. -/
theorem boussinesqPressureCorrection_sq :
    boussinesqPressureCorrection F B T H ^ 2 = 0 := by
  simp only [pow_two, boussinesqPressureCorrection, fromBlocks_multiply, fromBlocks_mul_fromRows,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, fromBlocks_zero, fromRows_zero]

/-- The ideal right-preconditioned system is the identity plus a square-zero
pressure correction. -/
theorem boussinesq_ideal_rightPreconditioned
    (hF : IsUnit F) (hS : IsUnit (boussinesqSchur F B)) (hH : IsUnit H) :
    boussinesqSystemMatrix F B T H * (equation_11_30 F B T H)⁻¹ =
      1 + boussinesqPressureCorrection F B T H := by
  rw [equation_11_30, boussinesq_rightPreconditioned F B T H _ hF hS hH,
    boussinesqRightFactor, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS),
    boussinesqPressureCorrection, ← fromBlocks_one, ← fromBlocks_one, fromBlocks_add,
    fromBlocks_add]
  simp

end Algebra

section AssembledSystem

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {ι κ η : Type*}
variable (E : NavierStokesL4Embedding Ω) (D : BoussinesqStepData Ω)
variable (X : Submodule ℝ (StokesVelocity Ω)) (P : Submodule ℝ (StokesPressure Ω))
variable (S : Submodule ℝ (BoussinesqTemperature Ω))
variable (φ : Basis ι ℝ X) (ψ : Basis κ ℝ P) (χ : Basis η ℝ S)

/-- The velocity block in (11.27) is the Chapter 10 Oseen block, with the
common frozen wind and the full velocity increment. -/
theorem boussinesqVelocityMatrix_eq_equation_10_40 :
    boussinesqVelocityMatrix E D X φ = equation_10_40
      (fun i j => boussinesqVelocityMass Ω (φ j) (φ i))
      (fun i j => stokesVelocityForm Ω (φ j) (φ i))
      (fun i j => navierStokesConvection Ω E D.wind (φ j) (φ i))
      D.viscosity D.step := by
  ext i j
  change D.velocityOperator E (φ j) (φ i) =
    2 * boussinesqVelocityMass Ω (φ j) (φ i) +
      (D.viscosity * D.step) * stokesVelocityForm Ω (φ j) (φ i) +
      D.step * navierStokesConvection Ω E D.wind (φ j) (φ i)
  simp [BoussinesqStepData.velocityOperator]

/-- The abstract elimination and preconditioning formulas apply directly to the
assembled Galerkin matrix of §11.2. -/
theorem boussinesqBlockMatrix_eq_systemMatrix :
    boussinesqBlockMatrix E D X P S φ ψ χ =
      boussinesqSystemMatrix (boussinesqVelocityMatrix E D X φ)
        (mixedStokesDivergence Ω φ ψ) ((D.step / 2) • equation_11_29 X S φ χ D)
        (boussinesqTemperatureMatrix E D S χ) := by
  simp only [boussinesqBlockMatrix, boussinesqSystemMatrix, equation_11_29, neg_smul]
  rfl

variable [Fintype ι] [Fintype κ] [Fintype η]

set_option maxHeartbeats 900000 in
-- The coordinate expansions and weak equations contain Sobolev subtypes.
/-- **Equation (11.27)** of [elman2014finite]. The Galerkin expansions with
affine lifts give the increment matrix and its three loads. -/
theorem equation_11_27 (hk : D.step ≠ 0)
    (lu : StokesVelocity Ω) (lt : BoussinesqTemperature Ω)
    (a : ι → ℝ) (b : κ → ℝ) (c : η → ℝ) :
    let z := boussinesqIncrementCoordinates X P S φ ψ χ lu lt a b c
    let u := D.velocity + D.step • z.1
    let θ := D.temperature + (D.step / 2) • z.2.2
    (equation_11_16 E D X u z.2.1 θ ∧ equation_11_17 P u ∧ equation_11_18 E D S θ) ↔
      boussinesqSystemMatrix (boussinesqVelocityMatrix E D X φ)
          (mixedStokesDivergence Ω φ ψ) ((D.step / 2) • equation_11_29 X S φ χ D)
          (boussinesqTemperatureMatrix E D S χ) *ᵥ Sum.elim (Sum.elim a b) c =
        boussinesqBlockLoad E D X P S φ ψ χ lu lt := by
  rw [← boussinesqBlockMatrix_eq_systemMatrix]
  exact boussinesqIncrement_iff_blockSystem E D X P S φ ψ χ hk lu lt a b c

omit [Fintype ι] [Fintype κ] [Fintype η] in
/-- The printed zero pressure load in (11.27) holds for a discretely
incompressible old velocity and a homogeneous velocity update. -/
theorem equation_11_27_pressure_load_zero (hu : equation_11_17 P D.velocity)
    (lt : BoussinesqTemperature Ω) (j : κ) :
    boussinesqBlockLoad E D X P S φ ψ χ 0 lt (Sum.inl (Sum.inr j)) = 0 :=
  boussinesqBlockLoad_pressure_zero E D X P S φ ψ χ hu lt j

end AssembledSystem

section ComponentAssembly

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {ι η : Type*}

/-- A free scalar space cut out by retaining selected members of a common shape basis. -/
def boussinesqFreeScalarSpace {Y : Submodule ℝ (BoussinesqTemperature Ω)}
    (χ : Basis η ℝ Y) (a : ι ↪ η) : Submodule ℝ (BoussinesqTemperature Ω) :=
  equation_11_26 (fun i => (χ (a i) : BoussinesqTemperature Ω))

/-- The retained scalar shapes are a basis of their free space. -/
def boussinesqFreeScalarBasis {Y : Submodule ℝ (BoussinesqTemperature Ω)}
    (χ : Basis η ℝ Y) (a : ι ↪ η) : Basis ι ℝ (boussinesqFreeScalarSpace χ a) :=
  Basis.span ((χ.linearIndependent.comp a a.injective).map' Y.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective))

/-- The free basis member is the corresponding retained shape in the ambient space. -/
@[simp]
theorem boussinesqFreeScalarBasis_apply {Y : Submodule ℝ (BoussinesqTemperature Ω)}
    (χ : Basis η ℝ Y) (a : ι ↪ η) (i : ι) :
    (boussinesqFreeScalarBasis χ a i : BoussinesqTemperature Ω) = χ (a i) :=
  Basis.coe_span_apply _ _

/-- The free heat matrix in (11.28) is the principal submatrix selected by the
thermal essential boundary conditions. Its entries use the unchanged scalar shapes. -/
theorem boussinesqFreeTemperatureMatrix {Y : Submodule ℝ (BoussinesqTemperature Ω)}
    (E : NavierStokesL4Embedding Ω) (D : BoussinesqStepData Ω)
    (χ : Basis η ℝ Y) (a : ι ↪ η) :
    boussinesqTemperatureMatrix E D (boussinesqFreeScalarSpace χ a)
      (boussinesqFreeScalarBasis χ a) =
      (boussinesqTemperatureMatrix E D Y χ).submatrix a a := by
  ext i j
  simp only [boussinesqTemperatureMatrix, Matrix.submatrix_apply,
    boussinesqFreeScalarBasis_apply]

/-- Vector velocity space assembled from the same free scalar space in each component. -/
def boussinesqComponentVelocitySpace (Y : Submodule ℝ (BoussinesqTemperature Ω)) :
    Submodule ℝ (StokesVelocity Ω) where
  carrier := {v | ∀ i, v i ∈ Y}
  zero_mem' _ := Y.zero_mem
  add_mem' hu hv i := Y.add_mem (hu i) (hv i)
  smul_mem' c _ hu i := Y.smul_mem c (hu i)

private def boussinesqComponentVelocityEquiv (Y : Submodule ℝ (BoussinesqTemperature Ω)) :
    boussinesqComponentVelocitySpace Y ≃ₗ[ℝ] (Fin d → Y) where
  toFun v i := ⟨(v : StokesVelocity Ω) i, v.property i⟩
  invFun v := ⟨WithLp.toLp 2 (fun i => (v i : BoussinesqTemperature Ω)), fun i => (v i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The scalar shapes inserted into each coordinate form the vector coefficient basis. -/
def boussinesqComponentVelocityBasis [Fintype ι]
    {Y : Submodule ℝ (BoussinesqTemperature Ω)} (φ : Basis ι ℝ Y) :
    Basis (Fin d × ι) ℝ (boussinesqComponentVelocitySpace Y) :=
  Basis.ofEquivFun ((boussinesqComponentVelocityEquiv Y).trans
    ((LinearEquiv.piCongrRight fun _ => φ.equivFun).trans
      (LinearEquiv.curry ℝ ℝ (Fin d) ι).symm))

/-- A component basis member is its scalar shape in exactly one coordinate. -/
@[simp]
theorem boussinesqComponentVelocityBasis_apply [Fintype ι]
    {Y : Submodule ℝ (BoussinesqTemperature Ω)} (φ : Basis ι ℝ Y) (i : Fin d × ι) :
    (boussinesqComponentVelocityBasis φ i : StokesVelocity Ω) =
      PiLp.single 2 i.1 (φ i.2 : BoussinesqTemperature Ω) := by
  classical
  rw [boussinesqComponentVelocityBasis, Basis.coe_ofEquivFun]
  apply WithLp.ofLp_injective 2
  funext k
  change (φ.equivFun.symm (fun j => Pi.single (M := fun _ : Fin d × ι => ℝ) i 1 (k, j)) :
    BoussinesqTemperature Ω) = _
  by_cases hk : k = i.1
  · subst k
    rw [PiLp.single_eq_same]
    have he : (fun j => Pi.single (M := fun _ : Fin d × ι => ℝ) i 1 (i.1, j)) =
        Pi.single i.2 1 := by
      funext j
      simp [Pi.single_apply, Prod.ext_iff]
    rw [he]
    simp [Basis.equivFun_symm_apply, Pi.single_apply]
  · rw [PiLp.single_eq_of_ne 2 hk]
    have he : (fun j => Pi.single (M := fun _ : Fin d × ι => ℝ) i 1 (k, j)) = 0 := by
      funext j
      simp [Prod.ext_iff, hk]
    rw [he, map_zero]
    rfl

/-- In the vector mass form, different components are orthogonal, and each
diagonal component is precisely the original scalar mass form. -/
theorem boussinesqVelocityMass_single (i j : Fin d) (u v : BoussinesqTemperature Ω) :
    boussinesqVelocityMass Ω (PiLp.single 2 j u) (PiLp.single 2 i v) =
      if i = j then boussinesqTemperatureMass Ω u v else 0 := by
  change ⟪velocityToL2 Ω (PiLp.single 2 j u), velocityToL2 Ω (PiLp.single 2 i v)⟫_ℝ = _
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · change ⟪temperatureToL2 Ω ((PiLp.single 2 j u : StokesVelocity Ω) i),
        temperatureToL2 Ω ((PiLp.single 2 i v : StokesVelocity Ω) i)⟫_ℝ = _
    by_cases h : i = j
    · subst j
      simp only [PiLp.single_eq_same]
      rfl
    · simp [h, PiLp.single_eq_same]
  · intro k _ hk
    change ⟪temperatureToL2 Ω ((PiLp.single 2 j u : StokesVelocity Ω) k),
        temperatureToL2 Ω ((PiLp.single 2 i v : StokesVelocity Ω) k)⟫_ℝ = _
    simp [hk]
  · simp

/-- In component-major ordering the velocity mass is a repeated copy of the
scalar mass on the free no-slip shapes. -/
theorem boussinesqComponentVelocityMass [Fintype ι]
    {Y : Submodule ℝ (BoussinesqTemperature Ω)} (φ : Basis ι ℝ Y) :
    (fun (i j : Fin d × ι) =>
      boussinesqVelocityMass Ω (boussinesqComponentVelocityBasis φ j)
        (boussinesqComponentVelocityBasis φ i)) =
      fun i j => if i.1 = j.1 then boussinesqTemperatureMass Ω (φ j.2) (φ i.2) else 0 := by
  funext i j
  simp only [boussinesqComponentVelocityBasis_apply, boussinesqVelocityMass_single]

/-- The velocity convection form restricted to a component equals the scalar
heat convection form for the same frozen wind. -/
theorem boussinesqVelocityConvection_single (E : NavierStokesL4Embedding Ω)
    (w : StokesVelocity Ω) (i j : Fin d) (u v : BoussinesqTemperature Ω) :
    navierStokesConvection Ω E w (PiLp.single 2 j u) (PiLp.single 2 i v) =
      if i = j then boussinesqTemperatureConvection Ω E w u v else 0 := by
  rw [navierStokesConvection_apply, boussinesqTemperatureConvection_apply, Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      simp only [PiLp.single_eq_same, ite_true]
    · rw [PiLp.single_eq_same, PiLp.single_eq_of_ne 2 h, ite_eq_right h]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← integral_zero (μ := volume.restrict (Ω : Set (FlowSpace d))) (G := ℝ)]
      apply integral_congr_ae
      have hz := Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (FlowSpace d)))
      rw [← SobolevMultiIndex.weakDerivL_apply, map_zero]
      exact hz.mono fun x hx => by
        change ((0 : StokesPressure Ω) : FlowSpace d → ℝ) x = 0 at hx
        dsimp only
        rw [hx, mul_zero, zero_mul]
  · intro k _ hk
    rw [PiLp.single_eq_of_ne 2 hk]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← integral_zero (μ := volume.restrict (Ω : Set (FlowSpace d))) (G := ℝ)]
    apply integral_congr_ae
    have hz : SobolevMultiIndex.fn (0 : BoussinesqTemperature Ω) =ᵐ[
        volume.restrict (Ω : Set (FlowSpace d))] 0 := by
      change ((temperatureToL2 Ω (0 : BoussinesqTemperature Ω)) : FlowSpace d → ℝ) =ᵐ[_] 0
      rw [map_zero]
      exact Lp.coeFn_zero ℝ 2 _
    exact hz.mono fun x hx => by
      dsimp only
      rw [show SobolevMultiIndex.fn (0 : BoussinesqTemperature Ω) x = 0 from hx, mul_zero]
  · simp

set_option maxHeartbeats 1200000 in
-- The basis coercions and Sobolev forms make the entrywise rewrites expensive.
/-- With the component basis, the momentum block in (11.27) repeats the same
scalar Oseen matrix (10.40) with zero off-diagonal component blocks. -/
theorem boussinesqComponentVelocityMatrix [Fintype ι]
    {Y : Submodule ℝ (BoussinesqTemperature Ω)} (φ : Basis ι ℝ Y)
    (E : NavierStokesL4Embedding Ω) (D : BoussinesqStepData Ω) :
    boussinesqVelocityMatrix E D (boussinesqComponentVelocitySpace Y)
      (boussinesqComponentVelocityBasis φ) =
      fun i j => if i.1 = j.1 then
        equation_10_40 (fun a b => boussinesqTemperatureMass Ω (φ b) (φ a))
          (fun a b => Elliptic.dirichletForm Ω (φ b) (φ a))
          (fun a b => boussinesqTemperatureConvection Ω E D.wind (φ b) (φ a))
          D.viscosity D.step i.2 j.2 else 0 := by
  ext i j
  rw [boussinesqVelocityMatrix_eq_equation_10_40]
  change 2 * boussinesqVelocityMass Ω _ _ + (D.viscosity * D.step) * stokesVelocityForm Ω _ _ +
    D.step * navierStokesConvection Ω E D.wind _ _ = _
  let u := (φ j.2 : BoussinesqTemperature Ω)
  let v := (φ i.2 : BoussinesqTemperature Ω)
  have hu : (boussinesqComponentVelocityBasis φ j : StokesVelocity Ω) = PiLp.single 2 j.1 u :=
    boussinesqComponentVelocityBasis_apply φ j
  have hv : (boussinesqComponentVelocityBasis φ i : StokesVelocity Ω) = PiLp.single 2 i.1 v :=
    boussinesqComponentVelocityBasis_apply φ i
  rw [hu, hv, boussinesqVelocityMass_single i.1 j.1 u v,
    stokesVelocityForm_single Ω j.1 i.1 u v,
    boussinesqVelocityConvection_single E D.wind i.1 j.1 u v]
  by_cases h : i.1 = j.1
  · rw [ite_eq_left h, ite_eq_left h.symm, ite_eq_left h, ite_eq_left h]
    rfl
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, add_zero]

/-- The action of the velocity matrix on each component is an independent
scalar Oseen matrix-vector product, as used in (11.30). -/
theorem boussinesqComponentVelocityMatrix_mulVec [Fintype ι]
    {Y : Submodule ℝ (BoussinesqTemperature Ω)} (φ : Basis ι ℝ Y)
    (E : NavierStokesL4Embedding Ω) (D : BoussinesqStepData Ω)
    (z : Fin d × ι → ℝ) (i : Fin d) (a : ι) :
    (boussinesqVelocityMatrix E D (boussinesqComponentVelocitySpace Y)
      (boussinesqComponentVelocityBasis φ) *ᵥ z) (i, a) =
      (equation_10_40 (fun b c => boussinesqTemperatureMass Ω (φ c) (φ b))
        (fun b c => Elliptic.dirichletForm Ω (φ c) (φ b))
        (fun b c => boussinesqTemperatureConvection Ω E D.wind (φ c) (φ b))
        D.viscosity D.step *ᵥ fun b => z (i, b)) a := by
  rw [boussinesqComponentVelocityMatrix]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
  · intro j _ hj
    simp only [ite_eq_right (Ne.symm hj), zero_mul, Finset.sum_const_zero]
  · simp

/-- The scalar mass used in (11.28) is the Chapter 3 mass matrix applied to
the spatial $L^2$ classes of the temperature shape functions. -/
theorem boussinesqTemperatureMass_eq_stokesPressureMass (shape : ι → BoussinesqTemperature Ω) :
    (fun i j => boussinesqTemperatureMass Ω (shape j) (shape i)) =
      stokesPressureMass (fun i => temperatureToL2 Ω (shape i)) := by
  ext i j
  exact real_inner_comm (temperatureToL2 Ω (shape i)) (temperatureToL2 Ω (shape j))

/-- Cell-supported thermal mass assembles by the Chapter 3 scatter formula.
Take the family to be the selected free shapes to assemble the heat mass
with its own boundary-condition connectivity. -/
theorem assembleBoussinesqTemperatureMass {Cell : Type*} [Fintype Cell]
    [DecidableEq ι] {Local : Cell → Type*} [∀ e, Fintype (Local e)]
    (mesh : StokesElementPartition Ω Cell) (shape : ι → BoussinesqTemperature Ω)
    (index : ∀ e, Local e → ι) (hinj : ∀ e, Function.Injective (index e))
    (hzero : ∀ e i, i ∉ Set.range (index e) →
      (temperatureToL2 Ω (shape i) : FlowSpace d → ℝ)
        =ᵐ[volume.restrict (mesh.cell e : Set (FlowSpace d))] 0) :
    (fun i j => boussinesqTemperatureMass Ω (shape j) (shape i)) =
      ∑ e, connectivity (index e) *
        stokesElementPressureMass mesh (fun i => temperatureToL2 Ω (shape i)) index e *
        (connectivity (index e))ᵀ := by
  rw [boussinesqTemperatureMass_eq_stokesPressureMass]
  exact assembleStokesPressureMass mesh _ index hinj hzero

end ComponentAssembly

section PhysicalCavityStep

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
variable {ι κ η : Type*}

local notation "G" => rectangularCavity L H

/-- The span in (11.26) satisfies the physical thermal constraints when the
temperature basis has zero trace on both essential walls. -/
theorem equation_11_26_cavity_le (heating : CavityHeating)
    {shape : η → BoussinesqTemperature G}
    (hshape : ∀ j, cavityTemperatureTrace hL hH heating (shape j) = 0) :
    equation_11_26 shape ≤ cavityTemperatureTests hL hH heating :=
  equation_11_26_le_ker (cavityTemperatureTrace hL hH heating) hshape

open SobolevMultiIndex in
/-- A continuous representative of each temperature generator can be checked
directly on the two heated and cooled wall measures. -/
theorem equation_11_26_cavity_le_of_walls (heating : CavityHeating)
    {shape : η → BoussinesqTemperature G} (f : η → FlowSpace 2 → ℝ)
    (hc : ∀ j, ContinuousOn (f j) (closure (G : Set (FlowSpace 2))))
    (hf : ∀ j, fn (shape j) =ᵐ[volume.restrict (G : Set (FlowSpace 2))] f j)
    (hhot : ∀ j, f j =ᵐ[heating.hotWall.arclength L H] 0)
    (hcold : ∀ j, f j =ᵐ[heating.coldWall.arclength L H] 0) :
    equation_11_26 shape ≤ cavityTemperatureTests hL hH heating :=
  equation_11_26_cavity_le hL hH heating
    (fun j => cavityTemperature_mem_tests_of_walls hL hH heating (hc j) (hf j) (hhot j) (hcold j))

open SobolevMultiIndex in
/-- The no-slip constraints on continuous representatives of the velocity
basis imply zero full trace throughout their span. -/
theorem cavityVelocitySpace_le_tests_of_basis
    {X : Submodule ℝ (StokesVelocity G)} (φ : Basis ι ℝ X) (f : ι → FlowSpace 2 → FlowSpace 2)
    (hc : ∀ j, ContinuousOn (f j) (closure (G : Set (FlowSpace 2))))
    (hf : ∀ j i, fn ((φ j : StokesVelocity G) i) =ᵐ[volume.restrict (G : Set (FlowSpace 2))]
      fun x => f j x i)
    (hwall : ∀ j (wall : CavityWall), f j =ᵐ[wall.arclength L H] (0 : FlowSpace 2 → FlowSpace 2)) :
    X ≤ cavityVelocityTests hL hH := by
  let Y := (cavityVelocityTests hL hH).comap X.subtype
  have hφ : Set.range φ ⊆ Y := by
    rintro _ ⟨j, rfl⟩
    exact cavityVelocity_mem_tests_of_walls hL hH (hc j) (hf j) (hwall j)
  have htop : (⊤ : Submodule ℝ X) ≤ Y :=
    φ.span_eq ▸ Submodule.span_le.mpr hφ
  exact fun x hx => htop (show (⟨x, hx⟩ : X) ∈ (⊤ : Submodule ℝ X) from Submodule.mem_top)

/-- A common basis and two selections produce physical free spaces: the
velocity selection must vanish on the full boundary and the temperature
selection only on the essential thermal walls. -/
theorem cavityFreeScalarSpaces_conforming (heating : CavityHeating)
    {Y : Submodule ℝ (BoussinesqTemperature G)} (χ : Basis η ℝ Y)
    (a : ι ↪ η) (b : κ ↪ η)
    (ha : ∀ i, (rectangularCavity_traceFamily hL hH).traceL
      2 ENNReal.ofNat_ne_top (χ (a i)) = 0)
    (hb : ∀ i, cavityTemperatureTrace hL hH heating (χ (b i)) = 0) :
    boussinesqComponentVelocitySpace (boussinesqFreeScalarSpace χ a) ≤ cavityVelocityTests hL hH ∧
    boussinesqFreeScalarSpace χ b ≤ cavityTemperatureTests hL hH heating := by
  refine ⟨fun u hu => (cavityVelocity_mem_tests_iff hL hH u).mpr fun i => ?_,
    equation_11_26_cavity_le hL hH heating hb⟩
  exact equation_11_26_le_ker _ ha (hu i)

variable [Fintype ι] [Fintype κ] [Fintype η]

set_option maxHeartbeats 1200000 in
-- The assembled endpoint includes dependent basis spaces and two trace measures.
/-- **Equation (11.27)** of [elman2014finite] in the physical rectangular
cavity. Any conforming bases subordinate to the no-slip and thermal trace
kernels can use zero velocity lift and the explicit ramped thermal lift. -/
theorem equation_11_27_cavity (heating : CavityHeating) (t₀ t₁ : ℝ)
    (D : BoussinesqStepData G) (hk : 0 < D.step)
    (hold : D.velocity ∈ cavityVelocityTests hL hH)
    (htemp : D.temperature ∈ cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH heating t₀))
    (X : Submodule ℝ (StokesVelocity G)) (P : Submodule ℝ (StokesPressure G))
    (S : Submodule ℝ (BoussinesqTemperature G))
    (hX : X ≤ cavityVelocityTests hL hH) (hS : S ≤ cavityTemperatureTests hL hH heating)
    (φ : Basis ι ℝ X) (ψ : Basis κ ℝ P) (χ : Basis η ℝ S)
    (a : ι → ℝ) (b : κ → ℝ) (c : η → ℝ) :
    let E := cavityL4Embedding hL hH
    let lt := (2 / D.step) •
      (cavityTemperatureLift hL hH heating t₁ - cavityTemperatureLift hL hH heating t₀)
    let z := boussinesqIncrementCoordinates X P S φ ψ χ 0 lt a b c
    IsBoussinesqEndpoint E D X P S (cavityVelocityTests hL hH : Set (StokesVelocity G))
      (cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH heating t₁))
      (D.velocity + D.step • z.1) z.2.1 (D.temperature + (D.step / 2) • z.2.2) ↔
      boussinesqSystemMatrix (boussinesqVelocityMatrix E D X φ)
          (mixedStokesDivergence G φ ψ) ((D.step / 2) • equation_11_29 X S φ χ D)
          (boussinesqTemperatureMatrix E D S χ) *ᵥ Sum.elim (Sum.elim a b) c =
        boussinesqBlockLoad E D X P S φ ψ χ 0 lt := by
  let E := cavityL4Embedding hL hH
  let lt := (2 / D.step) •
    (cavityTemperatureLift hL hH heating t₁ - cavityTemperatureLift hL hH heating t₀)
  let z := boussinesqIncrementCoordinates X P S φ ψ χ 0 lt a b c
  have hz : z.1 ∈ cavityVelocityTests hL hH := by
    change 0 + (φ.equivFun.symm a : StokesVelocity G) ∈ cavityVelocityTests hL hH
    rw [zero_add]
    exact hX (φ.equivFun.symm a).property
  have hu : D.velocity + D.step • z.1 ∈ cavityVelocityTests hL hH :=
    Submodule.add_mem _ hold (Submodule.smul_mem _ _ hz)
  have ht := cavityTemperatureLift_step hL hH hk.ne' t₀ t₁ D.temperature htemp
    ⟨(χ.equivFun.symm c : BoussinesqTemperature G), hS (χ.equivFun.symm c).property⟩
  change D.temperature + (D.step / 2) • z.2.2 ∈
    cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH heating t₁) at ht
  have hm := equation_11_27 E D X P S φ ψ χ hk.ne' 0 lt a b c
  constructor
  · intro h
    exact hm.mp h.2.2.2
  · intro h
    exact ⟨hk, hu, ht, hm.mpr h⟩

end PhysicalCavityStep

section PhysicalCavityPressure

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
local notation "G" => rectangularCavity L H
local notation "μ" => (volume.restrict (G : Set (FlowSpace 2)))

/-- The spatially constant pressure one on the physical rectangle. -/
def cavityPressureOne : StokesPressure G :=
  let := (rectangularCavityBoundaryData hL hH).isFiniteMeasure_volume_restrict
  Lp.const 2 μ 1

/-- The constant pressure has the representative one almost everywhere on the cavity. -/
theorem cavityPressureOne_ae :
    (cavityPressureOne hL hH : FlowSpace 2 → ℝ) =ᵐ[μ] fun _ => 1 := by
  let := (rectangularCavityBoundaryData hL hH).isFiniteMeasure_volume_restrict
  exact Lp.coeFn_const 2 μ (1 : ℝ)

/-- The constant pressure is nonzero on a rectangle with positive side lengths. -/
theorem cavityPressureOne_ne_zero : cavityPressureOne hL hH ≠ 0 := by
  have hne : (G : Set (FlowSpace 2)).Nonempty := by
    refine ⟨planeVector (L / 2) (H / 2), ?_⟩
    change planeVector _ _ 0 ∈ Set.Ioo 0 L ∧ planeVector _ _ 1 ∈ Set.Ioo 0 H
    simp only [planeVector_zero_coord, planeVector_one_coord, Set.mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hμ : μ ≠ 0 := by
    intro hz
    have hp := IsOpen.measure_pos volume (rectangularCavity L H).isOpen hne
    exact hp.ne' (by simpa using congrArg (fun m : Measure (FlowSpace 2) => m Set.univ) hz)
  let : (ae μ).NeBot := ae_neBot.mpr hμ
  intro hz
  have hz' := Lp.eq_zero_iff_ae_eq_zero.mp hz
  have he : (fun (_ : FlowSpace 2) => (1 : ℝ)) =ᵐ[μ] 0 :=
    (cavityPressureOne_ae hL hH).symm.trans hz'
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (Filter.Eventually.exists he).choose_spec

variable {ι κ : Type*} [Fintype κ]
variable {X : Submodule ℝ (StokesVelocity (rectangularCavity L H))}
variable {P : Submodule ℝ (StokesPressure (rectangularCavity L H))}
variable (ψ : Basis κ ℝ P)

/-- The physical pressure integral pulled back to coefficient space. -/
def cavityPressureCoefficientMean (hL' : 0 < L) (hH' : 0 < H)
    (basis : Basis κ ℝ P) : (κ → ℝ) →ₗ[ℝ] ℝ :=
  ((innerSL ℝ (cavityPressureOne hL' hH')).toLinearMap.comp P.subtype).comp
    basis.equivFun.symm.toLinearMap

/-- The pressure coefficient mean is the physical volume integral of the expansion. -/
theorem cavityPressureCoefficientMean_apply (q : κ → ℝ) :
    cavityPressureCoefficientMean hL hH ψ q =
      ∫ x, (ψ.equivFun.symm q : StokesPressure G) x ∂μ := by
  change ⟪cavityPressureOne hL hH, (ψ.equivFun.symm q : StokesPressure G)⟫_ℝ = _
  rw [L2.inner_eq_integral_mul]
  exact integral_congr_ae ((cavityPressureOne_ae hL hH).mono
    fun x hx => by
      dsimp only at hx ⊢
      rw [hx, one_mul])

/-- The actual volume mean detects the constant mode. -/
theorem cavityPressureCoefficientMean_one_pos (one : P)
    (hone : (one : StokesPressure G) = cavityPressureOne hL hH) :
    0 < cavityPressureCoefficientMean hL hH ψ (ψ.equivFun one) := by
  change 0 < ⟪cavityPressureOne hL hH, (ψ.equivFun.symm (ψ.equivFun one) : StokesPressure G)⟫_ℝ
  rw [LinearEquiv.symm_apply_apply, hone, real_inner_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (cavityPressureOne_ne_zero hL hH))

omit [Fintype κ] in
/-- Full no-slip trace kills the constant-pressure pairing by the physical
Gauss–Green identity. This conclusion requires no discrete inf–sup bound. -/
theorem cavityPressureOne_mem_discreteKernel
    (hX : X ≤ cavityVelocityTests hL hH) (one : P)
    (hone : (one : StokesPressure G) = cavityPressureOne hL hH) :
    one ∈ discretePressureKernel G X P := by
  refine discretePressureKernel_mem_one G (rectangularCavityBoundaryData hL hH)
    (rectangularCavity_traceFamily hL hH) one ?_ ?_
  · rw [hone]
    exact cavityPressureOne_ae hL hH
  · intro v
    exact (cavityVelocity_mem_tests_iff hL hH _).mp (hX v.property)

variable (φ : Basis ι ℝ X)

/-- The constant pressure coordinate vector is in the transpose-divergence kernel. -/
theorem cavityPressureOne_transpose_mulVec_zero
    (hX : X ≤ cavityVelocityTests hL hH) (one : P)
    (hone : (one : StokesPressure G) = cavityPressureOne hL hH) :
    (mixedStokesDivergence G φ ψ)ᵀ *ᵥ ψ.equivFun one = 0 := by
  apply (discretePressureKernel_iff_transpose_mulVec G φ ψ _).mp
  rw [LinearEquiv.symm_apply_apply]
  exact cavityPressureOne_mem_discreteKernel hL hH hX one hone

/-- The constant pressure is the entire transpose kernel provided the
discrete inf–sup lower bound holds on the physical mean-zero pressure space. -/
theorem cavityPressure_transpose_kernel_iff
    (hX : X ≤ cavityVelocityTests hL hH) (one : P)
    (hone : (one : StokesPressure G) = cavityPressureOne hL hH)
    {γ : ℝ} (hγ : 0 < γ)
    (hinf : ∀ q : P, (∫ x, ((q : StokesPressure G) : FlowSpace 2 → ℝ) x ∂μ) = 0 → q ≠ 0 →
      γ ≤ ⨆ v : X, |stokesPressureForm G q v| / (‖q‖ * ‖v‖)) (q : κ → ℝ) :
    (mixedStokesDivergence G φ ψ)ᵀ *ᵥ q = 0 ↔ ∃ α : ℝ, q = α • ψ.equivFun one := by
  have hne : one ≠ 0 := by
    intro hz
    exact cavityPressureOne_ne_zero hL hH (by simpa [hz] using hone.symm)
  have hker := discretePressureKernel_eq_span_constant G one hne
    (cavityPressureOne_mem_discreteKernel hL hH hX one hone) hγ (fun p hp => by
      apply hinf p
      have hm : cavityPressureCoefficientMean hL hH ψ (ψ.equivFun p) = 0 := by
        change ⟪cavityPressureOne hL hH, (ψ.equivFun.symm (ψ.equivFun p) : StokesPressure G)⟫_ℝ = 0
        rw [LinearEquiv.symm_apply_apply, ← hone]
        exact hp
      rwa [cavityPressureCoefficientMean_apply, LinearEquiv.symm_apply_apply] at hm)
  rw [← discretePressureKernel_iff_transpose_mulVec G φ ψ, hker, Submodule.mem_span_singleton]
  constructor <;> rintro ⟨α, ha⟩ <;> refine ⟨α, ?_⟩
  · simpa only [LinearEquiv.apply_symm_apply, map_smul] using (congrArg ψ.equivFun ha).symm
  · simpa only [LinearEquiv.symm_apply_apply, map_smul] using congrArg ψ.equivFun.symm ha.symm

end PhysicalCavityPressure

section PlanarBuoyancy

variable {Ω : Opens (FlowSpace 2)} {ι η : Type*}
variable (X : Submodule ℝ (StokesVelocity Ω)) (S : Submodule ℝ (BoussinesqTemperature Ω))
variable (φ : Basis ι ℝ X) (χ : Basis η ℝ S) (D : BoussinesqStepData Ω)

/-- In the planar upward direction, a horizontal test row has zero buoyancy. -/
theorem equation_11_29_horizontal (i : ι) (j : η)
    (f : BoussinesqTemperature Ω)
    (hup : D.up = EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    (hφ : (φ i : StokesVelocity Ω) = PiLp.single 2 (0 : Fin 2) f) :
    equation_11_29 X S φ χ D i j = 0 := by
  rw [equation_11_29_component X S φ χ D i j 0 f hφ, hup]
  simp

/-- In the planar upward direction, a vertical test row is the scalar cross mass. -/
theorem equation_11_29_vertical (i : ι) (j : η)
    (f : BoussinesqTemperature Ω)
    (hup : D.up = EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    (hφ : (φ i : StokesVelocity Ω) = PiLp.single 2 (1 : Fin 2) f) :
    equation_11_29 X S φ χ D i j = boussinesqTemperatureMass Ω (χ j) f := by
  rw [equation_11_29_component X S φ χ D i j 1 f hφ, hup]
  simp

end PlanarBuoyancy

section QuadraticPositivity

variable {v p t : Type*} [Fintype v] [Fintype p] [Fintype t]

/-- Positive mass and nonnegative diffusion and convection forms imply strict
quadratic positivity of the temperature matrix, including skew convection. -/
theorem equation_11_28_quadratic_pos {Q A N : Matrix t t ℝ}
    (hQ : Q.PosDef) (hA : A.PosSemidef) (hN : ∀ x : t → ℝ, 0 ≤ x ⬝ᵥ (N *ᵥ x))
    {ε k : ℝ} (hε : 0 ≤ ε) (hk : 0 ≤ k) {x : t → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (equation_11_28 Q A N ε k *ᵥ x) := by
  have hq : 0 < x ⬝ᵥ (Q *ᵥ x) := by simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hx
  have ha : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x
  simp only [equation_11_28, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg hq (mul_nonneg (by positivity) ha))
    (mul_nonneg (by positivity) (hN x))

/-- The scalar temperature system is nonsingular under the quadratic form hypotheses. -/
theorem equation_11_28_isUnit [DecidableEq t] {Q A N : Matrix t t ℝ}
    (hQ : Q.PosDef) (hA : A.PosSemidef) (hN : ∀ x : t → ℝ, 0 ≤ x ⬝ᵥ (N *ᵥ x))
    {ε k : ℝ} (hε : 0 ≤ ε) (hk : 0 ≤ k) : IsUnit (equation_11_28 Q A N ε k) := by
  apply isUnit_of_posDef_hermitianPart
  apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos _).mpr
  intro x hx
  simpa only [star_trivial, RCLike.re_to_real] using
    (equation_11_28_quadratic_pos hQ hA hN hε hk hx)

/-- With a quadratically positive velocity block and an injective transpose
constraint, the Schur operator is quadratically positive. -/
theorem boussinesqSchur_quadratic_pos [DecidableEq v] {F : Matrix v v ℝ} {B : Matrix p v ℝ}
    (hF : IsUnit F) (hpos : ∀ x : v → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (F *ᵥ x))
    (hB : Function.Injective Bᵀ.mulVec) {q : p → ℝ} (hq : q ≠ 0) :
    0 < q ⬝ᵥ (boussinesqSchur F B *ᵥ q) := by
  let x := F⁻¹ *ᵥ (Bᵀ *ᵥ q)
  have hx : F *ᵥ x = Bᵀ *ᵥ q := mulVec_nonsing_inv_mulVec hF _
  have hn : x ≠ 0 := by
    intro hz
    apply hq
    apply hB
    simpa [hz] using hx.symm
  rw [boussinesqSchur, ← mulVec_mulVec, ← mulVec_mulVec, ← hx]
  change 0 < q ⬝ᵥ (B *ᵥ (F⁻¹ *ᵥ (F *ᵥ x)))
  rw [nonsing_inv_mulVec_mulVec hF, ← dotProduct_transpose_mulVec, ← hx]
  simpa only [dotProduct_comm] using hpos x hn

/-- Quadratic positivity makes the pressure Schur operator nonsingular on
a space with injective transpose divergence. -/
theorem boussinesqSchur_isUnit [DecidableEq v] [DecidableEq p]
    {F : Matrix v v ℝ} {B : Matrix p v ℝ}
    (hF : IsUnit F) (hpos : ∀ x : v → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (F *ᵥ x))
    (hB : Function.Injective Bᵀ.mulVec) :
    IsUnit (boussinesqSchur F B) := by
  apply isUnit_of_posDef_hermitianPart
  apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos _).mpr
  intro q hq
  simpa only [star_trivial, RCLike.re_to_real] using boussinesqSchur_quadratic_pos hF hpos hB hq

end QuadraticPositivity

section AssembledHeatPositivity

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {η : Type*}
variable (S : Submodule ℝ (BoussinesqTemperature Ω)) (χ : Basis η ℝ S)

/-- A finite basis of temperature fields gives a positive definite $L^2$ mass matrix. -/
theorem boussinesqHeatMass_posDef [Finite η] :
    Matrix.PosDef (fun i j => boussinesqTemperatureMass Ω (χ j) (χ i) : Matrix η η ℝ) := by
  let L : S →ₗ[ℝ] StokesPressure Ω := (temperatureToL2 Ω).toLinearMap.comp S.subtype
  have hL : Function.Injective L := by
    intro x y h
    apply Subtype.ext
    exact SobolevMultiIndex.fnL_injective h
  have hχ := χ.linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hL)
  have hm : (fun i j => boussinesqTemperatureMass Ω (χ j) (χ i) : Matrix η η ℝ) =
      Matrix.gram ℝ (L ∘ χ) := by
    ext i j
    change ⟪temperatureToL2 Ω (χ j), temperatureToL2 Ω (χ i)⟫_ℝ =
      ⟪temperatureToL2 Ω (χ i), temperatureToL2 Ω (χ j)⟫_ℝ
    exact real_inner_comm _ _
  rw [hm]
  exact Matrix.posDef_gram_of_linearIndependent hχ

/-- The homogeneous temperature diffusion matrix is positive semidefinite. -/
theorem boussinesqHeatDiffusion_posSemidef [Finite η] :
    Matrix.PosSemidef (fun i j => Elliptic.dirichletForm Ω (χ j) (χ i) : Matrix η η ℝ) := by
  let _ := Fintype.ofFinite η
  let a := Elliptic.dirichletForm Ω
  let f : η → BoussinesqTemperature Ω := fun i => χ i
  change (a.gramMatrix f).PosSemidef
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (a.gramMatrix_isHermitian (Elliptic.dirichletForm_isHermitian Ω) f) fun x => ?_
  rw [star_trivial, a.dotProduct_gramMatrix_mulVec_real f x x]
  change 0 ≤ Elliptic.dirichletForm Ω _ _
  rw [Elliptic.dirichletForm_self_eq]
  positivity

/-- The actual assembled heat block is nonsingular if the frozen-convection
quadratic form is nonnegative. The mass and diffusion hypotheses follow from
the scalar Sobolev basis. -/
theorem boussinesqTemperatureMatrix_isUnit [Fintype η] [DecidableEq η]
    (E : NavierStokesL4Embedding Ω) (D : BoussinesqStepData Ω)
    (hε : 0 ≤ D.diffusivity) (hk : 0 ≤ D.step)
    (hN : ∀ x : η → ℝ, 0 ≤ x ⬝ᵥ
      (((fun i j => boussinesqTemperatureConvection Ω E D.wind (χ j) (χ i)) : Matrix η η ℝ) *ᵥ x)) :
    IsUnit (boussinesqTemperatureMatrix E D S χ) := by
  rw [boussinesqTemperatureMatrix_eq_equation_11_28]
  exact equation_11_28_isUnit (boussinesqHeatMass_posDef S χ)
    (boussinesqHeatDiffusion_posSemidef S χ) hN hε hk

end AssembledHeatPositivity

section EnclosedSystem

variable {v p t : Type*} [Fintype v] [Fintype p] [Fintype t]
variable (F : Matrix v v ℝ) (B : Matrix p v ℝ) (T : Matrix v t ℝ) (H : Matrix t t ℝ)

/-- Positivity on the divergence kernel forces the homogeneous saddle
solution to consist entirely of a pressure in the transpose kernel. -/
theorem boussinesqSaddle_kernel_iff
    (hF : ∀ u : v → ℝ, B *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ (F *ᵥ u))
    (u : v → ℝ) (q : p → ℝ) :
    fromBlocks F Bᵀ B (0 : Matrix p p ℝ) *ᵥ Sum.elim u q = 0 ↔
      u = 0 ∧ Bᵀ *ᵥ q = 0 := by
  rw [fromBlocks_mulVec_sumElim_eq_zero_iff, zero_mulVec, add_zero]
  constructor
  · rintro ⟨hu, hb⟩
    have huz : u = 0 := by
      by_contra hn
      have he := congrArg (u ⬝ᵥ ·) hu
      simp only [dotProduct_add, dotProduct_transpose_mulVec, hb, dotProduct_zero, add_zero] at he
      exact (hF u hb hn).ne' he
    exact ⟨huz, by simpa [huz] using hu⟩
  · rintro ⟨rfl, hq⟩
    simp [hq]

/-- A square real system is consistent exactly on the orthogonal complement
of its transpose kernel. -/
private theorem mulVec_solvable_iff {i : Type*} [Fintype i]
    (K : Matrix i i ℝ) (f : i → ℝ) :
    (∃ x, K *ᵥ x = f) ↔ ∀ y, Kᵀ *ᵥ y = 0 → y ⬝ᵥ f = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ y hy
    rw [← transpose_transpose K, dotProduct_transpose_mulVec, hy, dotProduct_zero]
  · intro hf
    classical
    let L := K.toEuclideanLin
    have hr : L.range = (LinearMap.adjoint L).kerᗮ := by
      rw [← LinearMap.orthogonal_range, Submodule.orthogonal_orthogonal]
    have hmem : WithLp.toLp 2 f ∈ L.range := by
      rw [hr, Submodule.mem_orthogonal]
      intro y hy
      have hz := LinearMap.mem_ker.mp hy
      change LinearMap.adjoint K.toEuclideanLin y = 0 at hz
      rw [← toEuclideanLin_transpose_eq_adjoint, toEuclideanLin_apply,
        ← WithLp.toLp_zero] at hz
      have hz' := WithLp.toLp_injective 2 hz
      rw [← WithLp.toLp_ofLp 2 y, EuclideanSpace.inner_toLp_toLp_real]
      exact hf _ hz'
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hmem
    change K.toEuclideanLin x = WithLp.toLp 2 f at hx
    rw [toEuclideanLin_apply] at hx
    exact ⟨WithLp.ofLp x, WithLp.toLp_injective 2 hx⟩

/-- The full system is solvable exactly when the pressure load is orthogonal
to the transpose-divergence kernel. The heat and momentum loads are arbitrary. -/
theorem boussinesqSystemMatrix_solvable_iff [DecidableEq t] (hH : IsUnit H)
    (hF : ∀ u : v → ℝ, B *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ (F *ᵥ u))
    (f : v → ℝ) (g : p → ℝ) (h : t → ℝ) :
    (∃ u q θ, boussinesqSystemMatrix F B T H *ᵥ Sum.elim (Sum.elim u q) θ =
      Sum.elim (Sum.elim f g) h) ↔ ∀ z, Bᵀ *ᵥ z = 0 → z ⬝ᵥ g = 0 := by
  constructor
  · rintro ⟨u, q, θ, hw⟩ z hz
    have hb := ((boussinesqSystemMatrix_solve_iff F B T H u q θ f g h).mp hw).2.2
    rw [← hb, ← transpose_transpose B, dotProduct_transpose_mulVec, hz, dotProduct_zero]
  · intro hg
    let θ := H⁻¹ *ᵥ h
    have hθ : H *ᵥ θ = h := mulVec_nonsing_inv_mulVec hH h
    let K := fromBlocks F Bᵀ B (0 : Matrix p p ℝ)
    have hFT (u : v → ℝ) (hb : B *ᵥ u = 0) (hu : u ≠ 0) :
        0 < u ⬝ᵥ (Fᵀ *ᵥ u) := by
      simpa only [dotProduct_transpose_mulVec] using hF u hb hu
    have htrans : Kᵀ = fromBlocks Fᵀ Bᵀ B 0 := by
      simp [K, fromBlocks_transpose]
    have hcompat : ∀ y, Kᵀ *ᵥ y = 0 → y ⬝ᵥ Sum.elim (f + T *ᵥ θ) g = 0 := by
      intro y hy
      let u := y ∘ Sum.inl
      let q := y ∘ Sum.inr
      have hsum : Sum.elim u q = y := by
        funext i
        cases i <;> rfl
      rw [htrans, ← hsum, boussinesqSaddle_kernel_iff Fᵀ B hFT] at hy
      rw [← hsum, sumElim_dotProduct_sumElim, hy.1, zero_dotProduct, zero_add]
      exact hg q hy.2
    obtain ⟨x, hx⟩ := (mulVec_solvable_iff K (Sum.elim (f + T *ᵥ θ) g)).mpr hcompat
    let u := x ∘ Sum.inl
    let q := x ∘ Sum.inr
    have hsum : Sum.elim u q = x := by
      funext i
      cases i <;> rfl
    rw [← hsum] at hx
    have hrows : F *ᵥ u + Bᵀ *ᵥ q = f + T *ᵥ θ ∧ B *ᵥ u = g := by
      simpa [K, fromBlocks_mulVec, Sum.elim_eq_iff] using hx
    exact ⟨u, q, θ, (boussinesqSystemMatrix_solve_iff F B T H u q θ f g h).mpr ⟨hθ, hrows⟩⟩

/-- There are no homogeneous velocity or temperature solutions under these
hypotheses. The full nullspace consists of pressure shifts. -/
theorem boussinesqSystemMatrix_kernel_iff [DecidableEq t] (hH : IsUnit H)
    (hF : ∀ u : v → ℝ, B *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ (F *ᵥ u))
    (u : v → ℝ) (q : p → ℝ) (θ : t → ℝ) :
    boussinesqSystemMatrix F B T H *ᵥ Sum.elim (Sum.elim u q) θ = 0 ↔
      u = 0 ∧ Bᵀ *ᵥ q = 0 ∧ θ = 0 := by
  have hz : Sum.elim (Sum.elim (0 : v → ℝ) (0 : p → ℝ)) (0 : t → ℝ) = 0 := by
    funext i
    rcases i with (i | i) | i <;> rfl
  rw [← hz, boussinesqSystemMatrix_solve_iff]
  constructor
  · rintro ⟨hθ, hf, hb⟩
    have hθz : θ = 0 := (mulVec_injective_iff_isUnit.mpr hH) (by simpa using hθ)
    have hK : fromBlocks F Bᵀ B (0 : Matrix p p ℝ) *ᵥ Sum.elim u q = 0 := by
      apply (fromBlocks_mulVec_sumElim_eq_zero_iff _ _ _ _ u q).mpr
      exact ⟨by simpa [hθz] using hf, by simpa using hb⟩
    obtain ⟨hu, hq⟩ := (boussinesqSaddle_kernel_iff F B hF u q).mp hK
    exact ⟨hu, hq, hθz⟩
  · rintro ⟨rfl, hq, rfl⟩
    simp [hq]

/-- Under the enclosed-flow pressure-kernel hypothesis, the only null direction
is constant pressure and compatibility is a single scalar condition. -/
theorem enclosed_boussinesq_singular_consistent [DecidableEq t] (hH : IsUnit H)
    (hF : ∀ u : v → ℝ, B *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ (F *ᵥ u))
    (c : p → ℝ) (hc : c ≠ 0)
    (hconst : ∀ q, Bᵀ *ᵥ q = 0 ↔ ∃ α : ℝ, q = α • c)
    (f : v → ℝ) (g : p → ℝ) (h : t → ℝ) :
    (∀ u q θ, boussinesqSystemMatrix F B T H *ᵥ Sum.elim (Sum.elim u q) θ = 0 ↔
      u = 0 ∧ (∃ α : ℝ, q = α • c) ∧ θ = 0) ∧
    (¬ Function.Injective (boussinesqSystemMatrix F B T H).mulVec) ∧
    ((∃ u q θ, boussinesqSystemMatrix F B T H *ᵥ Sum.elim (Sum.elim u q) θ =
      Sum.elim (Sum.elim f g) h) ↔ c ⬝ᵥ g = 0) := by
  have hker u q θ := boussinesqSystemMatrix_kernel_iff F B T H hH hF u q θ
  have hBc := (hconst c).mpr ⟨1, by simp⟩
  refine ⟨fun u q θ => by rw [hker, hconst], ?_, ?_⟩
  · intro hinj
    have he := (hker 0 c 0).mpr ⟨rfl, hBc, rfl⟩
    have hz := hinj (he.trans (mulVec_zero _).symm)
    exact hc (congrArg (fun z : ((v ⊕ p) ⊕ t) → ℝ => z ∘ Sum.inl ∘ Sum.inr) hz)
  · rw [boussinesqSystemMatrix_solvable_iff F B T H hH hF]
    refine ⟨fun hc' => hc' c hBc, fun hdot z hz => ?_⟩
    obtain ⟨α, rfl⟩ := (hconst z).mp hz
    simp [smul_dotProduct, hdot]

/-- A compatible enclosed system has a unique solution with fixed zero
pressure mean, provided the mean detects the constant-pressure direction. -/
theorem enclosed_boussinesq_gauge_unique [DecidableEq t] (hH : IsUnit H)
    (hF : ∀ u : v → ℝ, B *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ (F *ᵥ u))
    (c : p → ℝ) (hconst : ∀ q, Bᵀ *ᵥ q = 0 ↔ ∃ α : ℝ, q = α • c)
    (mean : (p → ℝ) →ₗ[ℝ] ℝ) (hmean : mean c ≠ 0)
    (f : v → ℝ) (g : p → ℝ) (h : t → ℝ) (hg : c ⬝ᵥ g = 0) :
    ∃! z : (v → ℝ) × (p → ℝ) × (t → ℝ),
      boussinesqSystemMatrix F B T H *ᵥ Sum.elim (Sum.elim z.1 z.2.1) z.2.2 =
        Sum.elim (Sum.elim f g) h ∧ mean z.2.1 = 0 := by
  have hc : c ≠ 0 := fun hz => hmean (by simp [hz])
  have hBc := (hconst c).mpr ⟨1, by simp⟩
  obtain ⟨u, q, θ, hsol⟩ :=
    ((enclosed_boussinesq_singular_consistent F B T H hH hF c hc hconst f g h).2.2).mpr hg
  obtain ⟨hθ, hmom, hdiv⟩ := (boussinesqSystemMatrix_solve_iff F B T H u q θ f g h).mp hsol
  let q₀ := q - (mean q / mean c) • c
  have hq₀ : mean q₀ = 0 := by
    rw [show q₀ = _ from rfl, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hmean, sub_self]
  have hb₀ : Bᵀ *ᵥ q₀ = Bᵀ *ᵥ q := by
    rw [show q₀ = _ from rfl, mulVec_sub, mulVec_smul, hBc, smul_zero, sub_zero]
  have hmom₀ : F *ᵥ u + Bᵀ *ᵥ q₀ = f + T *ᵥ θ := hb₀.symm ▸ hmom
  refine ⟨(u, q₀, θ), ⟨(boussinesqSystemMatrix_solve_iff F B T H u q₀ θ f g h).mpr
    ⟨hθ, hmom₀, hdiv⟩, hq₀⟩, ?_⟩
  rintro ⟨u', q', θ'⟩ ⟨hsol', hq'⟩
  obtain ⟨hθ', hmom', hdiv'⟩ := (boussinesqSystemMatrix_solve_iff F B T H u' q' θ' f g h).mp hsol'
  have htEq : θ' = θ := (mulVec_injective_iff_isUnit.mpr hH) (hθ'.trans hθ.symm)
  have hK : fromBlocks F Bᵀ B (0 : Matrix p p ℝ) *ᵥ
      Sum.elim (u' - u) (q' - q₀) = 0 := by
    apply (fromBlocks_mulVec_sumElim_eq_zero_iff _ _ _ _ _ _).mpr
    constructor
    · rw [mulVec_sub, mulVec_sub, ← add_sub_add_comm, hmom', hmom₀, htEq, sub_self]
    · simp only [zero_mulVec, add_zero, mulVec_sub, hdiv', hdiv, sub_self]
  obtain ⟨hdu, hdq⟩ := (boussinesqSaddle_kernel_iff F B hF _ _).mp hK
  obtain ⟨α, hα⟩ := (hconst (q' - q₀)).mp hdq
  have hα0 : α = 0 := by
    have he := congrArg mean hα
    simp only [map_sub, map_smul, hq', hq₀, sub_zero, smul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hmean
  have hqEq : q' = q₀ := sub_eq_zero.mp (by simpa only [hα0, zero_smul] using hα)
  exact Prod.ext (sub_eq_zero.mp hdu) (Prod.ext hqEq htEq)

end EnclosedSystem

section PhysicalCavityGauge

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
local notation "G" => rectangularCavity L H
local notation "μ" => (volume.restrict (G : Set (FlowSpace 2)))

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
variable {X : Submodule ℝ (StokesVelocity (rectangularCavity L H))}
variable {P : Submodule ℝ (StokesPressure (rectangularCavity L H))}
variable {S : Submodule ℝ (BoussinesqTemperature (rectangularCavity L H))}
variable (φ : Basis ι ℝ X) (ψ : Basis κ ℝ P) (χ : Basis η ℝ S)
variable (D : BoussinesqStepData (rectangularCavity L H))

/-- The no-slip cavity system has a zero eigenvalue in the constant pressure
direction whenever the pressure space contains constants. -/
theorem cavityBoussinesq_zero_eigenvalue [DecidableEq ι] [DecidableEq κ] [DecidableEq η]
    (hX : X ≤ cavityVelocityTests hL hH) (one : P)
    (hone : (one : StokesPressure G) = cavityPressureOne hL hH) :
    Module.End.HasEigenvalue
      (Matrix.toLin' (boussinesqBlockMatrix (cavityL4Embedding hL hH) D X P S φ ψ χ)) (0 : ℝ) := by
  let z := Sum.elim (Sum.elim (0 : ι → ℝ) (ψ.equivFun one)) (0 : η → ℝ)
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := z)
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, zero_smul]
  constructor
  · rw [boussinesqBlockMatrix_eq_systemMatrix]
    have hz : (0 : (ι ⊕ κ) ⊕ η → ℝ) =
        Sum.elim (Sum.elim (0 : ι → ℝ) (0 : κ → ℝ)) (0 : η → ℝ) := by
      funext i
      rcases i with (i | i) | i <;> rfl
    rw [hz]
    refine (boussinesqSystemMatrix_solve_iff _ _ _ _ _ _ _ _ _ _).mpr
      ⟨mulVec_zero _, ?_, mulVec_zero _⟩
    simp only [mulVec_zero, zero_add, add_zero]
    exact cavityPressureOne_transpose_mulVec_zero hL hH ψ φ hX one hone
  · intro hz
    have hc : ψ.equivFun one = 0 := congrArg (fun w => w ∘ Sum.inl ∘ Sum.inr) hz
    exact (cavityPressureCoefficientMean_one_pos hL hH ψ one hone).ne' (by simp [hc])

set_option maxHeartbeats 900000 in
-- The assembled coefficients depend on the ambient physical Sobolev spaces.
/-- A compatible cavity load has a unique coefficient solution with zero
physical pressure integral, under the mean-zero inf–sup and Oseen block
hypotheses. The lift contributions remain in the supplied loads. -/
theorem cavityBoussinesq_gauge_unique [DecidableEq η]
    (hX : X ≤ cavityVelocityTests hL hH) (one : P)
    (hone : (one : StokesPressure G) = cavityPressureOne hL hH)
    {γ : ℝ} (hγ : 0 < γ)
    (hinf : ∀ q : P, (∫ x, ((q : StokesPressure G) : FlowSpace 2 → ℝ) x ∂μ) = 0 → q ≠ 0 →
      γ ≤ ⨆ v : X, |stokesPressureForm G q v| / (‖q‖ * ‖v‖))
    (hT : IsUnit (boussinesqTemperatureMatrix (cavityL4Embedding hL hH) D S χ))
    (hF : ∀ u : ι → ℝ, mixedStokesDivergence G φ ψ *ᵥ u = 0 → u ≠ 0 →
      0 < u ⬝ᵥ (boussinesqVelocityMatrix (cavityL4Embedding hL hH) D X φ *ᵥ u))
    (f : ι → ℝ) (g : κ → ℝ) (h : η → ℝ) (hg : ψ.equivFun one ⬝ᵥ g = 0) :
    ∃! z : (ι → ℝ) × (κ → ℝ) × (η → ℝ),
      boussinesqBlockMatrix (cavityL4Embedding hL hH) D X P S φ ψ χ *ᵥ
        Sum.elim (Sum.elim z.1 z.2.1) z.2.2 = Sum.elim (Sum.elim f g) h ∧
      (∫ x, ((ψ.equivFun.symm z.2.1 : StokesPressure G) : FlowSpace 2 → ℝ) x ∂μ) = 0 := by
  simp only [boussinesqBlockMatrix_eq_systemMatrix, ← cavityPressureCoefficientMean_apply hL hH ψ]
  exact enclosed_boussinesq_gauge_unique _ _ _ _ hT hF (ψ.equivFun one)
    (cavityPressure_transpose_kernel_iff hL hH ψ φ hX one hone hγ hinf)
    (cavityPressureCoefficientMean hL hH ψ)
    (cavityPressureCoefficientMean_one_pos hL hH ψ one hone).ne' f g h hg

/-- The pressure trial and test space for the zero-integral gauge. -/
def cavityMeanZeroPressureSpace (hL' : 0 < L) (hH' : 0 < H)
    (Q : Submodule ℝ (StokesPressure (rectangularCavity L H))) :
    Submodule ℝ (StokesPressure G) :=
  letI := (rectangularCavityBoundaryData hL' hH').isFiniteMeasure_volume_restrict
  Q ⊓ stokesMeanZeroPressure G

set_option maxHeartbeats 750000 in
-- The physical gauge is a submodule of the pressure L² space.
/-- On a basis of the physical mean-zero space, the pressure Schur block
in (11.30) is invertible under the discrete inf–sup and velocity quadratic
positivity hypotheses. -/
theorem cavityBoussinesq_meanZero_schur_isUnit {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {X₀ : Submodule ℝ (StokesVelocity G)}
    (φ₀ : Basis ι ℝ X₀) (ψ₀ : Basis κ ℝ (cavityMeanZeroPressureSpace hL hH P))
    {γ : ℝ} (hγ : 0 < γ)
    (hinf : ∀ q : cavityMeanZeroPressureSpace hL hH P, q ≠ 0 →
      γ ≤ ⨆ v : X₀, |stokesPressureForm G q v| / (‖q‖ * ‖v‖))
    (F : Matrix ι ι ℝ) (hF : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (F *ᵥ x)) :
    IsUnit (boussinesqSchur F (mixedStokesDivergence G φ₀ ψ₀)) := by
  let B := mixedStokesDivergence G φ₀ ψ₀
  have hB : Function.Injective Bᵀ.mulVec := by
    intro a b hab
    have hz : Bᵀ *ᵥ (a - b) = 0 := by rw [mulVec_sub, hab, sub_self]
    have hk := (discretePressureKernel_iff_transpose_mulVec G φ₀ ψ₀ (a - b)).mpr hz
    by_contra hab'
    let q := ψ₀.equivFun.symm (a - b)
    have hq : q ≠ 0 := by
      intro he
      apply hab'
      apply sub_eq_zero.mp
      exact ψ₀.equivFun.symm.injective (he.trans (map_zero _).symm)
    have hbound := hinf q hq
    have hzero : ∀ v : X₀, stokesPressureForm G q v = 0 :=
      (mem_discretePressureKernel_iff G q).mp hk
    simp only [hzero, abs_zero, zero_div, ciSup_const] at hbound
    exact (not_le_of_gt hγ) hbound
  have hunit : IsUnit F := by
    apply isUnit_of_posDef_hermitianPart
    apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos F).mpr
    intro x hx
    simpa only [star_trivial, RCLike.re_to_real] using hF x hx
  exact boussinesqSchur_isUnit hunit hF hB

end PhysicalCavityGauge

/-- Midpoint averaging of adjacent enclosed-flow velocities retains the
discrete divergence constraint at each reset time. -/
theorem enclosed_boussinesq_averaging {d : ℕ} {Ω : Opens (FlowSpace d)}
    (P : Submodule ℝ (StokesPressure Ω)) (prev old next : StokesVelocity Ω)
    (hprev : equation_11_17 P prev) (hold : equation_11_17 P old)
    (hnext : equation_11_17 P next) :
    equation_11_17 P (equation_10_38 prev old next).1 ∧
      equation_11_17 P (equation_10_38 prev old next).2 := by
  have hn : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simpa only [equation_11_17, equation_10_33, equation_10_38, thetaInterpolant, hn, smul_add] using
    And.intro (tr_midpoint_discrete_mass Ω prev old P hprev hold)
      (tr_midpoint_discrete_mass Ω old next P hold hnext)

section IdealGMRES

open Polynomial

variable {v p t : Type*} [Fintype v] [Fintype p] [Fintype t]
variable [DecidableEq v] [DecidableEq p] [DecidableEq t]
variable (F : Matrix v v ℝ) (B : Matrix p v ℝ) (T : Matrix v t ℝ) (H : Matrix t t ℝ)

/-- On an invertible pressure space, the exact right preconditioner gives
an exact physical solution from the second minimum-residual iterate onward. -/
theorem boussinesq_ideal_gmres
    (hF : IsUnit F) (hS : IsUnit (boussinesqSchur F B)) (hH : IsUnit H)
    (b y₀ y : EuclideanSpace ℝ ((v ⊕ p) ⊕ t)) {k : ℕ} (hk : 2 ≤ k) :
    let K := boussinesqSystemMatrix F B T H
    let M := equation_11_30 F B T H
    Krylov.IsMinResidualIterate (toEuclideanLin (K * M⁻¹)) b y₀ k y →
      toEuclideanLin K (toEuclideanLin M⁻¹ y) = b := by
  intro K M hy
  let A := K * M⁻¹
  let poly : ℝ[X] := (Polynomial.X - 1) ^ 2
  have hdeg : poly.natDegree ≤ 2 := by dsimp [poly]; compute_degree
  have hzero : aeval A poly = 0 := by
    simp only [poly, map_pow, map_sub, aeval_X, map_one]
    change (boussinesqSystemMatrix F B T H * (equation_11_30 F B T H)⁻¹ - 1) ^ 2 = 0
    rw [boussinesq_ideal_rightPreconditioned F B T H hF hS hH, add_sub_cancel_left,
      boussinesqPressureCorrection_sq]
  have hL : aeval (toEuclideanLin A) poly = 0 := by
    rw [← toEuclideanLin_aeval, hzero, map_zero]
  have hres := hy.norm_residual_le_norm_aeval poly
    (natDegree_le_iff_degree_le.mp (hdeg.trans hk)) (by norm_num [poly])
  rw [hL, LinearMap.zero_apply, norm_zero] at hres
  have hz := sub_eq_zero.mp (norm_le_zero_iff.mp hres)
  simpa only [toEuclideanLin_mul_apply] using hz.symm

end IdealGMRES

end ElmanSilvesterWathen.Chapter11
