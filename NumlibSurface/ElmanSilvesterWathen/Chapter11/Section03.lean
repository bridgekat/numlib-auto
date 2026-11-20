import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Numlib.Variational.Galerkin
import NumlibSurface.ElmanSilvesterWathen.Chapter11.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section02

/-!
# Elman, Silvester and Wathen §11.3: solvers for the linearized Boussinesq step

The incremental Galerkin system solves for temperature before velocity and pressure.
On a pressure space with a nonsingular Schur block, right triangular preconditioning
uses independent heat and pressure solves followed by a velocity solve.

## Deviations from the source

* The scalar coefficients in (11.27) represent the scaled temperature increment
  of (11.19). The known affine temperature lift contributes to both loads.
* The zero continuity load in (11.27) uses a discretely divergence-free old
  velocity and zero velocity lift. The general continuity load is retained.
* Quadratic positivity of the Oseen blocks does not require symmetry.

## Not formalized

The basis and trace maps are inputs. Constructing conforming polynomial spaces
on the concrete meshes and verifying the practical PCD and LSC benchmark
performance require additional hypotheses.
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
