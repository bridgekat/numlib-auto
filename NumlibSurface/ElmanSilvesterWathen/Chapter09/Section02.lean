/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Cholesky
import Numlib.LinearAlgebra.Matrix.LeastSquares
import NumlibSurface.ElmanSilvesterWathen.Introduction
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section01

/-!
# Elman, Silvester and Wathen, Section 9.2: Pressure Schur approximations

The pressure convection–diffusion preconditioner is motivated by the commutator
of divergence with convection–diffusion. An exact matrix identity relates its
commutator defect to the Schur approximation before replacing the pressure
Laplacian factor. Weighted normal equations lead to the least-squares
commutator preconditioner, with boundary-weighted and stabilized variants.

## Deviations from the source

* **Equation (9.13)** (reading). Both terms use divergence, so the
  commutator maps velocity fields to scalar pressure fields.
* **Equations (9.16) and (9.19)** (reading). The exact identity with vanishing
  discrete commutator applies to the unstabilized Schur block. The preconditioner
  for stabilized systems is defined by the same pressure model.

## Not formalized

* The mesh trace and flux derivations of the boundary-modified pressure operators,
  and the local stabilization matrices in §§9.2.2–9.2.5 remain pending.
-/

namespace ElmanSilvesterWathen.Chapter09

open Matrix MeasureTheory TopologicalSpace
open scoped Laplacian InnerProductSpace

section DifferentialOperators

variable {d : ℕ}

/-- The convection–diffusion differential expression (9.12) of [elman2014finite].
It acts on both scalar pressure fields and Euclidean velocity fields. -/
noncomputable def pressureConvectionDiffusionOperator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : ℝ)
    (w : FlowSpace d → FlowSpace d) (u : FlowSpace d → E) : FlowSpace d → E :=
  fun x => -(ν • (Δ u) x) + VectorField.transportDeriv w u x

/-- **Equation (9.13)** of [elman2014finite]. The classical differential
commutator is evaluated on the common composition domain. -/
noncomputable def pressureConvectionDiffusionCommutator (ν : ℝ)
    (w u : FlowSpace d → FlowSpace d) : FlowSpace d → ℝ :=
  EuclideanSpace.div (pressureConvectionDiffusionOperator ν w u) -
    pressureConvectionDiffusionOperator ν w (EuclideanSpace.div u)

variable (Ω : Opens (FlowSpace d)) {m : Type*}

/-- The conforming pressure Laplacian matrix of (9.17). -/
noncomputable def pressureLaplacianMatrix (ψ : m → SobolevEuclidean d 1 2 Ω) :
    Matrix m m ℝ := fun i j => Elliptic.dirichletForm Ω (ψ j) (ψ i)

/-- The conforming pressure convection–diffusion matrix of (9.15). The
homogeneous pressure boundary conditions are encoded in the trial family. -/
noncomputable def pressureConvectionDiffusionMatrix (ν : ℝ)
    (w : Lp (FlowSpace d) ⊤ (volume.restrict (Ω : Set (FlowSpace d))))
    (ψ : m → SobolevEuclidean d 1 2 Ω) : Matrix m m ℝ :=
  fun i j => Chapter06.convectionDiffusionForm Ω ν w (ψ j) (ψ i)

/-- Column $j$ is assembled by testing the weak convection and diffusion of
shape $j$ against the pressure shapes. -/
theorem pressureConvectionDiffusionMatrix_apply (ν : ℝ)
    (w : Lp (FlowSpace d) ⊤ (volume.restrict (Ω : Set (FlowSpace d))))
    (ψ : m → SobolevEuclidean d 1 2 Ω) (i j : m) :
    pressureConvectionDiffusionMatrix Ω ν w ψ i j =
      ν * pressureLaplacianMatrix Ω ψ i j +
        ∫ x in (Ω : Set (FlowSpace d)), ⟪w x, SobolevMultiIndex.gradFn (ψ j) x⟫_ℝ *
          SobolevMultiIndex.fn (ψ i) x := by
  rw [pressureConvectionDiffusionMatrix, Chapter06.convectionDiffusionForm_apply,
    Chapter06.convectionForm_apply]
  rfl

end DifferentialOperators

section Coefficients

variable {K n m : Type*} [Field K] [Fintype n] [Fintype m]
  [DecidableEq n] [DecidableEq m]

/-- The discrete commutator of (9.14). The negative divergence and each
convection–diffusion operator use the inverse mass matrix of their output space. -/
noncomputable def discretePressureCommutator (Q Fp : Matrix m m K)
    (Qv F : Matrix n n K) (B : Matrix m n K) : Matrix m n K :=
  (Q⁻¹ * B) * (Qv⁻¹ * F) - (Q⁻¹ * Fp) * (Q⁻¹ * B)

omit [DecidableEq n] in
/-- Testing the discrete negative divergence against the pressure basis
gives the velocity-to-pressure coefficient map $Q^{-1}B$. -/
theorem discreteDivergence_riesz_iff (Q : Matrix m m K) (B : Matrix m n K)
    (hQ : IsUnit Q) (u : n → K) (r : m → K) :
    Q *ᵥ r = B *ᵥ u ↔ r = (Q⁻¹ * B) *ᵥ u := by
  rw [← mulVec_mulVec]
  constructor
  · intro h
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det Q).mp hQ), one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det Q).mp hQ), one_mulVec]

omit [DecidableEq m] in
/-- Testing the adjoint divergence against the velocity basis gives
the pressure-to-velocity coefficient map $Q_v^{-1}B^T$. -/
theorem discreteDivergence_adjoint_riesz_iff (Qv : Matrix n n K) (B : Matrix m n K)
    (hQv : IsUnit Qv) (p : m → K) (r : n → K) :
    Qv *ᵥ r = Bᵀ *ᵥ p ↔ r = (Qv⁻¹ * Bᵀ) *ᵥ p :=
  discreteDivergence_riesz_iff Qv Bᵀ hQv p r

/-- Multiplying the discrete commutator by the factors surrounding (9.16)
gives the exact difference between the modeled and true pressure Schur blocks. -/
theorem schur_commutator_defect (Q Fp : Matrix m m K) (Qv F : Matrix n n K)
    (B : Matrix m n K) (hQ : IsUnit Q) (hFp : IsUnit Fp) (hF : IsUnit F) :
    (Q * Fp⁻¹ * Q) * discretePressureCommutator Q Fp Qv F B * F⁻¹ * Bᵀ =
      Q * Fp⁻¹ * B * Qv⁻¹ * Bᵀ - B * F⁻¹ * Bᵀ := by
  let L := Q * Fp⁻¹ * Q
  have hQdet := (isUnit_iff_isUnit_det Q).mp hQ
  have hFpdet := (isUnit_iff_isUnit_det Fp).mp hFp
  have hFdet := (isUnit_iff_isUnit_det F).mp hF
  have hleft : L * ((Q⁻¹ * B) * (Qv⁻¹ * F)) * F⁻¹ =
      Q * Fp⁻¹ * B * Qv⁻¹ := by
    calc
      _ = (Q * Fp⁻¹) * (Q * Q⁻¹) * B * Qv⁻¹ * (F * F⁻¹) := by
        simp only [L, Matrix.mul_assoc]
      _ = _ := by simp only [mul_nonsing_inv _ hQdet, mul_nonsing_inv _ hFdet, Matrix.mul_one]
  have hright : L * ((Q⁻¹ * Fp) * (Q⁻¹ * B)) * F⁻¹ = B * F⁻¹ := by
    calc
      _ = Q * (Fp⁻¹ * (Q * Q⁻¹) * Fp) * Q⁻¹ * B * F⁻¹ := by
        simp only [L, Matrix.mul_assoc]
      _ = _ := by
        simp only [mul_nonsing_inv _ hQdet, nonsing_inv_mul _ hFpdet, Matrix.mul_one, Matrix.one_mul]
  change L * (_ - _) * F⁻¹ * Bᵀ = _
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hleft, hright]

/-- **Equation (9.16)** of [elman2014finite]. Vanishing discrete commutator
makes the modeled pressure Schur block exact. -/
theorem schur_eq_of_commutator_eq_zero (Q Fp : Matrix m m K) (Qv F : Matrix n n K)
    (B : Matrix m n K) (hQ : IsUnit Q) (hFp : IsUnit Fp) (hF : IsUnit F)
    (hE : discretePressureCommutator Q Fp Qv F B = 0) :
    B * F⁻¹ * Bᵀ = Q * Fp⁻¹ * B * Qv⁻¹ * Bᵀ := by
  have h := schur_commutator_defect Q Fp Qv F B hQ hFp hF
  rw [hE, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- The pressure preconditioner from (9.18). The caller chooses either a
conforming pressure Laplacian or a divergence-based approximation for $A_p$. -/
noncomputable def pressureConvectionDiffusionPreconditioner (Q Fp Ap : Matrix m m K) :
    Matrix m m K := Q * Fp⁻¹ * Ap

omit [Fintype n] [DecidableEq n] in
/-- The inverse pressure application consists of a mass solve, a multiplication
by the pressure convection–diffusion matrix, and a pressure Laplacian solve. -/
theorem pressureConvectionDiffusionPreconditioner_inv (Q Fp Ap : Matrix m m K)
    (hQ : IsUnit Q) (hFp : IsUnit Fp) (hAp : IsUnit Ap) :
    (pressureConvectionDiffusionPreconditioner Q Fp Ap)⁻¹ = Ap⁻¹ * Fp * Q⁻¹ := by
  apply Matrix.inv_eq_right_inv
  simp only [pressureConvectionDiffusionPreconditioner, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hAp),
    nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hFp),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hQ)]

/-- With stabilization, the same pressure convection–diffusion design is
used for the pressure block of the block-triangular preconditioner. -/
noncomputable def stabilizedPressureConvectionDiffusionApproximation (F : Matrix n n K)
    (B : Matrix m n K) (Q Fp Ap : Matrix m m K) : Matrix (n ⊕ m) (n ⊕ m) K :=
  navierStokesBlockTriangular F B (pressureConvectionDiffusionPreconditioner Q Fp Ap)

end Coefficients


section PressureCells

open scoped Matrix

/-- **Remark 9.5** of [elman2014finite]. A single nonzero entry of the discrete
commutator can be arbitrarily large even with identity mass matrices and
invertible convection–diffusion blocks. -/
theorem remark_9_5 (r : ℝ) (hr : 0 ≤ r) :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ),
      IsUnit F ∧ discretePressureCommutator 1 1 1 F B = !![r + 1, 0] := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![r + 2, 1]
  let B : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
  refine ⟨F, B, ?_, ?_⟩
  · change IsUnit (diagonal (![r + 2, 1] : Fin 2 → ℝ))
    rw [isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]
    apply isUnit_iff_ne_zero.mpr
    change (r + 2) * 1 ≠ 0
    positivity
  · simp only [discretePressureCommutator, inv_one, Matrix.one_mul]
    ext i j
    fin_cases i
    fin_cases j <;> simp [F, B, Matrix.vecMul_diagonal] ; ring

/-- The two-sided jump in the outgoing pressure flux, with normal wind
measured in the orientation of the first cell. -/
def directionalPressureJump (pThis pOther normalWind : ℝ) : ℝ :=
  (pThis - pOther) * normalWind

/-- The two outward fluxes combine into the directional pressure jump when
the oriented normal wind has opposite signs on the two faces. -/
theorem directionalPressureJump_eq_outward_sum (pThis pOther normalWind : ℝ) :
    directionalPressureJump pThis pOther normalWind =
      pThis * normalWind + pOther * (-normalWind) := by
  unfold directionalPressureJump
  ring

/-- Reversing orientation and swapping the two cells gives the same
two-sided flux sum. -/
theorem directionalPressureJump_swap (pThis pOther normalWind : ℝ) :
    directionalPressureJump pOther pThis (-normalWind) =
      directionalPressureJump pThis pOther normalWind := by
  unfold directionalPressureJump
  ring

/-- **Equations (9.24)–(9.26)** of [elman2014finite]. Each edge contributes
half of its integrated jump. The normal wind is sampled at the interior
edge midpoint, which suffices for an affine normal trace. -/
noncomputable def p0PressureConvectionStencil {E : Type*} [Fintype E]
    (length normalWind : E → ℝ) (p : ℝ) (neighbors : E → ℝ) : ℝ :=
  (1 / 2) * ∑ e, length e * directionalPressureJump p (neighbors e) (normalWind e)

/-- **Equation (9.27)** of [elman2014finite]. With the four edges ordered
north, west, south, east and constant wind, division by the cell area gives
the centered differences of the pressure. -/
theorem p0PressureConvectionStencil_constWind {hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (wx wy p : ℝ) (neighbors : Fin 4 → ℝ) :
    p0PressureConvectionStencil ![hx, hy, hx, hy] ![wy, -wx, -wy, wx] p neighbors / (hx * hy) =
      wx * (neighbors 1 - neighbors 3) / (2 * hx) +
        wy * (neighbors 2 - neighbors 0) / (2 * hy) := by
  simp [p0PressureConvectionStencil, directionalPressureJump, Fin.sum_univ_succ]
  field_simp [hhx, hhy]
  ring

/-- **Equation (9.28)** of [elman2014finite]. Each $P_0$ face contributes a
pressure difference weighted by the edge length divided by the normal
distance between cell centers. -/
noncomputable def p0PressureLaplacianStencil {E : Type*} [Fintype E]
    (length distance : E → ℝ) (p : ℝ) (neighbors : E → ℝ) : ℝ :=
  ∑ e, (length e / distance e) * (p - neighbors e)

/-- **Equation (9.30)** of [elman2014finite]. The rectangular Laplacian
stencil uses the two reciprocal aspect ratios. -/
theorem p0PressureLaplacianStencil_rectangle (hx hy p : ℝ) (neighbors : Fin 4 → ℝ) :
    p0PressureLaplacianStencil ![hx, hy, hx, hy] ![hy, hx, hy, hx] p neighbors =
      (hy / hx) * (2 * p - neighbors 3 - neighbors 1) +
        (hx / hy) * (2 * p - neighbors 0 - neighbors 2) := by
  simp [p0PressureLaplacianStencil, Fin.sum_univ_succ]
  ring

/-- On square cells the pressure Laplacian is the five-point row. -/
theorem p0PressureLaplacianStencil_square {h : ℝ} (hh : h ≠ 0)
    (p : ℝ) (neighbors : Fin 4 → ℝ) :
    p0PressureLaplacianStencil ![h, h, h, h] ![h, h, h, h] p neighbors =
      4 * p - ∑ j, neighbors j := by
  rw [p0PressureLaplacianStencil_rectangle, div_self hh]
  simp [Fin.sum_univ_succ]
  ring

end PressureCells


section LeastSquaresCommutator

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The adjoint of the discrete commutator with respect to the velocity and
pressure mass pairings. -/
noncomputable def weightedPressureCommutatorAdjoint
    (Q : Matrix m m ℝ) (Qv : Matrix n n ℝ) (E : Matrix m n ℝ) : Matrix n m ℝ :=
  Qv⁻¹ * Eᵀ * Q

omit [DecidableEq m] in
/-- With invertible $Q_v$, the weighted adjoint has the defining
inner-product relation for every velocity and pressure coefficient vector. -/
theorem weightedPressureCommutatorAdjoint_pairing
    (Q : Matrix m m ℝ) (Qv : Matrix n n ℝ) (E : Matrix m n ℝ)
    (hQv : IsUnit Qv) (u : n → ℝ) (p : m → ℝ) :
    (E *ᵥ u) ⬝ᵥ (Q *ᵥ p) =
      u ⬝ᵥ (Qv *ᵥ (weightedPressureCommutatorAdjoint Q Qv E *ᵥ p)) := by
  rw [weightedPressureCommutatorAdjoint, mulVec_mulVec, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hQv),
    ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

/-- The two terms of the adjoint commutator take the target-minus-design form
used for the columnwise weighted least-squares problems (9.43). -/
theorem weightedPressureCommutatorAdjoint_eq
    (Q Fp : Matrix m m ℝ) (Qv F : Matrix n n ℝ) (B : Matrix m n ℝ)
    (hQ : IsUnit Q) (hQt : Qᵀ = Q) (hQvt : Qvᵀ = Qv) :
    weightedPressureCommutatorAdjoint Q Qv (discretePressureCommutator Q Fp Qv F B) =
      Qv⁻¹ * Fᵀ * Qv⁻¹ * Bᵀ - (Qv⁻¹ * Bᵀ * Q⁻¹) * Fpᵀ := by
  rw [weightedPressureCommutatorAdjoint, discretePressureCommutator, transpose_sub,
    Matrix.mul_sub, Matrix.sub_mul]
  have hi := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hQ)
  simp only [transpose_mul, transpose_nonsing_inv, hQt, hQvt, Matrix.mul_assoc, hi,
    Matrix.mul_one]

omit [DecidableEq m] in
/-- The divergence-based pressure Laplacian. The velocity mass can be replaced
by its diagonal in practical applications. -/
noncomputable def pressureDivergenceLaplacian (T : Matrix n n ℝ) (B : Matrix m n ℝ) :
    Matrix m m ℝ := B * T⁻¹ * Bᵀ

omit [DecidableEq m] in
/-- The middle matrix in (9.44)–(9.45) is the velocity operator compressed
by the mass-scaled discrete divergence. -/
noncomputable def pressureCommutatorCompressed (T F : Matrix n n ℝ) (B : Matrix m n ℝ) :
    Matrix m m ℝ := B * T⁻¹ * F * T⁻¹ * Bᵀ

/-- **Equation (9.45)** of [elman2014finite]. The pressure block sandwiches the
inverse compressed convection–diffusion operator between pressure Laplacians. -/
noncomputable def leastSquaresCommutatorPreconditioner (T F : Matrix n n ℝ) (B : Matrix m n ℝ) :
    Matrix m m ℝ :=
  let G := pressureDivergenceLaplacian T B
  let H := pressureCommutatorCompressed T F B
  G * H⁻¹ * G

/-- The inverse of (9.45) applies two pressure Laplacian solves and a
compressed convection–diffusion matrix multiplication. -/
theorem leastSquaresCommutatorPreconditioner_inv (T F : Matrix n n ℝ) (B : Matrix m n ℝ)
    (hG : IsUnit (pressureDivergenceLaplacian T B))
    (hH : IsUnit (pressureCommutatorCompressed T F B)) :
    (leastSquaresCommutatorPreconditioner T F B)⁻¹ =
      (pressureDivergenceLaplacian T B)⁻¹ * pressureCommutatorCompressed T F B *
        (pressureDivergenceLaplacian T B)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  simp only [leastSquaresCommutatorPreconditioner, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hG),
    nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hH),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hG)]

/-- **Equation (9.46)** of [elman2014finite]. Velocity components tagged as
tangential near an essential boundary receive the parameter $\varepsilon$.
The result is the inverse velocity metric acting on the unscaled residual. -/
noncomputable def leastSquaresCommutatorBoundaryWeight (T : Matrix n n ℝ)
    (tangential : n → Bool) (ε : ℝ) : Matrix n n ℝ :=
  let Dhalf : Matrix n n ℝ := diagonal (fun i => if tangential i then Real.sqrt ε else 1)
  Dhalf * T⁻¹ * Dhalf

/-- **Equation (9.47)** of [elman2014finite]. The weighted left derivative and
middle compression use the modified boundary metric $W$. -/
noncomputable def boundaryAdjustedLeastSquaresCommutator (T F W : Matrix n n ℝ)
    (B : Matrix m n ℝ) : Matrix m m ℝ :=
  (B * W * Bᵀ) * (B * T⁻¹ * F * W * Bᵀ)⁻¹ * pressureDivergenceLaplacian T B

/-- **Equation (9.59)** of [elman2014finite]. The two stabilization matrices
modify the pressure Laplacian and the compressed velocity operator separately. -/
noncomputable def stabilizedLeastSquaresCommutator (T F : Matrix n n ℝ)
    (B : Matrix m n ℝ) (C₁ C₂ : Matrix m m ℝ) : Matrix m m ℝ :=
  let G := pressureDivergenceLaplacian T B + C₁
  G * (pressureCommutatorCompressed T F B + C₂)⁻¹ * G

/-- **Equation (9.60)** of [elman2014finite]. The left and middle stabilization
terms are scaled along with the boundary-modified pressure factors. -/
noncomputable def boundaryAdjustedStabilizedLeastSquaresCommutator (T F W : Matrix n n ℝ)
    (B : Matrix m n ℝ) (C₁ C₂ : Matrix m m ℝ) (ε : ℝ) : Matrix m m ℝ :=
  (B * W * Bᵀ + ε • C₁) * (B * T⁻¹ * F * W * Bᵀ + ε • C₂)⁻¹ *
    (pressureDivergenceLaplacian T B + C₁)


/-- **Equation (9.44)** of [elman2014finite]. The weighted normal equations
for all columns of the transpose of the pressure operator determine the
stated coefficient matrix. Invertibility of the divergence Laplacian is
required on the working pressure space. -/
theorem pressureCommutator_leastSquares_normalEquations
    (Q Fp : Matrix m m ℝ) (Qv F : Matrix n n ℝ) (B : Matrix m n ℝ)
    (hQ : IsUnit Q) (hQv : IsUnit Qv) (hQt : Qᵀ = Q) (hQvt : Qvᵀ = Qv)
    (hG : IsUnit (pressureDivergenceLaplacian Qv B)) :
    let D := Qv⁻¹ * Bᵀ * Q⁻¹
    let Y := Qv⁻¹ * Fᵀ * Qv⁻¹ * Bᵀ
    Dᵀ * Qv * D * Fpᵀ = Dᵀ * Qv * Y ↔
      Fp = pressureCommutatorCompressed Qv F B * (pressureDivergenceLaplacian Qv B)⁻¹ * Q := by
  intro D Y
  let G := pressureDivergenceLaplacian Qv B
  let H := pressureCommutatorCompressed Qv F B
  have hQdet := (isUnit_iff_isUnit_det _).mp hQ
  have hGdet : IsUnit G.det := (isUnit_iff_isUnit_det _).mp hG
  have hGt : Gᵀ = G := by
    simp only [G, pressureDivergenceLaplacian, transpose_mul, transpose_transpose,
      transpose_nonsing_inv, hQvt, Matrix.mul_assoc]
  have hsides (hQv : IsUnit Qv) :
      Dᵀ * Qv * D = Q⁻¹ * G * Q⁻¹ ∧ Dᵀ * Qv * Y = Q⁻¹ * Hᵀ := by
    have hv := (isUnit_iff_isUnit_det _).mp hQv
    constructor <;>
      simp only [D, Y, G, H, pressureDivergenceLaplacian, pressureCommutatorCompressed,
        transpose_mul, transpose_nonsing_inv, transpose_transpose, hQt, hQvt, Matrix.mul_assoc,
        nonsing_inv_mul_cancel_left _ _ hv]
  obtain ⟨hl, hr⟩ := hsides hQv
  rw [hl, hr]
  change _ ↔ Fp = H * G⁻¹ * Q
  have hcancel :
      Q⁻¹ * G * Q⁻¹ * Fpᵀ = Q⁻¹ * Hᵀ ↔ G * Q⁻¹ * Fpᵀ = Hᵀ := by
    constructor
    · intro h
      have he := congrArg (Q * ·) h
      simpa only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hQdet] using he
    · intro h
      simpa only [Matrix.mul_assoc] using congrArg (Q⁻¹ * ·) h
  rw [hcancel]
  have htranspose : G * Q⁻¹ * Fpᵀ = Hᵀ ↔ Fp * Q⁻¹ * G = H := by
    constructor <;> intro h
    · simpa only [transpose_mul, transpose_nonsing_inv, hQt, hGt, transpose_transpose,
        Matrix.mul_assoc] using congrArg transpose h
    · simpa only [transpose_mul, transpose_nonsing_inv, hQt, hGt, transpose_transpose,
        Matrix.mul_assoc] using congrArg transpose h
  rw [htranspose]
  constructor
  · intro h
    calc
      Fp = (Fp * Q⁻¹ * G) * (G⁻¹ * Q) := by
        simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hGdet,
          nonsing_inv_mul _ hQdet, Matrix.mul_one]
      _ = H * G⁻¹ * Q := by rw [h, Matrix.mul_assoc]
  · intro h
    rw [h]
    simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hQdet, nonsing_inv_mul _ hGdet,
      Matrix.mul_one]

/-- **Equation (9.43)** of [elman2014finite]. Factoring the velocity inner
product as $Q_v=R^TR$ expresses each column problem in the Euclidean norm.
The normal equations give the unique minimizing pressure matrix on the
working pressure space. -/
theorem pressureCommutator_weightedColumnMinimizers
    (Q Fp : Matrix m m ℝ) (Qv F R : Matrix n n ℝ) (B : Matrix m n ℝ)
    (hQ : IsUnit Q) (hQv : IsUnit Qv) (hQt : Qᵀ = Q) (hR : Rᴴ * R = Qv)
    (hG : IsUnit (pressureDivergenceLaplacian Qv B)) :
    let D := Qv⁻¹ * Bᵀ * Q⁻¹
    let Y := Qv⁻¹ * Fᵀ * Qv⁻¹ * Bᵀ
    (∀ j, IsLeastSquaresSolution (R * D) (R.toEuclideanLin (WithLp.toLp 2 (Y.col j)))
        (WithLp.toLp 2 (Fpᵀ.col j))) ↔
      Fp = pressureCommutatorCompressed Qv F B * (pressureDivergenceLaplacian Qv B)⁻¹ * Q := by
  intro D Y
  have hQvH : Qv.IsHermitian := by rw [← hR]; exact isHermitian_conjTranspose_mul_self R
  have hQvt : Qvᵀ = Qv := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQvH
  have hleft : (R * D)ᴴ * (R * D) = Dᵀ * Qv * D := by
    rw [conjTranspose_mul, conjTranspose_eq_transpose_of_trivial D,
      Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ R, hR, Matrix.mul_assoc]
  have hright : (R * D)ᴴ * R = Dᵀ * Qv := by
    rw [conjTranspose_mul, conjTranspose_eq_transpose_of_trivial D,
      Matrix.mul_assoc, hR]
  have hcol (j : m) :
      IsLeastSquaresSolution (R * D) (R.toEuclideanLin (WithLp.toLp 2 (Y.col j)))
        (WithLp.toLp 2 (Fpᵀ.col j)) ↔
      (Dᵀ * Qv * D * Fpᵀ).col j = (Dᵀ * Qv * Y).col j := by
    rw [isLeastSquaresSolution_iff_normalEquations, ← toEuclideanLin_mul_apply, hleft, hright]
    simp only [toEuclideanLin_toLp, (WithLp.toLp_injective 2).eq_iff, col_mul_eq_mulVec_col]
  have hnormal : Dᵀ * Qv * D * Fpᵀ = Dᵀ * Qv * Y ↔
      Fp = pressureCommutatorCompressed Qv F B * (pressureDivergenceLaplacian Qv B)⁻¹ * Q :=
    pressureCommutator_leastSquares_normalEquations Q Fp Qv F B hQ hQv hQt hQvt hG
  rw [← hnormal]
  constructor
  · intro hj
    ext i j
    exact congrFun ((hcol j).mp (hj j)) i
  · intro h j
    exact (hcol j).mpr (congrArg (fun K : Matrix m m ℝ => K.col j) h)

/-- Positive velocity mass supplies a factor for the weighted norm, and
the column problems together have a unique minimizing pressure matrix. -/
theorem pressureCommutator_existsUnique_weightedColumnMinimizer
    (Q : Matrix m m ℝ) (Qv F : Matrix n n ℝ) (B : Matrix m n ℝ)
    (hQ : IsUnit Q) (hQv : Qv.PosDef) (hQt : Qᵀ = Q)
    (hG : IsUnit (pressureDivergenceLaplacian Qv B)) :
    let D := Qv⁻¹ * Bᵀ * Q⁻¹
    let Y := Qv⁻¹ * Fᵀ * Qv⁻¹ * Bᵀ
    ∃ R : Matrix n n ℝ, Rᴴ * R = Qv ∧ ∃! Fp : Matrix m m ℝ,
      ∀ j, IsLeastSquaresSolution (R * D) (R.toEuclideanLin (WithLp.toLp 2 (Y.col j)))
        (WithLp.toLp 2 (Fpᵀ.col j)) := by
  let _ : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  obtain ⟨R, _, hR⟩ := posDef_iff_exists_isUnit_conjTranspose_mul_self.mp hQv
  let Pstar := pressureCommutatorCompressed Qv F B *
    (pressureDivergenceLaplacian Qv B)⁻¹ * Q
  refine ⟨R, hR, Pstar, ?_, ?_⟩
  · exact (pressureCommutator_weightedColumnMinimizers Q Pstar Qv F R B
      hQ hQv.isUnit hQt hR hG).mpr rfl
  · intro P hP
    exact (pressureCommutator_weightedColumnMinimizers Q P Qv F R B
      hQ hQv.isUnit hQt hR hG).mp hP

/-- Minimizing each column also minimizes the sum of squared weighted
commutator residuals over all pressure matrices. -/
theorem pressureCommutator_weightedColumnMinimizers_sum
    (Q : Matrix m m ℝ) (Qv F R : Matrix n n ℝ) (B : Matrix m n ℝ)
    (hQ : IsUnit Q) (hQv : IsUnit Qv) (hQt : Qᵀ = Q) (hR : Rᴴ * R = Qv)
    (hG : IsUnit (pressureDivergenceLaplacian Qv B)) (P : Matrix m m ℝ) :
    let D := Qv⁻¹ * Bᵀ * Q⁻¹
    let Y := Qv⁻¹ * Fᵀ * Qv⁻¹ * Bᵀ
    let Fp := pressureCommutatorCompressed Qv F B * (pressureDivergenceLaplacian Qv B)⁻¹ * Q
    (∑ j, ‖R.toEuclideanLin (WithLp.toLp 2 ((Y - D * Fpᵀ).col j))‖ ^ 2) ≤
      ∑ j, ‖R.toEuclideanLin (WithLp.toLp 2 ((Y - D * Pᵀ).col j))‖ ^ 2 := by
  intro D Y Fp
  have hOpt :=
    (pressureCommutator_weightedColumnMinimizers Q Fp Qv F R B hQ hQv hQt hR hG).mpr rfl
  have hres (Z : Matrix m m ℝ) (j : m) :
      R.toEuclideanLin (WithLp.toLp 2 ((Y - D * Zᵀ).col j)) =
        R.toEuclideanLin (WithLp.toLp 2 (Y.col j)) -
          (R * D).toEuclideanLin (WithLp.toLp 2 (Zᵀ.col j)) := by
    have hcol : (Y - D * Zᵀ).col j = Y.col j - D *ᵥ Zᵀ.col j := by
      rw [← col_mul_eq_mulVec_col]
      rfl
    rw [toEuclideanLin_mul_apply, ← map_sub, hcol, WithLp.toLp_sub, toEuclideanLin_toLp D]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [hres]
  let y := R.toEuclideanLin (WithLp.toLp 2 (Y.col j))
  let x (Z : Matrix m m ℝ) := (R * D).toEuclideanLin (WithLp.toLp 2 (Zᵀ.col j))
  change ‖y - x Fp‖ ^ 2 ≤ ‖y - x P‖ ^ 2
  rw [norm_sub_rev y (x Fp), norm_sub_rev y (x P)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hOpt j (WithLp.toLp 2 (Pᵀ.col j))) 2

/-- Substituting the solution of the weighted normal equations into the
convection–diffusion pressure model gives the least-squares Schur formula. -/
theorem leastSquaresCommutatorPreconditioner_eq_pcd
    (Q : Matrix m m ℝ) (Qv F : Matrix n n ℝ) (B : Matrix m n ℝ)
    (hQ : IsUnit Q) (hG : IsUnit (pressureDivergenceLaplacian Qv B))
    (hH : IsUnit (pressureCommutatorCompressed Qv F B)) :
    leastSquaresCommutatorPreconditioner Qv F B =
      pressureConvectionDiffusionPreconditioner Q
        (pressureCommutatorCompressed Qv F B * (pressureDivergenceLaplacian Qv B)⁻¹ * Q)
        (pressureDivergenceLaplacian Qv B) := by
  let G := pressureDivergenceLaplacian Qv B
  let H := pressureCommutatorCompressed Qv F B
  have hQdet := (isUnit_iff_isUnit_det _).mp hQ
  have hGdet : IsUnit G.det := (isUnit_iff_isUnit_det _).mp hG
  have hHdet : IsUnit H.det := (isUnit_iff_isUnit_det _).mp hH
  have hi : (H * G⁻¹ * Q)⁻¹ = Q⁻¹ * G * H⁻¹ := by
    apply Matrix.inv_eq_right_inv
    simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hQdet,
      nonsing_inv_mul_cancel_left _ _ hGdet, mul_nonsing_inv _ hHdet]
  change G * H⁻¹ * G = Q * (H * G⁻¹ * Q)⁻¹ * G
  rw [hi]
  simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hQdet]

/-- The mixed pressure-potential pencil of (9.51) uses velocity mass in both
velocity blocks and a pressure Laplacian in the metric. -/
def pressurePotentialPencil (Qv : Matrix n n ℝ) (B : Matrix m n ℝ) (Ap : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ × Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  (navierStokesSystemMatrix Qv B 0, navierStokesBlockDiagonal Qv Ap)

omit [DecidableEq m] in
/-- Away from one, the mixed pencil in (9.51) reduces to the pressure pencil
with eigenvalue $z(z-1)$. -/
theorem pressurePotentialPencil_eigenvector_iff (Qv : Matrix n n ℝ) (B : Matrix m n ℝ)
    (Ap : Matrix m m ℝ) (hQv : IsUnit Qv) {z : ℝ} (hz : z ≠ 1)
    (u : n → ℝ) (p : m → ℝ) :
    HasPencilEigenvector (pressurePotentialPencil Qv B Ap).1 (pressurePotentialPencil Qv B Ap).2
        z (Sum.elim u p) ↔
      u = (z - 1)⁻¹ • (Qv⁻¹ *ᵥ (Bᵀ *ᵥ p)) ∧
        HasPencilEigenvector (pressureDivergenceLaplacian Qv B) Ap (z * (z - 1)) p := by
  simpa only [pressurePotentialPencil, pressureDivergenceLaplacian,
    navierStokesSchurComplement, add_zero] using
    (equation_9_5_eigenvector_iff (F := Qv) (B := B) (MS := Ap) hQv hz u p)

end LeastSquaresCommutator


section OneDimensionalBoundary

/-- The constant-coefficient one-dimensional convection–diffusion expression
in (9.38). -/
noncomputable def scalarPressureTransport (ν w : ℝ) (u : ℝ → ℝ) : ℝ → ℝ :=
  fun x => -ν * deriv (deriv u) x + w * deriv u x

/-- The differential expressions commute for constant wind and viscosity
at a point where the repeated derivatives are defined. -/
theorem pressureCommutator_oneDimensional (ν w : ℝ) (u : ℝ → ℝ) (x : ℝ)
    (hu₂ : DifferentiableAt ℝ (deriv u) x)
    (hu₃ : DifferentiableAt ℝ (deriv (deriv u)) x) :
    deriv (scalarPressureTransport ν w u) x = scalarPressureTransport ν w (deriv u) x := by
  unfold scalarPressureTransport
  exact ((hu₃.hasDerivAt.const_mul (-ν)).add (hu₂.hasDerivAt.const_mul w)).deriv

/-- The example at the left endpoint in (9.41) turns the vanishing velocity
operator into the Robin pressure condition for $p=u'$. -/
theorem scalarPressureTransport_zero_iff_robin (ν w : ℝ) (u : ℝ → ℝ) :
    scalarPressureTransport ν w u 0 = 0 ↔ -ν * deriv (deriv u) 0 + w * deriv u 0 = 0 :=
  Iff.rfl

end OneDimensionalBoundary

end ElmanSilvesterWathen.Chapter09
