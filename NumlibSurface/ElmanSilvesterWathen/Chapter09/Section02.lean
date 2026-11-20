/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Cholesky
import Numlib.LinearAlgebra.Matrix.LeastSquares
import NumlibSurface.ElmanSilvesterWathen.Introduction
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section03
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

The four-cell pressure-potential matrices in (9.52)–(9.53) share the
Chapter 3 modes. Their gauged generalized eigenvalues are the three
nonconstant ratios in Table 9.1, and both operators are invertible on
mean-zero pressures.

For the equal-order rectangular method the first and second projection
stabilizers use the cell weights $|T|^{-1}$ and $\nu |T|^{-2}$,
respectively, in their assembled bilinear forms.

## Not formalized

* The mesh trace and flux derivations of the boundary-modified pressure
  operators and the general mesh assembly of the stabilizers in
  §§9.2.2–9.2.5 remain pending.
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

section RectangularPressurePotential

open ElmanSilvesterWathen.Chapter03
open scoped Matrix

/-- The local pressure Laplacian of (9.29), with no exterior jumps.
The internal vertical edges carry weight $h_y/h_x$ and the horizontal
edges carry $h_x/h_y$. -/
noncomputable def q1p0MacroelementPressureLaplacian (hx hy : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let x := hy / hx
  let y := hx / hy
  !![x+y, -x, 0, -y; -x, x+y, -y, 0; 0, -y, x+y, -x; -y, 0, -x, x+y]

/-- The local first stabilizer of (9.53) and (9.55) is the normalized
four-cycle jump matrix with factor one quarter. -/
noncomputable def q1p0MacroelementFirstStabilizer : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 4 : ℝ) • q1p0JumpStabilization 1

/-- Dividing the area-weighted Chapter 3 stabilization by the cell area
gives the first pressure-potential stabilizer. -/
theorem q1p0MacroelementFirstStabilizer_eq_scaled {hx hy : ℝ}
    (hxpos : 0 < hx) (hypos : 0 < hy) :
    q1p0MacroelementFirstStabilizer =
      (1 / (4 * (hx * hy))) • q1p0JumpStabilization (hx * hy) := by
  simp only [q1p0MacroelementFirstStabilizer, q1p0JumpStabilization, one_smul, smul_smul]
  congr 1
  field_simp [hxpos.ne', hypos.ne']

/-- The four-cell instance of (9.52), computed with the consistent
velocity mass inverse. -/
theorem q1p0PressurePotentialGram_eq {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy) :
    pressureDivergenceLaplacian (q1p0MacroelementVelocityMass hx hy)
      (q1p0DivergenceTranspose hx hy)ᵀ =
      (4 / 9 * (hx * hy))⁻¹ •
        ((q1p0DivergenceTranspose hx hy)ᵀ * q1p0DivergenceTranspose hx hy) := by
  rw [pressureDivergenceLaplacian, q1p0MacroelementVelocityMass_inv hxpos hypos,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, transpose_transpose]

/-- The numerator in (9.53) before imposing the constant-pressure gauge. -/
noncomputable def q1p0MacroelementPressurePotential (hx hy : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  pressureDivergenceLaplacian (q1p0MacroelementVelocityMass hx hy)
    (q1p0DivergenceTranspose hx hy)ᵀ + q1p0MacroelementFirstStabilizer

/-- In Table 9.1 the unaugmented pressure potential has the stated two
stripe eigenvalues and vanishes on the constant and checkerboard. -/
theorem q1p0PressurePotentialGram_modes {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy)
    (i : Fin 4) :
    pressureDivergenceLaplacian (q1p0MacroelementVelocityMass hx hy)
      (q1p0DivergenceTranspose hx hy)ᵀ *ᵥ q1p0PressureModes i =
      (![0, 0, 9 * hx / (4 * hy), 9 * hy / (4 * hx)] i) • q1p0PressureModes i := by
  rw [q1p0PressurePotentialGram_eq hxpos hypos, Matrix.smul_mulVec,
    q1p0DivergenceGram_mulVec_modes, smul_smul]
  congr 1
  fin_cases i <;> simp
  all_goals field_simp [hxpos.ne', hypos.ne']

/-- The first stabilizer acts by $0,1,1/2,1/2$ on the modes of (3.70). -/
theorem q1p0MacroelementFirstStabilizer_modes (i : Fin 4) :
    q1p0MacroelementFirstStabilizer *ᵥ q1p0PressureModes i =
      ((![0, 1, 1 / 2, 1 / 2] : Fin 4 → ℝ) i) • q1p0PressureModes i := by
  rw [q1p0MacroelementFirstStabilizer, Matrix.smul_mulVec, q1p0JumpStabilization_mulVec_modes,
    smul_smul]
  congr 1
  fin_cases i <;> norm_num

private noncomputable def q1p0PressureLaplacianModalValue (hx hy : ℝ) : Fin 4 → ℝ :=
  ![0, 2 * (hx / hy + hy / hx), 2 * (hx / hy), 2 * (hy / hx)]

private theorem q1p0PressureLaplacianModalValue_ne_zero {hx hy : ℝ}
    (hxpos : 0 < hx) (hypos : 0 < hy) (i : Fin 4) (hi : i ≠ 0) :
    q1p0PressureLaplacianModalValue hx hy i ≠ 0 := by
  apply ne_of_gt
  fin_cases i
  · exact (hi rfl).elim
  · change 0 < 2 * (hx / hy + hy / hx)
    positivity
  · change 0 < 2 * (hx / hy)
    positivity
  · change 0 < 2 * (hy / hx)
    positivity

/-- The local Laplacian in (9.53) has the modal metric of Table 9.1. -/
theorem q1p0MacroelementPressureLaplacian_modes (hx hy : ℝ) (i : Fin 4) :
    q1p0MacroelementPressureLaplacian hx hy *ᵥ q1p0PressureModes i =
      (![0, 2 * (hx / hy + hy / hx), 2 * (hx / hy), 2 * (hy / hx)] i) • q1p0PressureModes i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [q1p0MacroelementPressureLaplacian, q1p0PressureModes, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring

/-- The gauged generalized eigenvalues in Table 9.1. The first slot is
unused because both matrix actions on the constant mode vanish. -/
noncomputable def q1p0PressurePotentialModalRatio (hx hy : ℝ) : Fin 4 → ℝ :=
  ![0, 1 / (2 * (hx / hy + hy / hx)), (9 + 2 * (hy / hx)) / 8,
    (9 + 2 * (hx / hy)) / 8]

/-- **Table 9.1** of [elman2014finite]. The pressure potential and its
metric have the three indicated generalized eigenvalues. The equation at
the constant slot gives their common kernel, with no ratio asserted there. -/
theorem pressurePotential_macroelement_spectrum {hx hy : ℝ}
    (hxpos : 0 < hx) (hypos : 0 < hy) (i : Fin 4) :
    q1p0MacroelementPressurePotential hx hy *ᵥ q1p0PressureModes i =
      q1p0PressurePotentialModalRatio hx hy i •
        (q1p0MacroelementPressureLaplacian hx hy *ᵥ q1p0PressureModes i) := by
  rw [q1p0MacroelementPressurePotential, Matrix.add_mulVec, q1p0PressurePotentialGram_modes hxpos hypos,
    q1p0MacroelementFirstStabilizer_modes, q1p0MacroelementPressureLaplacian_modes, smul_smul, ← add_smul]
  congr 1
  have hden : 2 * (hx / hy + hy / hx) ≠ 0 := by positivity
  fin_cases i <;> simp [q1p0PressurePotentialModalRatio]
  all_goals field_simp [hxpos.ne', hypos.ne', hden]
  all_goals ring

/-- Under the mean-zero pressure gauge a generalized eigenvalue of the
four-cell stabilized model is exactly one of the three ratios in Table 9.1. -/
theorem q1p0PressurePotential_gauged_spectrum_iff {hx hy : ℝ}
    (hxpos : 0 < hx) (hypos : 0 < hy) (μ : ℝ) :
    (∃ p : Fin 4 → ℝ, q1p0PressureModes 0 ⬝ᵥ p = 0 ∧
      HasPencilEigenvector (q1p0MacroelementPressurePotential hx hy)
        (q1p0MacroelementPressureLaplacian hx hy) μ p) ↔
      ∃ i : Fin 4, i ≠ 0 ∧ μ = q1p0PressurePotentialModalRatio hx hy i := by
  let Ap := q1p0MacroelementPressureLaplacian hx hy
  let S := q1p0MacroelementPressurePotential hx hy
  let a := q1p0PressureLaplacianModalValue hx hy
  let r := q1p0PressurePotentialModalRatio hx hy
  have hA (i : Fin 4) : Ap *ᵥ q1p0PressureModes i = a i • q1p0PressureModes i :=
    q1p0MacroelementPressureLaplacian_modes hx hy i
  have hS (i : Fin 4) : S *ᵥ q1p0PressureModes i = (r i * a i) • q1p0PressureModes i := by
    rw [show S *ᵥ q1p0PressureModes i = r i • (Ap *ᵥ q1p0PressureModes i) from
      pressurePotential_macroelement_spectrum hxpos hypos i, hA, smul_smul]
  have ha (i : Fin 4) (hi : i ≠ 0) : a i ≠ 0 :=
    q1p0PressureLaplacianModalValue_ne_zero hxpos hypos i hi
  constructor
  · rintro ⟨p, hp, h⟩
    have hne : ∃ i : Fin 4, i ≠ 0 ∧ q1p0PressureModes i ⬝ᵥ p ≠ 0 := by
      by_contra! hn
      apply h.1
      have hz (i : Fin 4) : q1p0PressureModes i ⬝ᵥ p = 0 := by
        by_cases hi : i = 0
        · simpa only [hi] using hp
        · exact hn i hi
      calc
        p = ∑ i, (q1p0PressureModes i ⬝ᵥ p / 4) • q1p0PressureModes i :=
          q1p0PressureModes_expansion p
        _ = 0 := by simp [hz]
    obtain ⟨i, hi, hn⟩ := hne
    refine ⟨i, hi, ?_⟩
    have hd := congrArg (fun v => q1p0PressureModes i ⬝ᵥ v) h.2
    change q1p0PressureModes i ⬝ᵥ (S *ᵥ p) = q1p0PressureModes i ⬝ᵥ (μ • (Ap *ᵥ p)) at hd
    rw [dotProduct_smul, smul_eq_mul, q1p0_mulVec_modeCoordinate S (fun j => r j * a j) hS p i,
      q1p0_mulVec_modeCoordinate Ap a hA p i, ← mul_assoc] at hd
    exact (mul_right_cancel₀ (ha i hi) (mul_right_cancel₀ hn hd)).symm
  · rintro ⟨i, hi, rfl⟩
    refine ⟨q1p0PressureModes i, ?_, ?_, pressurePotential_macroelement_spectrum hxpos hypos i⟩
    · simp [q1p0PressureModes_orthogonal, Ne.symm hi]
    · intro hz
      have he := q1p0PressureModes_orthogonal i i
      simp [hz] at he

/-- The finite-volume pressure Laplacian is the internal-edge pairing with
edge length divided by the distance between the two cell centers. -/
theorem q1p0MacroelementPressureLaplacian_bilinear (hx hy : ℝ) (p q : Fin 4 → ℝ) :
    q ⬝ᵥ (q1p0MacroelementPressureLaplacian hx hy *ᵥ p) =
      ∑ e, (![hy / hx, hx / hy, hy / hx, hx / hy] e) *
        q1p0AdjacentPressureJump p e * q1p0AdjacentPressureJump q e := by
  simp [q1p0MacroelementPressureLaplacian, q1p0AdjacentPressureJump, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]
  ring

/-- The two operators in (9.53) can each be inverted on mean-zero pressures.
Positive widths suffice without an additional inverse assumption. -/
theorem q1p0PressurePotential_existsUnique_meanZero {hx hy : ℝ}
    (hxpos : 0 < hx) (hypos : 0 < hy) (f : Fin 4 → ℝ)
    (hf : q1p0PressureModes 0 ⬝ᵥ f = 0) :
    (∃! p : Fin 4 → ℝ, q1p0PressureModes 0 ⬝ᵥ p = 0 ∧
      q1p0MacroelementPressurePotential hx hy *ᵥ p = f) ∧
    (∃! p : Fin 4 → ℝ, q1p0PressureModes 0 ⬝ᵥ p = 0 ∧
      q1p0MacroelementPressureLaplacian hx hy *ᵥ p = f) := by
  let Ap := q1p0MacroelementPressureLaplacian hx hy
  let S := q1p0MacroelementPressurePotential hx hy
  let a := q1p0PressureLaplacianModalValue hx hy
  let r := q1p0PressurePotentialModalRatio hx hy
  have ha (i : Fin 4) (hi : i ≠ 0) : a i ≠ 0 :=
    q1p0PressureLaplacianModalValue_ne_zero hxpos hypos i hi
  have hr (i : Fin 4) (hi : i ≠ 0) : r i ≠ 0 := by
    apply ne_of_gt
    fin_cases i
    · exact (hi rfl).elim
    · change 0 < 1 / (2 * (hx / hy + hy / hx))
      positivity
    · change 0 < (9 + 2 * (hy / hx)) / 8
      positivity
    · change 0 < (9 + 2 * (hx / hy)) / 8
      positivity
  have hA (i : Fin 4) : Ap *ᵥ q1p0PressureModes i = a i • q1p0PressureModes i :=
    q1p0MacroelementPressureLaplacian_modes hx hy i
  have hS (i : Fin 4) : S *ᵥ q1p0PressureModes i = (r i * a i) • q1p0PressureModes i := by
    rw [show S *ᵥ q1p0PressureModes i = r i • (Ap *ᵥ q1p0PressureModes i) from
      pressurePotential_macroelement_spectrum hxpos hypos i, hA, smul_smul]
  exact ⟨q1p0_existsUnique_meanZero_of_modes S _ hS
      (fun i hi => mul_ne_zero (hr i hi) (ha i hi)) f hf,
    q1p0_existsUnique_meanZero_of_modes Ap a hA ha f hf⟩

/-- The diagonal velocity-mass scaling used for the second stabilizer in
(9.57), with the exact area factor for the one-interior-node patch. -/
theorem q1p0Macroelement_massScaled_diffusion {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy)
    (ν : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (q1p0MacroelementVelocityMass hx hy)⁻¹ * (ν • A) * (q1p0MacroelementVelocityMass hx hy)⁻¹ =
      (81 * ν / (16 * (hx * hy) ^ 2)) • A := by
  simp only [q1p0MacroelementVelocityMass_inv hxpos hypos, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, smul_smul]
  congr 1
  field_simp [hxpos.ne', hypos.ne']
  ring

end RectangularPressurePotential

section Q1ProjectionNormalization

open Chapter03

variable {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J]

/-- **Equation (9.56)** of [elman2014finite]. The first equal-order stabilizer
assembles the projection matrices after dividing by each cell area. -/
noncomputable def q1LeastSquaresCommutatorFirstStabilizer (nodes : A → Fin 4 → J)
    (hx hy : A → ℝ) : Matrix J J ℝ :=
  assembleQ1PressureProjection nodes hx hy (fun t => (hx t * hy t)⁻¹)

/-- **Equation (9.58)** of [elman2014finite]. The second equal-order stabilizer
uses viscosity divided by the square of each cell area. -/
noncomputable def q1LeastSquaresCommutatorSecondStabilizer (nodes : A → Fin 4 → J)
    (hx hy : A → ℝ) (ν : ℝ) : Matrix J J ℝ :=
  assembleQ1PressureProjection nodes hx hy (fun t => ν / (hx t * hy t) ^ 2)

/-- The first local contribution is the area-normalized mass minus
the outer product of the averaging weights. -/
theorem q1LeastSquaresCommutatorFirstCell_eq {hx hy : ℝ}
    (hxpos : 0 < hx) (hypos : 0 < hy) :
    (hx * hy)⁻¹ • q1RectPressureProjectionMatrix hx hy =
      (hx * hy)⁻¹ • q1RectPressureMass hx hy -
        vecMulVec q1RectPressureAverageWeights q1RectPressureAverageWeights := by
  rw [q1RectPressureProjectionMatrix, smul_sub, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero hxpos.ne' hypos.ne'), one_smul]

/-- The first normalized contribution is independent of the side lengths,
and the second is $\nu/|T|$ times the first. -/
theorem q1LeastSquaresCommutatorCell_scaling {hx hy : ℝ}
    (hxpos : 0 < hx) (hypos : 0 < hy) (ν : ℝ) :
    (hx * hy)⁻¹ • q1RectPressureProjectionMatrix hx hy =
        (1 / 144 : ℝ) • !![7, -1, -5, -1; -1, 7, -1, -5; -5, -1, 7, -1; -1, -5, -1, 7] ∧
      (ν / (hx * hy) ^ 2) • q1RectPressureProjectionMatrix hx hy =
        (ν / (hx * hy)) • ((hx * hy)⁻¹ • q1RectPressureProjectionMatrix hx hy) := by
  constructor
  · rw [q1RectPressureProjectionMatrix_eq, smul_smul]
    congr 1
    rw [← mul_div_assoc, inv_mul_cancel₀ (mul_ne_zero hxpos.ne' hypos.ne')]
  · rw [smul_smul]
    simp only [div_eq_mul_inv, pow_two, mul_inv, mul_assoc]

/-- The two assembled matrices pair through the physical mean-free cell
integrals, with exactly the weights in (9.56) and (9.58). -/
theorem q1LeastSquaresCommutatorStabilizers_bilinear (nodes : A → Fin 4 → J)
    (hx hy : A → ℝ) (hX : ∀ t, 0 < hx t) (hY : ∀ t, 0 < hy t)
    (ν : ℝ) (p q : J → ℝ) :
    let cell (t : A) := stokesCellPressureProjection (q1RectPressureMeasure (hx t) (hy t))
      (q1RectPressure (hx t) (hy t) (q ∘ nodes t))
      (q1RectPressure (hx t) (hy t) (p ∘ nodes t))
    q ⬝ᵥ (q1LeastSquaresCommutatorFirstStabilizer nodes hx hy *ᵥ p) =
        ∑ t, cell t / (hx t * hy t) ∧
      q ⬝ᵥ (q1LeastSquaresCommutatorSecondStabilizer nodes hx hy ν *ᵥ p) =
        ∑ t, (ν / (hx t * hy t) ^ 2) * cell t := by
  intro cell
  refine ⟨?_, assembleQ1PressureProjection_bilinear nodes hx hy _ hX hY p q⟩
  rw [q1LeastSquaresCommutatorFirstStabilizer, assembleQ1PressureProjection_bilinear nodes hx hy _ hX hY]
  exact Finset.sum_congr rfl fun t _ => by rw [div_eq_mul_inv, mul_comm]

/-- The local scalings in (9.56) and (9.58) preserve the constant kernel for
positive viscosity on a connected pressure-node graph. -/
theorem q1LeastSquaresCommutatorStabilizers_kernel [Nonempty J] (nodes : A → Fin 4 → J)
    (hx hy : A → ℝ) (hX : ∀ t, 0 < hx t) (hY : ∀ t, 0 < hy t)
    {ν : ℝ} (hν : 0 < ν)
    (hconnected : ∀ i j, Relation.ReflTransGen
      (fun a b : J => ∃ t k l, nodes t k = a ∧ nodes t l = b) i j)
    (p : J → ℝ) :
    (q1LeastSquaresCommutatorFirstStabilizer nodes hx hy *ᵥ p = 0 ↔ ∃ a : ℝ, p = fun _ => a) ∧
      (q1LeastSquaresCommutatorSecondStabilizer nodes hx hy ν *ᵥ p = 0 ↔ ∃ a : ℝ, p = fun _ => a) := by
  refine ⟨assembleQ1PressureProjection_kernel_of_connected nodes hx hy _ hX hY
    (fun t => inv_pos.mpr (mul_pos (hX t) (hY t))) hconnected p, ?_⟩
  exact assembleQ1PressureProjection_kernel_of_connected nodes hx hy _ hX hY
    (fun t => div_pos hν (sq_pos_of_pos (mul_pos (hX t) (hY t)))) hconnected p

end Q1ProjectionNormalization

end ElmanSilvesterWathen.Chapter09
