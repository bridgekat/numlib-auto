/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.OperatorNorm
import Numlib.Analysis.Normed.Operator.Spectrum.Normal
import Numlib.LinearAlgebra.Eigenspace.SymmetricPencil
import Numlib.LinearAlgebra.Matrix.SaddlePoint.BlockSolve
import Numlib.NumericalLinearAlgebra.Stationary.Richardson
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.ChebyshevPressure
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter05.Section02

/-!
# Elman, Silvester and Wathen, Section 5.3: Preconditioning Poisson control

The zero-stabilization saddle matrix admits exact block diagonal preconditioning. For equal state
and control mass matrices, the two Schur approximations separate the large-regularization model from
the matched stiffness-plus-mass model. This material accompanies Chapter 5 of [elman2014finite].

## Deviations from the source

* In Theorem 5.1 the Euclidean contraction holds for every initial error.
* A one-step Chebyshev mass solve multiplies the inverse diagonal by the reciprocal interval
  midpoint. Both blocks recover the inverse diagonal exactly when both midpoints are normalized to
  one.
* Three ideal MINRES steps are an upper bound. The eigenvalue factors with exponent zero disappear
  in the corresponding degenerate dimensions.

## Not formalized

* The practical matched Schur bounds assume mass scaling and a uniform Euclidean contraction for the
  shifted solve. Verifying these hypotheses for a concrete AMG realization remains open. Tables
  5.1–5.2 record numerical measurements.

* **Section 5.3, geometric multigrid for the shifted blocks.** Uniform convergence on physical
  hierarchies requires compatible transfers and smoothing estimates.
-/

namespace ElmanSilvesterWathen.Chapter05

open Matrix
open ElmanSilvesterWathen.Chapter04
open scoped Matrix.Norms.L2Operator
open scoped Polynomial
open Polynomial

noncomputable section

variable {n m : Type*} [Fintype n] [Fintype m]

section IdealBlock

/-- **Equation (5.14)** of [elman2014finite]. The saddle matrix with
zero multiplier block. -/
abbrev equation_5_14 (H : Matrix n n ℝ) (B : Matrix m n ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks H Bᵀ B (-0)

omit [Fintype n] [Fintype m] in
/-- The bottom-right block of (5.14) is zero. -/
@[simp] theorem equation_5_14_blocks (H : Matrix n n ℝ) (B : Matrix m n ℝ) :
    equation_5_14 H B = fromBlocks H Bᵀ B 0 := by rw [equation_5_14, neg_zero]

variable [DecidableEq n] [DecidableEq m]

/-- **Equation (5.15)** of [elman2014finite]. The ideal diagonal preconditioner
uses the primal block and the positive multiplier Schur complement. -/
abbrev equation_5_15 (H : Matrix n n ℝ) (B : Matrix m n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  stokesBlockDiagonalPreconditioner H (stokesPressureSchur H B 0)

omit [Fintype m] [DecidableEq m] in
/-- The block diagonal has the explicit positive multiplier Schur block. -/
@[simp] theorem equation_5_15_blocks (H : Matrix n n ℝ) (B : Matrix m n ℝ) :
    equation_5_15 H B = fromBlocks H 0 0 (B * H⁻¹ * Bᵀ) := by
  simp [equation_5_15, stokesPressureSchur]

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
/-- The Poisson control KKT system has primal block $\operatorname{diag}(Q,\beta R)$
and constraint block $[A,-C]$. -/
theorem poissonControlKKT_eq_equation_5_14 (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (A : Matrix n n ℝ) (C : Matrix n m ℝ) (β : ℝ) :
    poissonControlKKT Q R A C β = equation_5_14 (fromBlocks Q 0 0 (β • R)) (fromCols A (-C)) := by
  rw [equation_5_14_blocks]
  rfl

omit [DecidableEq m] in
/-- The ideal control preconditioner is SPD if the primal block is SPD and
the constraint has full row rank. -/
theorem equation_5_15_posDef {H : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hH : H.PosDef) (hB : Function.Injective Bᵀ.mulVec) : (equation_5_15 H B).PosDef := by
  exact hH.fromBlocks_diagonal_real (stokesPressureSchur_posDef hH hB (C := 0) PosSemidef.zero)

omit [DecidableEq m] in
/-- Applying the exact block preconditioner splits into independent primal
and multiplier solves. -/
theorem equation_5_15_solve_iff (H : Matrix n n ℝ) (B : Matrix m n ℝ)
    (u f : n → ℝ) (p g : m → ℝ) :
    equation_5_15 H B *ᵥ Sum.elim u p = Sum.elim f g ↔
    H *ᵥ u = f ∧ (B * H⁻¹ * Bᵀ) *ᵥ p = g :=
  by
    classical
    rw [equation_5_15_blocks]
    exact stokesBlockDiagonalPreconditioner_solve_iff _ _ _ _ _ _

omit [DecidableEq n] [DecidableEq m] in
/-- Full row rank of the constraint and positive definiteness of the primal block
give a unique solution of (5.14) for every right-hand side. -/
theorem equation_5_14_existsUnique {H : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hH : H.PosDef) (hB : Function.Injective Bᵀ.mulVec) (f : n ⊕ m → ℝ) :
    ∃! x, equation_5_14 H B *ᵥ x = f := by
  classical
  have hK : IsUnit (equation_5_14 H B) := by
    simpa [equation_5_14, Matrix.saddleMatrix, conjTranspose_eq_transpose_of_trivial] using
      (isUnit_saddleMatrix_zero (A := H) (B := Bᵀ) hH hB)
  have hx : equation_5_14 H B *ᵥ ((equation_5_14 H B)⁻¹ *ᵥ f) = f := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hK), one_mulVec]
  exact ⟨_, hx, fun _ h => (mulVec_injective_iff_isUnit.mpr hK) (h.trans hx.symm)⟩

/-- The exact left-preconditioned saddle matrix has the golden-ratio eigenvalues
with multiplicity equal to the multiplier dimension, and eigenvalue one with
multiplicity equal to the dimension of the constraint kernel. -/
theorem ideal_control_preconditioner_spectrum {H : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hH : H.PosDef) (hB : Function.Injective Bᵀ.mulVec) :
    ((equation_5_15 H B)⁻¹ * equation_5_14 H B).charpoly =
      (X - 1) ^ (Fintype.card n - Fintype.card m) *
        (X - C ((1 - Real.sqrt 5) / 2)) ^ Fintype.card m *
          (X - C ((1 + Real.sqrt 5) / 2)) ^ Fintype.card m := by
  rw [charpoly_mul_comm]
  simpa [equation_5_14, equation_5_15, stokesPressureSchur] using
    stokesIdealSchurPreconditioner_spectrum hH hB

local notation "L" => Matrix.toEuclideanLin

/-- For exact block diagonal preconditioning, every preconditioned MINRES iterate
at step three or later solves (5.14). The minimum residual is measured in the
ideal preconditioner's inner product on the left-preconditioned system. -/
theorem ideal_control_preconditioner_minres {H : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hH : H.PosDef) (hB : Function.Injective Bᵀ.mulVec)
    (b x₀ x : EuclideanSpace ℝ (n ⊕ m)) {k : ℕ} (hk : 3 ≤ k) :
    let M := equation_5_15 H B
    let hS := stokesPressureSchur_posDef hH hB (C := 0) PosSemidef.zero
    let hM := (stokesBlockDiagonalPreconditioner_posDef hH hS).isPreconditioner_toEuclideanLin
    Krylov.IsMinResidualIterate (hM.energyEnd (L (M⁻¹ * equation_5_14 H B)))
      (hM.toEnergy (L M⁻¹ b)) (hM.toEnergy x₀) k (hM.toEnergy x) →
      L (equation_5_14 H B) x = b := by
  exact stokesIdealSchurPreconditioner_minres hH hB b x₀ x hk

omit [DecidableEq m] in
/-- Eliminating the primal block yields the positive Schur equation with
right-hand side $BH^{-1}f-g$, followed by primal back-substitution. -/
theorem equation_5_14_schur_solve_iff {H : Matrix n n ℝ} (hH : IsUnit H)
    (B : Matrix m n ℝ) (u f : n → ℝ) (p g : m → ℝ) :
    equation_5_14 H B *ᵥ Sum.elim u p = Sum.elim f g ↔
      (B * H⁻¹ * Bᵀ) *ᵥ p = (B * H⁻¹) *ᵥ f - g ∧ H *ᵥ u = f - Bᵀ *ᵥ p := by
  rw [equation_5_14_blocks, fromBlocks_mulVec_eq_iff_schur Bᵀ B 0 hH,
    schurComplement_fromBlocks, zero_sub, neg_mulVec]
  rw [neg_eq_iff_eq_neg, neg_sub]

/-- Exactly the branches with positive exponent in the ideal characteristic
polynomial occur in the spectrum. -/
theorem ideal_control_preconditioner_mem_spectrum {H : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hH : H.PosDef) (hB : Function.Injective Bᵀ.mulVec) (μ : ℝ) :
    μ ∈ spectrum ℝ ((equation_5_15 H B)⁻¹ * equation_5_14 H B) ↔
      (μ = 1 ∧ Fintype.card m < Fintype.card n) ∨
      (μ = (1 - Real.sqrt 5) / 2 ∧ 0 < Fintype.card m) ∨
      (μ = (1 + Real.sqrt 5) / 2 ∧ 0 < Fintype.card m) := by
  rw [mem_spectrum_iff_isRoot_charpoly, ideal_control_preconditioner_spectrum hH hB]
  simp only [Polynomial.IsRoot, eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_C,
    mul_eq_zero, pow_eq_zero_iff', sub_eq_zero, Nat.sub_ne_zero_iff_lt, Nat.pos_iff_ne_zero]
  tauto

end IdealBlock

section Schur

variable [DecidableEq n]

/-- The first Schur model uses $A Q^{-1} A^T$. Its practical approximation
replaces $A$ by the stiffness preconditioner $P$. -/
def schurApproximationOne (P Q : Matrix n n ℝ) : Matrix n n ℝ :=
  P * Q⁻¹ * Pᵀ

/-- **Equation (5.16)** of [elman2014finite]. The inverse of the first
Schur approximation amounts to two solves and one mass multiplication
when the approximating operator $P$ is invertible. -/
theorem equation_5_16 {P Q : Matrix n n ℝ} (hQ : IsUnit Q) :
    (schurApproximationOne P Q)⁻¹ = (Pᵀ)⁻¹ * Q * P⁻¹ := by
  rw [schurApproximationOne, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have h : (Q⁻¹ : Matrix n n ℝ)⁻¹ = Q :=
    nonsing_inv_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQ)
  rw [h, Matrix.mul_assoc]

/-- The matching shifted operator is the stiffness-plus-mass matrix. -/
def controlShift (A Q : Matrix n n ℝ) (β : ℝ) : Matrix n n ℝ :=
  A + (Real.sqrt β)⁻¹ • Q

/-- The exact matched Schur model $S_2=(A+\beta^{-1/2}Q)Q^{-1}
(A+\beta^{-1/2}Q)$. -/
def schurApproximationTwo (A Q : Matrix n n ℝ) (β : ℝ) : Matrix n n ℝ :=
  controlShift A Q β * Q⁻¹ * controlShift A Q β

/-- **Equation (5.21)** of [elman2014finite]. The practical matched model
uses a symmetric approximation $P$ to the shifted operator. -/
def equation_5_21 (P Q : Matrix n n ℝ) : Matrix n n ℝ :=
  P * Q⁻¹ * P

private theorem matched_expand (A : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : IsUnit Q) (t : ℝ) :
    (A + t • Q) * Q⁻¹ * (A + t • Q) =
      A * Q⁻¹ * A + (2 * t) • A + (t * t) • Q := by
  have h₁ : Q * Q⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hQ)
  have h₂ : Q⁻¹ * Q = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hQ)
  have h₃ : A * Q⁻¹ * Q = A := by rw [Matrix.mul_assoc, h₂, Matrix.mul_one]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    h₁, h₃, Matrix.one_mul, smul_add, smul_smul]
  rw [show (2 : ℝ) * t = t + t by ring, add_smul]
  abel

private theorem inv_sqrt_mul_self {β : ℝ} (hβ : 0 ≤ β) :
    (Real.sqrt β)⁻¹ * (Real.sqrt β)⁻¹ = β⁻¹ := by
  rw [← pow_two, inv_pow, Real.sq_sqrt hβ]

/-- **Equation (5.20)** of [elman2014finite]. The matched model differs
from the exact Schur matrix by a positive multiple of the stiffness matrix.
The correction is positive semidefinite when the stiffness is. -/
theorem equation_5_20 {A Q : Matrix n n ℝ} (hA : Aᵀ = A) (hQ : IsUnit Q)
    {β : ℝ} (hβ : 0 < β) :
    schurApproximationTwo A Q β - (2 / Real.sqrt β) • A = poissonControlSchur A Q β := by
  unfold schurApproximationTwo controlShift poissonControlSchur
  rw [matched_expand A hQ, inv_sqrt_mul_self hβ.le, hA, div_eq_mul_inv]
  abel

omit [Fintype n] [DecidableEq n] in
private theorem transpose_eq_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef) : Aᵀ = A := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hA.1.eq

/-- When the state and control mass matrices coincide, the ideal KKT
preconditioner uses the positive Schur matrix of (5.11). -/
theorem poissonControlIdealPreconditioner_eq {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    (A : Matrix n n ℝ) {β : ℝ} (hβ : 0 < β) :
    equation_5_15 (fromBlocks Q 0 0 (β • Q)) (fromCols A (-Q)) =
      fromBlocks (fromBlocks Q 0 0 (β • Q)) 0 0 (poissonControlSchur A Q β) := by
  have hQsym := transpose_eq_of_posDef hQ
  obtain ⟨h₁, h₂⟩ := equation_5_11_equalMass Q A hQ.isUnit hQsym hβ.ne'
  have h := h₁.trans h₂
  simp only [poissonControlKKT, schurComplement_fromBlocks, zero_sub, neg_neg] at h
  rw [equation_5_15_blocks]
  exact congrArg (fromBlocks (fromBlocks Q 0 0 (β • Q)) 0 0) h

omit [Fintype n] [DecidableEq n] in
/-- In the regularized case the shifted block is itself positive definite. -/
theorem controlShift_posDef {A Q : Matrix n n ℝ} (hA : A.PosDef) (hQ : Q.PosDef)
    {β : ℝ} (hβ : 0 < β) : (controlShift A Q β).PosDef :=
  hA.add_posSemidef ((hQ.smul (inv_pos.mpr (Real.sqrt_pos.2 hβ))).posSemidef)

/-- For positive definite mass and stiffness the exact matched Schur model is SPD. -/
theorem schurApproximationTwo_posDef {A Q : Matrix n n ℝ} (hA : A.PosDef) (hQ : Q.PosDef)
    {β : ℝ} (hβ : 0 < β) : (schurApproximationTwo A Q β).PosDef := by
  have hD := controlShift_posDef hA hQ hβ
  have hI : Function.Injective (controlShift A Q β).mulVec :=
    mulVec_injective_iff_isUnit.mpr hD.isUnit
  simpa only [schurApproximationTwo, conjTranspose_eq_transpose_of_trivial,
    transpose_eq_of_posDef hD] using hQ.conjTranspose_mul_inv_mul hI

/-- The Loewner inequalities $S \preceq S_2 \preceq 2S$ are uniform
in the mesh and regularization parameter. -/
theorem schurApproximationTwo_bounds {A Q : Matrix n n ℝ} (hA : A.PosDef) (hQ : Q.PosDef)
    {β : ℝ} (hβ : 0 < β) :
    (schurApproximationTwo A Q β - poissonControlSchur A Q β).PosSemidef ∧
    ((2 : ℝ) • poissonControlSchur A Q β - schurApproximationTwo A Q β).PosSemidef := by
  let t := (Real.sqrt β)⁻¹
  have htsq : t * t = β⁻¹ := inv_sqrt_mul_self hβ.le
  have hAS := transpose_eq_of_posDef hA
  have hQS := transpose_eq_of_posDef hQ
  have ht : 0 ≤ t := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h₂ : schurApproximationTwo A Q β =
      A * Q⁻¹ * A + (2 * t) • A + β⁻¹ • Q := by
    rw [schurApproximationTwo, controlShift, matched_expand A hQ.isUnit, htsq]
  have hS : poissonControlSchur A Q β = A * Q⁻¹ * A + β⁻¹ • Q := by
    rw [poissonControlSchur, hAS]
  constructor
  · rw [show schurApproximationTwo A Q β - poissonControlSchur A Q β = (2 * t) • A by
      rw [h₂, hS]; abel]
    exact hA.posSemidef.smul (mul_nonneg (by norm_num) ht)
  · let D := A + (-t) • Q
    have hd : Dᵀ = D := by simp only [D, transpose_add, transpose_smul, hAS, hQS]
    rw [show (2 : ℝ) • poissonControlSchur A Q β - schurApproximationTwo A Q β =
        D * Q⁻¹ * D by
      dsimp only [D]
      rw [hS, h₂, matched_expand A hQ.isUnit, neg_mul_neg, htsq,
        mul_neg, neg_smul, two_smul]
      abel]
    simpa only [conjTranspose_eq_transpose_of_trivial, hd] using
      hQ.inv.posSemidef.conjTranspose_mul_mul_same D

private theorem controlSchur_isHermitian {A Q : Matrix n n ℝ} (hQ : Q.PosDef) (β : ℝ) :
    (poissonControlSchur A Q β).IsHermitian := by
  have ha : (A * Q⁻¹ * Aᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_mul_mul_conjTranspose A hQ.inv.1
  exact ha.add (hQ.1.smul (IsSelfAdjoint.all β⁻¹))

private theorem schur_spectrum_bounds_of_forms {S T : Matrix n n ℝ}
    (hS : S.IsHermitian) (hT : T.PosDef) {a b : ℝ}
    (hlo : ∀ x, a * (x ⬝ᵥ (T *ᵥ x)) ≤ x ⬝ᵥ (S *ᵥ x))
    (hhi : ∀ x, x ⬝ᵥ (S *ᵥ x) ≤ b * (x ⬝ᵥ (T *ᵥ x))) :
    spectrum ℂ (complexify (T⁻¹ * S)) ⊆ Complex.ofReal '' Set.Icc a b := by
  refine spectrum_inv_mul_subset_of_posDef hS hT (fun x => ?_) (fun x => ?_)
  · simpa only [dotProduct_comm (_ *ᵥ x) x] using hlo x
  · simpa only [dotProduct_comm (_ *ᵥ x) x] using hhi x

/-- **Lemma 5.2** of [elman2014finite]. The spectrum of the exact matched
preconditioned Schur matrix is contained in $[1/2,1]$. -/
theorem lemma_5_2 {A Q : Matrix n n ℝ} (hA : A.PosDef) (hQ : Q.PosDef)
    {β : ℝ} (hβ : 0 < β) :
    spectrum ℂ (complexify ((schurApproximationTwo A Q β)⁻¹ * poissonControlSchur A Q β)) ⊆
      Complex.ofReal '' Set.Icc (1 / 2) 1 := by
  have h₂ := schurApproximationTwo_posDef hA hQ hβ
  obtain ⟨hupper, hlower⟩ := schurApproximationTwo_bounds hA hQ hβ
  apply schur_spectrum_bounds_of_forms (controlSchur_isHermitian hQ β) h₂
  · intro x
    have h := hlower.dotProduct_mulVec_nonneg x
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      at h
    linarith only [h]
  · intro x
    have h := hupper.dotProduct_mulVec_nonneg x
    simp only [star_trivial, sub_mulVec, dotProduct_sub] at h
    linarith only [h]

end Schur

section SchurComparison

variable [DecidableEq n]

omit [DecidableEq n] in
private theorem form_comm {Q : Matrix n n ℝ} (hQ : Qᵀ = Q) (x y : n → ℝ) :
    x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ (Q *ᵥ x) := by
  simpa only [hQ] using dotProduct_transpose_mulVec Q x y

private theorem inverse_form_ge {Q : Matrix n n ℝ} (hQ : Q.PosDef) (x y : n → ℝ) :
    2 * (x ⬝ᵥ y) - y ⬝ᵥ (Q *ᵥ y) ≤ x ⬝ᵥ (Q⁻¹ *ᵥ x) := by
  let z := Q⁻¹ *ᵥ x
  have hz : Q *ᵥ z = x := mulVec_nonsing_inv_mulVec hQ.isUnit x
  have hz' : z ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
    rw [form_comm (transpose_eq_of_posDef hQ), hz, dotProduct_comm]
  have he := hQ.posSemidef.dotProduct_mulVec_nonneg (y - z)
  simp only [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, hz, hz'] at he
  rw [dotProduct_comm y x, dotProduct_comm z x] at he
  change _ ≤ x ⬝ᵥ z
  linarith only [he]

private theorem inverse_form_antitone {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (h : ∀ z, z ⬝ᵥ (A *ᵥ z) ≤ z ⬝ᵥ (B *ᵥ z)) (x : n → ℝ) :
    x ⬝ᵥ (B⁻¹ *ᵥ x) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by
  let z := B⁻¹ *ᵥ x
  have hz : B *ᵥ z = x := mulVec_nonsing_inv_mulVec hB.isUnit x
  calc
    x ⬝ᵥ z = 2 * (x ⬝ᵥ z) - z ⬝ᵥ (B *ᵥ z) := by rw [hz, dotProduct_comm z x]; ring
    _ ≤ 2 * (x ⬝ᵥ z) - z ⬝ᵥ (A *ᵥ z) := sub_le_sub_left (h z) _
    _ ≤ _ := inverse_form_ge hA x z

private theorem inv_smul_matrix_of_isUnit {A : Matrix n n ℝ} (hA : IsUnit A)
    {a : ℝ} (ha : a ≠ 0) : (a • A)⁻¹ = a⁻¹ • A⁻¹ := by
  apply inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA), one_smul]

private theorem inv_smul_matrix_one {a : ℝ} (ha : a ≠ 0) :
    (a • (1 : Matrix n n ℝ))⁻¹ = a⁻¹ • (1 : Matrix n n ℝ) := by
  rw [inv_smul_matrix_of_isUnit isUnit_one ha, inv_one]

private theorem inverse_mass_bounds {Q : Matrix n n ℝ} (hQ : Q.PosDef) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hlo : ∀ x, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x))
    (hhi : ∀ x, x ⬝ᵥ (Q *ᵥ x) ≤ b * (x ⬝ᵥ x)) (x : n → ℝ) :
    b⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q⁻¹ *ᵥ x) ∧ x ⬝ᵥ (Q⁻¹ *ᵥ x) ≤ a⁻¹ * (x ⬝ᵥ x) := by
  have ha' : (a • (1 : Matrix n n ℝ)).PosDef := PosDef.one.smul ha
  have hb' : (b • (1 : Matrix n n ℝ)).PosDef := PosDef.one.smul hb
  have hA : ∀ y, y ⬝ᵥ ((a • (1 : Matrix n n ℝ)) *ᵥ y) ≤ y ⬝ᵥ (Q *ᵥ y) := by
    simpa only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using hlo
  have hB : ∀ y, y ⬝ᵥ (Q *ᵥ y) ≤ y ⬝ᵥ ((b • (1 : Matrix n n ℝ)) *ᵥ y) := by
    simpa only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using hhi
  constructor
  · simpa only [inv_smul_matrix_one hb.ne', smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      using inverse_form_antitone hQ hb' hB x
  · simpa only [inv_smul_matrix_one ha.ne', smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      using inverse_form_antitone ha' hQ hA x

private theorem schur_one_quadratic (P Q : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (schurApproximationOne P Q *ᵥ x) =
      (Pᵀ *ᵥ x) ⬝ᵥ (Q⁻¹ *ᵥ (Pᵀ *ᵥ x)) := by
  have h : x ᵥ* P = Pᵀ *ᵥ x := by rw [← vecMul_transpose, transpose_transpose]
  rw [schurApproximationOne, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, h]

/-- The squared Schur Rayleigh quotient differs from the Euclidean Gram
quotient by at most the two mass spectral-equivalence factors. The bounds on
the mass are assumptions so the estimate applies to any basis or mesh for
which they have been established. -/
theorem schur_square_rayleigh_comparison {A P Q : Matrix n n ℝ} (hP : IsUnit P)
    (hQ : Q.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : ∀ x, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x))
    (hhi : ∀ x, x ⬝ᵥ (Q *ᵥ x) ≤ b * (x ⬝ᵥ x)) {x : n → ℝ} (hx : x ≠ 0) :
    let R := poissonControlRayleigh (schurApproximationOne A Q) (schurApproximationOne P Q) x
    let R₀ := poissonControlRayleigh (A * Aᵀ) (P * Pᵀ) x
    (a / b) * R₀ ≤ R ∧ R ≤ (b / a) * R₀ := by
  let y := Aᵀ *ᵥ x
  let z := Pᵀ *ᵥ x
  have hz : z ≠ 0 := by
    intro hz
    exact hx ((mulVec_injective_iff_isUnit.mpr ((isUnit_transpose P).mpr hP))
      (by simpa only [z, mulVec_zero] using hz))
  have hp : 0 < z ⬝ᵥ z := by
    rw [dotProduct_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr fun h => hz (WithLp.toLp_injective 2 (by simpa using h))) _
  have hy : 0 ≤ y ⬝ᵥ y := by rw [dotProduct_self_eq_norm_sq]; positivity
  have hzQ : 0 < z ⬝ᵥ (Q⁻¹ *ᵥ z) := by
    simpa only [star_trivial] using hQ.inv.dotProduct_mulVec_pos hz
  have hyQ : 0 ≤ y ⬝ᵥ (Q⁻¹ *ᵥ y) := by
    simpa only [star_trivial] using hQ.inv.posSemidef.dotProduct_mulVec_nonneg y
  have hv (M : Matrix n n ℝ) :
      x ⬝ᵥ ((M * Mᵀ) *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) := by
    have hh : x ᵥ* M = Mᵀ *ᵥ x := by rw [← vecMul_transpose, transpose_transpose]
    rw [← mulVec_mulVec, dotProduct_mulVec, hh]
  simp only [poissonControlRayleigh, schur_one_quadratic, hv]
  change (a / b) * ((y ⬝ᵥ y) / (z ⬝ᵥ z)) ≤ (y ⬝ᵥ (Q⁻¹ *ᵥ y)) / (z ⬝ᵥ (Q⁻¹ *ᵥ z)) ∧ _
  have hyb := inverse_mass_bounds hQ ha hb hlo hhi y
  have hzb := inverse_mass_bounds hQ ha hb hlo hhi z
  have hpA : 0 < a⁻¹ * (z ⬝ᵥ z) := mul_pos (inv_pos.2 ha) hp
  have hpB : 0 < b⁻¹ * (z ⬝ᵥ z) := mul_pos (inv_pos.2 hb) hp
  have hratio (s t c d : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) (hd : d ≠ 0) :
      (s / t) * (c / d) = (t⁻¹ * c) / (s⁻¹ * d) := by field_simp
  constructor
  · calc
      _ = (b⁻¹ * (y ⬝ᵥ y)) / (a⁻¹ * (z ⬝ᵥ z)) := hratio a b _ _ ha.ne' hb.ne' hp.ne'
      _ ≤ (y ⬝ᵥ (Q⁻¹ *ᵥ y)) / (a⁻¹ * (z ⬝ᵥ z)) := div_le_div_of_nonneg_right hyb.1 hpA.le
      _ ≤ _ := div_le_div_of_nonneg_left hyQ hzQ hzb.2
  · change (y ⬝ᵥ (Q⁻¹ *ᵥ y)) / (z ⬝ᵥ (Q⁻¹ *ᵥ z)) ≤ (b / a) * ((y ⬝ᵥ y) / (z ⬝ᵥ z))
    calc
      _ ≤ (y ⬝ᵥ (Q⁻¹ *ᵥ y)) / (b⁻¹ * (z ⬝ᵥ z)) := div_le_div_of_nonneg_left hyQ hpB hzb.1
      _ ≤ (a⁻¹ * (y ⬝ᵥ y)) / (b⁻¹ * (z ⬝ᵥ z)) := div_le_div_of_nonneg_right hyb.2 hpB.le
      _ = _ := (hratio b a _ _ hb.ne' ha.ne' hp.ne').symm

/-- The first Schur model is positive definite for positive definite mass
and a nonsingular stiffness approximation. -/
theorem schurApproximationOne_posDef {P Q : Matrix n n ℝ} (hP : IsUnit P) (hQ : Q.PosDef) :
    (schurApproximationOne P Q).PosDef := by
  have hi : Function.Injective Pᵀ.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_transpose P).mpr hP)
  simpa only [schurApproximationOne, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose] using
    hQ.conjTranspose_mul_inv_mul hi

private theorem schur_one_mass_form_bounds {A Q : Matrix n n ℝ} (hA : A.PosDef) (hQ : Q.PosDef)
    {l u : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hlo : ∀ x, l * (x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (Q *ᵥ x))
    (hhi : ∀ x, x ⬝ᵥ (Q *ᵥ x) ≤ u * (x ⬝ᵥ (A *ᵥ x))) (x : n → ℝ) :
    l ^ 2 * (x ⬝ᵥ (schurApproximationOne A Q *ᵥ x)) ≤ x ⬝ᵥ (Q *ᵥ x) ∧
      x ⬝ᵥ (Q *ᵥ x) ≤ u ^ 2 * (x ⬝ᵥ (schurApproximationOne A Q *ᵥ x)) := by
  have hAS := transpose_eq_of_posDef hA
  let v := A *ᵥ x
  have haq : v ⬝ᵥ (A⁻¹ *ᵥ v) = x ⬝ᵥ v := by
    rw [show A⁻¹ *ᵥ v = x from nonsing_inv_mulVec_mulVec hA.isUnit x, dotProduct_comm]
  have ha' : ∀ y, y ⬝ᵥ ((l • A) *ᵥ y) ≤ y ⬝ᵥ (Q *ᵥ y) := by
    simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul] using hlo
  have hb' : ∀ y, y ⬝ᵥ (Q *ᵥ y) ≤ y ⬝ᵥ ((u • A) *ᵥ y) := by
    simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul] using hhi
  have h₁ := inverse_form_antitone (hA.smul hl) hQ ha' v
  have h₂ := inverse_form_antitone hQ (hA.smul hu) hb' v
  rw [inv_smul_matrix_of_isUnit hA.isUnit hl.ne', smul_mulVec, dotProduct_smul, smul_eq_mul, haq]
    at h₁
  rw [inv_smul_matrix_of_isUnit hA.isUnit hu.ne', smul_mulVec, dotProduct_smul, smul_eq_mul, haq]
    at h₂
  rw [schur_one_quadratic, hAS]
  change l ^ 2 * (v ⬝ᵥ (Q⁻¹ *ᵥ v)) ≤ _ ∧ _ ≤ u ^ 2 * (v ⬝ᵥ (Q⁻¹ *ᵥ v))
  constructor
  · calc
      _ ≤ l ^ 2 * (l⁻¹ * (x ⬝ᵥ v)) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
      _ = l * (x ⬝ᵥ v) := by field_simp
      _ ≤ _ := hlo x
  · calc
      _ ≤ u * (x ⬝ᵥ v) := hhi x
      _ = u ^ 2 * (u⁻¹ * (x ⬝ᵥ v)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)

/-- **Problem 5.7** of [elman2014finite]. Under the stated planar mass and
stiffness form scalings, the spectrum of $S_1^{-1}S$ lies in the interval
$[1+(c_Q/C_A)^2h^4/\beta,1+(C_Q/c_A)^2/\beta]$. -/
theorem problem_5_7 {A Q : Matrix n n ℝ} (hA : A.PosDef) (hQ : Q.PosDef)
    {β h cA CA cQ CQ : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (hcA : 0 < cA) (hCA : 0 < CA) (hcQ : 0 < cQ) (hCQ : 0 < CQ)
    (hAlo : ∀ x, cA * h ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hAhi : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ CA * (x ⬝ᵥ x))
    (hQlo : ∀ x, cQ * h ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x))
    (hQhi : ∀ x, x ⬝ᵥ (Q *ᵥ x) ≤ CQ * h ^ 2 * (x ⬝ᵥ x)) :
    spectrum ℂ (complexify ((schurApproximationOne A Q)⁻¹ * poissonControlSchur A Q β)) ⊆
      Complex.ofReal '' Set.Icc (1 + β⁻¹ * (cQ * h ^ 2 / CA) ^ 2) (1 + β⁻¹ * (CQ / cA) ^ 2) := by
  let l := cQ * h ^ 2 / CA
  let u := CQ / cA
  let S₁ := schurApproximationOne A Q
  have hl : 0 < l := by dsimp [l]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hLo (x : n → ℝ) : l * (x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (Q *ᵥ x) := calc
    _ ≤ l * (CA * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (hAhi x) hl.le
    _ = cQ * h ^ 2 * (x ⬝ᵥ x) := by dsimp [l]; field_simp
    _ ≤ _ := hQlo x
  have hHi (x : n → ℝ) : x ⬝ᵥ (Q *ᵥ x) ≤ u * (x ⬝ᵥ (A *ᵥ x)) := calc
    _ ≤ CQ * h ^ 2 * (x ⬝ᵥ x) := hQhi x
    _ = u * (cA * h ^ 2 * (x ⬝ᵥ x)) := by dsimp [u]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hAlo x) hu.le
  have hS₁ := schurApproximationOne_posDef hA.isUnit hQ
  have he (x : n → ℝ) : x ⬝ᵥ (poissonControlSchur A Q β *ᵥ x) =
      x ⬝ᵥ (S₁ *ᵥ x) + β⁻¹ * (x ⬝ᵥ (Q *ᵥ x)) := by
    simp only [S₁, poissonControlSchur, schurApproximationOne, add_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  refine schur_spectrum_bounds_of_forms (controlSchur_isHermitian hQ β) hS₁ (fun x => ?_)
    (fun x => ?_)
  · have h := mul_le_mul_of_nonneg_left
      (schur_one_mass_form_bounds hA hQ hl hu hLo hHi x).1 (inv_nonneg.mpr hβ.le)
    rw [he, add_mul, one_mul, mul_assoc]
    exact add_le_add le_rfl h
  · have h := mul_le_mul_of_nonneg_left
      (schur_one_mass_form_bounds hA hQ hl hu hLo hHi x).2 (inv_nonneg.mpr hβ.le)
    rw [he, add_mul, one_mul, mul_assoc]
    exact add_le_add le_rfl h

end SchurComparison

section Stationary

variable [DecidableEq n]
local notation "L" => Matrix.toEuclideanLin

/-- **Equation (5.17)** of [elman2014finite]. One unit-step preconditioned
Richardson iteration, with $P^{-1}$ acting on the right-hand side. -/
def equation_5_17 (A P : Matrix n n ℝ) (f x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  L (1 - P⁻¹ * A) x + L P⁻¹ f

/-- The error matrix in (5.17) is the unit-step Richardson splitting matrix. -/
theorem equation_5_17_iteration_matrix (A : Matrix n n ℝ) {P : Matrix n n ℝ} (hP : IsUnit P) :
    (Stationary.Splitting.preconditionedRichardson A hP (one_ne_zero :
      (1 : ℝ) ≠ 0)).iterationOperator =
      1 - P⁻¹ * A := by
  simpa only [one_smul] using
    Stationary.Splitting.preconditionedRichardson_iterationOperator A hP (one_ne_zero : (1 : ℝ) ≠ 0)

/-- The solution error propagates by the Richardson iteration matrix. -/
theorem equation_5_17_error (A P : Matrix n n ℝ) {f x : EuclideanSpace ℝ n}
    (hx : L A x = f) (y : EuclideanSpace ℝ n) :
    x - equation_5_17 A P f y = L (1 - P⁻¹ * A) (x - y) := by
  simp only [equation_5_17, map_sub, LinearMap.sub_apply,
    toEuclideanLin_one, LinearMap.id_apply, toEuclideanLin_mul_apply, ← hx]
  abel

/-- **Equation (5.18)** of [elman2014finite]. The error bound is uniform over
all initial errors and is written as a Euclidean operator-norm bound. -/
def equation_5_18 (A P : Matrix n n ℝ) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ < 1 ∧ ‖1 - P⁻¹ * A‖ ≤ ρ

/-- The operator condition in (5.18) is equivalent to the bound for every error. -/
theorem equation_5_18_iff (A P : Matrix n n ℝ) (ρ : ℝ) :
    equation_5_18 A P ρ ↔
      0 ≤ ρ ∧ ρ < 1 ∧ ∀ e : EuclideanSpace ℝ n, ‖L (1 - P⁻¹ * A) e‖ ≤ ρ * ‖e‖ := by
  constructor
  · rintro ⟨h₀, h₁, hR⟩
    exact ⟨h₀, h₁, fun e => (norm_toEuclideanLin_apply_le _ e).trans
      (mul_le_mul_of_nonneg_right hR (norm_nonneg _))⟩
  · rintro ⟨h₀, h₁, hR⟩
    exact ⟨h₀, h₁, l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ h₀ hR⟩

/-- The $k$-step Euclidean error is bounded by $\rho^k$ times the initial error. -/
theorem controlRichardson_error_le {A P : Matrix n n ℝ} {ρ : ℝ} (hρ : equation_5_18 A P ρ)
    {f x : EuclideanSpace ℝ n} (hx : L A x = f) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    ‖x - (equation_5_17 A P f)^[k] x₀‖ ≤ ρ ^ k * ‖x - x₀‖ := by
  obtain ⟨h₀, -, hR⟩ := (equation_5_18_iff A P ρ).mp hρ
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', equation_5_17_error A P hx]
    calc
      _ ≤ ρ * ‖x - (equation_5_17 A P f)^[k] x₀‖ := hR _
      _ ≤ ρ * (ρ ^ k * ‖x - x₀‖) := mul_le_mul_of_nonneg_left ih h₀
      _ = _ := by rw [pow_succ]; ring

/-- The transpose of the Euclidean error operator yields two-sided norm bounds
for $A^T v$ in terms of $P^T v$. This form allows nonsymmetric matrices. -/
theorem controlTransposeNorm_bounds {A P : Matrix n n ℝ} (hP : IsUnit P) {ρ : ℝ}
    (hρ : equation_5_18 A P ρ) (v : EuclideanSpace ℝ n) :
    (1 - ρ) * ‖L Pᵀ v‖ ≤ ‖L Aᵀ v‖ ∧ ‖L Aᵀ v‖ ≤ (1 + ρ) * ‖L Pᵀ v‖ := by
  let E := (1 : Matrix n n ℝ) - P⁻¹ * A
  have hnorm : ‖Eᵀ‖ ≤ ρ := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    exact hρ.2.2
  have he : L Eᵀ (L Pᵀ v) = L Pᵀ v - L Aᵀ v := by
    dsimp only [E]
    rw [transpose_sub, transpose_one, transpose_mul, transpose_nonsing_inv,
      map_sub L, LinearMap.sub_apply, toEuclideanLin_one, LinearMap.id_apply,
      toEuclideanLin_mul_apply, toEuclideanLin_nonsing_inv_mul_apply ((isUnit_transpose P).mpr hP)]
  have hd := (norm_toEuclideanLin_apply_le Eᵀ (L Pᵀ v)).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  rw [he] at hd
  have hp := norm_le_norm_sub_add (L Pᵀ v) (L Aᵀ v)
  have ha := norm_le_norm_sub_add (L Aᵀ v) (L Pᵀ v)
  rw [norm_sub_rev (L Aᵀ v)] at ha
  constructor <;> linarith only [hd, hp, ha]

/-- The quadratic form of $MM^T$ is the squared Euclidean norm of $M^T v$. -/
private theorem controlGram_quadratic (M : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ ((M * Mᵀ) *ᵥ v) = ‖L Mᵀ (WithLp.toLp 2 v)‖ ^ 2 := by
  rw [← mulVec_mulVec, toEuclideanLin_apply, WithLp.ofLp_toLp, ← dotProduct_self_eq_norm_sq]
  have h : v ᵥ* M = Mᵀ *ᵥ v := by rw [← vecMul_transpose, transpose_transpose]
  rw [dotProduct_mulVec, h]

/-- **Theorem 5.1** of [elman2014finite]. Uniform Euclidean contraction gives
the squared-form comparison for symmetric $A,P$, including the zero vector. -/
theorem theorem_5_1 {A P : Matrix n n ℝ} (hA : Aᵀ = A) (hPs : Pᵀ = P) (hP : IsUnit P)
    {ρ : ℝ} (hρ : equation_5_18 A P ρ) (v : n → ℝ) :
    (1 - ρ) ^ 2 * (v ⬝ᵥ (P ^ 2 *ᵥ v)) ≤ v ⬝ᵥ (A ^ 2 *ᵥ v) ∧
      v ⬝ᵥ (A ^ 2 *ᵥ v) ≤ (1 + ρ) ^ 2 * (v ⬝ᵥ (P ^ 2 *ᵥ v)) := by
  have hQ (M : Matrix n n ℝ) (hM : Mᵀ = M) :
      v ⬝ᵥ (M ^ 2 *ᵥ v) = ‖L Mᵀ (WithLp.toLp 2 v)‖ ^ 2 := by
    have h := controlGram_quadratic M v
    simpa only [hM, ← pow_two] using h
  rw [hQ P hPs, hQ A hA]
  obtain ⟨hlo, hhi⟩ := controlTransposeNorm_bounds hP hρ (WithLp.toLp 2 v)
  have hnonneg : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2.1.le
  constructor
  · simpa only [mul_pow] using
      (pow_le_pow_left₀ (mul_nonneg hnonneg (norm_nonneg _)) hlo 2)
  · simpa only [mul_pow] using (pow_le_pow_left₀ (norm_nonneg _) hhi 2)

/-- **Equation (5.19)** of [elman2014finite]. The Rayleigh quotient of the squared
operators lies between $(1-\rho)^2$ and $(1+\rho)^2$ for nonzero vectors. -/
theorem equation_5_19 {A P : Matrix n n ℝ} (hA : Aᵀ = A) (hPs : Pᵀ = P) (hP : IsUnit P)
    {ρ : ℝ} (hρ : equation_5_18 A P ρ) {v : n → ℝ} (hv : v ≠ 0) :
    (1 - ρ) ^ 2 ≤ poissonControlRayleigh (A ^ 2) (P ^ 2) v ∧
      poissonControlRayleigh (A ^ 2) (P ^ 2) v ≤ (1 + ρ) ^ 2 := by
  have hp : P *ᵥ v ≠ 0 := by
    intro h
    exact hv ((mulVec_injective_iff_isUnit.mpr hP) (by simpa using h))
  have hpos : 0 < v ⬝ᵥ (P ^ 2 *ᵥ v) := by
    have h := controlGram_quadratic P v
    rw [hPs, ← pow_two, toEuclideanLin_apply, WithLp.ofLp_toLp] at h
    rw [h]
    exact pow_pos (norm_pos_iff.mpr fun hz => hp (WithLp.toLp_injective 2 (by simpa using hz))) _
  obtain ⟨h₁, h₂⟩ := theorem_5_1 hA hPs hP hρ v
  exact ⟨(le_div_iff₀ hpos).2 h₁, (div_le_iff₀ hpos).2 h₂⟩

end Stationary

section PracticalMatched

variable [DecidableEq n]

/-- A nonsingular symmetric approximation in (5.21) gives an SPD Schur block. -/
theorem equation_5_21_posDef {P Q : Matrix n n ℝ} (hPs : Pᵀ = P) (hP : IsUnit P) (hQ : Q.PosDef) :
    (equation_5_21 P Q).PosDef := by
  simpa only [schurApproximationOne, hPs, equation_5_21] using schurApproximationOne_posDef hP hQ

/-- With a uniform Euclidean contraction for the shifted solve, the inexact
matched Schur model has explicit spectral-equivalence bounds. The constants
use the mass condition ratio and the contraction factor of the shifted solve. -/
theorem inexact_control_schur_spectrum {A P Q : Matrix n n ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) (hPs : Pᵀ = P) (hP : IsUnit P)
    {β ρ a b : ℝ} (hβ : 0 < β) (hρ : equation_5_18 (controlShift A Q β) P ρ)
    (ha : 0 < a) (hb : 0 < b)
    (hlo : ∀ x, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x))
    (hhi : ∀ x, x ⬝ᵥ (Q *ᵥ x) ≤ b * (x ⬝ᵥ x)) :
    spectrum ℂ (complexify ((equation_5_21 P Q)⁻¹ * poissonControlSchur A Q β)) ⊆
      Complex.ofReal '' Set.Icc ((1 / 2) * ((a / b) * (1 - ρ) ^ 2)) ((b / a) * (1 + ρ) ^ 2) := by
  have hT := equation_5_21_posDef hPs hP hQ
  have hD := transpose_eq_of_posDef (controlShift_posDef hA hQ hβ)
  obtain ⟨hupper, hlower⟩ := schurApproximationTwo_bounds hA hQ hβ
  have hcompare (x : n → ℝ) :
      (a / b) * (1 - ρ) ^ 2 * (x ⬝ᵥ (equation_5_21 P Q *ᵥ x)) ≤
        x ⬝ᵥ (schurApproximationTwo A Q β *ᵥ x) ∧
      x ⬝ᵥ (schurApproximationTwo A Q β *ᵥ x) ≤
        (b / a) * (1 + ρ) ^ 2 * (x ⬝ᵥ (equation_5_21 P Q *ᵥ x)) := by
    by_cases hx : x = 0
    · simp [hx]
    have he := equation_5_19 hD hPs hP hρ hx
    have hr := schur_square_rayleigh_comparison (A := controlShift A Q β)
      hP hQ ha hb hlo hhi hx
    have hS₂ : schurApproximationOne (controlShift A Q β) Q = schurApproximationTwo A Q β := by
      rw [schurApproximationOne, hD, schurApproximationTwo]
    have hP₂ : schurApproximationOne P Q = equation_5_21 P Q := by
      rw [schurApproximationOne, hPs, equation_5_21]
    simp only [hS₂, hP₂, hD, hPs, ← pow_two] at hr
    have hpos : 0 < x ⬝ᵥ (equation_5_21 P Q *ᵥ x) := by
      simpa only [star_trivial] using hT.dotProduct_mulVec_pos hx
    exact ⟨(le_div_iff₀ hpos).mp
      ((mul_le_mul_of_nonneg_left he.1 (by positivity : 0 ≤ a / b)).trans hr.1),
      (div_le_iff₀ hpos).mp
        (hr.2.trans (mul_le_mul_of_nonneg_left he.2 (by positivity : 0 ≤ b / a)))⟩
  refine schur_spectrum_bounds_of_forms (controlSchur_isHermitian hQ β) hT (fun x => ?_)
    (fun x => ?_)
  · have hl := hlower.dotProduct_mulVec_nonneg x
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      at hl
    rw [mul_assoc]
    linarith only [(hcompare x).1, hl]
  · have hu := hupper.dotProduct_mulVec_nonneg x
    simp only [star_trivial, sub_mulVec, dotProduct_sub] at hu
    exact (sub_nonneg.mp hu).trans (hcompare x).2

end PracticalMatched

section EnergyConversion

local notation "en" => fun (A : Matrix n n ℝ) (v : n → ℝ) => Real.sqrt (v ⬝ᵥ (A *ᵥ v))
local notation "euc" => fun (v : n → ℝ) => ‖WithLp.toLp 2 v‖

/-- With planar stiffness scaling, an energy contraction by $\rho^k$ gives
a Euclidean error bound with the prefactor $\sqrt{C/c}/h$. -/
theorem energy_contraction_to_euclidean (A : Matrix n n ℝ) {c C h ρ : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hh : 0 < h) (hρ : 0 ≤ ρ)
    (hlo : ∀ x, c * h ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hhi : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ C * (x ⬝ᵥ x))
    (e : ℕ → n → ℝ) (k : ℕ) (henergy : en A (e k) ≤ ρ ^ k * en A (e 0)) :
    euc (e k) ≤ (Real.sqrt (C / c) / h) * ρ ^ k * euc (e 0) := by
  have hl := Real.sqrt_le_sqrt (hlo (e k))
  have hu := Real.sqrt_le_sqrt (hhi (e 0))
  rw [dotProduct_self_eq_norm_sq, Real.sqrt_mul (by positivity : 0 ≤ c * h ^ 2),
    Real.sqrt_mul hc.le, Real.sqrt_sq hh.le, Real.sqrt_sq (norm_nonneg _)] at hl
  rw [dotProduct_self_eq_norm_sq, Real.sqrt_mul hC.le, Real.sqrt_sq (norm_nonneg _)] at hu
  have he := hl.trans (henergy.trans (mul_le_mul_of_nonneg_left hu (pow_nonneg hρ k)))
  apply (le_of_mul_le_mul_left _ (mul_pos (Real.sqrt_pos.2 hc) hh))
  calc
    _ ≤ ρ ^ k * (Real.sqrt C * euc (e 0)) := he
    _ = (Real.sqrt c * h) * (Real.sqrt (C / c) / h * ρ ^ k * euc (e 0)) := by
      rw [Real.sqrt_div hC.le]
      field_simp [hh.ne', (Real.sqrt_pos.2 hc).ne']

/-- The nonnegative ceiling in the logarithmic cycle estimate suffices to
reduce an energy-to-Euclidean prefactor $D$ to a prescribed tolerance $\gamma$. -/
theorem poissonControl_logarithmic_cycles {D ρ γ : ℝ}
    (hD : 0 < D) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hγ : 0 < γ) {k : ℕ}
    (hk : ⌈Real.log (D / γ) / Real.log ρ⁻¹⌉₊ ≤ k) :
    D * ρ ^ k ≤ γ := by
  have hlog : 0 < Real.log ρ⁻¹ := Real.log_pos ((one_lt_inv₀ hρ₀).2 hρ₁)
  have hcast : (⌈Real.log (D / γ) / Real.log ρ⁻¹⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h := (div_le_iff₀ hlog).1 ((Nat.le_ceil _).trans hcast)
  have hpow : D / γ ≤ (ρ⁻¹) ^ k := calc
    _ = Real.exp (Real.log (D / γ)) := (Real.exp_log (div_pos hD hγ)).symm
    _ ≤ Real.exp ((k : ℝ) * Real.log ρ⁻¹) := Real.exp_le_exp.mpr h
    _ = _ := by rw [mul_comm, ← Real.rpow_def_of_pos (inv_pos.2 hρ₀), Real.rpow_natCast]
  have hm := mul_le_mul_of_nonneg_right hpow (pow_nonneg hρ₀.le k)
  rw [← mul_pow, inv_mul_cancel₀ hρ₀.ne', one_pow, div_mul_eq_mul_div] at hm
  exact (div_le_one hγ).1 hm


/-- The sufficient cycle count grows at most logarithmically as the mesh
width decreases, with a prefactor from the stiffness norm comparison. -/
theorem poissonControl_mesh_logarithmic_cycles {c C ρ γ h : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hγ : 0 < γ) (hh : 0 < h) :
    let D := Real.sqrt (C / c) / h
    let k := ⌈Real.log (D / γ) / Real.log ρ⁻¹⌉₊
    D * ρ ^ k ≤ γ ∧
      (k : ℝ) ≤ 1 + (max 0 (Real.log (Real.sqrt (C / c) / γ)) + |Real.log h|) /
        Real.log ρ⁻¹ := by
  intro D k
  have hroot : 0 < Real.sqrt (C / c) := Real.sqrt_pos.2 (div_pos hC hc)
  have hD : 0 < D := div_pos hroot hh
  refine ⟨poissonControl_logarithmic_cycles hD hρ₀ hρ₁ hγ (le_rfl : k ≤ k), ?_⟩
  have hl : 0 < Real.log ρ⁻¹ := Real.log_pos ((one_lt_inv₀ hρ₀).2 hρ₁)
  let b := (max 0 (Real.log (Real.sqrt (C / c) / γ)) + |Real.log h|) / Real.log ρ⁻¹
  have hb : 0 ≤ b := div_nonneg (add_nonneg (le_max_left _ _) (abs_nonneg _)) hl.le
  have he : D / γ = (Real.sqrt (C / c) / γ) / h := by
    dsimp only [D]
    ring
  have hw : Real.log (D / γ) / Real.log ρ⁻¹ ≤ b := by
    apply div_le_div_of_nonneg_right _ hl.le
    rw [he, Real.log_div (div_pos hroot hγ).ne' hh.ne']
    linarith [le_max_right 0 (Real.log (Real.sqrt (C / c) / γ)), neg_abs_le (Real.log h)]
  change (k : ℝ) ≤ 1 + b
  by_cases hw₀ : 0 ≤ Real.log (D / γ) / Real.log ρ⁻¹
  · have hk := (Nat.ceil_lt_add_one hw₀).le
    change (k : ℝ) ≤ _ at hk
    linarith
  · have hk : k = 0 := Nat.ceil_eq_zero.mpr (le_of_not_ge hw₀)
    rw [hk, Nat.cast_zero]
    positivity

end EnergyConversion

section DiagonalMass

variable [DecidableEq n] [DecidableEq m]

/-- Spectral equivalence of the two mass matrices to their diagonals lifts
to the primal block with the minimum lower constant and maximum upper constant.
The constants are independent of the positive regularization parameter. -/
theorem diagonal_control_mass_preconditioning {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) {β aQ bQ aR bR : ℝ} (hβ : 0 < β)
    (hQB : ∀ x, aQ * (x ⬝ᵥ (diagonal Q.diag *ᵥ x)) ≤ x ⬝ᵥ (Q *ᵥ x) ∧
      x ⬝ᵥ (Q *ᵥ x) ≤ bQ * (x ⬝ᵥ (diagonal Q.diag *ᵥ x)))
    (hRB : ∀ y, aR * (y ⬝ᵥ (diagonal R.diag *ᵥ y)) ≤ y ⬝ᵥ (R *ᵥ y) ∧
      y ⬝ᵥ (R *ᵥ y) ≤ bR * (y ⬝ᵥ (diagonal R.diag *ᵥ y)))
    (x : n → ℝ) (y : m → ℝ) :
    let H := fromBlocks Q 0 0 (β • R)
    let D := fromBlocks (diagonal Q.diag) 0 0 (β • diagonal R.diag)
    let z := Sum.elim x y
    min aQ aR * (z ⬝ᵥ (D *ᵥ z)) ≤ z ⬝ᵥ (H *ᵥ z) ∧
      z ⬝ᵥ (H *ᵥ z) ≤ max bQ bR * (z ⬝ᵥ (D *ᵥ z)) := by
  have hD₁ : (diagonal Q.diag).PosDef := PosDef.diagonal (fun _ => hQ.diag_pos)
  have hD₂ : (diagonal R.diag).PosDef := PosDef.diagonal (fun _ => hR.diag_pos)
  have h₁ : 0 ≤ x ⬝ᵥ (diagonal Q.diag *ᵥ x) := by
    simpa only [star_trivial] using hD₁.posSemidef.dotProduct_mulVec_nonneg x
  have h₂ : 0 ≤ y ⬝ᵥ (diagonal R.diag *ᵥ y) := by
    simpa only [star_trivial] using hD₂.posSemidef.dotProduct_mulVec_nonneg y
  dsimp only
  rw [stokesErrorNormMatrix_quadratic, stokesErrorNormMatrix_quadratic]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  constructor
  · rw [mul_add]
    refine add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) h₁).trans (hQB x).1) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) h₂).trans (hRB y).1) hβ.le
  · rw [mul_add]
    refine add_le_add ((hQB x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h₁)) ?_
    rw [mul_left_comm (max bQ bR)]
    exact mul_le_mul_of_nonneg_left
      ((hRB y).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h₂)) hβ.le

/-- Apply fixed-step diagonally scaled Chebyshev independently to the two
mass equations in the primal block of (5.15). -/
noncomputable def poissonControlChebyshevMassInverse
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (β : ℝ) (k : ℕ)
    (aQ bQ aR bR : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks (stokesChebyshevPressureInverse Q k aQ bQ) 0 0
    (β⁻¹ • stokesChebyshevPressureInverse R k aR bR)

/-- The one-step preconditioner uses the two inverse diagonals, weighted by
the inverses of the Chebyshev interval midpoints. Midpoint one on both
blocks gives the inverse diagonal preconditioner exactly. -/
theorem controlMass_chebyshev_one {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (β : ℝ)
    {aQ bQ aR bR : ℝ} (haQ : 0 < aQ) (habQ : aQ < bQ)
    (haR : 0 < aR) (habR : aR < bR) :
    poissonControlChebyshevMassInverse Q R β 1 aQ bQ aR bR =
      fromBlocks (((bQ + aQ) / 2)⁻¹ • (diagonal Q.diag)⁻¹) 0 0
        (β⁻¹ • (((bR + aR) / 2)⁻¹ • (diagonal R.diag)⁻¹)) := by
  rw [poissonControlChebyshevMassInverse, stokesChebyshevPressureInverse_one hQ haQ habQ,
    stokesChebyshevPressureInverse_one hR haR habR]

/-- **Section 5.3** of [elman2014finite]. The two fixed-step mass solves give
an SPD approximation to the primal inverse. Its relative quadratic-form
error is bounded by the worse of the two Chebyshev factors, independently of
the positive regularization parameter. -/
theorem controlMass_chebyshev {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {β : ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hβ : 0 < β)
    {aQ bQ aR bR : ℝ} (haQ : 0 < aQ) (habQ : aQ < bQ) (haR : 0 < aR) (habR : aR < bR)
    (hQB : ∀ x, aQ * (x ⬝ᵥ (diagonal Q.diag *ᵥ x)) ≤ x ⬝ᵥ (Q *ᵥ x) ∧
      x ⬝ᵥ (Q *ᵥ x) ≤ bQ * (x ⬝ᵥ (diagonal Q.diag *ᵥ x)))
    (hRB : ∀ x, aR * (x ⬝ᵥ (diagonal R.diag *ᵥ x)) ≤ x ⬝ᵥ (R *ᵥ x) ∧
      x ⬝ᵥ (R *ᵥ x) ≤ bR * (x ⬝ᵥ (diagonal R.diag *ᵥ x)))
    {k : ℕ} (hk : 0 < k) (x : n → ℝ) (y : m → ℝ) :
    let P := poissonControlChebyshevMassInverse Q R β k aQ bQ aR bR
    let H := fromBlocks Q 0 0 (β • R)
    let ηQ := 1 / (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval ((bQ + aQ) / (bQ - aQ))
    let ηR := 1 / (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval ((bR + aR) / (bR - aR))
    let z := Sum.elim x y
    P.PosDef ∧ 0 < max ηQ ηR ∧ max ηQ ηR < 1 ∧
      |z ⬝ᵥ (H⁻¹ *ᵥ z) - z ⬝ᵥ (P *ᵥ z)| ≤ max ηQ ηR * (z ⬝ᵥ (H⁻¹ *ᵥ z)) := by
  obtain ⟨hPQ, hηQ, hηQ₁, hx⟩ := stokesChebyshevPressureInverse_relative hQ haQ habQ hQB hk x
  obtain ⟨hPR, _, hηR₁, hy⟩ := stokesChebyshevPressureInverse_relative hR haR habR hRB hk y
  let P := poissonControlChebyshevMassInverse Q R β k aQ bQ aR bR
  let H := fromBlocks Q 0 0 (β • R)
  let D := fromBlocks Q⁻¹ 0 0 (β⁻¹ • R⁻¹)
  have hD : H⁻¹ = D := by
    apply Matrix.inv_eq_right_inv
    simp only [H, D, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit),
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero,
      inv_mul_cancel₀ hβ.ne', one_smul,
      Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit), fromBlocks_one]
  have hQx : 0 ≤ x ⬝ᵥ (Q⁻¹ *ᵥ x) := by
    simpa only [star_trivial] using hQ.inv.posSemidef.dotProduct_mulVec_nonneg x
  have hRy : 0 ≤ y ⬝ᵥ (R⁻¹ *ᵥ y) := by
    simpa only [star_trivial] using hR.inv.posSemidef.dotProduct_mulVec_nonneg y
  refine ⟨stokesBlockDiagonalPreconditioner_posDef hPQ (hPR.smul (inv_pos.mpr hβ)),
    hηQ.trans_le (le_max_left _ _), max_lt_iff.mpr ⟨hηQ₁, hηR₁⟩, ?_⟩
  change |Sum.elim x y ⬝ᵥ (H⁻¹ *ᵥ Sum.elim x y) -
      Sum.elim x y ⬝ᵥ (P *ᵥ Sum.elim x y)| ≤ _
  rw [hD]
  simp only [D, P, poissonControlChebyshevMassInverse,
    stokesErrorNormMatrix_quadratic, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hs : 0 ≤ β⁻¹ := (inv_pos.mpr hβ).le
  rw [add_sub_add_comm, ← mul_sub, mul_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hs]
  apply add_le_add
  · exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hQx)
  · rw [mul_left_comm _ β⁻¹]
    exact mul_le_mul_of_nonneg_left
      (hy.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hRy)) hs

/-- For two fixed, nondegenerate spectral intervals, the bound in
`controlMass_chebyshev` decreases strictly with the step count. -/
theorem controlMass_chebyshev_factor_strictAnti {aQ bQ aR bR : ℝ}
    (haQ : 0 < aQ) (habQ : aQ < bQ) (haR : 0 < aR) (habR : aR < bR) :
    StrictAnti fun k : ℕ =>
      max (1 / (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval ((bQ + aQ) / (bQ - aQ)))
        (1 / (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval ((bR + aR) / (bR - aR))) := by
  intro i j hij
  exact max_lt_iff.mpr
    ⟨(chebyshevMassFactor_strictAnti haQ habQ hij).trans_le (le_max_left _ _),
      (chebyshevMassFactor_strictAnti haR habR hij).trans_le (le_max_right _ _)⟩

end DiagonalMass

section SquaringCounterexample

/-- The stiffness example in Problem 5.6. -/
def controlSquareExampleA (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, a; a, 2 * a ^ 2]

/-- The diagonal preconditioner in Problem 5.6. -/
def controlSquareExampleB (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![3, 3 * a ^ 2]

/-- The ordinary quadratic forms in Problem 5.6 are uniformly equivalent. -/
theorem controlSquareExample_forms {a : ℝ} (ha : a ≠ 0) :
    (controlSquareExampleA a).PosDef ∧ (controlSquareExampleB a).PosDef ∧
      ∀ x : Fin 2 → ℝ,
        (x ⬝ᵥ (controlSquareExampleB a *ᵥ x)) / 3 ≤ x ⬝ᵥ (controlSquareExampleA a *ᵥ x) ∧
        x ⬝ᵥ (controlSquareExampleA a *ᵥ x) ≤ x ⬝ᵥ (controlSquareExampleB a *ᵥ x) := by
  let A := controlSquareExampleA a
  let B := controlSquareExampleB a
  have hB : B.PosDef := by
    refine PosDef.diagonal fun i => ?_
    fin_cases i
    · norm_num
    · exact mul_pos (by norm_num) (sq_pos_of_ne_zero ha)
  have hsym : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, controlSquareExampleA]
  have hform (x : Fin 2 → ℝ) :
      (x ⬝ᵥ (B *ᵥ x)) / 3 ≤ x ⬝ᵥ (A *ᵥ x) ∧ x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
    dsimp [A, B]
    norm_num [controlSquareExampleA, controlSquareExampleB, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    constructor
    · nlinarith only [sq_nonneg (x 0 + a * x 1)]
    · nlinarith only [sq_nonneg (x 0 - a * x 1)]
  refine ⟨PosDef.of_dotProduct_mulVec_pos hsym (fun x hx => ?_), hB, hform⟩
  have hp : 0 < x ⬝ᵥ (B *ᵥ x) := by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hx
  simpa only [star_trivial] using (div_pos hp (by norm_num : (0 : ℝ) < 3)).trans_le (hform x).1

/-- The two coordinate Rayleigh quotients for the squared matrices in Problem 5.6. -/
theorem controlSquareExample_rayleigh {a : ℝ} (ha : a ≠ 0) :
    let A := controlSquareExampleA a
    let B := controlSquareExampleB a
    poissonControlRayleigh (A ^ 2) (B ^ 2) ![1, 0] = (4 + a ^ 2) / 9 ∧
      poissonControlRayleigh (A ^ 2) (B ^ 2) ![0, 1] = (4 + 1 / a ^ 2) / 9 := by
  dsimp only
  constructor
  · norm_num [poissonControlRayleigh, controlSquareExampleA, controlSquareExampleB,
      pow_two, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [poissonControlRayleigh, controlSquareExampleA, controlSquareExampleB,
      pow_two, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [ha]
    ring

private theorem controlMatrix_sq_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : (A ^ 2).PosDef := by
  have h := PosDef.conjTranspose_mul_self A (Matrix.mulVec_injective_iff_isUnit.2 hA.isUnit)
  simpa only [pow_two, hA.isHermitian.eq] using h

/-- The extreme eigenvalues of a positive definite pencil bound the
Rayleigh quotient of every nonzero vector. -/
theorem poissonControlRayleigh_spectrum_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    ∃ lmin lmax : ℝ, IsLeast (pencilSpectrum A B) lmin ∧
      IsGreatest (pencilSpectrum A B) lmax ∧ 0 < lmin ∧
      ∀ x : ι → ℝ, x ≠ 0 →
        lmin ≤ poissonControlRayleigh A B x ∧ poissonControlRayleigh A B x ≤ lmax := by
  let d := Fintype.card ι
  have hd : 0 < d := Fintype.card_pos
  let lo : Fin d := ⟨d - 1, by omega⟩
  let hi : Fin d := ⟨0, hd⟩
  let eig := pencilEigenvalues hA.isHermitian hB
  have hspec : pencilSpectrum A B = Set.range eig := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (pencilSpectrum_eq_range_pencilEigenvalues hA.isHermitian hB)
  have hmin : IsLeast (pencilSpectrum A B) (eig lo) := by
    rw [hspec]
    refine ⟨⟨lo, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact pencilEigenvalues_antitone hA.isHermitian hB
      (Fin.le_def.mpr (by have hj := j.isLt; dsimp [lo]; omega))
  have hmax : IsGreatest (pencilSpectrum A B) (eig hi) := by
    rw [hspec]
    refine ⟨⟨hi, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact pencilEigenvalues_antitone hA.isHermitian hB
      (show hi ≤ j from Fin.le_def.mpr (Nat.zero_le _))
  refine ⟨eig lo, eig hi, hmin, hmax, ?_, ?_⟩
  · simpa only [RCLike.re_to_real] using re_pos_of_mem_pencilSpectrum_of_posDef hA hB hmin.1
  · obtain ⟨S, hS, hlow⟩ := (isGreatest_pencilEigenvalues hA.isHermitian hB lo).1
    obtain ⟨T, hT, hupp⟩ := (isLeast_pencilEigenvalues hA.isHermitian hB hi).1
    have hS' : S = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [hS, Module.finrank_pi]
      change d - 1 + 1 = d
      omega)
    have hT' : T = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [hT, Module.finrank_pi]
      change d - 0 = d
      simp)
    subst S
    subst T
    intro x hx
    simpa only [RCLike.re_to_real, star_trivial, poissonControlRayleigh] using
      And.intro (hlow x (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ (ι → ℝ))) hx)
        (hupp x (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ (ι → ℝ))) hx)

/-- **Problem 5.6** of [elman2014finite]. The extreme eigenvalues of the
squared preconditioned matrix have ratio at least $a^2/4$ for each nonzero
$a$, even though the two unsquared forms are uniformly equivalent. -/
theorem problem_5_6 {a : ℝ} (ha : a ≠ 0) :
    let A := controlSquareExampleA a
    let B := controlSquareExampleB a
    ∃ lmin lmax : ℝ,
      IsLeast (spectrum ℝ ((B ^ 2)⁻¹ * A ^ 2)) lmin ∧
      IsGreatest (spectrum ℝ ((B ^ 2)⁻¹ * A ^ 2)) lmax ∧
      0 < lmin ∧ a ^ 2 / 4 ≤ lmax / lmin := by
  dsimp only
  obtain ⟨hA, hB, _⟩ := controlSquareExample_forms ha
  obtain ⟨l, u, hl, hu, hlpos, hq⟩ :=
    poissonControlRayleigh_spectrum_bounds (controlMatrix_sq_posDef hA) (controlMatrix_sq_posDef hB)
  rw [pencilSpectrum_eq_spectrum_of_isUnit _ (controlMatrix_sq_posDef hB).isUnit] at hl hu
  refine ⟨l, u, hl, hu, hlpos, ?_⟩
  have hx : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h₀ := congrFun h 0
    norm_num at h₀
  have hy : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h₁ := congrFun h 1
    norm_num at h₁
  have h₁ := (hq ![1, 0] hx).2
  have h₂ := (hq ![0, 1] hy).1
  rw [(controlSquareExample_rayleigh ha).1] at h₁
  rw [(controlSquareExample_rayleigh ha).2] at h₂
  have hsq : 0 ≤ a ^ 2 / 4 := by positivity
  have he : (a ^ 2 / 4) * ((4 + 1 / a ^ 2) / 9) ≤ (4 + a ^ 2) / 9 := by
    have heq : (a ^ 2 / 4) * ((4 + 1 / a ^ 2) / 9) = (4 * a ^ 2 + 1) / 36 := by
      field_simp [ha]
      ring
    rw [heq]
    linarith
  exact (le_div_iff₀ hlpos).2
    (((mul_le_mul_of_nonneg_left h₂ hsq).trans he).trans h₁)

private theorem quadraticForm_conj {ι : Type*} [Fintype ι]
    (U C : Matrix ι ι ℝ) (x : ι → ℝ) :
    (U *ᵥ x) ⬝ᵥ (C *ᵥ (U *ᵥ x)) = x ⬝ᵥ ((Uᵀ * C * U) *ᵥ x) := by
  rw [dotProduct_mulVec, Matrix.vecMul_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- In §5.3, ordinary Loewner comparison transfers to the squares of a
commuting positive definite stiffness matrix and preconditioner. The lower
and upper comparison constants are squared. -/
theorem commuting_square_spectral_equivalence {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A P : Matrix ι ι ℝ}
    (hA : A.PosDef) (hP : P.PosDef) (hAP : Commute A P)
    {c C : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : ι → ℝ, c * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x) ≤ C * (x ⬝ᵥ (P *ᵥ x))) (x : ι → ℝ) :
    c ^ 2 * (x ⬝ᵥ (P ^ 2 *ᵥ x)) ≤ x ⬝ᵥ (A ^ 2 *ᵥ x) ∧
      x ⬝ᵥ (A ^ 2 *ᵥ x) ≤ C ^ 2 * (x ⬝ᵥ (P ^ 2 *ᵥ x)) := by
  obtain ⟨U, hU, a, p, hUa, hUp⟩ :=
    hA.isHermitian.exists_unitary_conj_diagonal_of_commute hP.isHermitian hAP
  have hUt : star U = Uᵀ := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hUU : U * Uᵀ = 1 := by rw [← hUt]; exact (Unitary.mem_iff.mp hU).2
  rw [hUt] at hUa hUp
  have ha (i : ι) : 0 < a i := by
    have hp := hA.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.2 (Matrix.isUnit_of_mem_unitaryGroup hU))
    rw [conjTranspose_eq_transpose_of_trivial, hUa] at hp
    exact Matrix.posDef_diagonal_iff.mp hp i
  have hp (i : ι) : 0 < p i := by
    have ht := hP.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.2 (Matrix.isUnit_of_mem_unitaryGroup hU))
    rw [conjTranspose_eq_transpose_of_trivial, hUp] at ht
    exact Matrix.posDef_diagonal_iff.mp ht i
  have hdi (i : ι) : c * p i ≤ a i ∧ a i ≤ C * p i := by
    have hi := h (U *ᵥ (Pi.single i 1 : ι → ℝ))
    rw [quadraticForm_conj, quadraticForm_conj, hUa, hUp] at hi
    simpa [Matrix.mulVec_diagonal, dotProduct, Pi.single_apply] using hi
  have hs (i : ι) : c ^ 2 * p i ^ 2 ≤ a i ^ 2 ∧ a i ^ 2 ≤ C ^ 2 * p i ^ 2 := by
    obtain ⟨hl, hu⟩ := hdi i
    constructor
    · rw [← mul_pow]
      exact (sq_le_sq₀ (mul_nonneg hc (hp i).le) (ha i).le).2 hl
    · rw [← mul_pow]
      exact (sq_le_sq₀ (ha i).le ((ha i).le.trans hu)).2 hu
  have hsq {D : Matrix ι ι ℝ} {f : ι → ℝ}
      (hf : Uᵀ * D * U = diagonal f) :
      Uᵀ * D ^ 2 * U = diagonal (fun i => f i ^ 2) := calc
    _ = Uᵀ * D * (U * Uᵀ) * D * U := by rw [hUU, Matrix.mul_one, pow_two, ← Matrix.mul_assoc]
    _ = diagonal f * diagonal f := by
      rw [← hf]
      simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.diagonal_mul_diagonal, pow_two]
  let y := Uᵀ *ᵥ x
  have hx : U *ᵥ y = x := by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hform {D : Matrix ι ι ℝ} {f : ι → ℝ} (hf : Uᵀ * D * U = diagonal f) :
      x ⬝ᵥ (D ^ 2 *ᵥ x) = ∑ i, f i ^ 2 * (y i) ^ 2 := by
    conv_lhs => rw [← hx, quadraticForm_conj, hsq hf]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hform hUa, hform hUp, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum (fun i _ => ?_), Finset.sum_le_sum (fun i _ => ?_)⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs i).1 (sq_nonneg _)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs i).2 (sq_nonneg _)

end SquaringCounterexample

end
end ElmanSilvesterWathen.Chapter05
