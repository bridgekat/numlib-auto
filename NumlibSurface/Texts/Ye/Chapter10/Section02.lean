/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section03.LineSearch

/-!
# Ye, Section 10.2.1: Solving the normal equation

This module formalizes the normal equation of Section 10.2.1 of [ye1997interior]. Eliminating the
primal direction from the augmented Newton system (10.4) gives the system
$$A D^2 A^T d_y = r \qquad (10.5)$$
with the weighted Gram matrix $AD^2A^T$. The matrix is positive semidefinite for every diagonal
scale, and positive definite when the scale is positive and the rows of $A$ are independent.

## Main definitions

* Equation (10.5), `Ye.scaledNormalMatrix`: the normal matrix $AD^2A^T$.

## Main results

* Equations (10.4)–(10.5), `Ye.normalEquation_iff_augmented`: the normal and augmented systems are
  equivalent.
-/

namespace Ye

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Equation (10.5)** of [ye1997interior]. The normal matrix for diagonal scale $D$ is
$AD^2A^T$. -/
noncomputable def scaledNormalMatrix (A : Matrix m n ℝ) (d : n → ℝ) : Matrix m m ℝ :=
  A * diagonal (fun i ↦ d i ^ 2) * Aᵀ

omit [Fintype m] in
/-- The normal matrix is the Gram matrix of the scaled rows. -/
theorem scaledNormalMatrix_eq_gram (A : Matrix m n ℝ) (d : n → ℝ) :
    scaledNormalMatrix A d = (A * diagonal d) * (A * diagonal d)ᵀ := by
  have hD : diagonal (fun i ↦ d i ^ 2) = diagonal d * diagonal d := by
    simp [diagonal_mul_diagonal, pow_two]
  rw [scaledNormalMatrix, hD, transpose_mul, diagonal_transpose, ← Matrix.mul_assoc A,
    Matrix.mul_assoc (A * diagonal d)]

omit [Fintype m] in
/-- The normal matrix is positive semidefinite for every real diagonal scale. -/
theorem scaledNormalMatrix_posSemidef [Finite m] (A : Matrix m n ℝ) (d : n → ℝ) :
    (scaledNormalMatrix A d).PosSemidef := by
  rw [scaledNormalMatrix_eq_gram, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose _

omit [Fintype m] in
/-- **§10.2.1** of [ye1997interior]. The normal equations are positive definite
for independent constraint rows and a strictly positive diagonal scale. -/
theorem scaledNormalMatrix_posDef [Finite m] (A : Matrix m n ℝ) (d : n → ℝ)
    (hA : LinearIndependent ℝ A) (hd : ∀ i, 0 < d i) : (scaledNormalMatrix A d).PosDef := by
  classical
  let _ := Fintype.ofFinite m
  let P : LinearProgram m n := ⟨A, 0, 0⟩
  have hu := isUnit_lpScaledGram_det_of_linearIndependent P hA hd
  have he : A * diagonal d * diagonal d * Aᵀ = scaledNormalMatrix A d := by
    rw [scaledNormalMatrix_eq_gram, transpose_mul, diagonal_transpose,
      Matrix.mul_assoc (A * diagonal d)]
  refine (scaledNormalMatrix_posSemidef A d).posDef_iff_isUnit.mpr ?_
  apply (isUnit_iff_isUnit_det _).mpr
  change IsUnit (A * diagonal d * diagonal d * Aᵀ).det at hu
  exact he ▸ hu

/-- **Equations (10.4)–(10.5)** of [ye1997interior]. Eliminating $d_x$ gives the
normal system for $d_y$, with the primal direction recovered by multiplication by $D^2$. -/
theorem normalEquation_iff_augmented (A : Matrix m n ℝ) (d c : n → ℝ) (b y : m → ℝ)
    (hd : ∀ i, d i ≠ 0) :
    (∃ x, diagonal (fun i ↦ (d i ^ 2)⁻¹) *ᵥ x - Aᵀ *ᵥ y = c ∧ A *ᵥ x = b) ↔
      scaledNormalMatrix A d *ᵥ y = b - (A * diagonal (fun i ↦ d i ^ 2)) *ᵥ c := by
  let D := diagonal (fun i ↦ d i ^ 2)
  have hx (x : n → ℝ) :
      diagonal (fun i ↦ (d i ^ 2)⁻¹) *ᵥ x - Aᵀ *ᵥ y = c ↔ x = D *ᵥ (c + Aᵀ *ᵥ y) := by
    rw [funext_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [D, mulVec_diagonal, Pi.sub_apply, Pi.add_apply]
    constructor
    · intro h
      have h' : (d i ^ 2)⁻¹ * x i = c i + (Aᵀ *ᵥ y) i := by linarith only [h]
      have hpow : d i ^ 2 ≠ 0 := pow_ne_zero _ (hd i)
      rw [inv_mul_eq_div] at h'
      exact (div_eq_iff hpow).mp h' |>.trans (mul_comm _ _)
    · intro h
      rw [h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (hd i)), one_mul, add_sub_cancel_right]
  have ht : A *ᵥ (D *ᵥ (c + Aᵀ *ᵥ y)) =
      (A * D) *ᵥ c + scaledNormalMatrix A d *ᵥ y := by
    rw [mulVec_mulVec, mulVec_add, mulVec_mulVec]
    rfl
  constructor
  · rintro ⟨x, he, hxb⟩
    rw [(hx x).mp he, ht] at hxb
    exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact hxb)
  · intro h
    refine ⟨D *ᵥ (c + Aᵀ *ᵥ y), (hx _).mpr rfl, ?_⟩
    rw [ht, h]
    abel

end Ye
