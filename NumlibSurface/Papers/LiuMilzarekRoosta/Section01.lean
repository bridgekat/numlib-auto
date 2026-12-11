/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.LeastSquares
import Numlib.NumericalLinearAlgebra.Krylov.Saunders

/-!
# Liu, Milzarek and Roosta, Section 1: Introduction

This module formalizes the definitions of Section 1 of [liu2025obtaining]. For
$A \in \mathbb{C}^{d \times d}$ and $b \in \mathbb{C}^d$, the least-squares problem (1.1) is
$\min_x \|b - Ax\|^2$; its solutions are the backbone `LinearMap.IsLeastSquaresSolution` of
`Numlib.Analysis.InnerProductSpace.LeastSquares`. The Moore–Penrose pseudoinverse $A^\dagger$ of
Definition 1.1 is the backbone `Matrix.pinv`; the library proves that it is the only matrix with
the four Penrose conditions (1.2a)–(1.2d), and that $x^+ = A^\dagger b$ is the unique solution of
(1.1) of least norm. The grade of Definition 1.2 is the backbone `Krylov.grade` for Krylov
subspaces and `Krylov.saundersGrade` for the Saunders subspaces of
`Numlib.NumericalLinearAlgebra.Krylov.Saunders`; the library proves that each is the unique number
$g$ with $\dim = \min\{t, g\}$, positive for $b \ne 0$.

## Main definitions

* (1.1), `LiuMilzarekRoosta.eq_1_1`: $x$ solves $\min_x \|b - Ax\|^2$.

## Main results

* Definition 1.1, `LiuMilzarekRoosta.definition_1_1`: $B$ satisfies (1.2a)–(1.2d) if and only if
  $B = A^\dagger$.
* Definition 1.1, `LiuMilzarekRoosta.definition_1_1_solution`: $x$ is the solution of (1.1) of
  least norm if and only if $x = A^\dagger b$.
* Definition 1.2, `LiuMilzarekRoosta.definition_1_2`: the Krylov and the Saunders grade are the
  unique $g$ with $\dim \mathcal{K}_t(A, b) = \min\{t, g\}$, respectively
  $\dim \mathcal{S}_t(A, b) = \min\{t, g\}$, and they are positive for $b \ne 0$.

## Deviations from the source

* **Definition 1.2** (reading). The grade is positive only for $b \ne 0$.
-/

open scoped Matrix

namespace LiuMilzarekRoosta

variable {d : ℕ}

/-- **Problem (1.1)** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ and
$b \in \mathbb{C}^d$. A vector $x \in \mathbb{C}^d$ **solves** the least-squares problem
$$\min_{x \in \mathbb{C}^d} \|b - Ax\|^2$$
if $\|b - Ax\| \le \|b - Ay\|$ for every $y \in \mathbb{C}^d$.

The definition is `LinearMap.IsLeastSquaresSolution` for the operator
`Matrix.toEuclideanLin A`. -/
abbrev eq_1_1 (A : Matrix (Fin d) (Fin d) ℂ) (b x : EuclideanSpace ℂ (Fin d)) : Prop :=
  (Matrix.toEuclideanLin A).IsLeastSquaresSolution b x

/-- **Definition 1.1** of [liu2025obtaining], the Moore–Penrose conditions. Let
$A \in \mathbb{C}^{d \times m}$ and $B \in \mathbb{C}^{m \times d}$. Then $B$ satisfies
$$ABA = A, \quad BAB = B, \quad (AB)^* = AB, \quad (BA)^* = BA \qquad \text{(1.2a)–(1.2d)}$$
if and only if $B = A^\dagger$. So the matrix of Definition 1.1 exists and is unique.

$A^\dagger$ is `Matrix.pinv A`, defined in the backbone independently of (1.2a)–(1.2d); the proof
uses `Matrix.pinv_unique`. -/
theorem definition_1_1 {m : ℕ} (A : Matrix (Fin d) (Fin m) ℂ) (B : Matrix (Fin m) (Fin d) ℂ) :
    (A * B * A = A ∧ B * A * B = B ∧ (A * B)ᴴ = A * B ∧ (B * A)ᴴ = B * A) ↔ B = A.pinv := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact A.pinv_unique h1 h2 h3 h4
  · rintro rfl
    exact ⟨A.mul_pinv_mul_self, A.pinv_mul_self_mul_pinv, A.isHermitian_mul_pinv,
      A.isHermitian_pinv_mul⟩

/-- **Definition 1.1** of [liu2025obtaining], the pseudoinverse solution. Let
$A \in \mathbb{C}^{d \times d}$ and $b \in \mathbb{C}^d$. A vector $x$ is a solution of (1.1) with
$\|x\| \le \|y\|$ for every solution $y$ of (1.1) if and only if
$$x = x^+ = A^\dagger b.$$
So the pseudoinverse solution is the unique minimum-norm solution of (1.1).

The left side is `LinearMap.IsMinNormLeastSquaresSolution` written out; the proof specializes
`Matrix.isMinNormLeastSquaresSolution_toEuclideanLin_iff`. -/
theorem definition_1_1_solution (A : Matrix (Fin d) (Fin d) ℂ) (b x : EuclideanSpace ℂ (Fin d)) :
    (eq_1_1 A b x ∧ ∀ y, eq_1_1 A b y → ‖x‖ ≤ ‖y‖) ↔
      x = Matrix.toEuclideanLin A.pinv b :=
  Matrix.isMinNormLeastSquaresSolution_toEuclideanLin_iff

/-- A number $g$ with $\dim V_t = \min\{t, g\}$ for all $t$ is unique: if
$\dim V_t = \min\{t, g\}$ for all $t$, then $\dim V_t = \min\{t, n\}$ for all $t$ holds exactly
for $n = g$. -/
private theorem forall_min_iff {f : ℕ → ℕ} {g : ℕ} (hf : ∀ t, f t = min t g) (n : ℕ) :
    (∀ t, f t = min t n) ↔ n = g := by
  refine ⟨fun h => ?_, fun h t => h ▸ hf t⟩
  have h1 := h (max n g)
  rw [hf] at h1
  omega

/-- **Definition 1.2** of [liu2025obtaining] (grade). Let $A \in \mathbb{C}^{d \times d}$ and
$b \in \mathbb{C}^d$.

* Let $g$ be the grade of $b$ with respect to $A$. For every $n \in \mathbb{N}$,
  $$\dim \mathcal{K}_t(A, b) = \min\{t, n\} \text{ for all } t \quad\Longleftrightarrow\quad
  n = g,$$
  and $g \ge 1$ if $b \ne 0$.
* Let $g$ be the grade of $b$ for the Saunders process. For every $n \in \mathbb{N}$,
  $$\dim \mathcal{S}_t(A, b) = \min\{t, n\} \text{ for all } t \quad\Longleftrightarrow\quad
  n = g,$$
  and $g \ge 1$ if $b \ne 0$.

**Reading.** The source calls the grade "the positive integer" with this property; it is
positive only for $b \ne 0$, and it is $0$ for $b = 0$.

**Generalization.** The source uses the Saunders grade for complex-symmetric $A$ only; the
statement holds for every $A$.

The grades are the backbone `Krylov.grade (Matrix.toEuclideanLin A) b`, the dimension of the full
Krylov space, and `Krylov.saundersGrade EuclideanSpace.conj (Matrix.toEuclideanLin A) b`, the
dimension of the full Saunders space. The subspaces are `Krylov.subspace` and
`Krylov.saundersSubspace`; the proof specializes `Krylov.finrank_subspace` and
`Krylov.finrank_saundersSubspace`. -/
theorem definition_1_2 (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d)) :
    ((b ≠ 0 → 0 < Krylov.grade (Matrix.toEuclideanLin A) b) ∧
      ∀ n : ℕ, (∀ t : ℕ, Module.finrank ℂ (Krylov.subspace (Matrix.toEuclideanLin A) b t) =
        min t n) ↔ n = Krylov.grade (Matrix.toEuclideanLin A) b) ∧
    ((b ≠ 0 → 0 < Krylov.saundersGrade EuclideanSpace.conj (Matrix.toEuclideanLin A) b) ∧
      ∀ n : ℕ, (∀ t : ℕ, Module.finrank ℂ
        (Krylov.saundersSubspace EuclideanSpace.conj (Matrix.toEuclideanLin A) b t) = min t n) ↔
        n = Krylov.saundersGrade EuclideanSpace.conj (Matrix.toEuclideanLin A) b) :=
  ⟨⟨Krylov.grade_pos_of_ne_zero _ _, forall_min_iff (Krylov.finrank_subspace _ _)⟩,
    ⟨Krylov.saundersGrade_pos_of_ne_zero _ _ _,
      forall_min_iff (Krylov.finrank_saundersSubspace _ _ _)⟩⟩

end LiuMilzarekRoosta
