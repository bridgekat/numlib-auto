/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.LiuMilzarekRoosta.AppendixB

/-!
# Liu, Milzarek and Roosta, §3.2: Preconditioned complex-symmetric systems

This module formalizes §3.2 of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ with
$A^\top = A$, $b \in \mathbb{C}^d$, and let the preconditioner be $M = SS^* \succeq 0$ with
$S \in \mathbb{C}^{d \times m}$, possibly singular. With $\tilde A = S^\top AS$ and
$\tilde b = S^\top b$ (B.1), the iterates of Algorithm 3.1 (complex-symmetric column, Appendix B)
are $x_t = S\tilde x_t$ for the complex-symmetric MINRES iterates $\tilde x_t$ of
$(\tilde A, \tilde b)$. The MN refinement of the final iterate, along $\bar{\hat r}_{\tilde g}$, is
$S\tilde A^\dagger\tilde b$ (Theorem 3.9); at every step it is $S$ applied to a projection of
$\tilde x_t$; and it is $A^\dagger b$ when $\operatorname{Range}(\bar M) = \operatorname{Range}(A)$
(Corollary 3.10). Algorithm 3.2 computes the same iterates from $(\tilde A, \tilde b)$.

## Main definitions

* Algorithm 3.2, complex-symmetric column, `LiuMilzarekRoosta.algorithm_3_2_cs` and
  `LiuMilzarekRoosta.algorithm_3_2_cs.rHat`; the printed residual vector
  `LiuMilzarekRoosta.algorithm_3_2_cs.rHatPrinted`.
* `LiuMilzarekRoosta.algorithm_3_1_cs_eq_algorithm_3_2_cs_printed`: the equivalence of
  Algorithms 3.1 and 3.2 with the printed residual vector, which is false.

## Main results

* Theorem 3.9, `LiuMilzarekRoosta.theorem_3_9`: the MN refinement of $x_{\tilde g}$ is
  $S\tilde A^\dagger\tilde b$.
* The display after Theorem 3.9, `LiuMilzarekRoosta.theorem_3_9_step`: the refinement at step $t$
  is $S$ times a projection.
* Corollary 3.10, `LiuMilzarekRoosta.corollary_3_10`: $x_{\tilde g} = A^\dagger b$ when
  $\operatorname{Range}(\bar M) = \operatorname{Range}(A)$.
* `LiuMilzarekRoosta.algorithm_3_1_cs_eq_algorithm_3_2_cs`: Algorithms 3.1 and 3.2
  (complex-symmetric columns) agree;
  `LiuMilzarekRoosta.algorithm_3_1_cs_eq_algorithm_3_2_cs_counterexample` shows that they do not
  with the printed $\hat r_t = S\tilde r_t$.

## Conventions

* Algorithm 3.1 (complex-symmetric column) and its vectors are
  `LiuMilzarekRoosta.algorithm_3_1_cs` and its namespace, with $\hat r_0 = \bar w_1$; the
  refinement is `LiuMilzarekRoosta.algorithm_3_1_cs.refine`.
* The Saunders grade $\tilde g$ of $\tilde b$ for $\tilde A$ is `Krylov.saundersGrade` of the
  operators `Matrix.toEuclideanLin` for `EuclideanSpace.conj`, and the MINRES quantities of
  $(\tilde A, \tilde b)$ are `LiuMilzarekRoosta.minresCS` and
  `LiuMilzarekRoosta.minresCSResidual`.

## Implementation notes

The proofs specialize
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Subpreconditioned.ComplexSymmetric` with the
conjugation `EuclideanSpace.conj` on both spaces and $S^\top$ the operator
`LinearMap.transposeWith` of $S$ (`LiuMilzarekRoosta.toEuclideanLin_transpose`).

## Deviations from the source

* **Theorem 3.9** (typo). The references (B.9) and (B.8a) for $\hat r$ and $\check r$ are
  swapped.
* **Corollary 3.10** (typo). The proof cites Theorem 3.7; the complex-symmetric Theorem 3.9 is
  meant.
* **Corollary 3.10** (reading). The identity $S(S^\top AS)^\dagger S^\top = A^\dagger$ of the
  proof is also stated.
* **Algorithm 3.2, complex-symmetric column** (correction). $\hat r_t = \bar S\tilde r_t$, not
  $S\tilde r_t$, as for Algorithm 3.1 (Lemma B.4); with the printed vector the equivalence of
  Algorithms 3.1 and 3.2 fails
  (`LiuMilzarekRoosta.algorithm_3_1_cs_eq_algorithm_3_2_cs_counterexample`).
* **Algorithm 3.2, its equivalence with Algorithm 3.1, and the display after Theorem 3.9**
  (generalization). The definition needs neither $A^\top = A$ nor $t \le m$; the equivalence holds
  for every $t$; the display also holds when $\hat r_t = 0$.
-/

open Matrix LinearMap Krylov
open scoped InnerProductSpace

namespace LiuMilzarekRoosta

local notation "𝔼" d => EuclideanSpace ℂ (Fin d)

local notation "𝒞" => EuclideanSpace.conj

section

variable {d m : ℕ}

/-! ### The MN refinement as an image under $S$ -/

/-- $\overline{S^\top b - S^\top AS\tilde x} = S^*\overline{(b - AS\tilde x)}$. -/
private theorem conj_sub_eq (S : (𝔼 m) →ₗ[ℂ] (𝔼 d)) (A : (𝔼 d) →ₗ[ℂ] (𝔼 d)) (b : 𝔼 d)
    (y : 𝔼 m) :
    𝒞 (transposeWith 𝒞 𝒞 S b - (transposeWith 𝒞 𝒞 S ∘ₗ A ∘ₗ S) y) =
      adjoint S (𝒞 (b - A (S y))) := by
  rw [← conj_transposeWith_apply S EuclideanSpace.isConjugation_conj,
    map_sub (transposeWith 𝒞 𝒞 S)]
  rfl

/-- The refinement of Theorem 3.9 of $S\tilde x$, written with any $\check r$ such that
$S^\top\check r = S^\top(b - AS\tilde x)$, is $S$ applied to the refinement of $\tilde x$. -/
private theorem apply_mnRefine_conj_eq (S : (𝔼 m) →ₗ[ℂ] (𝔼 d)) (A : (𝔼 d) →ₗ[ℂ] (𝔼 d))
    {b : 𝔼 d} {y : 𝔼 m} {rc : 𝔼 d}
    (hrc : transposeWith 𝒞 𝒞 S rc = transposeWith 𝒞 𝒞 S (b - A (S y))) :
    S (mnRefine ℂ (𝒞 (transposeWith 𝒞 𝒞 S b - (transposeWith 𝒞 𝒞 S ∘ₗ A ∘ₗ S) y)) y) =
      S y - (⟪𝒞 rc, S y⟫_ℂ / ⟪(S ∘ₗ adjoint S) (𝒞 (b - A (S y))), 𝒞 rc⟫_ℂ) •
        (S ∘ₗ adjoint S) (𝒞 (b - A (S y))) := by
  have hCF := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin m)
  have hrc' : adjoint S (𝒞 rc) = adjoint S (𝒞 (b - A (S y))) := by
    rw [← conj_transposeWith_apply S hCF, hrc, conj_transposeWith_apply S hCF]
  rw [conj_sub_eq, inner_comp_adjoint_apply_eq_norm_sq S hrc', ← adjoint_inner_left, hrc',
    mnRefine_eq, map_sub, map_smul]
  rfl

/-- $\tilde A = S^\top AS$ is complex symmetric when $A$ is. -/
private theorem isComplexSymmetric_transpose_mul_mul {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = A)
    (S : Matrix (Fin d) (Fin m) ℂ) :
    (toEuclideanLin (Sᵀ * A * S)).IsComplexSymmetric 𝒞 :=
  (Matrix.isComplexSymmetric_toEuclideanLin_iff _).2 (appendix_B_display hA S 0).1

/-- For $t \le \tilde g$: the refinement of Algorithm 3.1 (complex-symmetric column) at step $t$
is $S$ applied to the refinement of $\tilde x_t$, the denominator
$\langle\bar{\hat r}_t, \bar{\check r}_t\rangle$ is $\|\bar{\tilde r}_t\|^2$, and $\hat r_t = 0$ if
and only if $\tilde r_t = 0$, where $\tilde r_t = \tilde b - \tilde A\tilde x_t$. -/
private theorem refine_eq {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = A)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) {t : ℕ}
    (ht : t ≤ saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b)) :
    algorithm_3_1_cs.refine A (S * Sᴴ) b t = toEuclideanLin S (mnRefine ℂ
      (𝒞 (toEuclideanLin Sᵀ b -
        toEuclideanLin (Sᵀ * A * S) (minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b) t)))
      (minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b) t)) ∧
    ⟪𝒞 (algorithm_3_1_cs.rHat A (S * Sᴴ) b t), 𝒞 (algorithm_3_1_cs.rCheck A (S * Sᴴ) b t)⟫_ℂ =
      ((‖𝒞 (toEuclideanLin Sᵀ b -
        toEuclideanLin (Sᵀ * A * S) (minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b) t))‖ ^ 2 : ℝ)
          : ℂ) ∧
    (algorithm_3_1_cs.rHat A (S * Sᴴ) b t = 0 ↔ toEuclideanLin Sᵀ b -
        toEuclideanLin (Sᵀ * A * S) (minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b) t) = 0) := by
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin d)
  have hCF := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin m)
  have hA' := (Matrix.isComplexSymmetric_toEuclideanLin_iff A).2 hA
  have hM := toEuclideanLin_mul_conjTranspose S
  dsimp only [algorithm_3_1_cs.refine, algorithm_3_1_cs, algorithm_3_1_cs.rHat,
    algorithm_3_1_cs.rCheck, minresCS]
  rw [toEuclideanLin_transpose_mul_mul, toEuclideanLin_transpose S] at ht ⊢
  obtain ⟨h1, h2⟩ := subprecondSaundersResidual_eq hC hCF hA' hM ht
  have hx := subprecondSaundersMinres_eq (b := b) hC hCF hA' hM t
  rw [hx] at h1 h2 ⊢
  have hr : 𝒞 (subprecondSaundersMinres.rHat 𝒞 (toEuclideanLin A) (toEuclideanLin (S * Sᴴ)) b t) =
      (toEuclideanLin S ∘ₗ adjoint (toEuclideanLin S))
        (𝒞 (b - toEuclideanLin A (toEuclideanLin S (csMinres 𝒞 (transposeWith 𝒞 𝒞
          (toEuclideanLin S) ∘ₗ toEuclideanLin A ∘ₗ toEuclideanLin S)
            (transposeWith 𝒞 𝒞 (toEuclideanLin S) b) t)))) := by
    rw [h1, hC.apply_apply, hM]
  refine ⟨?_, ?_, ?_⟩
  · rw [apply_mnRefine_conj_eq _ _ h2, hr]
  · have hrc : adjoint (toEuclideanLin S) (𝒞 (subprecondSaundersMinres.rCheck 𝒞 (toEuclideanLin A)
        (toEuclideanLin (S * Sᴴ)) b t)) = adjoint (toEuclideanLin S) (𝒞 (b - toEuclideanLin A
          (toEuclideanLin S (csMinres 𝒞 (transposeWith 𝒞 𝒞 (toEuclideanLin S) ∘ₗ
            toEuclideanLin A ∘ₗ toEuclideanLin S) (transposeWith 𝒞 𝒞 (toEuclideanLin S) b)
              t)))) := by
      rw [← conj_transposeWith_apply _ hCF, h2, conj_transposeWith_apply _ hCF]
    rw [hr, inner_comp_adjoint_apply_eq_norm_sq _ hrc, conj_sub_eq]
    rfl
  · rw [← hC.apply_eq_apply_iff, map_zero, hr, comp_adjoint_apply_eq_zero_iff, ← conj_sub_eq,
      ← map_zero 𝒞, hCF.apply_eq_apply_iff, map_zero]

/-- The refinement of the final complex-symmetric MINRES iterate $\tilde x_{\tilde g}$ of
$(\tilde A, \tilde b)$ is $\tilde A^\dagger\tilde b$. -/
private theorem mnRefine_minresCS_eq_pinv {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = A)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) :
    mnRefine ℂ (𝒞 (toEuclideanLin Sᵀ b - toEuclideanLin (Sᵀ * A * S)
        (minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b)
            (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b)))))
      (minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b)
          (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b))) =
      toEuclideanLin (Sᵀ * A * S).pinv (toEuclideanLin Sᵀ b) := by
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin m)
  have hA' := isComplexSymmetric_transpose_mul_mul hA S
  exact isMinNormLeastSquaresSolution_toEuclideanLin_iff.1
    ((isSaundersMinResidualIterate_csMinres hC hA' le_rfl).isMinNormLeastSquaresSolution_mnRefine
      hC hA' le_rfl)


/-! ### Theorem 3.9 and the refinement at every step -/

/-- **Theorem 3.9** of [liu2025obtaining] (MN refinement for preconditioned complex-symmetric
systems). Let $A \in \mathbb{C}^{d \times d}$ with $A^\top = A$, $S \in \mathbb{C}^{d \times m}$,
$b \in \mathbb{C}^d$, $M = SS^*$, $\tilde A = S^\top AS$, $\tilde b = S^\top b$, $\tilde g$ the
Saunders grade of $\tilde b$ for $\tilde A$, and let $x_{\tilde g}$, $\hat r_{\tilde g}$,
$\check r_{\tilde g}$ be the final quantities of Algorithm 3.1 (complex-symmetric column).
1. If $\hat r_{\tilde g} = 0$, then $\tilde x_{\tilde g} = \tilde A^\dagger\tilde b$ and
   $x_{\tilde g} = S\tilde x_{\tilde g} = S\tilde A^\dagger\tilde b$, where $\tilde x_{\tilde g}$ is
   the complex-symmetric MINRES iterate of $(\tilde A, \tilde b)$.
2. If $\hat r_{\tilde g} \ne 0$, then
   $\langle\bar{\hat r}_{\tilde g}, \bar{\check r}_{\tilde g}\rangle \ne 0$ and
   $$\hat x^+ = x_{\tilde g} - \frac{\langle\bar{\check r}_{\tilde g}, x_{\tilde g}\rangle}
   {\langle\bar{\hat r}_{\tilde g}, \bar{\check r}_{\tilde g}\rangle}\,\bar{\hat r}_{\tilde g}
   = S\tilde A^\dagger\tilde b.$$

**Typo.** The source says that $\hat r_{\tilde g}$ and $\check r_{\tilde g}$ are defined as in
(B.9) and (B.8a); the references are swapped: $\hat r$ is (B.8a) and $\check r$ is (B.9).

The refinement $\hat x^+$ is `LiuMilzarekRoosta.algorithm_3_1_cs.refine`, and $\hat r_0 = \bar w_1$
as in `LiuMilzarekRoosta.algorithm_3_1_cs`. The source omits the proof. Here $\hat x^+$ is $S$
applied to the refinement of $\tilde x_{\tilde g}$, with
$\langle\bar{\hat r}_{\tilde g}, \bar{\check r}_{\tilde g}\rangle = \|\tilde r_{\tilde g}\|^2$
(`LiuMilzarekRoosta.lemma_B_4`, `LiuMilzarekRoosta.remark_B_6`), and the proof uses
`Krylov.IsSaundersMinResidualIterate.isMinNormLeastSquaresSolution_mnRefine` for
$(\tilde A, \tilde b)$, as `Krylov.subpreconditionedCS_mnRefine`. -/
theorem theorem_3_9 {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = A)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) :
    (algorithm_3_1_cs.rHat A (S * Sᴴ) b
        (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b)) = 0 →
      minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b)
          (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b)) =
        toEuclideanLin (Sᵀ * A * S).pinv (toEuclideanLin Sᵀ b) ∧
      algorithm_3_1_cs A (S * Sᴴ) b
          (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b)) =
        toEuclideanLin S (toEuclideanLin (Sᵀ * A * S).pinv (toEuclideanLin Sᵀ b))) ∧
    (algorithm_3_1_cs.rHat A (S * Sᴴ) b
        (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b)) ≠ 0 →
      ⟪𝒞 (algorithm_3_1_cs.rHat A (S * Sᴴ) b
          (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b))),
        𝒞 (algorithm_3_1_cs.rCheck A (S * Sᴴ) b
            (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b)))⟫_ℂ ≠ 0 ∧
      algorithm_3_1_cs.refine A (S * Sᴴ) b
          (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b)) =
        toEuclideanLin S (toEuclideanLin (Sᵀ * A * S).pinv (toEuclideanLin Sᵀ b))) := by
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin m)
  obtain ⟨href, hden, hz⟩ := refine_eq hA S b le_rfl
  rw [mnRefine_minresCS_eq_pinv hA S b] at href
  refine ⟨fun h0 => ⟨?_, ?_⟩, fun h0 => ⟨?_, href⟩⟩
  · rw [← mnRefine_minresCS_eq_pinv hA S b, hz.1 h0, map_zero, mnRefine_zero_left]
  · rw [← href, algorithm_3_1_cs.refine, h0, map_zero, smul_zero, sub_zero]
  · rw [hden, Ne, Complex.ofReal_eq_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero,
      ← map_zero 𝒞, hC.apply_eq_apply_iff, ← hz]
    exact h0

/-- The refinement at every step after **Theorem 3.9** of [liu2025obtaining]. Let
$A \in \mathbb{C}^{d \times d}$ with $A^\top = A$, $S \in \mathbb{C}^{d \times m}$,
$b \in \mathbb{C}^d$, $M = SS^*$, $\tilde A = S^\top AS$, $\tilde b = S^\top b$, and
$t \le \tilde g$, the Saunders grade of $\tilde b$ for $\tilde A$. The refinement at step $t$ of
Algorithm 3.1 (complex-symmetric column),
$$\hat x^\natural_t = x_t - \frac{\langle\bar{\check r}_t, x_t\rangle}
{\langle\bar{\check r}_t, \bar{\hat r}_t\rangle}\,\bar{\hat r}_t,$$
is $S$ applied to the refinement of Proposition 2.9 of the complex-symmetric MINRES iterate
$\tilde x_t$ of $(\tilde A, \tilde b)$, with $\tilde r_t = \tilde b - \tilde A\tilde x_t$, that is,
$S$ applied to the orthogonal projection of $\tilde x_t$ onto
$\bar{\tilde A}\mathcal{S}_t(\tilde A, \tilde b)$.

**Generalization.** The source states this for $1 \le t \le \tilde g$ with $\hat r_t \ne 0$; with
$x/0 = 0$ it also holds when $\hat r_t = 0$, as both sides are then $x_t$.

The denominator $\langle\bar{\check r}_t, \bar{\hat r}_t\rangle$ is the conjugate of the one in
Theorem 3.9; both are $\|\tilde r_t\|^2$. The proof uses `LiuMilzarekRoosta.proposition_2_9` for
$(\tilde A, \tilde b)$. -/
theorem theorem_3_9_step {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = A)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) {t : ℕ}
    (ht : t ≤ saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b)) :
    algorithm_3_1_cs A (S * Sᴴ) b t -
        (⟪𝒞 (algorithm_3_1_cs.rCheck A (S * Sᴴ) b t), algorithm_3_1_cs A (S * Sᴴ) b t⟫_ℂ /
          ⟪𝒞 (algorithm_3_1_cs.rCheck A (S * Sᴴ) b t),
            𝒞 (algorithm_3_1_cs.rHat A (S * Sᴴ) b t)⟫_ℂ) •
          𝒞 (algorithm_3_1_cs.rHat A (S * Sᴴ) b t) =
        toEuclideanLin S (minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b) t -
          (⟪𝒞 (toEuclideanLin Sᵀ b - toEuclideanLin (Sᵀ * A * S)
              (minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b) t)),
            minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b) t⟫_ℂ /
            ((‖𝒞 (toEuclideanLin Sᵀ b - toEuclideanLin (Sᵀ * A * S)
              (minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b) t))‖ ^ 2 : ℝ) : ℂ)) •
            𝒞 (toEuclideanLin Sᵀ b - toEuclideanLin (Sᵀ * A * S)
              (minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b) t))) ∧
      algorithm_3_1_cs A (S * Sᴴ) b t -
        (⟪𝒞 (algorithm_3_1_cs.rCheck A (S * Sᴴ) b t), algorithm_3_1_cs A (S * Sᴴ) b t⟫_ℂ /
          ⟪𝒞 (algorithm_3_1_cs.rCheck A (S * Sᴴ) b t),
            𝒞 (algorithm_3_1_cs.rHat A (S * Sᴴ) b t)⟫_ℂ) •
          𝒞 (algorithm_3_1_cs.rHat A (S * Sᴴ) b t) =
        toEuclideanLin S (((saundersSubspace 𝒞 (toEuclideanLin (Sᵀ * A * S))
          (toEuclideanLin Sᵀ b) t).map (toEuclideanLin ((Sᵀ * A * S).map star))).starProjection
            (minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b) t)) := by
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin m)
  obtain ⟨href, hden, -⟩ := refine_eq hA S b ht
  have hsw : ⟪𝒞 (algorithm_3_1_cs.rCheck A (S * Sᴴ) b t),
      𝒞 (algorithm_3_1_cs.rHat A (S * Sᴴ) b t)⟫_ℂ =
      ⟪𝒞 (algorithm_3_1_cs.rHat A (S * Sᴴ) b t),
        𝒞 (algorithm_3_1_cs.rCheck A (S * Sᴴ) b t)⟫_ℂ := by
    rw [← inner_conj_symm, hden, Complex.conj_ofReal]
  rw [hsw, ← algorithm_3_1_cs.refine, href, mnRefine_eq]
  exact ⟨rfl, congrArg _ (proposition_2_9
    (isSaundersMinResidualIterate_csMinres hC (isComplexSymmetric_transpose_mul_mul hA S) ht))⟩


/-! ### Corollary 3.10 -/

/-- $\operatorname{Range}(\bar B) = \overline{\operatorname{Range}(B)}$. -/
private theorem range_map_star (B : Matrix (Fin d) (Fin m) ℂ) :
    range (toEuclideanLin (B.map star)) = (range (toEuclideanLin B)).map 𝒞 := by
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin m)
  ext x
  simp only [Submodule.mem_map, mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨𝒞 y, rfl⟩, EuclideanSpace.conj_toEuclideanLin_conj B y⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨𝒞 y, by rw [← EuclideanSpace.conj_toEuclideanLin_conj, hC.apply_apply]⟩

/-- The identity $S(S^\top AS)^\dagger S^\top b = A^\dagger b$ for $A^\top = A$ and
$\overline{\operatorname{Range}(S)} = \operatorname{Range}(A)$. -/
private theorem apply_pinv_apply_of_range_eq {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = A)
    {S : Matrix (Fin d) (Fin m) ℂ}
    (hS : (range (toEuclideanLin S)).map 𝒞 = range (toEuclideanLin A))
    (b : 𝔼 d) :
    toEuclideanLin S (toEuclideanLin (Sᵀ * A * S).pinv (toEuclideanLin Sᵀ b)) =
      toEuclideanLin A.pinv b := by
  have h := ((isMinNormLeastSquaresSolution_toEuclideanLin_iff (A := Sᵀ * A * S)
    (b := toEuclideanLin Sᵀ b)).2 rfl).1
  rw [toEuclideanLin_transpose_mul_mul, toEuclideanLin_transpose S] at h
  rw [toEuclideanLin_transpose S]
  exact isMinNormLeastSquaresSolution_toEuclideanLin_iff.1
    (isMinNormLeastSquaresSolution_apply_of_map_range_eq EuclideanSpace.isConjugation_conj
      EuclideanSpace.isConjugation_conj ((Matrix.isComplexSymmetric_toEuclideanLin_iff A).2 hA)
      hS h)

/-- **Corollary 3.10** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ with
$A^\top = A$, $S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$, $M = SS^*$ with
$\operatorname{Range}(\bar M) = \operatorname{Range}(A)$, and $\tilde g$ the Saunders grade of
$\tilde b = S^\top b$ for $\tilde A = S^\top AS$. Then $\hat r_{\tilde g} = 0$ and the final
iterate of Algorithm 3.1 (complex-symmetric column) is $x_{\tilde g} = A^\dagger b$. Moreover
$S(S^\top AS)^\dagger S^\top = A^\dagger$, the identity of the proof.

**Typo.** The proof cites Theorem 3.7, the Hermitian result; the complex-symmetric
Theorem 3.9 is meant.

**Reading.** The identity $S(S^\top AS)^\dagger S^\top = A^\dagger$ of the proof is also stated.

The matrix $\bar M$ is `(S * Sᴴ).map star`. The proof uses
$\operatorname{Range}(\bar M) = \overline{\operatorname{Range}(S)}$
(`LiuMilzarekRoosta.fact_3_0_1`),
`Krylov.subpreconditionedCS_isMinNormLeastSquaresSolution_of_range_eq` for
$\hat r_{\tilde g} = 0$, and `LiuMilzarekRoosta.theorem_3_9`. -/
theorem corollary_3_10 {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = A)
    {S : Matrix (Fin d) (Fin m) ℂ}
    (hM : range (toEuclideanLin ((S * Sᴴ).map star)) = range (toEuclideanLin A)) (b : 𝔼 d) :
    algorithm_3_1_cs.rHat A (S * Sᴴ) b
        (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b)) = 0 ∧
      algorithm_3_1_cs A (S * Sᴴ) b
          (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b))
          = toEuclideanLin A.pinv b ∧
      S * (Sᵀ * A * S).pinv * Sᵀ = A.pinv := by
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin d)
  have hCF := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin m)
  have hA' := (Matrix.isComplexSymmetric_toEuclideanLin_iff A).2 hA
  have hS : (range (toEuclideanLin S)).map 𝒞 = range (toEuclideanLin A) := by
    rw [← (fact_3_0_1 S).2.2.2.2, ← range_map_star, hM]
  have hz : algorithm_3_1_cs.rHat A (S * Sᴴ) b
      (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b)) = 0 := by
    have hM' := toEuclideanLin_mul_conjTranspose S
    dsimp only [algorithm_3_1_cs.rHat]
    rw [toEuclideanLin_transpose_mul_mul, toEuclideanLin_transpose S]
    rw [(subprecondSaundersResidual_eq hC hCF hA' hM' le_rfl).1,
      subprecondSaundersMinres_eq hC hCF hA' hM', LinearMap.congr_fun hM',
      (subpreconditionedCS_isMinNormLeastSquaresSolution_of_range_eq hC hCF hA' hS le_rfl
        (isSaundersMinResidualIterate_csMinres hCF (hA'.transposeWith_comp_comp hC hCF _)
          le_rfl)).1, map_zero]
  refine ⟨hz, ((theorem_3_9 hA S b).1 hz).2.trans (apply_pinv_apply_of_range_eq hA hS b), ?_⟩
  refine toEuclideanLin.injective (LinearMap.ext fun x => ?_)
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, apply_pinv_apply_of_range_eq hA hS x]


/-! ### Algorithm 3.2 -/

/-- **Algorithm 3.2** of [liu2025obtaining], complex-symmetric column (subpreconditioned MINRES).
Let $A \in \mathbb{C}^{d \times d}$, $S \in \mathbb{C}^{d \times m}$ and $b \in \mathbb{C}^d$. With
$\tilde A = S^\top AS$, $\tilde b = S^\top b$ and $\tilde x_t$ the iterate of Algorithm 2.1
(complex-symmetric column) on $(\tilde A, \tilde b)$, the output is $x_t = S\tilde x_t$.

**Generalization.** The source asks for $A^\top = A$ and $t \le m$; the definition needs
neither. -/
noncomputable abbrev algorithm_3_2_cs (A : Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) (t : ℕ) : 𝔼 d :=
  toEuclideanLin S (minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b) t)

/-- **Algorithm 3.2** of [liu2025obtaining], complex-symmetric column, the residual vector
$\hat r_t = \bar S\tilde r_t$, where $\tilde r_t$ is the residual recurrence of Algorithm 2.1
(complex-symmetric column) on $(\tilde A, \tilde b)$ (`LiuMilzarekRoosta.minresCSResidual`).

**Correction.** The complex-symmetric column keeps $\hat r_t = S\tilde r_t$ of the Hermitian
column. The vector $\hat r_t$ of Algorithm 3.1 (complex-symmetric column) is
$\bar S\tilde r_t$ (`LiuMilzarekRoosta.lemma_B_4`), which differs: for $S = (1, i)^\top$,
$A = 0$ and $b = e_1$ one has $\tilde r_0 = \tilde b = 1$, $S\tilde r_0 = (1, i)$ but
$\hat r_0 = \bar S\tilde r_0 = (1, -i)$, and likewise at $t = 1$, so the printed vector
(`LiuMilzarekRoosta.algorithm_3_2_cs.rHatPrinted`) breaks the stated equivalence of the two
algorithms (`LiuMilzarekRoosta.algorithm_3_1_cs_eq_algorithm_3_2_cs_counterexample`). Here
$\hat r_t = \bar S\tilde r_t$, so that the two algorithms agree
(`LiuMilzarekRoosta.algorithm_3_1_cs_eq_algorithm_3_2_cs`).

The matrix $\bar S$ is `S.map star`. -/
noncomputable abbrev algorithm_3_2_cs.rHat (A : Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) (t : ℕ) : 𝔼 d :=
  toEuclideanLin (S.map star) (minresCSResidual (Sᵀ * A * S) (toEuclideanLin Sᵀ b) t)

/-- The equivalence of Algorithms 3.1 and 3.2, complex-symmetric columns, stated at the end of §3.2
of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ with $A^\top = A$,
$S \in \mathbb{C}^{d \times m}$ and $b \in \mathbb{C}^d$. For every $t$, Algorithm 3.1
(complex-symmetric column) with $M = SS^*$ and Algorithm 3.2 (complex-symmetric column) with $S$
produce the same iterate $x_t$ and the same vector $\hat r_t$.

**Generalization.** The source states this for $1 \le t \le \min\{m, \tilde g\}$; it holds for
every $t$.

The proof is `LiuMilzarekRoosta.eq_B_7` and `Krylov.subprecondSaundersMinres.rHat_eq`. -/
theorem algorithm_3_1_cs_eq_algorithm_3_2_cs {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = A)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) (t : ℕ) :
    algorithm_3_1_cs A (S * Sᴴ) b t = algorithm_3_2_cs A S b t ∧
      algorithm_3_1_cs.rHat A (S * Sᴴ) b t = algorithm_3_2_cs.rHat A S b t := by
  refine ⟨(eq_B_7 hA S b t).2.2.2.1, ?_⟩
  dsimp only [algorithm_3_2_cs.rHat, minresCSResidual, algorithm_3_1_cs.rHat]
  rw [subprecondSaundersMinres.rHat_eq EuclideanSpace.isConjugation_conj
      EuclideanSpace.isConjugation_conj ((Matrix.isComplexSymmetric_toEuclideanLin_iff A).2 hA)
      (toEuclideanLin_mul_conjTranspose S),
    EuclideanSpace.conj_toEuclideanLin_conj, toEuclideanLin_transpose_mul_mul,
    toEuclideanLin_transpose S]


/-! ### Algorithm 3.2 with the printed residual vector -/

/-- **Algorithm 3.2** of [liu2025obtaining], complex-symmetric column, the residual vector as
printed: $\hat r_t = S\tilde r_t$, kept from the Hermitian column, where $\tilde r_t$ is the
residual recurrence of Algorithm 2.1 (complex-symmetric column) on $\tilde A = S^\top AS$,
$\tilde b = S^\top b$. Let $A \in \mathbb{C}^{d \times d}$, $S \in \mathbb{C}^{d \times m}$ and
$b \in \mathbb{C}^d$.

The library's vector `LiuMilzarekRoosta.algorithm_3_2_cs.rHat` is $\bar S\tilde r_t$ instead.
With the printed vector the equivalence of Algorithms 3.1 and 3.2 fails: see
`LiuMilzarekRoosta.algorithm_3_1_cs_eq_algorithm_3_2_cs_counterexample`. -/
noncomputable def algorithm_3_2_cs.rHatPrinted (A : Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) (t : ℕ) : 𝔼 d :=
  toEuclideanLin S (minresCSResidual (Sᵀ * A * S) (toEuclideanLin Sᵀ b) t)

/-- The equivalence of Algorithms 3.1 and 3.2, complex-symmetric columns, stated at the end of §3.2
of [liu2025obtaining], with Algorithm 3.2 as printed. For every $A \in \mathbb{C}^{d \times d}$
with $A^\top = A$, every $S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$ and
$1 \le t \le \min\{m, \tilde g\}$, where $\tilde g$ is the Saunders grade of $\tilde b = S^\top b$
for $\tilde A = S^\top AS$, Algorithm 3.1 (complex-symmetric column) with $M = SS^*$ and
Algorithm 3.2 (complex-symmetric column) with $S$ produce the same iterate $x_t$ and the same
vector $\hat r_t$, the latter computed as printed in Algorithm 3.2, $\hat r_t = S\tilde r_t$
(`LiuMilzarekRoosta.algorithm_3_2_cs.rHatPrinted`).

This is false: see `LiuMilzarekRoosta.algorithm_3_1_cs_eq_algorithm_3_2_cs_counterexample`. The
vector $\hat r_t$ of Algorithm 3.1 is $\bar S\tilde r_t$ (`LiuMilzarekRoosta.lemma_B_4`, and the
proof of Corollary 3.10 in the source), and with $\hat r_t = \bar S\tilde r_t$ in Algorithm 3.2
the equivalence holds for every $t$ (`LiuMilzarekRoosta.algorithm_3_1_cs_eq_algorithm_3_2_cs`). -/
def algorithm_3_1_cs_eq_algorithm_3_2_cs_printed : Prop :=
  ∀ (d m : ℕ) (A : Matrix (Fin d) (Fin d) ℂ), Aᵀ = A → ∀ (S : Matrix (Fin d) (Fin m) ℂ)
    (b : 𝔼 d) (t : ℕ), 1 ≤ t →
    t ≤ min m (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b)) →
    algorithm_3_1_cs A (S * Sᴴ) b t = algorithm_3_2_cs A S b t ∧
      algorithm_3_1_cs.rHat A (S * Sᴴ) b t = algorithm_3_2_cs.rHatPrinted A S b t

/-- A counterexample to `LiuMilzarekRoosta.algorithm_3_1_cs_eq_algorithm_3_2_cs_printed`: with the
printed $\hat r_t = S\tilde r_t$, Algorithm 3.2 (complex-symmetric column) of [liu2025obtaining]
does not reproduce the vector $\hat r_t$ of Algorithm 3.1. Take $d = 2$, $m = 1$, $A = 0$,
$S = (1, i)^\top$, $b = e_1$ and $t = 1$. Then $\tilde A = 0$ and $\tilde b = 1 \ne 0$, so
$\tilde g = 1$ and $\tilde r_1 = \tilde b - \tilde A\tilde x_1 = 1$. Algorithm 3.1 gives
$\hat r_1 = \bar S\tilde r_1 = (1, -i)$, while the printed Algorithm 3.2 gives
$S\tilde r_1 = (1, i)$. -/
theorem algorithm_3_1_cs_eq_algorithm_3_2_cs_counterexample :
    ¬ algorithm_3_1_cs_eq_algorithm_3_2_cs_printed := by
  intro h
  set S : Matrix (Fin 2) (Fin 1) ℂ := !![1; Complex.I] with hSdef
  set e₁ : 𝔼 2 := EuclideanSpace.single 0 1
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin 1)
  have hT : Sᵀ * (0 : Matrix (Fin 2) (Fin 2) ℂ) * S = 0 := by simp
  have hb : toEuclideanLin Sᵀ e₁ ≠ 0 := fun h0 => by
    have := congrArg (· 0) h0
    simp [hSdef, e₁, toEuclideanLin_apply] at this
  have hg := saundersGrade_pos_of_ne_zero 𝒞
    (toEuclideanLin (Sᵀ * (0 : Matrix (Fin 2) (Fin 2) ℂ) * S)) _ hb
  have hA0 : (0 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = 0 := by simp
  have key := (h 2 1 0 hA0 S e₁ 1 le_rfl (le_min le_rfl hg)).2
  rw [(algorithm_3_1_cs_eq_algorithm_3_2_cs hA0 S e₁ 1).2] at key
  have hr : minresCSResidual (Sᵀ * (0 : Matrix (Fin 2) (Fin 2) ℂ) * S) (toEuclideanLin Sᵀ e₁) 1 =
      toEuclideanLin Sᵀ e₁ := by
    dsimp only [minresCSResidual]
    rw [← sub_apply_csMinres_eq hC
      ((Matrix.isComplexSymmetric_toEuclideanLin_iff _).2 (by rw [hT]; simp)) hg, hT]
    simp
  dsimp only [algorithm_3_2_cs.rHat, algorithm_3_2_cs.rHatPrinted] at key
  rw [hr] at key
  have hl : toEuclideanLin (S.map star) (toEuclideanLin Sᵀ e₁) 1 = -Complex.I := by
    simp [hSdef, e₁, toEuclideanLin_apply, Matrix.mulVec, dotProduct]
  have hr' : toEuclideanLin S (toEuclideanLin Sᵀ e₁) 1 = Complex.I := by
    simp [hSdef, e₁, toEuclideanLin_apply]
  have h1 := congrArg (· 1) key
  simp only [hl, hr'] at h1
  have := congrArg Complex.im h1
  norm_num at this

end

end LiuMilzarekRoosta
