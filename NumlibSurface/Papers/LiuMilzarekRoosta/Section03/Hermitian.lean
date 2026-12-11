/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Subpreconditioned
import NumlibSurface.Papers.LiuMilzarekRoosta.Section02
import NumlibSurface.Papers.LiuMilzarekRoosta.Section03

/-!
# Liu, Milzarek and Roosta, §3.1: Preconditioned Hermitian systems

This module formalizes §3.1 of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ be
Hermitian, $b \in \mathbb{C}^d$, and let the preconditioner be $M = SS^* \succeq 0$ with
$S \in \mathbb{C}^{d \times m}$, possibly singular. Preconditioned MINRES minimizes the seminorm
$\|b - Ax\|_M$ over $M\mathcal{K}_t(AM, b) = \mathcal{K}_t(MA, Mb)$ (3.4)–(3.6). This is MINRES on
the subpreconditioned system $\tilde A = S^*AS$, $\tilde b = S^*b$ (3.7)–(3.9): its iterates are
$x_t = S\tilde x_t$. Algorithm 3.1 runs the recurrences in terms of $M$ alone (Lemmas 3.1–3.5,
Remark 3.6), and the MN refinement (3.19) of its final iterate is $S\tilde A^\dagger\tilde b$
(Theorem 3.7), equal to $A^\dagger b$ when $\operatorname{Range}(M) = \operatorname{Range}(A)$
(Corollary 3.8). Algorithm 3.2 computes the same iterates from $(\tilde A, \tilde b)$.

The proofs specialize `Numlib.NumericalLinearAlgebra.Krylov.MINRES.Subpreconditioned` to the
operators `Matrix.toEuclideanLin A`, `Matrix.toEuclideanLin S` and `Matrix.toEuclideanLin (S * Sᴴ)`,
with $S^*$ as `LinearMap.adjoint` (`Matrix.toEuclideanLin_conjTranspose_eq_adjoint`).

## Main definitions

* (3.5), `LiuMilzarekRoosta.eq_3_5`: $x$ minimizes $\|b - Ax\|_M$ over $M\mathcal{K}_t(AM, b)$.
* Algorithm 3.1, `LiuMilzarekRoosta.algorithm_3_1`: the iterates $x_t$ of preconditioned MINRES,
  with the vectors `LiuMilzarekRoosta.algorithm_3_1.z`, `…w`, `…d`, `…rHat`, `…rCheck`,
  `…dCheck`, `…xCheck`, the scalars `…alpha`, `…beta`, `…coeffs`, and the refinement
  `LiuMilzarekRoosta.algorithm_3_1.refine` (3.19)/(3.20).
* Lemma 3.5 as printed, `LiuMilzarekRoosta.lemma_3_5_printed`; it is false.
* Algorithm 3.2, `LiuMilzarekRoosta.algorithm_3_2` and `LiuMilzarekRoosta.algorithm_3_2.rHat`.

## Main results

* (3.4) and (3.6), `LiuMilzarekRoosta.eq_3_4`, `LiuMilzarekRoosta.eq_3_6`: $M\breve x$ solves
  (3.5), and $M\mathcal{K}_t(AM, b) = \mathcal{K}_t(MA, Mb)$.
* (3.7)–(3.9), `LiuMilzarekRoosta.eq_3_7`: (3.5) for $M = SS^*$ is MINRES on
  $(\tilde A, \tilde b)$ followed by $x = S\tilde x$.
* Lemma 3.1, `LiuMilzarekRoosta.lemma_3_1`:
  $\mathcal{K}_t(\tilde A, \tilde b) = S^\dagger\mathcal{K}_t(MA, Mb) = S^*\mathcal{K}_t(AM, b)$.
* Lemmas 3.2 and 3.3, `LiuMilzarekRoosta.lemma_3_2`, `LiuMilzarekRoosta.lemma_3_3`: the spans of
  $w_t$ and $z_t$, (3.11), and the coefficients of (3.12).
* (3.13)–(3.15), `LiuMilzarekRoosta.eq_3_14`: $d_t = S\tilde d_t$, $x_t = S\tilde x_t$, and
  $\breve d_t$, $\breve x_t$.
* Lemma 3.4, `LiuMilzarekRoosta.lemma_3_4`: (3.16)–(3.17).
* Lemma 3.5, `LiuMilzarekRoosta.lemma_3_5`, corrected, and
  `LiuMilzarekRoosta.lemma_3_5_counterexample`.
* Remark 3.6, `LiuMilzarekRoosta.remark_3_6`: (3.18) and the subspaces of the vectors.
* The sanity check, `LiuMilzarekRoosta.sanity_check_pinv`: for $M = A^\dagger$, $x_1 = A^\dagger b$.
* Theorem 3.7, `LiuMilzarekRoosta.theorem_3_7`: the MN refinement (3.19) is
  $S\tilde A^\dagger\tilde b$.
* (3.20), `LiuMilzarekRoosta.eq_3_20`: the refinement at step $t$ is $S$ times a projection.
* Corollary 3.8, `LiuMilzarekRoosta.corollary_3_8`: $x_{\tilde g} = A^\dagger b$ when
  $\operatorname{Range}(M) = \operatorname{Range}(A)$.
* `LiuMilzarekRoosta.algorithm_3_1_eq_algorithm_3_2`: Algorithms 3.1 and 3.2 agree.

## Conventions

* The preconditioner is written $M = SS^*$ in all results about Algorithm 3.1; the definitions
  take any $M$. The grade $\tilde g$ of $\tilde b = S^* b$ for $\tilde A = S^*AS$ is `Krylov.grade`
  of the operators `Matrix.toEuclideanLin`.
* The MINRES quantities of $(\tilde A, \tilde b)$ are `LiuMilzarekRoosta.minres`, `MINRES.d`,
  `MINRES.v`, `MINRES.alpha`, `MINRES.beta`, in the paper's indexing.
* $PP^* = SS^\dagger$, the orthogonal projection onto $\operatorname{Range}(S)$, is
  `Matrix.toEuclideanLin (S * S.pinv)` (`LiuMilzarekRoosta.fact_3_0_1`).
* A recurrence for $t \ge 1$ is stated at $t + 1$.

## Implementation notes

* Algorithm 3.1 is formalized by its recurrences (`Krylov.subprecondLanczos`,
  `Krylov.subprecondMinres`), which are total functions of $t$, with $x/0 = 0$; the loop stops at
  $\tilde g$ (`LiuMilzarekRoosta.lemma_3_3`).

## Deviations from the source

* **Algorithm 3.1** (reading). The loop is replaced by its recurrences, which stop at $\tilde g$.
  When $\beta_{t+1} = 0$ the source sets $\hat r_t = 0$, which here follows from $s_t = 0$; the
  update of $\check r_t$ divides by $\beta_{t+1} = 0$, and $x/0 = 0$ gives the value consistent
  with Remark 3.6 since then $\tilde r_{\tilde g} = 0$. The source sets $\beta_0 = \beta_1$; here
  $\beta_0 = 0$, which changes nothing since $z_0 = 0$.
* **Lemma 3.5** (correction). The span of $\hat r_0, \dots, \hat r_{t-1}$ is only contained in
  $\mathcal{K}_t(MA, Mb)$; equality holds when $c_1, \dots, c_{t-1} \ne 0$, and fails when MINRES
  stagnates (`LiuMilzarekRoosta.lemma_3_5_counterexample`).
* **(3.18)** (typo). $\check r_t p$ is $\check r_{t-1}$.
* **Theorem 3.7** (typo). The references (3.18) and (3.17a) for $\hat r$ and $\check r$ are
  swapped.
* **Corollary 3.8** (reading). $\hat r_{\tilde g} = 0$ is part of the conclusion; the identity
  $S(S^*AS)^\dagger S^* = A^\dagger$ of the proof is also stated.
* **The sanity check $M = A^\dagger$** (reading). $M = A^\dagger$ must be $SS^*$, that is
  $A \succeq 0$, and $A^\dagger b \ne 0$.
* **Remark 3.6** (reading). That the vectors depend on $M$ only is true by construction.
* **Remark 3.6** (typo). It initializes $\check r_{-1} \triangleq 0$, whereas Algorithm 3.1 sets
  $\check r_0 = b$; its first list of memberships prints $d_t$ for $\breve d_t$.
* **(3.4), (3.7), Lemmas 3.1–3.4, (3.13)–(3.15), (3.20), Algorithm 3.2 and its equivalence with
  Algorithm 3.1** (generalization). The recurrences, the memberships and the identities with the
  MINRES quantities of $(\tilde A, \tilde b)$ hold for every $t$ (and (3.4) for every $M$, (3.7)
  and Lemma 3.1 for every $A$), not only for $1 \le t \le \tilde g$; (3.20) also holds when
  $\hat r_t = 0$. The span identities of Lemma 3.2, (3.16), (3.17b), the identity
  $PP^*\check r_t = PP^* r_t$ of Remark 3.6 and the minimality (3.5) in (3.14) keep
  $t \le \tilde g$.
-/

open Matrix LinearMap Krylov
open scoped InnerProductSpace

namespace LiuMilzarekRoosta

local notation "𝔼" d => EuclideanSpace ℂ (Fin d)

section

variable {d m : ℕ}

/-! ### Matrices as operators -/

/-- The operator of $\tilde A = S^* A S$ is $S^* \circ A \circ S$. -/
theorem toEuclideanLin_conjTranspose_mul_mul (A : Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin m) ℂ) :
    toEuclideanLin (Sᴴ * A * S) =
      adjoint (toEuclideanLin S) ∘ₗ toEuclideanLin A ∘ₗ toEuclideanLin S := by
  rw [toEuclideanLin_mul, toEuclideanLin_mul, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.comp_assoc]

/-- The operator of $M = S S^*$ is $S \circ S^*$. -/
theorem toEuclideanLin_mul_conjTranspose (S : Matrix (Fin d) (Fin m) ℂ) :
    toEuclideanLin (S * Sᴴ) = toEuclideanLin S ∘ₗ adjoint (toEuclideanLin S) := by
  rw [toEuclideanLin_mul, toEuclideanLin_conjTranspose_eq_adjoint]

/-- With $M = SS^*$: $\langle u, Mu\rangle = \|S^* u\|^2$. -/
theorem inner_mul_conjTranspose (S : Matrix (Fin d) (Fin m) ℂ) (u : 𝔼 d) :
    ⟪u, toEuclideanLin (S * Sᴴ) u⟫_ℂ = ((‖toEuclideanLin Sᴴ u‖ ^ 2 : ℝ) : ℂ) := by
  rw [toEuclideanLin_mul_conjTranspose, inner_self_comp_adjoint_apply,
    toEuclideanLin_conjTranspose_eq_adjoint]
  rfl

/-- With $M = SS^*$: $\operatorname{Re}\langle u, Mu\rangle = \|S^* u\|^2$, the square of the
$M$-seminorm. -/
theorem re_inner_mul_conjTranspose (S : Matrix (Fin d) (Fin m) ℂ) (u : 𝔼 d) :
    (⟪u, toEuclideanLin (S * Sᴴ) u⟫_ℂ).re = ‖toEuclideanLin Sᴴ u‖ ^ 2 := by
  rw [toEuclideanLin_mul_conjTranspose, inner_self_comp_adjoint_apply,
    toEuclideanLin_conjTranspose_eq_adjoint]
  exact RCLike.ofReal_re (K := ℂ) _

/-! ### The preconditioned problems (3.4)–(3.9) -/

/-- **Problem (3.5)** of [liu2025obtaining]. Let $A, M \in \mathbb{C}^{d \times d}$,
$b \in \mathbb{C}^d$ and $t \in \mathbb{N}$. A vector $x \in \mathbb{C}^d$ **solves (3.5) at step
$t$** if
$$x \in M\mathcal{K}_t(AM, b) \quad\text{and}\quad \|b - Ax\|_M^2 \le \|b - Ay\|_M^2 \quad
\text{for all } y \in M\mathcal{K}_t(AM, b),$$
where $\|u\|_M^2 = \operatorname{Re}\langle u, Mu \rangle$.

For $M \succeq 0$, $\|\cdot\|_M$ is the seminorm of the source; the definition makes sense for every
$M$. By (3.6) (`LiuMilzarekRoosta.eq_3_6`) the search space is $\mathcal{K}_t(MA, Mb)$. -/
def eq_3_5 (A M : Matrix (Fin d) (Fin d) ℂ) (b : 𝔼 d) (t : ℕ) (x : 𝔼 d) : Prop :=
  x ∈ (subspace (toEuclideanLin (A * M)) b t).map (toEuclideanLin M) ∧
    ∀ y ∈ (subspace (toEuclideanLin (A * M)) b t).map (toEuclideanLin M),
      (⟪b - toEuclideanLin A x, toEuclideanLin M (b - toEuclideanLin A x)⟫_ℂ).re ≤
        (⟪b - toEuclideanLin A y, toEuclideanLin M (b - toEuclideanLin A y)⟫_ℂ).re

/-- **The display before (3.6)** of [liu2025obtaining]. For all $A, M \in \mathbb{C}^{d \times d}$,
$b \in \mathbb{C}^d$ and $t$,
$$M\mathcal{K}_t(AM, b) = \mathcal{K}_t(MA, Mb),$$
so (3.5) is the problem (3.6) of minimizing $\|b - Ax\|_M$ over $\mathcal{K}_t(MA, Mb)$.

The proof is `Krylov.map_subspace_of_semiconj`: $M(AM) = (MA)M$. -/
theorem eq_3_6 (A M : Matrix (Fin d) (Fin d) ℂ) (b : 𝔼 d) (t : ℕ) :
    (subspace (toEuclideanLin (A * M)) b t).map (toEuclideanLin M) =
      subspace (toEuclideanLin (M * A)) (toEuclideanLin M b) t := by
  refine map_subspace_of_semiconj (fun x => ?_) b t
  simp only [toEuclideanLin_mul, LinearMap.comp_apply]

/-- **Problem (3.4)** of [liu2025obtaining] solves (3.5). Let $A, M \in \mathbb{C}^{d \times d}$,
$b \in \mathbb{C}^d$, and let $\breve x \in \mathcal{K}_t(AM, b)$ minimize
$\|b - AM\breve y\|_M^2$ over $\breve y \in \mathcal{K}_t(AM, b)$ (3.4a). Then $x = M\breve x$
(3.4b) solves (3.5) at step $t$.

**Generalization.** The source takes $M \succeq 0$; the implication holds for every $M$, with
$\|u\|_M^2 = \operatorname{Re}\langle u, Mu \rangle$. -/
theorem eq_3_4 {A M : Matrix (Fin d) (Fin d) ℂ} {b : 𝔼 d} {t : ℕ} {xc : 𝔼 d}
    (hmem : xc ∈ subspace (toEuclideanLin (A * M)) b t)
    (hmin : ∀ y ∈ subspace (toEuclideanLin (A * M)) b t,
      (⟪b - toEuclideanLin (A * M) xc, toEuclideanLin M (b - toEuclideanLin (A * M) xc)⟫_ℂ).re ≤
        (⟪b - toEuclideanLin (A * M) y, toEuclideanLin M (b - toEuclideanLin (A * M) y)⟫_ℂ).re) :
    eq_3_5 A M b t (toEuclideanLin M xc) := by
  refine ⟨Submodule.mem_map_of_mem hmem, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  simpa only [toEuclideanLin_mul_apply] using hmin y hy

/-- (3.5) for $M = SS^*$ is the minimal-residual condition for $S^*(b - Ax)$ over
$\mathcal{K}_t(MA, Mb)$. -/
private theorem eq_3_5_iff_isMinResidual (A : Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) (t : ℕ) (x : 𝔼 d) :
    eq_3_5 A (S * Sᴴ) b t x ↔
      IsMinResidual (adjoint (toEuclideanLin S) ∘ₗ toEuclideanLin A)
        (adjoint (toEuclideanLin S) b) 0
        (subspace (toEuclideanLin (S * Sᴴ) ∘ₗ toEuclideanLin A) (toEuclideanLin (S * Sᴴ) b) t)
        x := by
  have key : ∀ y, (⟪b - toEuclideanLin A y,
      toEuclideanLin (S * Sᴴ) (b - toEuclideanLin A y)⟫_ℂ).re =
        ‖adjoint (toEuclideanLin S) b -
          (adjoint (toEuclideanLin S) ∘ₗ toEuclideanLin A) y‖ ^ 2 := by
    intro y
    rw [re_inner_mul_conjTranspose, toEuclideanLin_conjTranspose_eq_adjoint, map_sub,
      LinearMap.comp_apply]
  unfold eq_3_5
  simp only [key]
  rw [eq_3_6, toEuclideanLin_mul (S * Sᴴ) A]
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨by rwa [sub_zero], fun y hy => ?_⟩
    rw [sub_zero] at hy
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hmin y hy)
  · rintro ⟨hx, hmin⟩
    refine ⟨by rwa [sub_zero] at hx, fun y hy => ?_⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hmin y (by rwa [sub_zero])) 2

/-- **(3.6) ⟺ (3.7), (3.8) and (3.9)** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$,
$S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$, $M = SS^*$, and
$$\tilde A = S^* A S, \qquad \tilde b = S^* b \tag{3.8}.$$
Then

* if $A$ is Hermitian, so is $\tilde A$;
* for every $\tilde x \in \mathbb{C}^m$, $\tilde b - \tilde A\tilde x = S^*(b - AS\tilde x)$, that
  is $\tilde r = S^* r$ for $x = S\tilde x$ (3.9);
* for every $t$, $x \in \mathbb{C}^d$ solves (3.5), equivalently (3.6), at step $t$ if and only if
  $x = S\tilde x$ (3.7b) for some $\tilde x$ that minimizes $\|\tilde b - \tilde A\tilde y\|$ over
  $\tilde y \in \mathcal{K}_t(\tilde A, \tilde b)$ (3.7a).

**Generalization.** The source assumes $A$ Hermitian throughout; only the first item uses it.

The minimization (3.7a) is `Krylov.IsMinResidualIterate` from $0$. The proof specializes
`Krylov.isMinResidual_subpreconditioned_iff`, with $\|u\|_M = \|S^* u\|$. -/
theorem eq_3_7 (A : Matrix (Fin d) (Fin d) ℂ) (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) :
    (A.IsHermitian → (Sᴴ * A * S).IsHermitian) ∧
    (∀ y : 𝔼 m, toEuclideanLin Sᴴ (b - toEuclideanLin A (toEuclideanLin S y)) =
      toEuclideanLin Sᴴ b - toEuclideanLin (Sᴴ * A * S) y) ∧
    ∀ (t : ℕ) (x : 𝔼 d), eq_3_5 A (S * Sᴴ) b t x ↔
      ∃ y, IsMinResidualIterate (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) 0 t y ∧
        toEuclideanLin S y = x := by
  refine ⟨fun hA => ?_, fun y => ?_, fun t x => ?_⟩
  · exact isHermitian_conjTranspose_mul_mul S hA
  · rw [toEuclideanLin_conjTranspose_mul_mul, toEuclideanLin_conjTranspose_eq_adjoint]
    exact adjoint_sub_apply_eq _ _ _ y
  · rw [eq_3_5_iff_isMinResidual, toEuclideanLin_conjTranspose_mul_mul,
      toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_mul_conjTranspose,
      LinearMap.comp_assoc]
    exact isMinResidual_subpreconditioned_iff _ _ _ t x

/-! ### Lemma 3.1 -/

/-- **Lemma 3.1** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$,
$S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$, $M = SS^*$, $\tilde A = S^* A S$ and
$\tilde b = S^* b$. Then for every $t$
$$\mathcal{K}_t(\tilde A, \tilde b) = S^\dagger\mathcal{K}_t(MA, Mb) = S^*\mathcal{K}_t(AM, b).$$

**Generalization.** The source states the first identity for $1 \le t \le \tilde g$ and Hermitian
$A$; it holds for every $t$ and every $A$.

The second identity is `Krylov.subspace_subpreconditioned_eq`; the first follows with
$S^\dagger M = S^\dagger S S^* = S^*$ (`Matrix.pinv_mul_self_mul_conjTranspose`) and (3.6). -/
theorem lemma_3_1 (A : Matrix (Fin d) (Fin d) ℂ) (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d)
    (t : ℕ) :
    subspace (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) t =
        (subspace (toEuclideanLin (S * Sᴴ * A)) (toEuclideanLin (S * Sᴴ) b) t).map
          (toEuclideanLin S.pinv) ∧
      subspace (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) t =
        (subspace (toEuclideanLin (A * (S * Sᴴ))) b t).map (toEuclideanLin Sᴴ) := by
  have h2 : subspace (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) t =
      (subspace (toEuclideanLin (A * (S * Sᴴ))) b t).map (toEuclideanLin Sᴴ) := by
    rw [toEuclideanLin_conjTranspose_mul_mul, toEuclideanLin_mul A,
      toEuclideanLin_mul_conjTranspose, toEuclideanLin_conjTranspose_eq_adjoint]
    exact subspace_subpreconditioned_eq _ _ _ t
  refine ⟨?_, h2⟩
  rw [← eq_3_6, ← Submodule.map_comp, ← toEuclideanLin_mul, ← Matrix.mul_assoc,
    pinv_mul_self_mul_conjTranspose, h2]

/-! ### Algorithm 3.1 -/

/-- **Algorithm 3.1** of [liu2025obtaining], Hermitian column: the iterates $x_t$ of preconditioned
MINRES. Let $A, M \in \mathbb{C}^{d \times d}$ and $b \in \mathbb{C}^d$. The algorithm runs the
preconditioned Lanczos recurrence (3.12),
$$z_0 = 0, \quad z_1 = b, \quad z_{t+1} = \frac{1}{\beta_t} A w_t - \frac{\alpha_t}{\beta_t} z_t
  - \frac{\beta_t}{\beta_{t-1}} z_{t-1},$$
with $w_t = Mz_t$, $\beta_t = \sqrt{\operatorname{Re}\langle z_t, w_t \rangle}$ and
$\alpha_t = \operatorname{Re}\langle w_t, Aw_t \rangle / \beta_t^2$; the reflectors $c_t, s_t$
and the scalars $\gamma^{(2)}_t, \delta^{(2)}_t, \epsilon_t, \tau_t, \phi_t$ of MINRES for these
coefficients; the directions (3.14)
$d_t = (w_t/\beta_t - \delta^{(2)}_t d_{t-1} - \epsilon_t d_{t-2})/\gamma^{(2)}_t$; and the iterates
$x_0 = 0$, $x_t = x_{t-1} + \tau_t d_t$. The other vectors of the algorithm are
`LiuMilzarekRoosta.algorithm_3_1.z`, `LiuMilzarekRoosta.algorithm_3_1.w`,
`LiuMilzarekRoosta.algorithm_3_1.d`, `LiuMilzarekRoosta.algorithm_3_1.rHat` (3.17a) and
`LiuMilzarekRoosta.algorithm_3_1.rCheck` (3.18); the MN refinement (3.19) of its output is
`LiuMilzarekRoosta.algorithm_3_1.refine`.

**Reading.** The source stops at the first $t$ with $\beta_{t+1} = 0$ (or $\gamma^{(2)}_t = 0$); for
$M = SS^*$ this is $t = \tilde g$ (`LiuMilzarekRoosta.lemma_3_3`), and the final iterate is
$x_{\tilde g}$. Here the iterates are defined for every $t$, with $x / 0 = 0$, and the vectors
vanish after breakdown. When $\beta_{t+1} = 0$ the source sets $\hat r_t = 0$ explicitly; here
this follows from the update (3.17a), since then $s_t = 0$ and $w_{t+1} = 0$. The update (3.18) of
$\check r_t$ divides $z_{t+1}$ by $\beta_{t+1} = 0$ in the source; here $x/0 = 0$ gives
$\check r_t = s_t^2\check r_{t-1}$, which is consistent with Remark 3.6 because then
$\tilde r_{\tilde g} = 0$. The source sets $\beta_0 = \beta_1$; here $\beta_0 = 0$, which changes
nothing since $z_0 = 0$.

The iterate is `Krylov.subprecondMinres` for the operators of $A$ and $M$. -/
noncomputable abbrev algorithm_3_1 (A M : Matrix (Fin d) (Fin d) ℂ) (b : 𝔼 d) (t : ℕ) : 𝔼 d :=
  subprecondMinres (toEuclideanLin A) (toEuclideanLin M) b t

end

namespace algorithm_3_1

variable {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℂ) (b : 𝔼 n) (t : ℕ)

/-- The vectors $z_t$ of (3.12) in Algorithm 3.1 of [liu2025obtaining]. -/
noncomputable abbrev z : 𝔼 n := subprecondLanczos (toEuclideanLin A) (toEuclideanLin M) b t

/-- The vectors $w_t = Mz_t$ of Algorithm 3.1 of [liu2025obtaining]. -/
noncomputable abbrev w : 𝔼 n := subprecondLanczos.w (toEuclideanLin A) (toEuclideanLin M) b t

/-- The coefficients $\alpha_t = \operatorname{Re}\langle w_t, Aw_t\rangle/\beta_t^2$ of (3.12). -/
noncomputable abbrev alpha : ℝ := subprecondLanczos.alpha (toEuclideanLin A) (toEuclideanLin M) b t

/-- The coefficients $\beta_t = \sqrt{\operatorname{Re}\langle z_t, w_t\rangle}$ of (3.12). -/
noncomputable abbrev beta : ℝ := subprecondLanczos.beta (toEuclideanLin A) (toEuclideanLin M) b t

/-- The scalars $c_t, s_t, \gamma^{(2)}_t, \tau_t, \phi_t, \dots$ of Algorithm 3.1 at step $t$. -/
noncomputable abbrev coeffs : MINRES.QRCoeffs ℂ :=
  subprecondLanczos.coeffs (toEuclideanLin A) (toEuclideanLin M) b t

/-- The directions $d_t$ of (3.14). -/
noncomputable abbrev d : 𝔼 n := subprecondMinres.d (toEuclideanLin A) (toEuclideanLin M) b t

/-- The vectors $\hat r_t$ of (3.17a): $\hat r_0 = w_1$ and
$\hat r_t = s_t^2 \hat r_{t-1} - \phi_t c_t w_{t+1}/\beta_{t+1}$. -/
noncomputable abbrev rHat : 𝔼 n := subprecondMinres.rHat (toEuclideanLin A) (toEuclideanLin M) b t

/-- The vectors $\check r_t$ of (3.18): $\check r_0 = b$ and
$\check r_t = s_t^2 \check r_{t-1} - \phi_t c_t z_{t+1}/\beta_{t+1}$. -/
noncomputable abbrev rCheck : 𝔼 n :=
  subprecondMinres.rCheck (toEuclideanLin A) (toEuclideanLin M) b t

/-- The directions $\breve d_t$ of (3.15). -/
noncomputable abbrev dCheck : 𝔼 n :=
  subprecondMinres.dCheck (toEuclideanLin A) (toEuclideanLin M) b t

/-- The vectors $\breve x_t$ of (3.15). -/
noncomputable abbrev xCheck : 𝔼 n :=
  subprecondMinres.xCheck (toEuclideanLin A) (toEuclideanLin M) b t

/-- The MN refinement (3.19) and (3.20) of the iterate of Algorithm 3.1 at step $t$:
$$\hat x^\natural_t = x_t - \frac{\langle \check r_t, x_t \rangle}{\langle \hat r_t, \check r_t
\rangle} \hat r_t,$$
with $x/0 = 0$. -/
noncomputable abbrev refine : 𝔼 n :=
  algorithm_3_1 A M b t -
    (⟪rCheck A M b t, algorithm_3_1 A M b t⟫_ℂ / ⟪rHat A M b t, rCheck A M b t⟫_ℂ) • rHat A M b t

/-- The cosines of Algorithm 3.1 are real. -/
theorem conj_coeffs_c : starRingEnd ℂ (coeffs A M b t).c = (coeffs A M b t).c := by
  simp only [coeffs, subprecondLanczos.coeffs, MINRES.qr_ofReal, MINRES.QRCoeffs.ofReal]
  exact Complex.conj_ofReal _

end algorithm_3_1

section

variable {d m : ℕ}

/-- A Hermitian matrix acts as a symmetric operator. -/
private theorem isSymmetric_of_isHermitian {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (toEuclideanLin A).IsSymmetric :=
  isSymmetric_toEuclideanLin_iff.2 hA

/-! ### Lemmas 3.2 and 3.3 -/

/-- **Lemma 3.2 and (3.11)** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ be
Hermitian, $S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$, $M = SS^*$, $\tilde A = S^* A S$,
$\tilde b = S^* b$, and let $\tilde g$ be the grade of $\tilde b$ for $\tilde A$, $\tilde v_t$
and $\tilde\beta_t$ the Lanczos vectors and coefficients (3.10) of $(\tilde A, \tilde b)$, and
$z_t$, $w_t$ the vectors of Algorithm 3.1. Then

* for $t \le \tilde g$,
  $$\operatorname{span}\{w_1, \dots, w_t\} = \mathcal{K}_t(MA, Mb), \qquad
  PP^*\operatorname{span}\{z_1, \dots, z_t\} = PP^*\mathcal{K}_t(AM, b),$$
  where $PP^* = SS^\dagger$ is the orthogonal projection onto $\operatorname{Range}(S)$;
* for every $t$, $S^* z_t = \tilde\beta_t\tilde v_t$ and $w_t = \tilde\beta_t S\tilde v_t$ (3.11);
* $w_{\tilde g + 1} = 0$ and $z_{\tilde g + 1} \in \operatorname{Null}(M)$.

**Generalization.** The source states the spans for $1 \le t \le \tilde g$; at $t = 0$ both sides
are $0$.

The vectors $\tilde v_t$ and coefficients $\tilde\beta_t$ are `MINRES.v` and `MINRES.beta` in paper
indexing. The proof specializes `Krylov.span_subprecondLanczos_eq` and
`Krylov.subprecondLanczos_eq`;
the projection $PP^* = (S^\dagger)^* S^*$ (3.3b) is determined by $S^*$. -/
theorem lemma_3_2 {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) :
    (∀ t, t ≤ grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) →
      Submodule.span ℂ (algorithm_3_1.w A (S * Sᴴ) b '' Set.Icc 1 t) =
          subspace (toEuclideanLin (S * Sᴴ * A)) (toEuclideanLin (S * Sᴴ) b) t ∧
        (Submodule.span ℂ (algorithm_3_1.z A (S * Sᴴ) b '' Set.Icc 1 t)).map
            (toEuclideanLin (S * S.pinv)) =
          (subspace (toEuclideanLin (A * (S * Sᴴ))) b t).map (toEuclideanLin (S * S.pinv))) ∧
    (∀ t, toEuclideanLin Sᴴ (algorithm_3_1.z A (S * Sᴴ) b t) =
        (MINRES.beta (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) t : ℂ) •
          MINRES.v (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) t ∧
      algorithm_3_1.w A (S * Sᴴ) b t =
        (MINRES.beta (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) t : ℂ) •
          toEuclideanLin S (MINRES.v (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) t)) ∧
    algorithm_3_1.w A (S * Sᴴ) b
        (grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) + 1) = 0 ∧
    toEuclideanLin (S * Sᴴ) (algorithm_3_1.z A (S * Sᴴ) b
        (grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) + 1)) = 0 := by
  have hA' := isSymmetric_of_isHermitian hA
  have hM := toEuclideanLin_mul_conjTranspose S
  have hw : algorithm_3_1.w A (S * Sᴴ) b
      (grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) + 1) = 0 := by
    rw [algorithm_3_1.w, subprecondLanczos.w_eq hA' hM, toEuclideanLin_conjTranspose_mul_mul,
      toEuclideanLin_conjTranspose_eq_adjoint S, MINRES.beta_grade_add_one]
    simp
  refine ⟨fun t ht => ?_, fun t => ?_, hw, hw⟩
  · rw [toEuclideanLin_conjTranspose_mul_mul, toEuclideanLin_conjTranspose_eq_adjoint S] at ht
    obtain ⟨h1, h2⟩ := span_subprecondLanczos_eq hA' hM ht
    refine ⟨by rw [toEuclideanLin_mul (S * Sᴴ) A]; exact h1, ?_⟩
    rw [mul_pinv_eq_pinv_conjTranspose_mul, toEuclideanLin_mul, Submodule.map_comp,
      Submodule.map_comp, toEuclideanLin_conjTranspose_eq_adjoint S, toEuclideanLin_mul A, h2]
  · rw [toEuclideanLin_conjTranspose_mul_mul, toEuclideanLin_conjTranspose_eq_adjoint S]
    exact ⟨subprecondLanczos_eq hA' hM t, subprecondLanczos.w_eq hA' hM t⟩

/-- **Lemma 3.3** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ be Hermitian,
$S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$ and $M = SS^*$, and let $\tilde\alpha_t$,
$\tilde\beta_t$ be the Lanczos coefficients (3.10) of $(\tilde A, \tilde b) = (S^* A S, S^* b)$.
For every $t$, the coefficients $\alpha_t$, $\beta_t$ of (3.12) in Algorithm 3.1 satisfy
$$\alpha_t = \tilde\alpha_t, \quad \beta_t = \tilde\beta_t, \quad
\alpha_t = \frac{1}{\beta_t^2}\langle w_t, Aw_t \rangle, \quad
\beta_t = \sqrt{\langle z_t, w_t \rangle} \ge 0,$$
the last one in the form $\beta_t \ge 0$, $\beta_t^2 = \langle z_t, w_t \rangle$. Moreover
$\beta_1 = \|\tilde b\|$, and for $t \ge 1$, $\beta_t = 0$ if and only if $t > \tilde g$.

**Generalization.** The source states the formulas for $1 \le t \le \tilde g$ (for $\beta_{t+1}$);
they hold for every $t$, with $x/0 = 0$.

The proof specializes `Krylov.subprecondLanczos.alpha_eq` and `Krylov.subprecondLanczos.beta_eq`;
$\langle w_t, Aw_t \rangle$ is real because $A$ is Hermitian, and
$\langle z_t, w_t \rangle = \|S^* z_t\|^2$. -/
theorem lemma_3_3 {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) (t : ℕ) :
    algorithm_3_1.alpha A (S * Sᴴ) b t =
        MINRES.alpha (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) t ∧
      algorithm_3_1.beta A (S * Sᴴ) b t =
        MINRES.beta (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) t ∧
      (algorithm_3_1.alpha A (S * Sᴴ) b t : ℂ) =
        ⟪algorithm_3_1.w A (S * Sᴴ) b t, toEuclideanLin A (algorithm_3_1.w A (S * Sᴴ) b t)⟫_ℂ /
          (algorithm_3_1.beta A (S * Sᴴ) b t : ℂ) ^ 2 ∧
      0 ≤ algorithm_3_1.beta A (S * Sᴴ) b t ∧
      (algorithm_3_1.beta A (S * Sᴴ) b t : ℂ) ^ 2 =
        ⟪algorithm_3_1.z A (S * Sᴴ) b t, algorithm_3_1.w A (S * Sᴴ) b t⟫_ℂ ∧
      algorithm_3_1.beta A (S * Sᴴ) b 1 = ‖toEuclideanLin Sᴴ b‖ ∧
      (1 ≤ t → (algorithm_3_1.beta A (S * Sᴴ) b t = 0 ↔
        grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) < t)) := by
  have hA' := isSymmetric_of_isHermitian hA
  have hM := toEuclideanLin_mul_conjTranspose S
  have hzw : ∀ k, ⟪algorithm_3_1.z A (S * Sᴴ) b k, algorithm_3_1.w A (S * Sᴴ) b k⟫_ℂ =
      ((‖toEuclideanLin Sᴴ (algorithm_3_1.z A (S * Sᴴ) b k)‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    exact inner_mul_conjTranspose S _
  have hbeta : ∀ k, algorithm_3_1.beta A (S * Sᴴ) b k =
      ‖toEuclideanLin Sᴴ (algorithm_3_1.z A (S * Sᴴ) b k)‖ := by
    intro k
    rw [algorithm_3_1.beta, subprecondLanczos.beta, ← algorithm_3_1.z, ← algorithm_3_1.w, hzw]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
  have hre : ((⟪algorithm_3_1.w A (S * Sᴴ) b t,
      toEuclideanLin A (algorithm_3_1.w A (S * Sᴴ) b t)⟫_ℂ).re : ℂ) =
        ⟪algorithm_3_1.w A (S * Sᴴ) b t, toEuclideanLin A (algorithm_3_1.w A (S * Sᴴ) b t)⟫_ℂ := by
    refine Complex.conj_eq_iff_re.mp ?_
    rw [inner_conj_symm, hA']
  rw [toEuclideanLin_conjTranspose_mul_mul, toEuclideanLin_conjTranspose_eq_adjoint S]
  refine ⟨subprecondLanczos.alpha_eq hA' hM t, subprecondLanczos.beta_eq hA' hM t, ?_,
    (hbeta t).symm ▸ norm_nonneg _, ?_, ?_, fun ht => ?_⟩
  · rw [algorithm_3_1.alpha, subprecondLanczos.alpha, Complex.ofReal_div, Complex.ofReal_pow]
    exact congrArg (· / _) hre
  · rw [hzw, hbeta]
    push_cast
    rfl
  · rw [hbeta, algorithm_3_1.z, subprecondLanczos_one, toEuclideanLin_conjTranspose_eq_adjoint]
  · dsimp only [algorithm_3_1.beta]
    rw [subprecondLanczos.beta_eq hA' hM t]
    exact MINRES.beta_eq_zero_iff_grade_lt _ _ ht


/-! ### The directions and iterates (3.13)–(3.15) -/

/-- If $x \in \operatorname{Range}(S^*)$, then $S^\dagger S x = x$. -/
private theorem pinv_apply_apply_of_mem_range (S : Matrix (Fin d) (Fin m) ℂ) {x : 𝔼 m}
    (hx : x ∈ range (adjoint (toEuclideanLin S))) :
    toEuclideanLin S.pinv (toEuclideanLin S x) = x := by
  obtain ⟨y, rfl⟩ := hx
  rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_apply,
    ← toEuclideanLin_mul_apply, pinv_mul_self_mul_conjTranspose]

/-- **(3.13)–(3.15)** of [liu2025obtaining] and the text between them. Let
$A \in \mathbb{C}^{d \times d}$ be Hermitian, $S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$,
$M = SS^*$, $\tilde A = S^* A S$, $\tilde b = S^* b$, and let $\tilde d_t$ (3.13) and
$\tilde x_t$ be the directions and iterates of MINRES (Algorithm 2.1) on $(\tilde A, \tilde b)$.
For every $t$, the vectors $d_t$ (3.14), $x_t$, $\breve d_t$ and $\breve x_t$ (3.15) of
Algorithm 3.1 satisfy
$$d_t = S\tilde d_t, \quad S^\dagger d_t = \tilde d_t, \quad d_t \in \mathcal{K}_t(MA, Mb),
\quad x_t = S\tilde x_t,$$
$$\breve d_t, \breve x_t \in \mathcal{K}_t(AM, b), \quad S^*\breve d_t = \tilde d_t, \quad
S^*\breve x_t = \tilde x_t, \quad M\breve x_t = x_t,$$
and for $t \le \tilde g$ the iterate $x_t$ solves (3.5): it is the iterate (3.4) of
right-preconditioned MINRES.

**Generalization.** The source states these for $1 \le t \le \tilde g$; all but the last hold for
every $t$.

The directions $\tilde d_t$ are `MINRES.d`. The proof specializes `Krylov.subprecondMinres.d_eq`,
`Krylov.subprecondMinres_eq`, `Krylov.subprecondMinres.adjoint_dCheck`,
`Krylov.subprecondMinres.adjoint_xCheck`, `Krylov.apply_xCheck` and
`Krylov.isMinResidual_subprecondMinres`; $S^\dagger S\tilde d_t = \tilde d_t$ because
$\tilde d_t \in \mathcal{K}_t(\tilde A, \tilde b) \subseteq \operatorname{Range}(S^*)$
(`LiuMilzarekRoosta.lemma_3_1`). -/
theorem eq_3_14 {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) (t : ℕ) :
    algorithm_3_1.d A (S * Sᴴ) b t =
        toEuclideanLin S (MINRES.d (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) t) ∧
      toEuclideanLin S.pinv (algorithm_3_1.d A (S * Sᴴ) b t) =
        MINRES.d (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) t ∧
      algorithm_3_1.d A (S * Sᴴ) b t ∈
        subspace (toEuclideanLin (S * Sᴴ * A)) (toEuclideanLin (S * Sᴴ) b) t ∧
      algorithm_3_1 A (S * Sᴴ) b t =
        toEuclideanLin S (minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b) t) ∧
      algorithm_3_1.dCheck A (S * Sᴴ) b t ∈ subspace (toEuclideanLin (A * (S * Sᴴ))) b t ∧
      algorithm_3_1.xCheck A (S * Sᴴ) b t ∈ subspace (toEuclideanLin (A * (S * Sᴴ))) b t ∧
      toEuclideanLin Sᴴ (algorithm_3_1.dCheck A (S * Sᴴ) b t) =
        MINRES.d (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) t ∧
      toEuclideanLin Sᴴ (algorithm_3_1.xCheck A (S * Sᴴ) b t) =
        minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b) t ∧
      toEuclideanLin (S * Sᴴ) (algorithm_3_1.xCheck A (S * Sᴴ) b t) = algorithm_3_1 A (S * Sᴴ) b t ∧
      (t ≤ grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) →
        eq_3_5 A (S * Sᴴ) b t (algorithm_3_1 A (S * Sᴴ) b t)) := by
  have hA' := isSymmetric_of_isHermitian hA
  have hM := toEuclideanLin_mul_conjTranspose S
  have hd := subprecondMinres.d_eq (b := b) hA' hM t
  have hmem : MINRES.d (adjoint (toEuclideanLin S) ∘ₗ toEuclideanLin A ∘ₗ toEuclideanLin S)
      (adjoint (toEuclideanLin S) b) t ∈ range (adjoint (toEuclideanLin S)) := by
    have h := MINRES.d_mem_subspace
      (A := adjoint (toEuclideanLin S) ∘ₗ toEuclideanLin A ∘ₗ toEuclideanLin S)
      (b := adjoint (toEuclideanLin S) b) t
    rw [subspace_subpreconditioned_eq] at h
    obtain ⟨y, -, hy⟩ := h
    exact ⟨y, hy⟩
  have hmin : t ≤ grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) →
      eq_3_5 A (S * Sᴴ) b t (algorithm_3_1 A (S * Sᴴ) b t) := by
    intro ht
    rw [toEuclideanLin_conjTranspose_mul_mul, toEuclideanLin_conjTranspose_eq_adjoint S] at ht
    exact (eq_3_5_iff_isMinResidual A S b t _).2 (isMinResidual_subprecondMinres hA' hM ht)
  dsimp only [minres]
  rw [toEuclideanLin_conjTranspose_mul_mul, toEuclideanLin_conjTranspose_eq_adjoint S]
  refine ⟨hd, by rw [show algorithm_3_1.d A (S * Sᴴ) b t = _ from hd,
    pinv_apply_apply_of_mem_range S hmem], ?_, subprecondMinres_eq hA' hM t,
    ?_, ?_, subprecondMinres.adjoint_dCheck hA' hM t, subprecondMinres.adjoint_xCheck hA' hM t,
    apply_xCheck _ _ _ t, ?_⟩
  · rw [toEuclideanLin_mul (S * Sᴴ) A]
    exact subprecondMinres.d_mem_subspace _ _ _ t
  · rw [toEuclideanLin_mul A]
    exact subprecondMinres.dCheck_mem_subspace _ _ _ t
  · rw [toEuclideanLin_mul A]
    exact subprecondMinres.xCheck_mem_subspace _ _ _ t
  · rwa [toEuclideanLin_conjTranspose_mul_mul, toEuclideanLin_conjTranspose_eq_adjoint S] at hmin


/-! ### Lemmas 3.4 and 3.5, Remark 3.6 -/

/-- $PP^* u = PP^* v$ for $PP^* = SS^\dagger$ as soon as $S^* u = S^* v$. -/
private theorem mul_pinv_apply_eq_of_adjoint (S : Matrix (Fin d) (Fin m) ℂ) {u v : 𝔼 d}
    (h : adjoint (toEuclideanLin S) u = adjoint (toEuclideanLin S) v) :
    toEuclideanLin (S * S.pinv) u = toEuclideanLin (S * S.pinv) v := by
  rw [mul_pinv_eq_starProjection]
  exact (adjoint_apply_eq_iff_starProjection_eq _ u v).1 h

/-- The recurrence (3.17a) for every $t$:
$\hat r_{t+1} = s_{t+1}^2 \hat r_t - \frac{\phi_{t+1} c_{t+1}}{\beta_{t+2}} w_{t+2}$. -/
private theorem rHat_succ (A M : Matrix (Fin d) (Fin d) ℂ) (b : 𝔼 d) (t : ℕ) :
    algorithm_3_1.rHat A M b (t + 1) =
      ((algorithm_3_1.coeffs A M b (t + 1)).s : ℂ) ^ 2 • algorithm_3_1.rHat A M b t -
        (((algorithm_3_1.coeffs A M b (t + 1)).phi : ℂ) * (algorithm_3_1.coeffs A M b (t + 1)).c /
          (algorithm_3_1.beta A M b (t + 2) : ℂ)) • algorithm_3_1.w A M b (t + 2) := by
  rw [algorithm_3_1.rHat, subprecondMinres.rHat, MINRES.qrResidual_succ, ← subprecondMinres.rHat,
    subprecondLanczos.u, smul_smul, ← subprecondLanczos.coeffs, algorithm_3_1.conj_coeffs_c,
    div_eq_mul_inv]
  rfl

/-- The recurrence (3.18) for every $t$:
$\check r_{t+1} = s_{t+1}^2 \check r_t - \frac{\phi_{t+1} c_{t+1}}{\beta_{t+2}} z_{t+2}$. -/
private theorem rCheck_succ (A M : Matrix (Fin d) (Fin d) ℂ) (b : 𝔼 d) (t : ℕ) :
    algorithm_3_1.rCheck A M b (t + 1) =
      ((algorithm_3_1.coeffs A M b (t + 1)).s : ℂ) ^ 2 • algorithm_3_1.rCheck A M b t -
        (((algorithm_3_1.coeffs A M b (t + 1)).phi : ℂ) * (algorithm_3_1.coeffs A M b (t + 1)).c /
          (algorithm_3_1.beta A M b (t + 2) : ℂ)) • algorithm_3_1.z A M b (t + 2) := by
  rw [algorithm_3_1.rCheck, subprecondMinres.rCheck, MINRES.qrResidual_succ,
    ← subprecondMinres.rCheck, subprecondLanczos.zNormed, smul_smul, ← subprecondLanczos.coeffs,
    algorithm_3_1.conj_coeffs_c, div_eq_mul_inv]
  rfl

/-- **Lemma 3.4** of [liu2025obtaining], with (3.16). Let $A \in \mathbb{C}^{d \times d}$ be
Hermitian, $S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$, $M = SS^*$, $\tilde A = S^* A S$,
$\tilde b = S^* b$, $\tilde g$ the grade of $\tilde b$ for $\tilde A$, $\tilde x_t$ the MINRES
iterates of $(\tilde A, \tilde b)$, and $x_t$, $w_t$, $z_t$, $\hat r_t$, $c_t$, $s_t$, $\phi_t$,
$\beta_t$ the quantities of Algorithm 3.1, $r_t = b - Ax_t$. Then

* for $t \le \tilde g$, $\hat r_t = S\tilde r_t$ with $\tilde r_t = \tilde b - \tilde A\tilde x_t$
  (3.16), and $\hat r_t = Mr_t$;
* for every $t \ge 1$,
  $$\hat r_t = s_t^2 \hat r_{t-1} - \frac{\phi_t c_t}{\beta_{t+1}} w_{t+1}; \tag{3.17a}$$
* for $1 \le t \le \tilde g$,
  $$PP^* r_t = PP^*\Bigl(s_t^2 r_{t-1} - \frac{\phi_t c_t}{\beta_{t+1}} z_{t+1}\Bigr), \tag{3.17b}$$
  where $PP^* = SS^\dagger$ is the orthogonal projection onto $\operatorname{Range}(S)$.

**Generalization.** (3.17a) holds for every $t$, as the definition of $\hat r_t$ in Algorithm 3.1.

The step $t \ge 1$ is written $t + 1$. The algorithm defines $\hat r_t$ by (3.17a); that it equals
$S\tilde r_t$ is `Krylov.subprecondResidual_eq`, and (3.17b) follows from
$S^*\check r_t = S^* r_t$ and the recurrence (3.18). -/
theorem lemma_3_4 {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) (t : ℕ) :
    (t ≤ grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) →
      algorithm_3_1.rHat A (S * Sᴴ) b t = toEuclideanLin S (toEuclideanLin Sᴴ b -
          toEuclideanLin (Sᴴ * A * S) (minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b) t)) ∧
        algorithm_3_1.rHat A (S * Sᴴ) b t =
          toEuclideanLin (S * Sᴴ) (b - toEuclideanLin A (algorithm_3_1 A (S * Sᴴ) b t))) ∧
      algorithm_3_1.rHat A (S * Sᴴ) b (t + 1) =
        ((algorithm_3_1.coeffs A (S * Sᴴ) b (t + 1)).s : ℂ) ^ 2 •
            algorithm_3_1.rHat A (S * Sᴴ) b t -
          (((algorithm_3_1.coeffs A (S * Sᴴ) b (t + 1)).phi : ℂ) *
              (algorithm_3_1.coeffs A (S * Sᴴ) b (t + 1)).c /
            (algorithm_3_1.beta A (S * Sᴴ) b (t + 2) : ℂ)) • algorithm_3_1.w A (S * Sᴴ) b (t + 2) ∧
      (t + 1 ≤ grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) →
        toEuclideanLin (S * S.pinv) (b - toEuclideanLin A (algorithm_3_1 A (S * Sᴴ) b (t + 1))) =
          toEuclideanLin (S * S.pinv)
            (((algorithm_3_1.coeffs A (S * Sᴴ) b (t + 1)).s : ℂ) ^ 2 •
                (b - toEuclideanLin A (algorithm_3_1 A (S * Sᴴ) b t)) -
              (((algorithm_3_1.coeffs A (S * Sᴴ) b (t + 1)).phi : ℂ) *
                  (algorithm_3_1.coeffs A (S * Sᴴ) b (t + 1)).c /
                (algorithm_3_1.beta A (S * Sᴴ) b (t + 2) : ℂ)) •
                algorithm_3_1.z A (S * Sᴴ) b (t + 2))) := by
  have hA' := isSymmetric_of_isHermitian hA
  have hM := toEuclideanLin_mul_conjTranspose S
  have hg : grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) =
      grade (adjoint (toEuclideanLin S) ∘ₗ toEuclideanLin A ∘ₗ toEuclideanLin S)
        (adjoint (toEuclideanLin S) b) := by
    rw [toEuclideanLin_conjTranspose_mul_mul, toEuclideanLin_conjTranspose_eq_adjoint S]
  refine ⟨fun ht => ?_, rHat_succ _ _ _ _, fun ht => ?_⟩
  · rw [hg] at ht
    have h1 := (subprecondResidual_eq hA' hM ht).1
    refine ⟨?_, h1⟩
    dsimp only [minres]
    rw [show algorithm_3_1.rHat A (S * Sᴴ) b t = _ from h1, LinearMap.congr_fun hM,
      LinearMap.comp_apply,
      subprecondMinres_eq hA' hM t, adjoint_sub_apply_eq, toEuclideanLin_conjTranspose_mul_mul,
      toEuclideanLin_conjTranspose_eq_adjoint S]
  · rw [hg] at ht
    apply mul_pinv_apply_eq_of_adjoint
    rw [← (subprecondResidual_eq hA' hM ht).2, show subprecondMinres.rCheck (toEuclideanLin A)
      (toEuclideanLin (S * Sᴴ)) b (t + 1) = _ from rCheck_succ A (S * Sᴴ) b t]
    simp only [map_sub, map_smul]
    rw [(subprecondResidual_eq hA' hM (by omega : t ≤ _)).2, map_sub]

/-- **Lemma 3.5** of [liu2025obtaining], corrected. Let $A \in \mathbb{C}^{d \times d}$ be
Hermitian, $S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$, $M = SS^*$, and $\tilde g$ the
grade of $\tilde b = S^* b$ for $\tilde A = S^* A S$. For every $t$,
$$x_t \in \mathcal{K}_t(MA, Mb), \qquad
\operatorname{span}\{\hat r_0, \dots, \hat r_{t-1}\} \subseteq \mathcal{K}_t(MA, Mb),$$
and if $t \le \tilde g$ and the cosines $c_i$ of Algorithm 3.1 are nonzero for $1 \le i \le t - 1$,
then $\operatorname{span}\{\hat r_0, \dots, \hat r_{t-1}\} = \mathcal{K}_t(MA, Mb)$.

**Correction.** The source claims the equality for all $1 \le t \le \tilde g$. It fails when MINRES
stagnates ($c_i = 0$, so $\hat r_i = \hat r_{i-1}$): see
`LiuMilzarekRoosta.lemma_3_5_counterexample`. The rest of the source uses only the inclusion.

The proof specializes `Krylov.subprecondMinres_mem_subspace`, `Krylov.span_subprecondResidual_le`
and `Krylov.span_subprecondResidual_eq`. -/
theorem lemma_3_5 {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) (t : ℕ) :
    algorithm_3_1 A (S * Sᴴ) b t ∈
        subspace (toEuclideanLin (S * Sᴴ * A)) (toEuclideanLin (S * Sᴴ) b) t ∧
      Submodule.span ℂ (algorithm_3_1.rHat A (S * Sᴴ) b '' Set.Iio t) ≤
        subspace (toEuclideanLin (S * Sᴴ * A)) (toEuclideanLin (S * Sᴴ) b) t ∧
      (t ≤ grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) →
        (∀ i, 1 ≤ i → i < t → (algorithm_3_1.coeffs A (S * Sᴴ) b i).c ≠ 0) →
        Submodule.span ℂ (algorithm_3_1.rHat A (S * Sᴴ) b '' Set.Iio t) =
          subspace (toEuclideanLin (S * Sᴴ * A)) (toEuclideanLin (S * Sᴴ) b) t) := by
  rw [toEuclideanLin_mul (S * Sᴴ) A]
  refine ⟨subprecondMinres_mem_subspace _ _ _ t, span_subprecondResidual_le _ _ _ t,
    fun ht hc => ?_⟩
  rw [toEuclideanLin_conjTranspose_mul_mul, toEuclideanLin_conjTranspose_eq_adjoint S] at ht
  exact span_subprecondResidual_eq (isSymmetric_of_isHermitian hA)
    (toEuclideanLin_mul_conjTranspose S) ht hc

/-- **Remark 3.6** of [liu2025obtaining], with (3.18). Let $A \in \mathbb{C}^{d \times d}$ be
Hermitian, $S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$, $M = SS^*$, and $\tilde g$ the
grade of $\tilde b = S^* b$ for $\tilde A = S^* A S$. The vectors $\check r_t$ of Algorithm 3.1
satisfy $\check r_0 = b$ and
$$\check r_t = s_t^2 \check r_{t-1} - \frac{\phi_t c_t}{\beta_{t+1}} z_{t+1} \quad (t \ge 1),
\tag{3.18}$$
and $PP^*\check r_t = PP^* r_t$ for $t \le \tilde g$, where $r_t = b - Ax_t$ and
$PP^* = SS^\dagger$.
For every $t$,
$$z_t, \breve d_t, \breve x_t, \check r_{t-1} \in \mathcal{K}_t(AM, b), \qquad
w_t, d_t, x_t, \hat r_{t-1} \in \mathcal{K}_t(MA, Mb),$$
where the memberships of $\check r_{t-1}$ and $\hat r_{t-1}$ are written for $\check r_t$,
$\hat r_t$ and $\mathcal{K}_{t+1}$.

**Typo.** The source prints (3.18) as $\check r_t = s_t^2 \check r_t p - \dots$; the recurrence uses
$\check r_{t-1}$. It initializes with $\check r_{-1} \triangleq 0$, whereas Algorithm 3.1 sets
$\check r_0 = b$, which is used here. In the first list of memberships it prints $d_t$ for
$\breve d_t$.

**Reading.** The source concludes that these vectors depend only on $M$, not on the factor $S$.
Here Algorithm 3.1 is a function of $A$, $M$ and $b$ (`LiuMilzarekRoosta.algorithm_3_1`), so this is
true by construction. The memberships hold for every $M$; they are stated for $M = SS^*$. The
conjuncts $\check r_0 = b$ and (3.18) hold by definition of $\check r_t$ in Algorithm 3.1. -/
theorem remark_3_6 {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) (t : ℕ) :
    algorithm_3_1.rCheck A (S * Sᴴ) b 0 = b ∧
      algorithm_3_1.rCheck A (S * Sᴴ) b (t + 1) =
        ((algorithm_3_1.coeffs A (S * Sᴴ) b (t + 1)).s : ℂ) ^ 2 •
            algorithm_3_1.rCheck A (S * Sᴴ) b t -
          (((algorithm_3_1.coeffs A (S * Sᴴ) b (t + 1)).phi : ℂ) *
              (algorithm_3_1.coeffs A (S * Sᴴ) b (t + 1)).c /
            (algorithm_3_1.beta A (S * Sᴴ) b (t + 2) : ℂ)) • algorithm_3_1.z A (S * Sᴴ) b (t + 2) ∧
      (t ≤ grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) →
        toEuclideanLin (S * S.pinv) (algorithm_3_1.rCheck A (S * Sᴴ) b t) =
          toEuclideanLin (S * S.pinv) (b - toEuclideanLin A (algorithm_3_1 A (S * Sᴴ) b t))) ∧
      algorithm_3_1.z A (S * Sᴴ) b t ∈ subspace (toEuclideanLin (A * (S * Sᴴ))) b t ∧
      algorithm_3_1.dCheck A (S * Sᴴ) b t ∈ subspace (toEuclideanLin (A * (S * Sᴴ))) b t ∧
      algorithm_3_1.xCheck A (S * Sᴴ) b t ∈ subspace (toEuclideanLin (A * (S * Sᴴ))) b t ∧
      algorithm_3_1.rCheck A (S * Sᴴ) b t ∈ subspace (toEuclideanLin (A * (S * Sᴴ))) b (t + 1) ∧
      algorithm_3_1.w A (S * Sᴴ) b t ∈
        subspace (toEuclideanLin (S * Sᴴ * A)) (toEuclideanLin (S * Sᴴ) b) t ∧
      algorithm_3_1.d A (S * Sᴴ) b t ∈
        subspace (toEuclideanLin (S * Sᴴ * A)) (toEuclideanLin (S * Sᴴ) b) t ∧
      algorithm_3_1 A (S * Sᴴ) b t ∈
        subspace (toEuclideanLin (S * Sᴴ * A)) (toEuclideanLin (S * Sᴴ) b) t ∧
      algorithm_3_1.rHat A (S * Sᴴ) b t ∈
        subspace (toEuclideanLin (S * Sᴴ * A)) (toEuclideanLin (S * Sᴴ) b) (t + 1) := by
  refine ⟨rfl, rCheck_succ _ _ _ _, fun ht => ?_, ?_⟩
  · rw [toEuclideanLin_conjTranspose_mul_mul, toEuclideanLin_conjTranspose_eq_adjoint S] at ht
    exact mul_pinv_apply_eq_of_adjoint S (subprecondResidual_eq (isSymmetric_of_isHermitian hA)
      (toEuclideanLin_mul_conjTranspose S) ht).2
  rw [toEuclideanLin_mul (S * Sᴴ) A, toEuclideanLin_mul A]
  exact ⟨subprecondLanczos_mem_subspace _ _ _ t, subprecondMinres.dCheck_mem_subspace _ _ _ t,
    subprecondMinres.xCheck_mem_subspace _ _ _ t, subprecondMinres.rCheck_mem_subspace _ _ _ t,
    subprecondLanczos.w_mem_subspace _ _ _ t, subprecondMinres.d_mem_subspace _ _ _ t,
    subprecondMinres_mem_subspace _ _ _ t, subprecondMinres.rHat_mem_subspace _ _ _ t⟩


/-! ### Theorem 3.7, (3.20) and Corollary 3.8 -/

/-- The refinement (3.19)/(3.20) of $Sy$, written with any $\check r$ such that
$S^*\check r = S^*(b - ASy)$, is $S$ applied to the refinement of $y$. -/
private theorem apply_mnRefine_eq (S : (𝔼 m) →ₗ[ℂ] (𝔼 d)) (A : (𝔼 d) →ₗ[ℂ] (𝔼 d)) {b : 𝔼 d}
    {y : 𝔼 m} {rc : 𝔼 d} (hrc : adjoint S rc = adjoint S (b - A (S y))) :
    S (mnRefine ℂ (adjoint S b - (adjoint S ∘ₗ A ∘ₗ S) y) y) =
      S y - (⟪rc, S y⟫_ℂ / ⟪(S ∘ₗ adjoint S) (b - A (S y)), rc⟫_ℂ) •
        (S ∘ₗ adjoint S) (b - A (S y)) := by
  rw [inner_comp_adjoint_apply_eq_norm_sq S hrc, ← adjoint_inner_left, hrc, adjoint_sub_apply_eq,
    mnRefine_eq]
  simp only [map_sub, map_smul]
  rfl

/-- For $t \le \tilde g$, the refinement of Algorithm 3.1 at step $t$ is $S$ applied to the
refinement of the MINRES iterate $\tilde x_t$ of $(\tilde A, \tilde b)$. -/
private theorem refine_eq {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) {t : ℕ}
    (ht : t ≤ grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b)) :
    algorithm_3_1.refine A (S * Sᴴ) b t = toEuclideanLin S (mnRefine ℂ
      (toEuclideanLin Sᴴ b -
        toEuclideanLin (Sᴴ * A * S) (minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b) t))
      (minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b) t)) := by
  have hA' := isSymmetric_of_isHermitian hA
  have hM := toEuclideanLin_mul_conjTranspose S
  dsimp only [minres]
  rw [toEuclideanLin_conjTranspose_mul_mul, toEuclideanLin_conjTranspose_eq_adjoint S] at ht ⊢
  obtain ⟨h1, h2⟩ := subprecondResidual_eq hA' hM ht
  rw [subprecondMinres_eq hA' hM t] at h1 h2
  rw [apply_mnRefine_eq _ _ h2, ← LinearMap.congr_fun hM, ← h1, ← subprecondMinres_eq hA' hM t]

/-- For $t \le \tilde g$, $\langle\hat r_t, \check r_t\rangle = \|S^* r_t\|^2$ and $\hat r_t = 0$ if
and only if $S^* r_t = 0$, where $r_t = b - Ax_t$. -/
private theorem inner_rHat_rCheck {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) {t : ℕ}
    (ht : t ≤ grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b)) :
    ⟪algorithm_3_1.rHat A (S * Sᴴ) b t, algorithm_3_1.rCheck A (S * Sᴴ) b t⟫_ℂ =
        ((‖adjoint (toEuclideanLin S) (b - toEuclideanLin A (algorithm_3_1 A (S * Sᴴ) b t))‖ ^ 2
          : ℝ) : ℂ) ∧
      (algorithm_3_1.rHat A (S * Sᴴ) b t = 0 ↔
        adjoint (toEuclideanLin S) (b - toEuclideanLin A (algorithm_3_1 A (S * Sᴴ) b t)) = 0) := by
  have hM := toEuclideanLin_mul_conjTranspose S
  rw [toEuclideanLin_conjTranspose_mul_mul, toEuclideanLin_conjTranspose_eq_adjoint S] at ht
  obtain ⟨h1, h2⟩ := subprecondResidual_eq (isSymmetric_of_isHermitian hA) hM ht
  rw [show algorithm_3_1.rHat A (S * Sᴴ) b t = _ from h1, LinearMap.congr_fun hM]
  exact ⟨inner_comp_adjoint_apply_eq_norm_sq _ h2, comp_adjoint_apply_eq_zero_iff _ _⟩

/-- The refinement of the MINRES iterate $\tilde x_{\tilde g}$ of $(\tilde A, \tilde b)$ is
$\tilde A^\dagger\tilde b$. -/
private theorem mnRefine_minres_eq_pinv {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) :
    mnRefine ℂ (toEuclideanLin Sᴴ b - toEuclideanLin (Sᴴ * A * S)
        (minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b)
          (grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b))))
      (minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b)
        (grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b))) =
      toEuclideanLin (Sᴴ * A * S).pinv (toEuclideanLin Sᴴ b) := by
  have hA' := isSymmetric_toEuclideanLin_iff.2 (isHermitian_conjTranspose_mul_mul S hA)
  exact isMinNormLeastSquaresSolution_toEuclideanLin_iff.1
    ((MINRES.isMinResidualIterate hA' le_rfl).isMinNormLeastSquaresSolution_mnRefine hA' le_rfl)

/-- $S^*(b - AS\tilde x) = \tilde b - \tilde A\tilde x$, in the form used by
`LiuMilzarekRoosta.theorem_3_7`. -/
private theorem eq_3_7_residual {A : Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin m) ℂ}
    {b : 𝔼 d} (y : 𝔼 m) :
    adjoint (toEuclideanLin S) (b - toEuclideanLin A (toEuclideanLin S y)) =
      toEuclideanLin Sᴴ b - toEuclideanLin (Sᴴ * A * S) y := by
  rw [← toEuclideanLin_conjTranspose_eq_adjoint]
  exact (eq_3_7 A S b).2.1 y

/-- **Theorem 3.7** of [liu2025obtaining] (MN refinement for preconditioned Hermitian systems), with
(3.19). Let $A \in \mathbb{C}^{d \times d}$ be Hermitian, $S \in \mathbb{C}^{d \times m}$,
$b \in \mathbb{C}^d$, $M = SS^*$, $\tilde A = S^* A S$, $\tilde b = S^* b$, $\tilde g$ the grade of
$\tilde b$ for $\tilde A$, and let $x_{\tilde g}$, $\hat r_{\tilde g}$, $\check r_{\tilde g}$ be the
final quantities of Algorithm 3.1.
1. If $\hat r_{\tilde g} = 0$, then $\tilde x_{\tilde g} = \tilde A^\dagger\tilde b$ and
   $x_{\tilde g} = S\tilde x_{\tilde g} = S\tilde A^\dagger\tilde b$, where $\tilde x_{\tilde g}$ is
   the MINRES iterate of $(\tilde A, \tilde b)$.
2. If $\hat r_{\tilde g} \ne 0$, then $\langle\hat r_{\tilde g}, \check r_{\tilde g}\rangle \ne 0$
   and
   $$\hat x^+ = x_{\tilde g} - \frac{\langle\check r_{\tilde g}, x_{\tilde g}\rangle}
   {\langle\hat r_{\tilde g}, \check r_{\tilde g}\rangle}\,\hat r_{\tilde g}
   = S\tilde A^\dagger\tilde b. \tag{3.19}$$

**Typo.** The source says that $\hat r_{\tilde g}$ and $\check r_{\tilde g}$ are defined as in
(3.18) and (3.17a); the references are swapped: $\hat r$ is (3.17a) and $\check r$ is (3.18).

The refinement $\hat x^+$ is `LiuMilzarekRoosta.algorithm_3_1.refine`. The proof writes
$x_{\tilde g} = S\tilde x_{\tilde g}$ (`LiuMilzarekRoosta.eq_3_14`), shows that $\hat x^+$ is $S$
applied to the refinement of $\tilde x_{\tilde g}$ (with
$\langle\hat r_{\tilde g}, \check r_{\tilde g}\rangle = \|S^* r_{\tilde g}\|^2$ by
`Krylov.inner_comp_adjoint_apply_eq_norm_sq`), and uses
`Krylov.IsMinResidualIterate.isMinNormLeastSquaresSolution_mnRefine` for $(\tilde A, \tilde b)$. -/
theorem theorem_3_7 {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) :
    (algorithm_3_1.rHat A (S * Sᴴ) b
        (grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b)) = 0 →
      minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b)
          (grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b)) =
        toEuclideanLin (Sᴴ * A * S).pinv (toEuclideanLin Sᴴ b) ∧
      algorithm_3_1 A (S * Sᴴ) b (grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b)) =
        toEuclideanLin S (toEuclideanLin (Sᴴ * A * S).pinv (toEuclideanLin Sᴴ b))) ∧
    (algorithm_3_1.rHat A (S * Sᴴ) b
        (grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b)) ≠ 0 →
      ⟪algorithm_3_1.rHat A (S * Sᴴ) b
          (grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b)),
        algorithm_3_1.rCheck A (S * Sᴴ) b
          (grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b))⟫_ℂ ≠ 0 ∧
      algorithm_3_1.refine A (S * Sᴴ) b
          (grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b)) =
        toEuclideanLin S (toEuclideanLin (Sᴴ * A * S).pinv (toEuclideanLin Sᴴ b))) := by
  have href := refine_eq hA S b le_rfl
  rw [mnRefine_minres_eq_pinv hA S b] at href
  obtain ⟨hin, hz⟩ := inner_rHat_rCheck hA S b le_rfl
  refine ⟨fun h0 => ⟨?_, ?_⟩, fun h0 => ⟨?_, href⟩⟩
  · have hr := hz.1 h0
    rw [(eq_3_14 hA S b _).2.2.2.1, eq_3_7_residual] at hr
    rw [← mnRefine_minres_eq_pinv hA S b, hr, mnRefine_zero_left]
  · rw [← href, algorithm_3_1.refine, h0, smul_zero, sub_zero]
  · rw [hin, Ne, Complex.ofReal_eq_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero, ← hz]
    exact h0

/-- **(3.20)** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ be Hermitian,
$S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$, $M = SS^*$, $\tilde A = S^* A S$,
$\tilde b = S^* b$, and $t \le \tilde g$. The refinement at step $t$ of Algorithm 3.1,
$$\hat x^\natural_t = x_t - \frac{\langle\check r_t, x_t\rangle}{\langle\hat r_t, \check r_t\rangle}
\,\hat r_t,$$
is $S$ applied to the refinement (2.3) of the MINRES iterate $\tilde x_t$ of $(\tilde A, \tilde b)$,
that is, $S$ applied to the orthogonal projection of $\tilde x_t$ onto
$\tilde A\mathcal{K}_t(\tilde A, \tilde b)$.

**Generalization.** The source assumes $\hat r_t \ne 0$; with $x/0 = 0$ the identity also holds when
$\hat r_t = 0$, as both sides are then $x_t$.

The proof uses `LiuMilzarekRoosta.proposition_2_4` for $(\tilde A, \tilde b)$. -/
theorem eq_3_20 {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) {t : ℕ}
    (ht : t ≤ grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b)) :
    algorithm_3_1.refine A (S * Sᴴ) b t =
        toEuclideanLin S (minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b) t -
          (⟪toEuclideanLin Sᴴ b - toEuclideanLin (Sᴴ * A * S)
              (minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b) t),
            minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b) t⟫_ℂ /
            ((‖toEuclideanLin Sᴴ b - toEuclideanLin (Sᴴ * A * S)
              (minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b) t)‖ ^ 2 : ℝ) : ℂ)) •
            (toEuclideanLin Sᴴ b - toEuclideanLin (Sᴴ * A * S)
              (minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b) t))) ∧
      algorithm_3_1.refine A (S * Sᴴ) b t =
        toEuclideanLin S (((subspace (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) t).map
          (toEuclideanLin (Sᴴ * A * S))).starProjection
            (minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b) t)) := by
  have hA' := isSymmetric_toEuclideanLin_iff.2 (isHermitian_conjTranspose_mul_mul S hA)
  rw [refine_eq hA S b ht, mnRefine_eq]
  exact ⟨rfl, congrArg _ (proposition_2_4 (MINRES.isMinResidualIterate hA' ht))⟩

/-- The identity $S(S^*AS)^\dagger S^* b = A^\dagger b$ for Hermitian $A$ and
$\operatorname{Range}(S) = \operatorname{Range}(A)$. -/
private theorem apply_pinv_apply_of_range_eq {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {S : Matrix (Fin d) (Fin m) ℂ} (hS : range (toEuclideanLin S) = range (toEuclideanLin A))
    (b : 𝔼 d) :
    toEuclideanLin S (toEuclideanLin (Sᴴ * A * S).pinv (toEuclideanLin Sᴴ b)) =
      toEuclideanLin A.pinv b := by
  have h := ((isMinNormLeastSquaresSolution_toEuclideanLin_iff (A := Sᴴ * A * S)
    (b := toEuclideanLin Sᴴ b)).2 rfl).1
  have hb : toEuclideanLin Sᴴ b = adjoint (toEuclideanLin S) b := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint]
  rw [toEuclideanLin_conjTranspose_mul_mul, toEuclideanLin_conjTranspose_eq_adjoint S] at h
  rw [hb]
  exact isMinNormLeastSquaresSolution_toEuclideanLin_iff.1
    (isMinNormLeastSquaresSolution_apply_of_range_eq (isSymmetric_of_isHermitian hA) hS h)

/-- **Corollary 3.8** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ be Hermitian,
$S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$, $M = SS^*$ with
$\operatorname{Range}(M) = \operatorname{Range}(A)$, and $\tilde g$ the grade of $\tilde b = S^* b$
for $\tilde A = S^* A S$. Then $\hat r_{\tilde g} = 0$ and the final iterate of Algorithm 3.1 is
$x_{\tilde g} = A^\dagger b$. Moreover $S(S^*AS)^\dagger S^* = A^\dagger$, the identity of the
proof.

**Reading.** The source writes "$\hat r_{\tilde g} = 0$" as part of the conclusion; it is proved
here.

The proof uses $\operatorname{Range}(M) = \operatorname{Range}(S)$
(`LiuMilzarekRoosta.fact_3_0_1`),
`Krylov.subpreconditioned_isMinNormLeastSquaresSolution_of_range_eq` for $\hat r_{\tilde g} = 0$,
and `LiuMilzarekRoosta.theorem_3_7`. -/
theorem corollary_3_8 {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {S : Matrix (Fin d) (Fin m) ℂ}
    (hM : range (toEuclideanLin (S * Sᴴ)) = range (toEuclideanLin A)) (b : 𝔼 d) :
    algorithm_3_1.rHat A (S * Sᴴ) b
        (grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b)) = 0 ∧
      algorithm_3_1 A (S * Sᴴ) b (grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b)) =
        toEuclideanLin A.pinv b ∧
      S * (Sᴴ * A * S).pinv * Sᴴ = A.pinv := by
  have hS : range (toEuclideanLin S) = range (toEuclideanLin A) :=
    (fact_3_0_1 S).2.2.2.2.symm.trans hM
  have hz : algorithm_3_1.rHat A (S * Sᴴ) b
      (grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b)) = 0 := by
    have hA' := isSymmetric_of_isHermitian hA
    have hM' := toEuclideanLin_mul_conjTranspose S
    rw [toEuclideanLin_conjTranspose_mul_mul, toEuclideanLin_conjTranspose_eq_adjoint S]
    rw [show algorithm_3_1.rHat _ _ _ _ = _ from (subprecondResidual_eq hA' hM' le_rfl).1,
      subprecondMinres_eq hA' hM', LinearMap.congr_fun hM']
    exact (subpreconditioned_isMinNormLeastSquaresSolution_of_range_eq hA' hS le_rfl
      (MINRES.isMinResidualIterate (hA'.adjoint_conj _) le_rfl)).1
  refine ⟨hz, ((theorem_3_7 hA S b).1 hz).2.trans (apply_pinv_apply_of_range_eq hA hS b), ?_⟩
  refine toEuclideanLin.injective (LinearMap.ext fun x => ?_)
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, apply_pinv_apply_of_range_eq hA hS x]


/-! ### The sanity check $M = A^\dagger$ -/

/-- If $SS^*ASS^* = SS^*$, then $S^*AS = S^\dagger S$. -/
private theorem conjTranspose_mul_mul_eq_pinv_mul {A : Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin m) ℂ} (h : S * Sᴴ * A * (S * Sᴴ) = S * Sᴴ) :
    Sᴴ * A * S = S.pinv * S := by
  have hS : S * Sᴴ * S.pinvᴴ = S := by
    rw [Matrix.mul_assoc, ← pinv_mul_eq_conjTranspose_mul_pinv_conjTranspose, ← Matrix.mul_assoc,
      mul_pinv_mul_self]
  calc Sᴴ * A * S = S.pinv * S * Sᴴ * A * (S * Sᴴ * S.pinvᴴ) := by
        rw [pinv_mul_self_mul_conjTranspose, hS]
    _ = S.pinv * (S * Sᴴ * A * (S * Sᴴ)) * S.pinvᴴ := by simp only [Matrix.mul_assoc]
    _ = S.pinv * S * (S.pinv * S) := by
        rw [h]; simp only [Matrix.mul_assoc]
        rw [← pinv_mul_eq_conjTranspose_mul_pinv_conjTranspose]
    _ = S.pinv * S := by rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]

/-- The sanity check after Remark 3.6 of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$
be Hermitian, $b \in \mathbb{C}^d$ with $A^\dagger b \ne 0$, and let the preconditioner be
$M = A^\dagger = SS^*$ with $S \in \mathbb{C}^{d \times m}$. Then $\tilde g = 1$, Algorithm 3.1
stops after one iteration ($\beta_2 = 0$), and $x_1 = A^\dagger b$.

**Reading.** The source takes $M = A^\dagger$ without comment; a preconditioner must be
$M \succeq 0$, so $A^\dagger \succeq 0$, that is $A \succeq 0$. Here this is the hypothesis that
$A^\dagger = SS^*$ for some $S$. The hypothesis $A^\dagger b \ne 0$ excludes $\tilde b = 0$, where
$\tilde g = 0$.

The proof shows $\tilde A = S^\dagger S$, so that $\tilde A\tilde b = \tilde b$. -/
theorem sanity_check_pinv {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {S : Matrix (Fin d) (Fin m) ℂ} (hS : S * Sᴴ = A.pinv) {b : 𝔼 d}
    (hb : toEuclideanLin A.pinv b ≠ 0) :
    grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) = 1 ∧
      algorithm_3_1.beta A (S * Sᴴ) b 2 = 0 ∧
      algorithm_3_1 A (S * Sᴴ) b 1 = toEuclideanLin A.pinv b := by
  have hAt : Sᴴ * A * S = S.pinv * S :=
    conjTranspose_mul_mul_eq_pinv_mul (by rw [hS]; exact pinv_mul_self_mul_pinv (A := A))
  have hfix : toEuclideanLin (Sᴴ * A * S) (toEuclideanLin Sᴴ b) = toEuclideanLin Sᴴ b := by
    rw [hAt, ← toEuclideanLin_mul_apply, pinv_mul_self_mul_conjTranspose]
  have hSb : toEuclideanLin S (toEuclideanLin Sᴴ b) = toEuclideanLin A.pinv b := by
    rw [← toEuclideanLin_mul_apply, hS]
  have hb0 : toEuclideanLin Sᴴ b ≠ 0 := fun h => hb (by rw [← hSb, h, map_zero])
  have hg : grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) = 1 := by
    refine le_antisymm ((grade_le_iff _ _).2 ?_) (grade_pos_of_ne_zero _ _ hb0)
    rw [pow_one, hfix, subspace_one]
    exact Submodule.mem_span_singleton_self _
  refine ⟨hg, ((lemma_3_3 hA S b 2).2.2.2.2.2.2 (by norm_num)).2 (by omega), ?_⟩
  rw [(eq_3_14 hA S b 1).2.2.2.1, ← hSb]
  congr 1
  have hA' := isSymmetric_toEuclideanLin_iff.2 (isHermitian_conjTranspose_mul_mul S hA)
  have hy := MINRES.isMinResidualIterate hA' hg.ge
  have hres : toEuclideanLin (Sᴴ * A * S) (minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b) 1) =
      toEuclideanLin Sᴴ b := by
    have h := hy.min (toEuclideanLin Sᴴ b) (by
      simp only [sub_zero, map_zero]
      rw [subspace_one]
      exact Submodule.mem_span_singleton_self _)
    rw [hfix, sub_self, norm_zero] at h
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h)).symm
  have hmem := hy.mem
  simp only [sub_zero, map_zero] at hmem
  rw [subspace_one] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have hfix' : toEuclideanLin (Sᴴ * A * S) (minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b) 1) =
      minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b) 1 := by
    dsimp only [minres]
    rw [← hc, map_smul, hfix]
  exact hfix'.symm.trans hres


/-! ### Lemma 3.5 as printed -/

/-- **Lemma 3.5** of [liu2025obtaining], as printed. For every Hermitian
$A \in \mathbb{C}^{d \times d}$, every $S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$ and
$1 \le t \le \tilde g$, with $M = SS^*$,
$$\operatorname{span}\{\hat r_0, \dots, \hat r_{t-1}\} = \mathcal{K}_t(MA, Mb).$$

This is false: see `LiuMilzarekRoosta.lemma_3_5_counterexample`, and `LiuMilzarekRoosta.lemma_3_5`
for the corrected statement. -/
def lemma_3_5_printed : Prop :=
  ∀ (d m : ℕ) (A : Matrix (Fin d) (Fin d) ℂ), A.IsHermitian → ∀ (S : Matrix (Fin d) (Fin m) ℂ)
    (b : 𝔼 d) (t : ℕ), 1 ≤ t → t ≤ grade (toEuclideanLin (Sᴴ * A * S)) (toEuclideanLin Sᴴ b) →
    Submodule.span ℂ (algorithm_3_1.rHat A (S * Sᴴ) b '' Set.Iio t) =
      subspace (toEuclideanLin (S * Sᴴ * A)) (toEuclideanLin (S * Sᴴ) b) t

/-- A counterexample to `LiuMilzarekRoosta.lemma_3_5_printed`: Lemma 3.5 of [liu2025obtaining] as
printed is false. Take
$$A = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}, \qquad S = M = I_2, \qquad b = e_1,
\qquad t = 2.$$
Then $\tilde g = 2$, MINRES stagnates at the first step ($x_1 = 0$, $c_1 = 0$), so
$\hat r_0 = \hat r_1 = e_1$, while $\mathcal{K}_2(A, e_1) = \mathbb{C}^2$ contains $Ae_1 = e_2$. -/
theorem lemma_3_5_counterexample : ¬ lemma_3_5_printed := by
  intro h
  set A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0] with hAdef
  set e₁ : 𝔼 2 := EuclideanSpace.single 0 1
  set e₂ : 𝔼 2 := EuclideanSpace.single 1 1
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hAdef]
  have hAe : toEuclideanLin A e₁ = e₂ := by
    ext i; fin_cases i <;> simp [hAdef, e₁, e₂, toEuclideanLin_apply]
  have he₂ : e₂ ∉ ℂ ∙ e₁ := fun h => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    have := congrArg (· 1) ha
    simp [e₁, e₂] at this
  have hS : ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * A * 1) = A := by simp
  have hb : toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ e₁ = e₁ := by simp
  have hg : 2 ≤ grade (toEuclideanLin A) e₁ := by
    by_contra hlt
    have := (grade_le_iff (toEuclideanLin A) e₁).1 (by omega : grade (toEuclideanLin A) e₁ ≤ 1)
    rw [pow_one, hAe, subspace_one] at this
    exact he₂ this
  -- The MINRES iterate at step 1 is $0$.
  have hy := MINRES.isMinResidualIterate (isSymmetric_toEuclideanLin_iff.2 hA) (by omega : 1 ≤ _)
    (b := e₁)
  have hx₁ : MINRES.iterate (toEuclideanLin A) e₁ 1 = 0 := by
    have hmem := hy.mem
    simp only [sub_zero, map_zero] at hmem
    rw [subspace_one] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have hmin := hy.min 0 (by simp)
    rw [← hc, map_smul, hAe, map_zero, sub_zero] at hmin
    have hn : ‖e₁ - c • e₂‖ ^ 2 = 1 + ‖c‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [e₁, e₂]
    have he : ‖e₁‖ = 1 := by simp [e₁]
    rw [he] at hmin
    have hc0 : ‖c‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg (e₁ - c • e₂)]
    rw [← hc, norm_eq_zero.1 (by nlinarith [norm_nonneg c] : ‖c‖ = 0), zero_smul]
  -- Both residuals $\hat r_0$ and $\hat r_1$ are $e_1$.
  have hr : ∀ t < 2, algorithm_3_1.rHat A (1 * 1ᴴ) e₁ t = e₁ := by
    intro t ht
    have hgt : t ≤ grade (toEuclideanLin (1ᴴ * A * 1)) (toEuclideanLin 1ᴴ e₁) := by
      rw [hS, hb]; omega
    rw [((lemma_3_4 hA 1 e₁ t).1 hgt).2, (eq_3_14 hA 1 e₁ t).2.2.2.1]
    dsimp only [minres]
    rw [hS, hb]
    interval_cases t
    · simp [MINRES.iterate]
    · simp [hx₁]
  have key := h 2 2 A hA 1 e₁ 2 (by norm_num) (by rw [hS, hb]; exact hg)
  have hmem : e₂ ∈ subspace (toEuclideanLin (1 * 1ᴴ * A)) (toEuclideanLin (1 * 1ᴴ) e₁) 2 := by
    simp only [conjTranspose_one, mul_one, one_mul, toEuclideanLin_one, LinearMap.id_apply]
    rw [← hAe]
    simpa using pow_apply_mem_subspace (A := toEuclideanLin A) (v := e₁) (i := 1) (by norm_num)
  rw [← key] at hmem
  refine he₂ (Submodule.span_le.2 ?_ hmem)
  rintro _ ⟨t, ht, rfl⟩
  rw [hr t ht]
  exact Submodule.mem_span_singleton_self _


/-! ### Algorithm 3.2 -/

/-- **Algorithm 3.2** of [liu2025obtaining], Hermitian column (subpreconditioned MINRES). Let
$A \in \mathbb{C}^{d \times d}$, $S \in \mathbb{C}^{d \times m}$ and $b \in \mathbb{C}^d$. With
$\tilde A = S^* A S$, $\tilde b = S^* b$ and $\tilde x_t$ the iterate of Algorithm 2.1 on
$(\tilde A, \tilde b)$, the output is $x_t = S\tilde x_t$.

**Generalization.** The source asks for Hermitian $A$ and $t \le m$; the definition needs
neither. -/
noncomputable abbrev algorithm_3_2 (A : Matrix (Fin d) (Fin d) ℂ) (S : Matrix (Fin d) (Fin m) ℂ)
    (b : 𝔼 d) (t : ℕ) : 𝔼 d :=
  toEuclideanLin S (minres (Sᴴ * A * S) (toEuclideanLin Sᴴ b) t)

/-- **Algorithm 3.2** of [liu2025obtaining], Hermitian column, the residual vector
$\hat r_t = S\tilde r_t$, where $\tilde r_t$ is the residual recurrence of Algorithm 2.1 on
$(\tilde A, \tilde b)$ (`LiuMilzarekRoosta.minresResidual`). -/
noncomputable abbrev algorithm_3_2.rHat (A : Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) (t : ℕ) : 𝔼 d :=
  toEuclideanLin S (minresResidual (Sᴴ * A * S) (toEuclideanLin Sᴴ b) t)

/-- The equivalence of Algorithms 3.1 and 3.2 stated after Corollary 3.8 of [liu2025obtaining]. Let
$A \in \mathbb{C}^{d \times d}$ be Hermitian, $S \in \mathbb{C}^{d \times m}$ and
$b \in \mathbb{C}^d$. For every $t$, Algorithm 3.1 with $M = SS^*$ and Algorithm 3.2 with $S$
produce the same iterate $x_t$ and the same vector $\hat r_t$.

**Generalization.** The source states this for $1 \le t \le \min\{m, \tilde g\}$; it holds for
every $t$.

The proof is `Krylov.subprecondMinres_eq` and `Krylov.subprecondMinres.rHat_eq_qrResidual`. -/
theorem algorithm_3_1_eq_algorithm_3_2 {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) (t : ℕ) :
    algorithm_3_1 A (S * Sᴴ) b t = algorithm_3_2 A S b t ∧
      algorithm_3_1.rHat A (S * Sᴴ) b t = algorithm_3_2.rHat A S b t := by
  have hA' := isSymmetric_of_isHermitian hA
  have hM := toEuclideanLin_mul_conjTranspose S
  dsimp only [algorithm_3_2, algorithm_3_2.rHat, minres, minresResidual]
  rw [toEuclideanLin_conjTranspose_mul_mul, toEuclideanLin_conjTranspose_eq_adjoint S]
  exact ⟨subprecondMinres_eq hA' hM t, subprecondMinres.rHat_eq_qrResidual hA' hM t⟩

end

end LiuMilzarekRoosta
