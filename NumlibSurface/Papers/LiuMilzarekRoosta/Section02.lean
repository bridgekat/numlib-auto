/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.GeneralizedInverse.Matrix
import Numlib.NumericalLinearAlgebra.Krylov.MINRES
import NumlibSurface.Papers.LiuMilzarekRoosta.Section01

/-!
# Liu, Milzarek and Roosta, Section 2: Pseudoinverse solutions in MINRES

This module formalizes Section 2 of [liu2025obtaining]. For $A \in \mathbb{C}^{d \times d}$ and
$b \in \mathbb{C}^d$, MINRES (Algorithm 2.1) minimizes $\|b - Ax\|$ over the Krylov subspaces
$\mathcal{K}_t(A, b)$ when $A$ is Hermitian (2.1), and over the conjugated Saunders subspaces
$\overline{\mathcal{S}_t(A, b)} = \mathcal{S}_t(\bar A, \bar b)$ when $A^\top = A$. The final
iterate $x_g$, $g$ the grade, solves the least-squares problem (1.1), whose solutions are described
by Lemma 2.1. On an incompatible system $x_g$ is in general not $A^\dagger b$; the minimum-norm
(MN) refinement
$$\hat x^+ = x_g - \frac{\langle r_g, x_g\rangle}{\|r_g\|^2}\, r_g, \qquad r_g = b - Ax_g,$$
with $\bar r_g$ in place of $r_g$ in the complex-symmetric case, is $A^\dagger b$ (Theorems 2.2
and 2.7, Corollary 2.5 for skew-Hermitian $A$). At every step the refinement of $x_t$ is the
orthogonal projection of $x_t$ onto $A\mathcal{K}_t(A, b)$, respectively
$\bar A\mathcal{S}_t(A, b)$ (Propositions 2.4 and 2.9).

The proofs specialize `Numlib.NumericalLinearAlgebra.Krylov.MINRES.Hermitian`,
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.ComplexSymmetric`,
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Pseudoinverse`,
`Numlib.NumericalLinearAlgebra.Krylov.Saunders` and
`Numlib.Analysis.InnerProductSpace.LeastSquares` to the operator `Matrix.toEuclideanLin A` and the
entrywise conjugation `EuclideanSpace.conj`.

## Main definitions

* Algorithm 2.1, `LiuMilzarekRoosta.algorithm_2_1`: the output $\hat x^+$ of the Hermitian
  column, built from the iterates `LiuMilzarekRoosta.minres` and the residual recurrence
  `LiuMilzarekRoosta.minresResidual`; `LiuMilzarekRoosta.algorithm_2_1_cs`: the output of the
  complex-symmetric column, built from `LiuMilzarekRoosta.minresCS` and
  `LiuMilzarekRoosta.minresCSResidual`.
* (2.4) as printed, `LiuMilzarekRoosta.eq_2_4_printed`: the sum in (2.4) is direct for every $t$;
  it is false.

## Main results

* Algorithm 2.1, `LiuMilzarekRoosta.algorithm_2_1_stop`, `LiuMilzarekRoosta.algorithm_2_1_cs_stop`:
  the algorithm stops at the grade; `LiuMilzarekRoosta.algorithm_2_1_eq_pinv`,
  `LiuMilzarekRoosta.algorithm_2_1_cs_eq_pinv`: its output is $A^\dagger b$.
* (2.1), `LiuMilzarekRoosta.eq_2_1`: for Hermitian $A$ and $t \le g$, $x_t$ minimizes
  $\|b - Ax\|$ over $\mathcal{K}_t(A, b)$, and the residual recurrence gives $b - Ax_t$.
* Lemma 2.1, `LiuMilzarekRoosta.lemma_2_1`: the solutions of (1.1) are
  $A^\dagger b + (I - A^\dagger A)y$, equivalently $x^+ + z$ with $z \in \operatorname{Null}(A)$.
* Theorem 2.2, `LiuMilzarekRoosta.theorem_2_2`: the MN refinement for Hermitian systems;
  `LiuMilzarekRoosta.minres_eq_pinv_of_mem_range`: for $b \in \operatorname{Range}(A)$,
  $x_g = A^\dagger b$.
* Remark 2.3, `LiuMilzarekRoosta.remark_2_3`: a least-squares solution in
  $\mathcal{K}_g(A, b)$ is $x^+ + \alpha r$.
* Proposition 2.4, `LiuMilzarekRoosta.proposition_2_4`: the refinement of $x_t$ is the projection
  of $x_t$ onto $A\mathcal{K}_t(A, b)$.
* Corollary 2.5, `LiuMilzarekRoosta.corollary_2_5`: the MN refinement for skew-Hermitian systems.
* (2.4), `LiuMilzarekRoosta.eq_2_4`: $\mathcal{S}_t(A, b) = \mathcal{K}_{t_1}(A\bar A, b) +
  \mathcal{K}_{t_2}(A\bar A, A\bar b)$, direct for $t \le g$;
  `LiuMilzarekRoosta.eq_2_4_counterexample`: the sum is not direct for every $t$.
* Lemma 2.6, `LiuMilzarekRoosta.lemma_2_6`: $r_t = s_t^2 r_{t-1} - \phi_t \bar c_t v_{t+1}$.
* Theorem 2.7, `LiuMilzarekRoosta.theorem_2_7`: the MN refinement for complex-symmetric systems.
* Lemma 2.8, `LiuMilzarekRoosta.lemma_2_8`: $A\bar r_t$ in the Saunders vectors, and the
  orthogonality relations of $r_t$.
* Proposition 2.9, `LiuMilzarekRoosta.proposition_2_9`: the refinement of $x_t$ with $\bar r_t$ is
  the projection of $x_t$ onto $\bar A\mathcal{S}_t(A, b)$.

## Conventions

* $A$ is Hermitian if `A.IsHermitian`, skew-Hermitian if `Aᴴ = -A`, and complex symmetric if
  `Aᵀ = A`; $\bar A$ is `A.map star`. The grade $g$ is `Krylov.grade (Matrix.toEuclideanLin A) b`
  for Hermitian $A$ and `Krylov.saundersGrade EuclideanSpace.conj (Matrix.toEuclideanLin A) b`
  for complex-symmetric $A$.
* The scalars $c_t, s_t, \gamma_t, \delta_t, \delta^{[2]}_t, \epsilon_t, \gamma^{[2]}_t, \tau_t,
  \phi_t$ of the complex-symmetric column are the fields `c`, `s`, `gamma1`, `delta1`, `delta2`,
  `epsilon`, `gamma2`, `tau`, `phi` of `Krylov.csMinres.coeffs EuclideanSpace.conj
  (Matrix.toEuclideanLin A) b t`, and the Saunders vector $v_t$ is
  `Krylov.csMinres.v EuclideanSpace.conj (Matrix.toEuclideanLin A) b t` ($v_0 = 0$). The Hermitian
  column uses `MINRES.c`, …, `MINRES.phi` and `MINRES.v`.
* "$x_t$ minimizes $\|b - Ax\|$ over $\mathcal{K}_t(A, b)$" is
  `Krylov.IsMinResidualIterate (Matrix.toEuclideanLin A) b 0 t x`, and its complex-symmetric
  counterpart over $\mathcal{S}_t(\bar A, \bar b)$ is `Krylov.IsSaundersMinResidualIterate`.

## Implementation notes

* Algorithm 2.1 is formalized by its recurrences, which are total functions of the step $t$; the
  loop and its early returns are replaced by the grade, at which the algorithm stops
  (`LiuMilzarekRoosta.algorithm_2_1_stop`). The two cases of the returned vector are one formula:
  the refinement along $0$ is the identity (`Krylov.mnRefine_zero_left`).
* The refinement formulas are written with $\langle u, x\rangle / \|u\|^2$ and Lean's division by
  $0$; they are `Krylov.mnRefine ℂ u x` (`Krylov.mnRefine_eq`).

## Deviations from the source

* **Algorithm 2.1** (reading). The loop is replaced by its recurrences up to the grade, and the
  output is the refinement of $x_g$ along $r_g$ in both branches.
* **Theorems 2.2 and 2.7, Corollary 2.5** (generalization). They hold for every minimal-residual
  iterate at a step $m \ge g$, not only the final iterate of Algorithm 2.1.
* **Propositions 2.4 and 2.9** (generalization). They hold for every $A$, every $t$ and every
  minimal-residual iterate $x_t$.
* **Equation (2.4)** (correction). The sum of the two Krylov subspaces is direct only for $t$ up to
  the grade; for $A = I_1$, $b = 1$, $t = 2$ both summands are $\mathbb{C}$.
* **Equation (2.4)** (generalization). The sum formula holds for every $A$, not only
  complex-symmetric $A$.
* **Lemma 2.8** (reading). $\gamma_{t+1}$ and $\delta_{t+2}$ are the entries
  $\gamma^{(1)}_{t+1}$, $\delta^{(1)}_{t+2}$ before the reflection, and $v_{g+1} = 0$ is proved.

## Not formalized

* **The Takagi factorization of §2.2.** It is used only in the omitted proof of Theorem 2.7, which
  is replaced by $(\operatorname{range} A)^\perp = \overline{\ker A}$
  (`LinearMap.IsComplexSymmetric.orthogonal_range_eq_map_ker`).
* **The claim of §2.1 on (1.2a)–(1.2c)** for the final iterate, cited from the literature; the
  backbone `Krylov.IsMinResidualIterate.exists_generalizedInverse` gives a $\{2, 3\}$-inverse that
  produces the iterate.
-/

open scoped InnerProductSpace Matrix
open Matrix (toEuclideanLin)

namespace LiuMilzarekRoosta

variable {d : ℕ}

/-! ### Algorithm 2.1 -/

/-- **Algorithm 2.1** of [liu2025obtaining], Hermitian column, the iterates. Let
$A \in \mathbb{C}^{d \times d}$ and $b \in \mathbb{C}^d$. The MINRES iterate $x_t$ is given by
$x_0 = 0$ and
$$d_t = \frac{1}{\gamma^{[2]}_t}\bigl(v_t - \delta^{[2]}_t d_{t-1} - \epsilon_t d_{t-2}\bigr),
\qquad x_t = x_{t-1} + \tau_t d_t,$$
with the Lanczos vectors $v_t$ and the scalars of the loop of Algorithm 2.1 ($d_t = 0$ when
$\gamma^{[2]}_t = 0$).

It is `MINRES.iterate (Matrix.toEuclideanLin A) b t`; the scalars are `MINRES.c`, …,
`MINRES.phi`. -/
noncomputable abbrev minres (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d))
    (t : ℕ) : EuclideanSpace ℂ (Fin d) :=
  MINRES.iterate (toEuclideanLin A) b t

/-- **Algorithm 2.1** of [liu2025obtaining], Hermitian column, the residual recurrence. Let
$A \in \mathbb{C}^{d \times d}$ and $b \in \mathbb{C}^d$. Then $r_0 = b$ and
$$r_t = s_t^2 r_{t-1} - \phi_t c_t v_{t+1} \qquad (t \ge 1),$$
with the Lanczos vectors $v_t$ and the scalars of the loop. For Hermitian $A$ and $t \le g$ it is
the residual $b - Ax_t$ (`LiuMilzarekRoosta.eq_2_1`).

It is `MINRES.qrResidual` with $\rho_0 = b$ and the vectors `MINRES.v`. That recurrence is written
with $\bar c_t$, which is $c_t$ here, since the scalars are real (`MINRES.qr_ofReal`). -/
noncomputable abbrev minresResidual (A : Matrix (Fin d) (Fin d) ℂ)
    (b : EuclideanSpace ℂ (Fin d)) (t : ℕ) : EuclideanSpace ℂ (Fin d) :=
  MINRES.qrResidual (fun j => (MINRES.alpha (toEuclideanLin A) b j : ℂ))
    (MINRES.beta (toEuclideanLin A) b) b (MINRES.v (toEuclideanLin A) b) t

/-- **Algorithm 2.1** of [liu2025obtaining], complex-symmetric column, the iterates. Let
$A \in \mathbb{C}^{d \times d}$ and $b \in \mathbb{C}^d$. The iterate $x_t$ is given by $x_0 = 0$
and
$$d_t = \frac{1}{\gamma^{[2]}_t}\bigl(\bar v_t - \delta^{[2]}_t d_{t-1} - \epsilon_t d_{t-2}\bigr),
\qquad x_t = x_{t-1} + \tau_t d_t,$$
with the Saunders vectors $v_t$ and the scalars of the loop, where $q_t = A\bar v_t$ and
$\tau_t = \bar c_t\phi_{t-1}$.

It is `Krylov.csMinres EuclideanSpace.conj (Matrix.toEuclideanLin A) b t`. -/
noncomputable abbrev minresCS (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d))
    (t : ℕ) : EuclideanSpace ℂ (Fin d) :=
  Krylov.csMinres EuclideanSpace.conj (toEuclideanLin A) b t

/-- **Algorithm 2.1** of [liu2025obtaining], complex-symmetric column, the residual recurrence. Let
$A \in \mathbb{C}^{d \times d}$ and $b \in \mathbb{C}^d$. Then $r_0 = b$ and
$$r_t = s_t^2 r_{t-1} - \phi_t \bar c_t v_{t+1} \qquad (t \ge 1),$$
with the Saunders vectors $v_t$. For $A^\top = A$ and $t \le g$ it is the residual $b - Ax_t$
(`Krylov.sub_apply_csMinres_eq`, Lemma 2.6).

It is `Krylov.csMinresResidual EuclideanSpace.conj (Matrix.toEuclideanLin A) b t`. -/
noncomputable abbrev minresCSResidual (A : Matrix (Fin d) (Fin d) ℂ)
    (b : EuclideanSpace ℂ (Fin d)) (t : ℕ) : EuclideanSpace ℂ (Fin d) :=
  Krylov.csMinresResidual EuclideanSpace.conj (toEuclideanLin A) b t

/-- **Algorithm 2.1** of [liu2025obtaining], Hermitian column, the output. Let
$A \in \mathbb{C}^{d \times d}$ and $b \in \mathbb{C}^d$, let $g$ be the grade of $b$ with respect
to $A$, and let $x_g$ and $r_g$ be the iterate and the residual recurrence of Algorithm 2.1 at $g$.
The output is
$$\hat x^+ = x_g - \frac{\langle r_g, x_g\rangle}{\|r_g\|^2}\, r_g,$$
which is $x_g$ if $r_g = 0$. For Hermitian $A$ it is $A^\dagger b$
(`LiuMilzarekRoosta.algorithm_2_1_eq_pinv`).

**Reading.** The source runs a loop that stops at the first $t$ with $\beta_{t+1} = 0$ or
$\gamma^{[2]}_t = 0$, and returns $x_g$ in the first case and the refinement of $x_g$ in the
second. The loop stops at the grade (`LiuMilzarekRoosta.algorithm_2_1_stop`). In the first case
$\gamma^{[2]}_g \ne 0$, so $b \in \operatorname{Range}(A)$ (`MINRES.residual_grade_eq`) and
$r_g = 0$, where the refinement is $x_g$. So both branches are this one formula.

The grade is `Krylov.grade (Matrix.toEuclideanLin A) b`, and the refinement is
`Krylov.mnRefine ℂ`, the orthogonal projection onto $r_g^\perp$. -/
noncomputable def algorithm_2_1 (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin d) :=
  Krylov.mnRefine ℂ (minresResidual A b (Krylov.grade (toEuclideanLin A) b))
    (minres A b (Krylov.grade (toEuclideanLin A) b))

/-- **Algorithm 2.1** of [liu2025obtaining], complex-symmetric column, the output. Let
$A \in \mathbb{C}^{d \times d}$ and $b \in \mathbb{C}^d$, let $g$ be the Saunders grade of $b$, and
let $x_g$ and $r_g$ be the iterate and the residual recurrence of the complex-symmetric column at
$g$. The output is (2.5),
$$\hat x^+ = x_g - \frac{\langle \bar r_g, x_g\rangle}{\|\bar r_g\|^2}\, \bar r_g,$$
which is $x_g$ if $r_g = 0$. For $A^\top = A$ it is $A^\dagger b$
(`LiuMilzarekRoosta.algorithm_2_1_cs_eq_pinv`).

**Reading.** As for `LiuMilzarekRoosta.algorithm_2_1`, the loop is replaced by the grade
(`LiuMilzarekRoosta.algorithm_2_1_cs_stop`), and both branches of the return are this formula.

The grade is `Krylov.saundersGrade EuclideanSpace.conj (Matrix.toEuclideanLin A) b`. -/
noncomputable def algorithm_2_1_cs (A : Matrix (Fin d) (Fin d) ℂ)
    (b : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  Krylov.mnRefine ℂ
    (EuclideanSpace.conj (minresCSResidual A b
      (Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b)))
    (minresCS A b (Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b))

variable {A : Matrix (Fin d) (Fin d) ℂ} {b : EuclideanSpace ℂ (Fin d)}

/-- **Algorithm 2.1** of [liu2025obtaining], Hermitian column, termination. Let
$A \in \mathbb{C}^{d \times d}$, $b \in \mathbb{C}^d$ and let $g$ be the grade of $b$. For
$1 \le t < g$,
$$\beta_{t+1} \ne 0 \quad\text{and}\quad \gamma^{[2]}_t \ne 0,$$
and $\beta_{g+1} = 0$. So the loop of Algorithm 2.1 runs exactly until $t = g$.

The scalars are `MINRES.beta` and `MINRES.gamma2` of `Matrix.toEuclideanLin A`. No hypothesis on
$A$ is needed. -/
theorem algorithm_2_1_stop :
    (∀ t, 1 ≤ t → t < Krylov.grade (toEuclideanLin A) b →
      MINRES.beta (toEuclideanLin A) b (t + 1) ≠ 0 ∧
        MINRES.gamma2 (toEuclideanLin A) b t ≠ 0) ∧
      MINRES.beta (toEuclideanLin A) b (Krylov.grade (toEuclideanLin A) b + 1) = 0 :=
  ⟨fun _ ht1 ht => ⟨(MINRES.beta_pos_of_le_grade (by omega) ht).ne',
    (MINRES.gamma2_pos_of_lt_grade ht1 ht).ne'⟩, MINRES.beta_grade_add_one _ _⟩

private theorem isComplexSymmetric (hA : Aᵀ = A) :
    (toEuclideanLin A).IsComplexSymmetric EuclideanSpace.conj :=
  (Matrix.isComplexSymmetric_toEuclideanLin_iff A).2 hA

/-- **Algorithm 2.1** of [liu2025obtaining], complex-symmetric column, termination. Let
$A \in \mathbb{C}^{d \times d}$ with $A^\top = A$, $b \in \mathbb{C}^d$, and let $g$ be the Saunders
grade of $b$. For $1 \le t < g$,
$$\beta_{t+1} \ne 0 \quad\text{and}\quad \gamma^{[2]}_t \ne 0,$$
and $\beta_{g+1} = 0$. So the loop of the complex-symmetric column runs exactly until $t = g$.

The scalars are `Krylov.csMinres.beta` and the field `gamma2` of `Krylov.csMinres.coeffs`. -/
theorem algorithm_2_1_cs_stop (hA : Aᵀ = A) :
    (∀ t, 1 ≤ t → t < Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b →
      Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b (t + 1) ≠ 0 ∧
        (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b t).gamma2 ≠ 0) ∧
      Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b
        (Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b + 1) = 0 :=
  ⟨fun _ ht1 ht => ⟨(Krylov.csMinres.beta_pos_of_le_saundersGrade b (by omega) ht).ne',
    ((Krylov.csMinres.tridiagRelation b EuclideanSpace.isConjugation_conj
      (isComplexSymmetric hA)).gamma2_pos ht1 ht).ne'⟩,
    Krylov.csMinres.beta_saundersGrade_add_one _ _ b⟩

/-! ### (2.1) -/

/-- **Equation (2.1)** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ be Hermitian,
$b \in \mathbb{C}^d$, $g$ the grade of $b$, and $t \le g$. Then the iterate $x_t$ of Algorithm 2.1
solves
$$\min_{x \in \mathcal{K}_t(A, b)} \|b - Ax\|^2,$$
and the residual recurrence of Algorithm 2.1 gives its residual: $r_t = b - Ax_t$.

The minimization is `Krylov.IsMinResidualIterate (Matrix.toEuclideanLin A) b 0 t`. The proof
specializes `MINRES.isMinResidualIterate` and `MINRES.residual_eq_qrResidual`. -/
theorem eq_2_1 (hA : A.IsHermitian) {t : ℕ} (ht : t ≤ Krylov.grade (toEuclideanLin A) b) :
    Krylov.IsMinResidualIterate (toEuclideanLin A) b 0 t (minres A b t) ∧
      minresResidual A b t = b - toEuclideanLin A (minres A b t) :=
  ⟨MINRES.isMinResidualIterate (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) ht,
    (MINRES.residual_eq_qrResidual (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) ht).symm⟩

/-! ### Lemma 2.1 -/

private theorem eq_1_1_iff_apply_eq (A : Matrix (Fin d) (Fin d) ℂ)
    (b x : EuclideanSpace ℂ (Fin d)) :
    eq_1_1 A b x ↔ toEuclideanLin A x = toEuclideanLin (A * A.pinv) b := by
  have hp : eq_1_1 A b (toEuclideanLin A.pinv b) :=
    (Matrix.isMinNormLeastSquaresSolution_toEuclideanLin_iff.2 rfl).1
  rw [eq_1_1, hp.isLeastSquaresSolution_iff_sub_mem_ker, LinearMap.mem_ker, map_sub, sub_eq_zero,
    Matrix.toEuclideanLin_mul_apply]

/-- **Lemma 2.1** of [liu2025obtaining], with the display after it. Let
$A \in \mathbb{C}^{d \times d}$ and $b \in \mathbb{C}^d$. Then:
* $x$ solves (1.1) if and only if $x = A^\dagger b + (I_d - A^\dagger A)y$ for some
  $y \in \mathbb{C}^d$;
* every solution $x$ of (1.1) has $Ax = AA^\dagger b$ and $r = b - Ax = (I - AA^\dagger)b$;
* $x$ solves (1.1) if and only if $x = x^+ + z$ for some $z \in \operatorname{Null}(A)$, where
  $x^+ = A^\dagger b$.

$A^\dagger$ is `Matrix.pinv A`, and (1.1) is `LiuMilzarekRoosta.eq_1_1`. The proof uses
`LinearMap.IsLeastSquaresSolution.isLeastSquaresSolution_iff_sub_mem_ker` and the Penrose
conditions. -/
theorem lemma_2_1 (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d)) :
    (∀ x, eq_1_1 A b x ↔
      ∃ y, x = toEuclideanLin A.pinv b + toEuclideanLin (1 - A.pinv * A) y) ∧
    (∀ x, eq_1_1 A b x → toEuclideanLin A x = toEuclideanLin (A * A.pinv) b ∧
      b - toEuclideanLin A x = toEuclideanLin (1 - A * A.pinv) b) ∧
    (∀ x, eq_1_1 A b x ↔
      ∃ z ∈ LinearMap.ker (toEuclideanLin A), x = toEuclideanLin A.pinv b + z) := by
  have hAp : ∀ y, toEuclideanLin A (toEuclideanLin (1 - A.pinv * A) y) = 0 := fun y => by
    rw [← Matrix.toEuclideanLin_mul_apply, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      A.mul_pinv_mul_self, sub_self, map_zero, LinearMap.zero_apply]
  refine ⟨fun x => ⟨fun hx => ⟨x, ?_⟩, ?_⟩, fun x hx => ?_,
    fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have h := (eq_1_1_iff_apply_eq A b x).1 hx
    rw [Matrix.toEuclideanLin_sub_apply, Matrix.toEuclideanLin_one_apply,
      Matrix.toEuclideanLin_mul_apply, h, ← Matrix.toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
      A.pinv_mul_self_mul_pinv]
    abel
  · rintro ⟨y, rfl⟩
    rw [eq_1_1_iff_apply_eq, map_add, hAp, add_zero, Matrix.toEuclideanLin_mul_apply]
  · have h := (eq_1_1_iff_apply_eq A b x).1 hx
    refine ⟨h, ?_⟩
    rw [h, Matrix.toEuclideanLin_sub_apply, Matrix.toEuclideanLin_one_apply]
  · refine ⟨x - toEuclideanLin A.pinv b, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, (eq_1_1_iff_apply_eq A b x).1 hx,
      Matrix.toEuclideanLin_mul_apply, sub_self]
  · rintro ⟨z, hz, rfl⟩
    rw [eq_1_1_iff_apply_eq, map_add, LinearMap.mem_ker.1 hz, add_zero,
      Matrix.toEuclideanLin_mul_apply]

/-! ### Theorem 2.2 -/

/-- The two cases of the refinement. -/
private theorem mnRefine_cases {u x y : EuclideanSpace ℂ (Fin d)}
    (h : Krylov.mnRefine ℂ u x = y) :
    (u = 0 → x = y) ∧
      (u ≠ 0 → x - (⟪u, x⟫_ℂ / ((‖u‖ ^ 2 : ℝ) : ℂ)) • u = y) := by
  refine ⟨fun hu => ?_, fun _ => ?_⟩
  · rwa [hu, Krylov.mnRefine_zero_left] at h
  · rwa [Krylov.mnRefine_eq] at h

/-- **Theorem 2.2** of [liu2025obtaining] (MN refinement for Hermitian systems). Let
$A \in \mathbb{C}^{d \times d}$ be Hermitian, $b \in \mathbb{C}^d$, $g$ the grade of $b$, $m \ge g$,
and let $x$ minimize $\|b - Ax\|$ over $\mathcal{K}_m(A, b)$, with residual $r = b - Ax$.
1. If $r = 0$, then $x = A^\dagger b$.
2. If $r \ne 0$, then the MN refinement (2.2) is the pseudoinverse solution:
   $$\hat x^+ = x - \frac{\langle r, x\rangle}{\|r\|^2}\, r = A^\dagger b.$$

**Generalization.** The source states this for the final iterate $x_g$ of Algorithm 2.1; it holds
for every minimal-residual iterate at every step $m \ge g$. The final iterate is one by
`LiuMilzarekRoosta.eq_2_1`.

The minimization is `Krylov.IsMinResidualIterate (Matrix.toEuclideanLin A) b 0 m x`. The proof
specializes `Krylov.IsMinResidualIterate.isMinNormLeastSquaresSolution_mnRefine`. -/
theorem theorem_2_2 (hA : A.IsHermitian) {m : ℕ} (hm : Krylov.grade (toEuclideanLin A) b ≤ m)
    {x : EuclideanSpace ℂ (Fin d)} (hx : Krylov.IsMinResidualIterate (toEuclideanLin A) b 0 m x) :
    (b - toEuclideanLin A x = 0 → x = toEuclideanLin A.pinv b) ∧
      (b - toEuclideanLin A x ≠ 0 →
        x - (⟪b - toEuclideanLin A x, x⟫_ℂ /
            ((‖b - toEuclideanLin A x‖ ^ 2 : ℝ) : ℂ)) •
          (b - toEuclideanLin A x) = toEuclideanLin A.pinv b) :=
  mnRefine_cases (Matrix.isMinNormLeastSquaresSolution_toEuclideanLin_iff.1
    (hx.isMinNormLeastSquaresSolution_mnRefine (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hm))

/-- **Algorithm 2.1** of [liu2025obtaining], Hermitian column, the output line. Let
$A \in \mathbb{C}^{d \times d}$ be Hermitian and $b \in \mathbb{C}^d$. Then the output of
Algorithm 2.1 is the pseudoinverse solution:
$$\hat x^+ = A^\dagger b.$$
This is Theorem 2.2 for the final iterate. -/
theorem algorithm_2_1_eq_pinv (hA : A.IsHermitian) :
    algorithm_2_1 A b = toEuclideanLin A.pinv b := by
  obtain ⟨hx, hr⟩ := eq_2_1 hA (b := b) le_rfl
  rw [algorithm_2_1, hr]
  exact Matrix.isMinNormLeastSquaresSolution_toEuclideanLin_iff.1
    (hx.isMinNormLeastSquaresSolution_mnRefine (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) le_rfl)

/-- **Section 2.1** of [liu2025obtaining], the claim after (2.1). Let
$A \in \mathbb{C}^{d \times d}$ be Hermitian and $b \in \operatorname{Range}(A)$, and let $g$ be the
grade of $b$. Then the final MINRES iterate is the pseudoinverse solution:
$$x_g = A^\dagger b.$$

The source cites this from the literature. Here $r_g = 0$
(`MINRES.residual_grade_eq_zero_iff_mem_range`), and the claim is case 1 of
`LiuMilzarekRoosta.theorem_2_2`. -/
theorem minres_eq_pinv_of_mem_range (hA : A.IsHermitian)
    (hb : b ∈ LinearMap.range (toEuclideanLin A)) :
    minres A b (Krylov.grade (toEuclideanLin A) b) = toEuclideanLin A.pinv b := by
  have h0 := (MINRES.residual_grade_eq_zero_iff_mem_range
    (Matrix.isSymmetric_toEuclideanLin_iff.2 hA)).2 hb
  exact (theorem_2_2 hA le_rfl (eq_2_1 hA le_rfl).1).1 h0

/-! ### Remark 2.3 and Proposition 2.4 -/

/-- **Remark 2.3** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ be Hermitian,
$b \in \mathbb{C}^d$, $g$ the grade of $b$, and let $x$ be a solution of (1.1) with
$x \in \mathcal{K}_g(A, b)$. Then for some $\alpha \in \mathbb{C}$
$$x = x^+ + \alpha r, \qquad r = b - Ax, \quad x^+ = A^\dagger b.$$

The proof specializes `Krylov.sub_mem_span_residual_of_mem_fullSubspace`, with
$\mathcal{K}_g(A, b)$ the full Krylov space (`Krylov.subspace_grade_eq_fullSubspace`). -/
theorem remark_2_3 (hA : A.IsHermitian) {x : EuclideanSpace ℂ (Fin d)} (hx : eq_1_1 A b x)
    (hxK : x ∈ Krylov.subspace (toEuclideanLin A) b (Krylov.grade (toEuclideanLin A) b)) :
    ∃ α : ℂ, x = toEuclideanLin A.pinv b + α • (b - toEuclideanLin A x) := by
  rw [Krylov.subspace_grade_eq_fullSubspace] at hxK
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1
    (Krylov.sub_mem_span_residual_of_mem_fullSubspace (Matrix.isSymmetric_toEuclideanLin_iff.2 hA)
      hx hxK (Matrix.isMinNormLeastSquaresSolution_toEuclideanLin_iff.2 rfl))
  exact ⟨α, by rw [hα]; abel⟩

/-- **Proposition 2.4** of [liu2025obtaining], with (2.3). Let $A \in \mathbb{C}^{d \times d}$,
$b \in \mathbb{C}^d$, $t \in \mathbb{N}$, and let $x_t$ minimize $\|b - Ax\|$ over
$\mathcal{K}_t(A, b)$, with residual $r_t = b - Ax_t$. Then
$$\hat x^\natural_t = x_t - \frac{\langle r_t, x_t\rangle}{\|r_t\|^2}\, r_t
  = P_{A\mathcal{K}_t(A, b)}\, x_t,$$
the orthogonal projection of $x_t$ onto $A\mathcal{K}_t(A, b)$. If $r_t = 0$, the left side is
$x_t$.

**Generalization.** The source states this for the MINRES iterate with Hermitian $A$ and $t \le g$;
no hypothesis on $A$ or $t$ is needed. The MINRES iterate is a minimal-residual iterate by
`LiuMilzarekRoosta.eq_2_1`.

The projection is `Submodule.starProjection` of the image of `Krylov.subspace` under
`Matrix.toEuclideanLin A`. The proof specializes
`Krylov.IsMinResidualIterate.mnRefine_eq_starProjection`. -/
theorem proposition_2_4 {t : ℕ} {x : EuclideanSpace ℂ (Fin d)}
    (hx : Krylov.IsMinResidualIterate (toEuclideanLin A) b 0 t x) :
    x - (⟪b - toEuclideanLin A x, x⟫_ℂ / ((‖b - toEuclideanLin A x‖ ^ 2 : ℝ) : ℂ)) •
        (b - toEuclideanLin A x) =
      ((Krylov.subspace (toEuclideanLin A) b t).map (toEuclideanLin A)).starProjection x := by
  exact (Krylov.mnRefine_eq (𝕜 := ℂ) _ x).symm.trans hx.mnRefine_eq_starProjection

/-! ### Corollary 2.5 -/

/-- **Corollary 2.5** of [liu2025obtaining] (MN refinement for skew-Hermitian systems). Let
$A \in \mathbb{C}^{d \times d}$ be skew-Hermitian, $A^* = -A$, let $b \in \mathbb{C}^d$, let $g$ be
the grade of $ib$ with respect to $iA$, let $m \ge g$, and let $x$ minimize $\|ib - iAx\|$ over
$\mathcal{K}_m(iA, ib)$, with $r = ib - iAx$. Then $(iA)^\dagger(ib) = A^\dagger b$, and:
1. if $r = 0$, then $x = A^\dagger b$;
2. if $r \ne 0$, then $x - \frac{\langle r, x\rangle}{\|r\|^2}\, r = A^\dagger b$.

**Generalization.** As in `LiuMilzarekRoosta.theorem_2_2`, $x$ is any minimal-residual iterate at a
step $m \ge g$, not only the final iterate of Algorithm 2.1 on $(iA, ib)$.

The proof shows that $iA$ is Hermitian, applies `LiuMilzarekRoosta.theorem_2_2`, and uses
$(iA)^\dagger = -iA^\dagger$ (`Matrix.pinv_smul`). -/
theorem corollary_2_5 (hA : Aᴴ = -A) {m : ℕ}
    (hm : Krylov.grade (toEuclideanLin (Complex.I • A)) (Complex.I • b) ≤ m)
    {x : EuclideanSpace ℂ (Fin d)}
    (hx : Krylov.IsMinResidualIterate (toEuclideanLin (Complex.I • A)) (Complex.I • b) 0 m x) :
    toEuclideanLin (Complex.I • A).pinv (Complex.I • b) = toEuclideanLin A.pinv b ∧
    (Complex.I • b - toEuclideanLin (Complex.I • A) x = 0 → x = toEuclideanLin A.pinv b) ∧
      (Complex.I • b - toEuclideanLin (Complex.I • A) x ≠ 0 →
        x - (⟪Complex.I • b - toEuclideanLin (Complex.I • A) x, x⟫_ℂ /
            ((‖Complex.I • b - toEuclideanLin (Complex.I • A) x‖ ^ 2 : ℝ) : ℂ)) •
          (Complex.I • b - toEuclideanLin (Complex.I • A) x) = toEuclideanLin A.pinv b) := by
  have hpinv :
      toEuclideanLin (Complex.I • A).pinv (Complex.I • b) = toEuclideanLin A.pinv b := by
    rw [Matrix.pinv_smul, Matrix.toEuclideanLin_smul_apply, map_smul, smul_smul,
      inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
  have hH : (Complex.I • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA, Complex.star_def, Complex.conj_I,
      smul_neg, neg_smul, neg_neg]
  rw [← hpinv]
  exact ⟨rfl, theorem_2_2 hH hm hx⟩

/-! ### The Saunders subspace (2.4) -/

/-- $T^2 = A\bar A$. -/
private theorem saundersSq_eq (A : Matrix (Fin d) (Fin d) ℂ) :
    (((toEuclideanLin A ∘ₛₗ EuclideanSpace.conj) ∘ₛₗ
        (toEuclideanLin A ∘ₛₗ EuclideanSpace.conj) :
      EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d))) =
      toEuclideanLin (A * A.map star) := by
  ext1 x
  simp only [LinearMap.comp_apply, Matrix.toEuclideanLin_mul_apply,
    EuclideanSpace.conj_toEuclideanLin_conj]

/-- **Equation (2.4)** of [liu2025obtaining] (the Saunders subspace). Let
$A \in \mathbb{C}^{d \times d}$, $b \in \mathbb{C}^d$, $t \in \mathbb{N}$, and
$t_1 = \lceil t/2\rceil$, $t_2 = \lfloor t/2\rfloor$. Then
$$\mathcal{S}_t(A, b) = \mathcal{K}_{t_1}(A\bar A, b) + \mathcal{K}_{t_2}(A\bar A, A\bar b),$$
and if $t \le g$, the Saunders grade of $b$, the two summands intersect in $0$, so the sum is
direct.

**Correction.** The source writes $\oplus$, the direct sum, for every $t$. Beyond the grade the sum
need not be direct: `LiuMilzarekRoosta.eq_2_4_counterexample` refutes
`LiuMilzarekRoosta.eq_2_4_printed`.

**Generalization.** The source considers complex-symmetric $A$; the statement holds for every $A$.

$\mathcal{S}_t(A, b)$ is
`Krylov.saundersSubspace EuclideanSpace.conj (Matrix.toEuclideanLin A) b t`, $\bar A$ is
`A.map star`, $t_1$ is `(t + 1) / 2` and $t_2$ is `t / 2`. The proof specializes
`Krylov.saundersSubspace_eq_sup` and `Krylov.disjoint_subspace_of_le_saundersGrade`, with
$x \mapsto A\overline{A\bar x} = A\bar A x$. -/
theorem eq_2_4 (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d)) (t : ℕ) :
    Krylov.saundersSubspace EuclideanSpace.conj (toEuclideanLin A) b t =
      Krylov.subspace (toEuclideanLin (A * A.map star)) b ((t + 1) / 2) ⊔
        Krylov.subspace (toEuclideanLin (A * A.map star))
          (toEuclideanLin A (EuclideanSpace.conj b)) (t / 2) ∧
    (t ≤ Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b →
      Disjoint (Krylov.subspace (toEuclideanLin (A * A.map star)) b ((t + 1) / 2))
        (Krylov.subspace (toEuclideanLin (A * A.map star))
          (toEuclideanLin A (EuclideanSpace.conj b)) (t / 2))) := by
  rw [← saundersSq_eq]
  exact ⟨Krylov.saundersSubspace_eq_sup _ _ _ t,
    fun ht => Krylov.disjoint_subspace_of_le_saundersGrade _ _ _ ht⟩

/-- **Equation (2.4)** of [liu2025obtaining] as printed: for every $d$, every complex-symmetric
$A \in \mathbb{C}^{d \times d}$, every $b \in \mathbb{C}^d$ and every $t$, the sum
$\mathcal{K}_{t_1}(A\bar A, b) + \mathcal{K}_{t_2}(A\bar A, A\bar b)$ is direct, with
$t_1 = \lceil t/2\rceil$ and $t_2 = \lfloor t/2\rfloor$.

This proposition is false (`LiuMilzarekRoosta.eq_2_4_counterexample`); the sum is direct for $t$ up
to the grade (`LiuMilzarekRoosta.eq_2_4`). -/
def eq_2_4_printed : Prop :=
  ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d)) (t : ℕ),
    Aᵀ = A →
    Disjoint (Krylov.subspace (toEuclideanLin (A * A.map star)) b ((t + 1) / 2))
      (Krylov.subspace (toEuclideanLin (A * A.map star))
        (toEuclideanLin A (EuclideanSpace.conj b)) (t / 2))

/-- **Equation (2.4)** of [liu2025obtaining], counterexample. Take $d = 1$, $A = (1)$, $b = (1)$
and $t = 2$. Then $A^\top = A$ and
$$\mathcal{K}_1(A\bar A, b) = \mathcal{K}_1(A\bar A, A\bar b) = \mathbb{C},$$
so the sum in (2.4) is not direct, and `LiuMilzarekRoosta.eq_2_4_printed` is false. Here the
Saunders grade is $1 < t$. -/
theorem eq_2_4_counterexample : ¬ eq_2_4_printed := by
  intro h
  have hb : EuclideanSpace.conj (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) =
      EuclideanSpace.single 0 1 := by
    ext i
    simp
  have h1 := h 1 1 (EuclideanSpace.single 0 1) 2 (by simp)
  simp only [Nat.reduceAdd, Nat.reduceDiv, Krylov.subspace_one, hb,
    Matrix.toEuclideanLin_one, LinearMap.id_apply] at h1
  have := (Submodule.disjoint_def.1 h1) _ (Submodule.mem_span_singleton_self _)
    (Submodule.mem_span_singleton_self _)
  simp at this

/-! ### Complex-symmetric systems -/

/-- **Lemma 2.6** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ with $A^\top = A$,
$b \in \mathbb{C}^d$, $g$ the Saunders grade of $b$, and $1 \le t \le g$. The residuals
$r_t = b - Ax_t$ of the complex-symmetric column of Algorithm 2.1 satisfy
$$r_t = s_t^2 r_{t-1} - \phi_t \bar c_t v_{t+1}.$$

The vectors $v_t$ are `Krylov.csMinres.v`, and $s_t$, $\phi_t$, $c_t$ are fields of
`Krylov.csMinres.coeffs`. The proof is `Krylov.sub_apply_csMinres_eq` with
`Krylov.csMinresResidual_succ`. -/
theorem lemma_2_6 (hA : Aᵀ = A) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : t ≤ Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b) :
    b - toEuclideanLin A (minresCS A b t) =
      ((Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b t).s : ℂ) ^ 2 •
          (b - toEuclideanLin A (minresCS A b (t - 1))) -
        (((Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b t).phi : ℂ) *
          starRingEnd ℂ (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b t).c) •
          Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b (t + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin d)
  rw [Nat.add_sub_cancel, Krylov.sub_apply_csMinres_eq hC (isComplexSymmetric hA) ht,
    Krylov.sub_apply_csMinres_eq hC (isComplexSymmetric hA) (by omega),
    Krylov.csMinresResidual_succ]
  rfl

/-- **Theorem 2.7** of [liu2025obtaining] (MN refinement for complex-symmetric systems). Let
$A \in \mathbb{C}^{d \times d}$ with $A^\top = A$, $b \in \mathbb{C}^d$, $g$ the Saunders grade of
$b$, $m \ge g$, and let $x$ minimize $\|b - Ax\|$ over $\mathcal{S}_m(\bar A, \bar b)$, with
residual $r = b - Ax$.
1. If $r = 0$, then $x = A^\dagger b$.
2. If $r \ne 0$, then the MN refinement (2.5) is the pseudoinverse solution:
   $$\hat x^+ = x - \frac{\langle \bar r, x\rangle}{\|\bar r\|^2}\, \bar r = A^\dagger b.$$

**Generalization.** The source states this for the final iterate $x_g$ of Algorithm 2.1; it holds
for every complex-symmetric minimal-residual iterate at every step $m \ge g$. The final iterate is
one by `Krylov.isSaundersMinResidualIterate_csMinres`.

The minimization is `Krylov.IsSaundersMinResidualIterate EuclideanSpace.conj
(Matrix.toEuclideanLin A) b m x`, over the conjugate of $\mathcal{S}_m(A, b)$. The source omits the
proof, which would use the Takagi factorization. The proof specializes
`Krylov.IsSaundersMinResidualIterate.isMinNormLeastSquaresSolution_mnRefine`, which uses
$(\operatorname{range} A)^\perp = \overline{\ker A}$ instead. -/
theorem theorem_2_7 (hA : Aᵀ = A) {m : ℕ}
    (hm : Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b ≤ m)
    {x : EuclideanSpace ℂ (Fin d)}
    (hx : Krylov.IsSaundersMinResidualIterate EuclideanSpace.conj (toEuclideanLin A) b m x) :
    (b - toEuclideanLin A x = 0 → x = toEuclideanLin A.pinv b) ∧
      (b - toEuclideanLin A x ≠ 0 →
        x - (⟪EuclideanSpace.conj (b - toEuclideanLin A x), x⟫_ℂ /
            ((‖EuclideanSpace.conj (b - toEuclideanLin A x)‖ ^ 2 : ℝ) : ℂ)) •
          EuclideanSpace.conj (b - toEuclideanLin A x) = toEuclideanLin A.pinv b) := by
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin d)
  obtain ⟨h1, h2⟩ := mnRefine_cases (Matrix.isMinNormLeastSquaresSolution_toEuclideanLin_iff.1
    (hx.isMinNormLeastSquaresSolution_mnRefine hC (isComplexSymmetric hA) hm))
  refine ⟨fun hr => h1 (by rw [hr, map_zero]), fun hr => h2 fun h0 => hr ?_⟩
  rwa [← map_zero EuclideanSpace.conj, hC.apply_eq_apply_iff] at h0

/-- **Algorithm 2.1** of [liu2025obtaining], complex-symmetric column, the output line. Let
$A \in \mathbb{C}^{d \times d}$ with $A^\top = A$ and $b \in \mathbb{C}^d$. Then the output of the
complex-symmetric column of Algorithm 2.1 is the pseudoinverse solution:
$$\hat x^+ = A^\dagger b.$$
This is Theorem 2.7 for the final iterate. -/
theorem algorithm_2_1_cs_eq_pinv (hA : Aᵀ = A) :
    algorithm_2_1_cs A b = toEuclideanLin A.pinv b := by
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin d)
  rw [algorithm_2_1_cs, minresCSResidual,
    ← Krylov.sub_apply_csMinres_eq hC (isComplexSymmetric hA) le_rfl]
  exact Matrix.isMinNormLeastSquaresSolution_toEuclideanLin_iff.1
    ((Krylov.isSaundersMinResidualIterate_csMinres hC (isComplexSymmetric hA)
      le_rfl).isMinNormLeastSquaresSolution_mnRefine hC (isComplexSymmetric hA) le_rfl)

/-- The conjugate of the Saunders subspace. -/
private theorem map_conj_saundersSubspace (A : Matrix (Fin d) (Fin d) ℂ)
    (b : EuclideanSpace ℂ (Fin d)) (t : ℕ) :
    (Krylov.saundersSubspace EuclideanSpace.conj (toEuclideanLin A) b t).map
        EuclideanSpace.conj =
      Krylov.saundersSubspace EuclideanSpace.conj (toEuclideanLin (A.map star))
        (EuclideanSpace.conj b) t := by
  have hsc : Function.Semiconj EuclideanSpace.conj
      (toEuclideanLin A ∘ₛₗ EuclideanSpace.conj)
      (toEuclideanLin (A.map star) ∘ₛₗ EuclideanSpace.conj) := fun x => by
    simp only [LinearMap.comp_apply, EuclideanSpace.conj_toEuclideanLin_conj,
      EuclideanSpace.isConjugation_conj.apply_apply]
  rw [Krylov.saundersSubspace, Krylov.saundersSubspace, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i
  exact hsc.iterate_right i b

/-- $C A C \mathcal S = \bar A \mathcal S$. -/
private theorem map_conj_map_map_conj (A : Matrix (Fin d) (Fin d) ℂ)
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    ((K.map EuclideanSpace.conj).map (toEuclideanLin A)).map EuclideanSpace.conj =
      K.map (toEuclideanLin (A.map star)) := by
  ext x
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    exact ⟨w, hw, (EuclideanSpace.conj_toEuclideanLin_conj A w).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, EuclideanSpace.conj_toEuclideanLin_conj A w⟩

/-- **Lemma 2.8** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ with $A^\top = A$,
$b \in \mathbb{C}^d$, $g$ the Saunders grade of $b$, and $0 \le t \le g$. Let $x_i$ be the iterates
of the complex-symmetric column of Algorithm 2.1 and $r_t = b - Ax_t$. Then
$$A\bar r_t = \phi_t\bigl(\gamma_{t+1} v_{t+1} + \delta_{t+2} v_{t+2}\bigr), \qquad
\langle \bar x_i, A\bar r_t\rangle = 0 \quad (0 \le i \le t), \qquad
r_t \perp A\mathcal{S}_t(\bar A, \bar b),$$
and $v_{g+1} = 0$.

**Reading.** The entries $\gamma_{t+1}$ and $\delta_{t+2}$ are those of Algorithm 2.1 before the
reflection, the fields `gamma1` and `delta1` of `Krylov.csMinres.coeffs`. The source assumes
$v_{g+1} = 0$; here it is a property of the Saunders vectors.

The proof specializes `Krylov.apply_conj_csMinresResidual`,
`Krylov.inner_conj_csMinres_apply_conj_csMinresResidual` and
`Krylov.IsSaundersMinResidualIterate.residual_mem_orthogonal`, with
$\overline{\mathcal{S}_t(A, b)} = \mathcal{S}_t(\bar A, \bar b)$. -/
theorem lemma_2_8 (hA : Aᵀ = A) {t : ℕ}
    (ht : t ≤ Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b) :
    toEuclideanLin A (EuclideanSpace.conj (b - toEuclideanLin A (minresCS A b t))) =
        ((Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b t).phi : ℂ) •
          ((Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (t + 1)).gamma1 •
              Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b (t + 1) +
            (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (t + 2)).delta1 •
              Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b (t + 2)) ∧
      (∀ i ≤ t, ⟪EuclideanSpace.conj (minresCS A b i),
        toEuclideanLin A (EuclideanSpace.conj (b - toEuclideanLin A (minresCS A b t)))⟫_ℂ =
          0) ∧
      b - toEuclideanLin A (minresCS A b t) ∈
        ((Krylov.saundersSubspace EuclideanSpace.conj (toEuclideanLin (A.map star))
          (EuclideanSpace.conj b) t).map (toEuclideanLin A))ᗮ ∧
      Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b
        (Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b + 1) = 0 := by
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin d)
  have hr := Krylov.sub_apply_csMinres_eq hC (isComplexSymmetric hA) ht
  refine ⟨?_, fun i hi => ?_, ?_, Krylov.csMinres.v_saundersGrade_add_one _ _ b⟩
  · rw [hr]
    exact Krylov.apply_conj_csMinresResidual hC (isComplexSymmetric hA) t
  · rw [hr]
    exact Krylov.inner_conj_csMinres_apply_conj_csMinresResidual hC (isComplexSymmetric hA) hi
  · rw [← map_conj_saundersSubspace]
    exact (Krylov.isSaundersMinResidualIterate_csMinres hC (isComplexSymmetric hA)
      ht).residual_mem_orthogonal

/-- **Proposition 2.9** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$,
$b \in \mathbb{C}^d$, $t \in \mathbb{N}$, and let $x_t$ minimize $\|b - Ax\|$ over
$\mathcal{S}_t(\bar A, \bar b)$, with residual $r_t = b - Ax_t$. Then
$$\hat x^\natural_t = x_t - \frac{\langle \bar r_t, x_t\rangle}{\|\bar r_t\|^2}\, \bar r_t
  = P_{\bar A\mathcal{S}_t(A, b)}\, x_t,$$
the orthogonal projection of $x_t$ onto $\bar A\mathcal{S}_t(A, b)$. If $r_t = 0$, the left side is
$x_t$.

**Generalization.** The source states this for the iterate of Algorithm 2.1 with $A^\top = A$ and
$t \le g$; no hypothesis on $A$ or $t$ is needed. That iterate is a complex-symmetric
minimal-residual iterate by `Krylov.isSaundersMinResidualIterate_csMinres`.

The minimization is `Krylov.IsSaundersMinResidualIterate`. The proof specializes
`Krylov.IsSaundersMinResidualIterate.mnRefine_conj_eq_starProjection`, with
$\overline{A\,\overline{\mathcal{S}_t(A, b)}} = \bar A\mathcal{S}_t(A, b)$. -/
theorem proposition_2_9 {t : ℕ} {x : EuclideanSpace ℂ (Fin d)}
    (hx : Krylov.IsSaundersMinResidualIterate EuclideanSpace.conj (toEuclideanLin A) b t x) :
    x - (⟪EuclideanSpace.conj (b - toEuclideanLin A x), x⟫_ℂ /
        ((‖EuclideanSpace.conj (b - toEuclideanLin A x)‖ ^ 2 : ℝ) : ℂ)) •
        EuclideanSpace.conj (b - toEuclideanLin A x) =
      ((Krylov.saundersSubspace EuclideanSpace.conj (toEuclideanLin A) b t).map
        (toEuclideanLin (A.map star))).starProjection x := by
  simp only [← map_conj_map_map_conj]
  exact (Krylov.mnRefine_eq (𝕜 := ℂ) _ x).symm.trans
    (hx.mnRefine_conj_eq_starProjection EuclideanSpace.isConjugation_conj)

end LiuMilzarekRoosta
