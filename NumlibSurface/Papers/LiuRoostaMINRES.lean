/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.Singular

set_option linter.style.longLine false in
/-!
# Liu and Roosta, *MINRES: from negative curvature detection to monotonicity properties*

This library formalizes the mathematical results of the paper [liu2022minres] by Y. Liu and
F. Roosta (SIAM J. Optim. 32(4), 2022). For a real symmetric, possibly indefinite or singular
$A \in \mathbb{R}^{d \times d}$ and $b \in \mathbb{R}^d$, the paper studies MINRES from $x_0 = 0$
(Algorithm 2.1, with the QR recurrence of Paige and Saunders [paige1975solution] in the form of
[choi2006iterative]). It shows that the readily available quantity $c_{k-1}\gamma^{(1)}_k$
detects nonpositive curvature: if $c_{k-1}\gamma^{(1)}_k \ge 0$ then $r_{k-1}$ is an NPC
direction, and as long as this never happens $T_k \succ 0$ (Theorem 3.3) and, under a condition
on the grade, $A \succeq 0$ (Theorem 3.5). Before NPC is detected, the iterates have CG-like
monotonicity properties: $\langle x_k, b\rangle > \langle x_k, Ax_k\rangle$, the quadratic model
decreases and $\|x_k\|$ increases (Theorems 3.8 and 3.11). The proofs specialize the backbone
modules `Numlib.NumericalLinearAlgebra.Krylov.MINRES.Basic` (the recurrences and the QR
factorization (2.5)), `Numlib.NumericalLinearAlgebra.Krylov.MINRES.Residual` and
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Hermitian` (the Lanczos instance, minimal-residual
property, (3.2)),
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.NonpositiveCurvature` (§3.1, Lemma A.1),
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Minors` (Theorem 3.7, Lemma A.4) and
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Monotonicity` (§3.2, Lemmas A.3, A.5–A.8), on top of
the Lanczos and minimal-residual theory in `Numlib.NumericalLinearAlgebra.Krylov.Lanczos`,
`Numlib.NumericalLinearAlgebra.Krylov.LanczosTridiag`, `Numlib.NumericalLinearAlgebra.Krylov.IterateSpec`,
`Numlib.NumericalLinearAlgebra.Krylov.Hessenberg` and `Numlib.NumericalLinearAlgebra.Krylov.Singular`.

## Coverage

The paper has 2 definitions (1.2, 1.3), 1 algorithm (2.1), 5 theorems (3.3, 3.5, 3.7, 3.8,
3.11), 9 lemmas (3.1, 3.4, A.1, A.3–A.8) and 9 remarks (1.1, 1.4, 2.1, 3.2, 3.6, 3.9, 3.10, 3.12,
A.2). All of them except Remarks 1.1 and 2.1 are formalized, together with the displays
(2.1)–(2.5), (3.1)–(3.8) and (A.1), and the unnumbered claims of §2 ($\|r_k\| = \phi_k$) and
after (3.4) ($p_{(k,l)} > 0$). Statements printed with a false range are stated as printed,
refuted by an explicit counterexample, and proved in corrected form. Not formalized: §4 (numerical experiments) and
(4.1); Remarks 1.1 and 2.1, which make no mathematical claim (the library fixes $x_0 = 0$, and the
early NPC return is optional); Properties (I)–(V) of §1, which are informal previews of Theorems
3.3, 3.5, 3.8 and 3.11; the proof-internal displays (A.2)–(A.9), which are steps of the proof of
(3.7).

## Contents

| Source | Module | Subject |
|---|---|---|
| §1 Introduction | `Section01` | Definitions 1.2–1.3, Remark 1.4 |
| §2 MINRES: Review | `Section02` | (2.1)–(2.5), Algorithm 2.1, $\|r_k\| = \phi_k$ |
| §3 MINRES: Main properties | `Section03` | index of §3.1–§3.2 |
| §3.1 Nonpositive curvature detection | `Section03.NonpositiveCurvature` | Lemma 3.1, (3.2)–(3.3), Remark 3.2, Theorem 3.3, Lemma 3.4, Theorem 3.5, Remark 3.6, (3.4)–(3.7), Theorem 3.7 |
| §3.2 Monotonicity properties | `Section03.Monotonicity` | Theorem 3.8, Remarks 3.9–3.10, Theorem 3.11, Remark 3.12 |
| Appendix A | `AppendixA` | Lemma A.1, Remark A.2, Lemmas A.3–A.8 |

## Conventions

* Theorem 3.11 (c) is `LiuRoostaMINRES.theorem_3_11_c`, equation (3.1c) is
  `LiuRoostaMINRES.eq_3_1_c`, and a statement printed in the source that is false is
  `LiuRoostaMINRES.<name>_printed`, with its refutation `LiuRoostaMINRES.<name>_counterexample`.
  All declarations are in the namespace `LiuRoostaMINRES`.
* $A$ is `A : Matrix (Fin d) (Fin d) ℝ` with `A.IsHermitian`, acting by
  `Matrix.toEuclideanLin A` on `EuclideanSpace ℝ (Fin d)`; $b \ne 0$.
* Indices are those of the paper (1-based Lanczos vectors, $c_0 = -1$, $s_0 = 0$,
  $\phi_0 = \tau_0 = \beta_1$). The scalars and vectors of Algorithm 2.1 are the backbone
  definitions `MINRES.c`, `MINRES.s`, `MINRES.gamma1`, …, `MINRES.iterate`, `MINRES.residual`
  applied to `Matrix.toEuclideanLin A`, used directly without surface abbreviations; they are
  total functions of $k$, and the early returns of Algorithm 2.1 are modelled by
  `LiuRoostaMINRES.algorithm_2_1`.
* $g$ is `Krylov.grade (Matrix.toEuclideanLin A) b`; $T_k$ is `Lanczos.tridiag`.
* "The NPC condition (3.3) has not been detected for $1 \le k \le \ell$" is
  `MINRES.PosCurvaturePrefix _ b ℓ`.

## Deviations from the source

* **"As long as the NPC condition has not been detected for $1 \le k < g$"** (Theorems 3.8,
  3.11, Lemmas A.3, A.5–A.8; "$2 \le k \le g$" in Theorem 3.7, "$1 \le k \le g$" in Lemma A.1)
  (reading). The library reads the hypothesis of the statement about iteration $k$ as "not
  detected in iterations $1, \dots, k$", which is how the proofs use it, and which is weaker than
  "not detected in any iteration before $g$". The extensions to $k = g$ (Remarks 3.10(i), 3.12(i),
  and the "Furthermore" parts of Lemmas A.3–A.8) are the same statements with $k = g$: the prefix
  hypothesis at $g$ forces $\gamma^{(2)}_g \ne 0$, i.e. $b \in \operatorname{range} A$.
* **Theorem 3.11 (a)–(b), $\|x\|_A$** (reading). The paper writes $\|x\|_A$ for $x^\top A x$
  (§1) but uses $\|x\|_A^2 = x^\top A x$ in the proof. Since $A$ may be indefinite, the library
  states the results for the quadratic form $(x^\star - x)^\top A (x^\star - x)$. This form
  does not depend on the choice of the solution $x^\star$, but it can be negative (for
  $A = \operatorname{diag}(1, -1)$, $b = (1, 0.9)$ it is $0.19$ at $x_0$ and about $-0.19$ at
  $x_1$), so it is neither a norm nor the square of one.
* **Remark 3.10 (ii)** (correction). The displayed chain ends with
  $x_{g-1}^\top r_{g-1} > 0$, which fails for $g = 1$ ($x_0 = 0$); see
  `remark_3_10_ii_counterexample` ($d = 1$, $A = 0$, $b = 1$). The corrected statement
  `remark_3_10_ii` assumes $g \ge 2$.
* **Lemma A.1, (A.1d)** (correction). As printed $\delta^{(2)}_k > 0$ and $\epsilon_k > 0$ for all
  $1 \le k \le g$, but $\delta^{(2)}_1 = 0$ and $\epsilon_1 = \epsilon_2 = 0$ always; see
  `lemma_A_1_d_counterexample` ($d = 1$, $A = 1$, $b = 1$). The corrected `lemma_A_1_d` uses the
  ranges of the proof: $\delta^{(2)}_k > 0$ for $k \ge 2$ and $\epsilon_k > 0$ for $k \ge 3$.
* **Lemma A.1, (A.1b)** (typo). $|c_t|$ is read as $|c_k|$.
* **Theorem 3.3** (generalization). The proof in the backbone needs no case analysis and no bound
  $\ell \le g$ for the spec-level statement; the paper's form is a specialization.
* **Lemma 3.4 (i)** (alternative proof). Via $\ker A \cap \mathcal{K}_k = 0$ for $k < g$ instead of
  the Sturm sequence / interlacing argument.
-/
