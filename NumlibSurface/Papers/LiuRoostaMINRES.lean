/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.Singular
import NumlibSurface.Papers.LiuRoostaMINRES.Section01
import NumlibSurface.Papers.LiuRoostaMINRES.Section02
import NumlibSurface.Papers.LiuRoostaMINRES.Section03
import NumlibSurface.Papers.LiuRoostaMINRES.AppendixA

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
`Numlib.NumericalLinearAlgebra.Krylov.LanczosTridiag`,
`Numlib.NumericalLinearAlgebra.Krylov.IterateSpec`,
`Numlib.NumericalLinearAlgebra.Krylov.Hessenberg` and
`Numlib.NumericalLinearAlgebra.Krylov.Singular`.

## Coverage

The paper has 2 definitions (1.2, 1.3), 1 algorithm (2.1), 5 theorems (3.3, 3.5, 3.7, 3.8,
3.11), 9 lemmas (3.1, 3.4, A.1, A.3–A.8) and 9 remarks (1.1, 1.4, 2.1, 3.2, 3.6, 3.9, 3.10, 3.12,
A.2). All of them except Remarks 1.1 and 2.1, which make no mathematical claim, are formalized,
together with the displays (2.1)–(2.5), (3.1)–(3.8) and (A.1), and the unnumbered claims of §2
($x_k$ minimizes the residual, $\|r_k\| = \phi_k$, the lucky breakdown) and of §3.1 ($p_{(k,l)} > 0$
after (3.4), the characterization of the condition of Theorem 3.5). Three printed statements are
false (Theorem 3.7, Remark 3.10 (ii), (A.1d)); each is stated as printed, refuted by an explicit
counterexample, and proved in corrected form. The numerical experiments of §4 are out of scope.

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

* Theorem 3.11 (c) is `LiuRoostaMINRES.theorem_3_11_c`, (3.1c) of Lemma 3.1 is
  `LiuRoostaMINRES.lemma_3_1_c`, equation (3.4) is `LiuRoostaMINRES.eq_3_4`, and a statement
  printed in the source that is false is
  `LiuRoostaMINRES.<name>_printed`, with its refutation `LiuRoostaMINRES.<name>_counterexample`.
  All declarations are in the namespace `LiuRoostaMINRES`.
* $A$ is `A : Matrix (Fin d) (Fin d) ℝ` with `A.IsHermitian`, acting by
  `Matrix.toEuclideanLin A` on `EuclideanSpace ℝ (Fin d)`; $\langle u, v\rangle = u^\top v$ is
  `⟪u, v⟫`. The paper assumes $b \ne 0$; the declarations assume it only where it is needed.
* Indices are those of the paper (1-based Lanczos vectors, $c_0 = -1$, $s_0 = 0$,
  $\phi_0 = \tau_0 = \beta_1$). The scalars and vectors of Algorithm 2.1 are the backbone
  definitions `MINRES.c`, `MINRES.s`, `MINRES.gamma1`, …, `MINRES.iterate`, `MINRES.residual`
  applied to `Matrix.toEuclideanLin A`, used directly without surface abbreviations; they are
  total functions of $k$, and the early returns of Algorithm 2.1 are modelled by
  `LiuRoostaMINRES.algorithm_2_1`.
* $g$ is `Krylov.grade (Matrix.toEuclideanLin A) b`; $T_k$ is `Lanczos.tridiag`; the quadratic
  model $m(x) = \frac12\langle x, Ax\rangle - \langle b, x\rangle$ is `energyFunctional`.
* "The NPC condition (3.3) holds at $k$" is `MINRES.NonposCurvatureCondition _ b k`, and "it has
  not been detected in iterations $1, \dots, k$" is `MINRES.PosCurvaturePrefix _ b k`.

## Deviations from the source

**§2**

* **Equations (2.1)–(2.2)** (generalization). The three-term recursion holds for every $j \ge 1$,
  with $v_0 = 0$, and needs no bound by $g$. See `LiuRoostaMINRES.eq_2_1`.
* **Equation (2.4)** (reading). The hypothesis $\gamma^{(2)}_j \ne 0$, implicit in the divisions,
  is stated. See `LiuRoostaMINRES.eq_2_4`.
* **Equation (2.4)** (generalization). The identity $c_j^2 + s_j^2 = 1$ is also stated. See
  `LiuRoostaMINRES.eq_2_4`.

**§3.1**

* **Lemma 3.1 (3.1a), (3.1b), (3.1d), Lemma 3.4(i), (3.4), (3.5), (3.7), Theorem 3.7**
  (generalization). The trivial boundary index $0$ is included ($x_0 = 0$, $r_0 = b$, $T_0$ and
  the minors of order $0$).
* **Equation (3.2)** (reading). The source gives no range; the identities are stated for
  $k \le g$, the first one for $k \ge 1$. See `LiuRoostaMINRES.eq_3_2`.
* **Theorem 3.3** (generalization). The bounds $\ell \le g$ and $k \le g$ are not needed. See
  `LiuRoostaMINRES.theorem_3_3`.
* **(3.4), (3.5)** (generalization). The bound $k \le g$ is not needed. See
  `LiuRoostaMINRES.eq_3_4` and `LiuRoostaMINRES.eq_3_5`.
* **Theorem 3.7** (correction). The hypothesis "not detected for $2 \le k \le g$" must include
  $k = 1$: for $A = \begin{bmatrix} -1 & 1 \\ 1 & 0 \end{bmatrix}$ and $b = e_1$ the NPC condition
  is detected at $k = 1$ only, and $q_{(2,1)} = -1/\sqrt2 < 0$; see
  `LiuRoostaMINRES.theorem_3_7_counterexample`. The corrected `LiuRoostaMINRES.theorem_3_7`
  assumes that it is not detected in iterations $1, \dots, k$.

**§3.2**

* **Theorems 3.8, 3.11** (reading). The hypothesis "not detected for $1 \le k < g$" of the
  statement about iteration $k$ is read as "not detected in iterations $1, \dots, k$", which is
  how the proofs use it. See `LiuRoostaMINRES.theorem_3_8_a`.
* **Theorem 3.11** (generalization). The statements hold for $1 \le k \le g$; the case $k = g$
  is Remark 3.12 (i). See `LiuRoostaMINRES.theorem_3_11_a`.
* **Theorem 3.11 (a)–(b), $\|x\|_A$** (reading). The paper writes $\|x\|_A^2 = x^\top A x$.
  Since $A$ may be indefinite, the library states the results for the quadratic form
  $(x^\star - x)^\top A (x^\star - x)$, which can be negative. See
  `LiuRoostaMINRES.theorem_3_11_a`.
* **Remark 3.9** (reading). It is stated for $1 \le k < g$; the cases $k = 0$ and $k = g$ are
  trivial. See `LiuRoostaMINRES.remark_3_9`.
* **Remark 3.10 (ii)** (correction). The displayed chain ends with $x_{g-1}^\top r_{g-1} > 0$,
  which fails for $g = 1$ ($x_0 = 0$); see `LiuRoostaMINRES.remark_3_10_ii_counterexample`
  ($d = 1$, $A = 0$, $b = 1$). The corrected `LiuRoostaMINRES.remark_3_10_ii` assumes $g \ge 2$
  for the positivity.
* **Remark 3.10 (ii), Remark 3.12 (ii)** (generalization). The detection of (3.3) at $g$ and the
  stagnation $x_g = x_{g-1}$ need no hypothesis on the iterations $1, \dots, g - 1$. See
  `LiuRoostaMINRES.remark_3_10_ii` and `LiuRoostaMINRES.remark_3_12_ii`.

**Appendix A**

* **Lemma A.1** (reading). The hypothesis "not detected for $1 \le k \le g$" is read as "not
  detected in iterations $1, \dots, k$". See `LiuRoostaMINRES.lemma_A_1_a`.
* **Lemma A.1, (A.1b), (A.1e)** (generalization). The case $k = 0$ is included. See
  `LiuRoostaMINRES.lemma_A_1_b` and `LiuRoostaMINRES.lemma_A_1_e`.
* **Lemma A.1, (A.1b)** (typo). $|c_t|$ is read as $|c_k|$. See `LiuRoostaMINRES.lemma_A_1_b`.
* **Lemma A.1, (A.1d)** (correction). As printed $\delta^{(2)}_k > 0$ and $\epsilon_k > 0$ for all
  $1 \le k \le g$, but $\delta^{(2)}_1 = 0$ and $\epsilon_1 = \epsilon_2 = 0$ always; see
  `LiuRoostaMINRES.lemma_A_1_d_counterexample` ($d = 1$, $A = 1$, $b = 1$). The corrected
  `LiuRoostaMINRES.lemma_A_1_d` uses the ranges of the proof: $\delta^{(2)}_k > 0$ for $k \ge 2$
  and $\epsilon_k > 0$ for $k \ge 3$.
* **Lemmas A.3, A.5–A.8** (reading). The hypothesis "not detected for $1 \le k < g$", and for
  $k = g$ "not detected in all $g$ iterations and $\gamma^{(2)}_g \ne 0$", is read as "not
  detected in iterations $1, \dots, k$"; one statement covers $1 \le k \le g$. See
  `LiuRoostaMINRES.lemma_A_3`.

## Not formalized

* **Properties (I)–(V) of §1.** They are informal previews of Theorems 3.3, 3.5, 3.8 and 3.11.
* **Remark 1.1.** It makes no mathematical claim; the library fixes $x_0 = 0$.
* **Remark 1.4, first and third bullets.** They refer to Properties (I), (IV) and (V).
* **Remark 2.1.** It makes no mathematical claim: the NPC return of Algorithm 2.1 is optional,
  and the library takes it.
* **The derivation of the update $x_k = x_{k-1} + \tau_k d_k$ from $V_k = D_k R_k$ (§2).** The
  update is the definition `MINRES.iterate` of the backbone, whose correctness is
  `LiuRoostaMINRES.isMinResidual_iterate`.
* **Remark 3.9, the comparison of MINRES and CG directions for $\min_w f(w)$.** It is informal.
* **Displays (A.2)–(A.9).** They are steps of the proof of (3.7) in the proof of Theorem 3.7.
* **§4 Numerical experiments, with (4.1).** Numerical experiments are out of scope.
-/
