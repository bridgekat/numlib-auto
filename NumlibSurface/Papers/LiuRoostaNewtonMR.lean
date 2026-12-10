/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Init

set_option linter.style.longLine false in
/-!
# Liu and Roosta, *A Newton-MR algorithm with complexity guarantees for nonconvex smooth unconstrained optimization*

This library formalizes the paper [liu2023newton] by Y. Liu and F. Roosta (version of
October 2, 2023). The paper minimizes a nonconvex function $f : \mathbb{R}^d \to
\mathbb{R}$ with a Lipschitz continuous Hessian by a line-search Newton-MR method. Each iteration
runs MINRES on $\min_s \|\nabla^2 f(x_k) s + \nabla f(x_k)\|$ until the residual of the previous
iterate has nonpositive curvature, which gives a nonpositive curvature direction, or an inexactness
condition holds, which gives an inexact Newton step. The paper bounds the number of iterations and
of Hessian-vector products needed to reach $\|\nabla f(x)\| \le \varepsilon_g$, and, with a random
start vector when the gradient is small, $\lambda_{\min}(\nabla^2 f(x)) \ge -\varepsilon_H$. The
proofs specialize the backbone modules `Numlib.NumericalLinearAlgebra.Krylov.RelevantSpectrum`,
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.CurvatureSpec`, `Numlib.Optimization.NewtonMR.Nonconvex`,
`Numlib.Optimization.NewtonMR.Subsolver`, `Numlib.Optimization.NewtonMR.Complexity`,
`Numlib.NumericalLinearAlgebra.Eigen.RandomizedLanczos` and
`Numlib.MeasureTheory.Constructions.UniformSphere`.

## Coverage

Every numbered definition, assumption, algorithm, lemma, theorem and corollary is formalized:
Definitions 1–4, Assumptions 1–6, Algorithms 1–5, Lemmas 1–13, Theorems 1–6 and Corollaries 1–4.
The displays formalized as declarations of their own are (5), (8), (10), (17), (19)–(26), (28).
Examples 1–2, Remarks 1–4 and Section 4 are not formalized. Five printed statements are false and
are formalized with a counterexample and a corrected statement: the second sentence of Theorem 1,
item 2 of Theorem 2, Lemma 4, Corollary 1 (when a negative relevant eigenvalue exists) and (20);
Lemma 6 is false and Corollary 2, which the paper derives from it, is proved directly.

## Contents

| Source | Module | Subject |
|---|---|---|
| §1 Introduction | `Section01` | Definitions 1–3 |
| §2 MINRES: Newton-MR's workhorse | `Section02` | Algorithm 1, (5), (8), Definition 4, (10), Lemmas 1–3, Theorems 1–2, Lemma 4, Corollary 1, Lemmas 5–6, Corollary 2 |
| §3 Newton-MR: algorithms and convergence analysis | `Section03` | Assumptions 1–6, Corollary 3, (17), Algorithms 2–5, Lemmas 7–10, Theorems 3–6, (19)–(24), Corollary 4 |
| Appendix A MINRES: review and further details | `AppendixA` | (25), (26), (28), Lemmas 11–13 |

The module names are relative to `NumlibSurface.Papers.LiuRoostaNewtonMR`.

## Conventions

* A declaration is named for the item that it states: Lemma 7 is `LiuRoostaNewtonMR.lemma_7`,
  Algorithm 4 is `LiuRoostaNewtonMR.algorithm_4`, Assumption 1 is `LiuRoostaNewtonMR.Assumption1`
  and display (22) is `LiuRoostaNewtonMR.equation_22`. A false printed statement is
  `<item>_printed`, its refutation `<item>_counterexample`, and the corrected statement takes the
  item's name.
* The space $\mathbb{R}^d$ is a finite-dimensional real inner product space $E$, with
  $d = \operatorname{finrank} E$. The gradient is `gradient f x`, the Hessian the operator
  `Optimization.hessianOperator f x`, and $\lambda_{\min}(\nabla^2 f(x))$ is
  `minCurvature (iteratedFDeriv ℝ 2 f x)`.
* The Krylov subspace $\mathcal{K}_t(H, g)$ is `Krylov.subspace H g t` (dimension $t$ up to the
  grade). MINRES iterates are minimal-residual iterates (`NewtonMR.iterate`), with residual
  $r_t = -g - H s_t$; $T_t \succ 0$ is `LinearMap.IsStrictlyCopositiveOn H (Krylov.subspace H g t)`.
* Step sizes are the largest steps satisfying the line-search conditions, as in the analysis.
* "With probability" refers to `MeasureTheory.Measure.uniformSphere E` for the random vector
  $\tilde g$ and to `MeasureTheory.Measure.infinitePi` for the sequence of them in Algorithm 5.
* $\mathcal{O}$-bounds are stated with explicit counts.

## Deviations from the source

**§1–§2**
* **Definition 1** (reading). The grade is also defined, as $0$, for $g = 0$. See `Krylov.grade`.
* **Algorithm 1** (reading). Formalized by its specification: the iterates are minimal-residual
  iterates and the NPC test is $r_{t-1} \ne 0 \wedge \langle r_{t-1}, H r_{t-1}\rangle \le 0$; when
  $g \in \operatorname{Range}(H)$ the solver stops with SOL at the grade, where the printed loop
  would read an undefined Lanczos vector. See `NewtonMR.subsolve`.
* **Definition 4, (9), (11)** (typo). "$g \nsubseteq \mathcal{E}_\lambda$" means "$g$ is not
  orthogonal to $\mathcal{E}_\lambda$"; index typos in (9a), (9d) and (11). See
  `LiuRoostaNewtonMR.definition_4`.
* **Theorem 1, second sentence** (correction). $\psi_- \ge 1$ does not imply strict detection
  ($H = \operatorname{diag}(1, -1)$, $g = (1, 1)$). See `LiuRoostaNewtonMR.theorem_1_counterexample`.
* **Theorem 2, item 2** (correction). $H \succ 0$ is never detected; the item holds for singular
  $H \succeq 0$. See `LiuRoostaNewtonMR.theorem_2_2`.
* **Lemma 4** (correction). The rate is in $\kappa$, not $\sqrt\kappa$: one polynomial must serve
  both signs. See `LiuRoostaNewtonMR.lemma_4_counterexample` and `LiuRoostaNewtonMR.lemma_4`.
* **Corollary 1** (correction). False when a negative relevant eigenvalue exists; it assumes
  $\psi_- = 0$. See `LiuRoostaNewtonMR.corollary_1`.
* **Lemma 5** (generalization). $\|U^\top H U\|$ may be any upper bound $L$.
* **Lemma 6 and (15)** (correction). False; no corrected form is used. Corollary 2 is proved
  directly, with a sharper threshold. See `LiuRoostaNewtonMR.lemma_6_counterexample` and
  `LiuRoostaNewtonMR.corollary_2`.

**§3 and Appendix A**
* **Assumptions 1, 3, 4** (reading). Stated on the sublevel set $\{f \le f(x_0)\}$; $f^\star$ is any
  lower bound $f_{low}$.
* **Corollary 3** (typo). The proof's $L_H/4$ is $L_H/6$; the statement is unaffected.
* **Lemma 7** (typo). $c_0$ is the value derived in the proof. See `NewtonMR.c0`.
* **Lemma 10** (typo). $c_4$ has no minus sign; $\lambda_{\min}(H_k) \le -\varepsilon_H$ is not
  needed. See `LiuRoostaNewtonMR.lemma_10`.
* **Theorem 3** (reading). "After at most $K$ iterations" is $k \le \lceil K\rceil$.
* **Assumption 5 and (20)** (correction). (20) is false; the corrected count has rate $L_g/\mu$ in
  case (i), needs $\psi_- = 0$ in case (ii), and is capped by $\mathfrak g + 1$; Assumption 5(i)
  has a typo ($j$ for $i$) and its bound on $\nu$ must be strict. See
  `LiuRoostaNewtonMR.equation_20_counterexample` and `LiuRoostaNewtonMR.equation_20`.
* **(19)** (proof gap). The printed count does not follow from Corollary 2; the derived count is
  stated. See `LiuRoostaNewtonMR.equation_19`.
* **Theorems 4 and 6, Corollary 4** (reading). The $\mathcal{O}$-bounds are explicit counts; the
  $\mathcal{O}(\varepsilon_g^{-3/2})$ of Theorem 4 is only $\tilde{\mathcal{O}}$, since an NPC call may
  cost as much as a SOL call. See `LiuRoostaNewtonMR.theorem_4`.
* **Theorem 5** (proof gap). The final display needs one shared decrease budget; the statement is
  formalized as printed. See `NewtonMR.exists_isApproxSecondOrder_of_forall_good`.
* **(22) and Theorem 6** (correction). The bound needs $\|\nabla^2 f(x)\| \le L_g$ for the full
  Hessian, added as a hypothesis. See `LiuRoostaNewtonMR.theorem_6`.
* **Corollary 4** (reading). $\varepsilon_g < \iota$ is strict; the detection count comes from the
  corrected Corollary 2.
* **Lemma 12** (typo). "$T_t \not\succ 0$" is "$T_k \not\succ 0$".

## Not formalized

* **Examples 1–2.** Numerical illustrations.
* **Remarks 1–4.** No statement beyond the cited results; the iteration count after Lemma 5 and
  the comparison in Remark 3 rest on the false Lemma 4 and are superseded by `equation_20`.
* **Section 4.** Numerical experiments.
-/
