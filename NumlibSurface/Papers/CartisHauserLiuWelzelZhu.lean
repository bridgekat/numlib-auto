/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section01
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section02
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section03
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section04
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.AppendixA
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.AppendixB
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.AppendixE

set_option linter.style.longLine false in
/-!
# Cartis, Hauser, Liu, Welzel and Zhu, *Efficient implementation of third-order tensor methods with adaptive regularization for unconstrained optimization*

This library formalizes the mathematical content of [cartis2026efficient] (Mathematical Programming
Computation, 2026). The paper studies the adaptive-regularization method AR$p$ with the model
$m^p_{x,\sigma}(s) = t^p_x(s) + \frac{\sigma}{p+1}\|s\|^{p+1}$, mainly for $p = 3$. It proposes a
Taylor choice of $\sigma_0$ (§2), an interpolation-based update of $\sigma_k$ that extends
[gould2012updating] to $p \ge 2$ (§3), and a pre-rejection of trial steps based on persistent and
transient minimizers of the regularized subproblem (§4). The proofs specialize the backbone modules
`Numlib.Optimization.Subproblem.MinimizerCurve` (regularized minimizers, minimizer curves, the
general Theorem 1), `Numlib.Optimization.Subproblem.MinimizerCurve.Univariate` (Theorem 3,
Corollary 1), `Numlib.Optimization.Subproblem.MinimizerCurve.Quadratic` (Theorem 2),
`Numlib.Optimization.ModelBased.InterpolationUpdate`, `Numlib.Optimization.ModelBased.PreRejection`,
`Numlib.LinearAlgebra.Multilinear.Polarization` and `Numlib.Analysis.Calculus.ContDiff.Gluing`,
together with the AR$p$ run `Optimization.IsARpRun` of [cartis2022evaluation].

## Coverage

Besides Algorithm 1.1 and Procedures 1.2, 3.1, 3.2, 4.1 and 4.2, the paper has 14 numbered items:
Definitions 1–3, Theorems 1–3, Corollary 1, Remarks 1–5 and Examples 1–2. All of them are
formalized except Example 1 (an experiment), together with the algorithm and the five procedures
(as relations with their provable properties), the AR$p$ variants of Table 1, the displays
(1)–(3), (5)–(29), (31), (33)–(44), (48)–(49), (53)–(54), (TC.a), (TC.r), (TC.g), footnotes 8, 10
and 11, and the unnumbered mathematical claims of §1.1 (complexity of AR$p$-Simple with (TC.r)), §2
($\sigma_0 \le L_p/p!$, the Powell singular function MGH13), §3.1, §4.1, §4.2 (AR1, a transient AR2
curve, Figure 6), §4.3 (uniqueness of the persistent curve, the worked example) and §4.4 (Figure
8b). Numerical experiments are out of scope.

## Contents

| Source | Module | Subject |
|---|---|---|
| §1 Introduction | `Section01` | (1), (2), Algorithm 1.1, Procedure 1.2, (TC.a), (TC.r), AR$p$-Simple and its complexity |
| §2 The initial regularization parameter | `Section02` | (3), the bound $\sigma_0 \le L_p/p!$, MGH13, footnote 8 |
| §3 An interpolation-based update | `Section03` | (5)–(18), Procedures 3.1–3.2, AR$p$-Interp, footnote 10 |
| §4 A pre-rejection framework | `Section04` | index of §4.1–§4.6 |
| §4.1 | `Section04.Discontinuity` | Example 2, AR1/AR2/AR3 subproblem claims |
| §4.2 | `Section04.Persistence` | Definitions 1–3, Theorems 1–2, Figure 6, footnote 11 |
| §4.3 | `Section04.OneDimensional` | (19)–(25), Theorem 3, Corollary 1, Remarks 1–2 |
| §4.4–§4.5 | `Section04.PreRejection` | Procedure 4.1, (26)–(28), Remarks 3–5, Figure 8b |
| §4.6 | `Section04.BGMS` | Procedure 4.2, (29) |
| Appendix A | `AppendixA` | (31), (33)–(40) |
| Appendix B | `AppendixB` | (41)–(44), (48)–(49), (53), (54) |
| Appendix E | `AppendixE` | (TC.g) |

## Conventions

* Theorem 3 is `CartisHauserLiuWelzelZhu.theorem_3`, display (15)–(17) is `eq_15_17`, Procedure
  4.1 is `procedure_4_1`, (TC.r) is `tc_r`; a printed false statement is `<name>_printed` (a
  proposition) with its refutation `<name>_counterexample`. All declarations are in the namespace
  `CartisHauserLiuWelzelZhu`.
* $E$ is a real inner product space (the paper's $\mathbb{R}^d$); the concrete examples use
  `EuclideanSpace ℝ (Fin d)`, and Appendix A uses `ℝ × ℝ` and `Fin d → ℝ`.
* The model is $m^p_{x,\sigma}(s) = t^p_x(s) + \frac{\sigma}{p+1}\|s\|^{p+1}$
  (`Subproblem.regularized`), which is the model `Optimization.regularizedModel` of
  [cartis2022evaluation] with weight $p!\,\sigma$; a weight $\sigma$ here is the weight
  $\sigma/(p+1)$ of the model $t^p_x(s) + \sigma\|s\|^{p+1}$ of the Welzel–Liu–Hauser–Cartis
  surface.
* Univariate polynomials are `Polynomial ℝ`; "degree $p$" is read as `natDegree ≤ p`.

## Deviations from the source

**Section 1–3.**

* **Algorithm 1.1** (reading). The test $\|\nabla f(x_k)\| < \varepsilon$ is checked at every $k$,
  and the termination condition and update are parameters. See
  `CartisHauserLiuWelzelZhu.algorithm_1_1`.
* **§1.1, complexity of AR$p$-Simple** (reading). Derived from the AR$p$ run of
  [cartis2022evaluation] (weights $p!\,\sigma_k$, $\gamma_3 = \gamma_2$, $\theta_1 = \theta$) for
  every $\theta > 0$, with explicit constants, for the first hit of $\|\nabla f(x_k)\| \le
  \varepsilon$, under the extra hypothesis $\sigma_{\min} \le \sigma_0$, which Algorithm 1.1 does
  not ask for; the update rule (2.4.4) of [cartis2022evaluation] needs $\sigma_k \ge \sigma_{\min}$.
  See `CartisHauserLiuWelzelZhu.ARpSimple_complexity`.
* **(3)** (reading). The offset $y$ is a parameter, not a standard normal sample. See
  `CartisHauserLiuWelzelZhu.eq_3`.
* **Footnote 8** (reading). The third derivative vanishes on the null space $N$ of the Hessian
  (all three arguments in $N$); it need not vanish when one argument leaves $N$. See
  `CartisHauserLiuWelzelZhu.footnote_8_counterexample`.
* **(17)** (typo). The sign of the first term. See `CartisHauserLiuWelzelZhu.eq_15_17`.
* **(9) ⇔ (15)** (reading). Assumes a positive model decrease. See
  `CartisHauserLiuWelzelZhu.eq_15_17`.
* **Procedure 3.2** (reading). "$(\alpha^*, \sigma^*)$ from (14)" is read through the optimal value
  $\sigma^*$ and some optimal $\alpha^* \le \alpha_{\max}\|s_k\|$. See
  `CartisHauserLiuWelzelZhu.procedure_3_2`.
* **Footnote 10** (reading). At most one local minimizer $\alpha > 0$, and exactly one when
  $t_\to'(0) < 0$. See `CartisHauserLiuWelzelZhu.footnote_10`.

**Section 4.**

* **§4.1, the AR3 Taylor expansion** (reading). "The third derivative of $f$ at $x_k$ is nonzero"
  is read as $\nabla^3 f(x_k) \ne 0$ for $f$ of class $C^3$ at $x_k$. See
  `CartisHauserLiuWelzelZhu.ar3_taylor_unbounded`.
* **Definitions 2–3** (reading). Minimizer curves have nonempty domains; persistence is a property
  of the domain. See `CartisHauserLiuWelzelZhu.definition_2`.
* **Remark after Definition 2** (correction). Points of a minimizer curve are regularized minimizers
  only for $\sigma > 0$. See `CartisHauserLiuWelzelZhu.definition_2_remark_counterexample` and
  `CartisHauserLiuWelzelZhu.definition_2_remark`.
* **Theorem 2** (correction). False for $\sigma = 0$, not only because Definition 1 asks
  $\sigma > 0$: for a singular positive semidefinite $H$, a global minimizer of $m_0$ need not lie
  on any minimizer curve that reaches a weight $\sigma > 0$, and the proof in Appendix B.2 breaks
  when $\lambda_* = 0$ and $v \ne 0$, where the curve $\sigma_2$ is identically $0$. Stated for
  $\sigma > 0$, with a globally persistent curve through the minimizer. See
  `CartisHauserLiuWelzelZhu.theorem_2` and
  `CartisHauserLiuWelzelZhu.theorem_2_curve_counterexample`.
* **§4.4, directional transience of non-descent steps** (correction). True for
  $\nabla f(x_k)^\top s_k > 0$, false for $= 0$. See
  `CartisHauserLiuWelzelZhu.transient_of_not_descent_counterexample`.
* **Procedure 4.1** (reading). Lines 1–3 end the procedure. See
  `CartisHauserLiuWelzelZhu.procedure_4_1`.
* **Remark 3** (reading). $\bar\alpha$ is computed with the $\xi$ of line 5 at the current
  $\sigma_k$. See `CartisHauserLiuWelzelZhu.remark_3`.
* **Remark 5** (generalization). $\sigma \ge L_p/p!$ suffices. See
  `CartisHauserLiuWelzelZhu.remark_5`.
* **Figure 8b** (reading). "At $\xi = 1.4$, $\bar\alpha$ becomes $+\infty$" is read as: the
  relaxed conditions (27) hold on all of $(0, \infty)$ for $\xi \ge 1.4$, which is true. The
  literal smallest positive root of line 6 of Procedure 4.1 gives $\bar\alpha = 4/5$ at
  $\xi = 1.4$, a root of even multiplicity, and $\bar\alpha = +\infty$ for $\xi > 1.4$. See
  `CartisHauserLiuWelzelZhu.figure_8b`.
* **Procedure 4.2 and AR$p$-BGMS** (reading). A relation on the extended state; a missing step is
  an explicit option; $\sigma^{\mathrm{ini}}_0 > 0$ is a parameter. See
  `CartisHauserLiuWelzelZhu.procedure_4_2` and `CartisHauserLiuWelzelZhu.ARpBGMS`.

**Appendices.**

* **(34)** (reading). Uniqueness among polynomials of degree $\le 7$; $q_{60}$ has degree 5. See
  `CartisHauserLiuWelzelZhu.eq_34`.
* **(36), (37)–(39)** (reading). Smoothness on the open strip $(-1, 1) \times \mathbb{R}$. See
  `CartisHauserLiuWelzelZhu.eq_36` and `CartisHauserLiuWelzelZhu.eq_37_39`.
* **(40)** (typo). The two printed cases disagree by $1$ on $y = 0$ and the first evaluates
  $g$ outside $[-1, 1]$; a $-1$ is missing in the first argument of $g$. The intended function is
  continuous and $C^3$ off $y = 0$. See `CartisHauserLiuWelzelZhu.fSlalom` and
  `CartisHauserLiuWelzelZhu.eq_40`.
* **(53)** (typo). $H + \lambda_* I$ for $H - \lambda_* I$. See `CartisHauserLiuWelzelZhu.eq_53`.
* **(54)** (typo). A missing minus sign; the boundedness hypothesis is not needed. See
  `CartisHauserLiuWelzelZhu.eq_54`.

## Not formalized

* **§2.1 (except MGH13), §3.2, §4.5, §5–§8, Appendices C, D, F and the experiments of Appendix
  E.** Numerical experiments, performance profiles (4), dot plots and benchmarks.
* **Example 1 and Figure 1.** An experiment; the smoothness of its functions is in `AppendixA`, and
  the location of the hairpin minimizer is not precise.
* **(30), (32), Tables 2–3.** Random test instances and software descriptions.
* **(S1)–(S3), footnote 9, the literature remarks of §3.1.** Heuristics and statements about other
  papers.
* **Footnote 1, Remark 1's "generic polynomials have simple roots".** Notation; not used.
* **Figures 7c–7d, 8a, 8c, 8d.** The polynomials are not specified or the content is numerical.
* **Cited results.** Optimality of the AR$p$ bound, the local rates, the complexity of BGMS, and
  "any local minimizer retains the optimal complexity": results of other papers.
-/
