/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.WelzelLiuHauserCartis.Section01
import NumlibSurface.Papers.WelzelLiuHauserCartis.Section02
import NumlibSurface.Papers.WelzelLiuHauserCartis.Section03
import NumlibSurface.Papers.WelzelLiuHauserCartis.Section03.ArbitraryMinimizer
import NumlibSurface.Papers.WelzelLiuHauserCartis.Section03.RightMinimizer
import NumlibSurface.Papers.WelzelLiuHauserCartis.Section04
import NumlibSurface.Papers.WelzelLiuHauserCartis.Section06

/-!
# Welzel, Liu, Hauser and Cartis, *Local convergence of adaptively regularized tensor methods*

This library formalizes the mathematical results of the paper [welzel2025local] by K. Welzel,
Y. Liu, R. A. Hauser and C. Cartis (arXiv 2510.25643, 2025). For $f$ with Lipschitz continuous
$p$th derivative, the adaptive regularization method ARp (Algorithm 2.1) computes trial points
$y_k$ that approximately minimize the regularized Taylor model
$m_k(y) = t_k(y) + \sigma_k\|y - x_k\|^{p+1}$ and adapts $\sigma_k$ to the ratio of actual and
predicted decrease. Near a minimizer $x_*$ around which $f$ is locally uniformly convex of order
$q < p + 1$ (Definition 3.1), the paper proves Q-order $p/(q-1)$ along the successful
iterations, R-order $(p/(q-1))^{1/(\alpha+1)}$ along all iterations with
$\gamma_1 = \gamma_2^{-\alpha}$, an $O(\log\log\varepsilon^{-1})$ local iteration count, and
Q-order $p/(q-1)$ for all iterations when the trial point is a model minimizer near $x_*$;
§4 shows that the orders are sharp and that with global model minimizers $\sigma_k$ can
oscillate forever. The proofs specialize the backbone
`Numlib.Optimization.ModelBased.LocalConvergence` (single steps, runs, the rates along
successful iterations, the basin of attraction, model minimizers and the oscillation of
$\sigma_k$), together with `Numlib.Analysis.Convex.Strong` (uniform convexity of degree $q$),
`Numlib.Nonlinear.Order.RConvergence` (R-order),
`Numlib.Topology.Connected.LocallyConnected` and `Numlib.Topology.Order.LocalExtr`.

## Coverage

The paper has 16 numbered results: Lemmas 2.2, 3.2–3.4, 3.9–3.12 and 4.2, Theorems 3.5–3.8,
3.13, 4.3 and 4.4, together with Algorithm 2.1, Definitions 2.1 and 3.1, and Examples 2.3 and
4.1. All are formalized, together with the displays (2.1)–(2.3), (3.1)–(3.14), (3.17), (3.18),
(3.24), (4.1), (4.2), footnote 5, the remark after Lemma 2.2, and the decrease bound and order
comparison of §6. The numerical experiments of §5 are out of scope.

## Contents

| Source | Module | Subject |
|---|---|---|
| §1 Introduction | `Section01` | uniform convexity of degree $q$ |
| §2 The ARp algorithm | `Section02` | Algorithm 2.1, Definition 2.1, Lemma 2.2, Example 2.3 |
| §3 Local convergence | `Section03` | Definition 3.1, (3.2), Lemma 3.2 |
| §3.1 | `Section03.ArbitraryMinimizer` | Lemmas 3.3, 3.4, Theorems 3.5–3.8 |
| §3.2 | `Section03.RightMinimizer` | Lemmas 3.9–3.12, footnote 5, Theorem 3.13 |
| §4 Sharpness | `Section04` | Example 4.1, Lemma 4.2, Theorems 4.3, 4.4 |
| §6 Discussion | `Section06` | the decrease bound, the comparison of orders |

The module names are relative to `NumlibSurface.Papers.WelzelLiuHauserCartis`.

## Conventions

* Lemma 3.2 is `WelzelLiuHauserCartis.lemma_3_2` and equation (3.2) is
  `WelzelLiuHauserCartis.eq_3_2`; all declarations are in the namespace `WelzelLiuHauserCartis`.
* $\mathbb{R}^n$ is a finite-dimensional real inner product space $E$, $\nabla f(x)$ is
  `fderiv ℝ f x`, and the examples are on $\mathbb{R}$.
* The paper's weight $\sigma$ is the backbone weight divided by $(p+1)!$:
  $m_{x,\sigma}(y) =$
  `Optimization.regularizedModel (ftaylorSeries ℝ f x) p ((p+1)! * σ) (y - x)`.
* Runs are infinite with $\nabla f(x_k) \ne 0$; the successful iterations are enumerated by
  `Nat.nth`; "$x_0$ close enough to $x_*$" is an explicit $\delta > 0$ depending on $\sigma_0$.
* Q-order is `ConvergesWithOrder`, R-order is `ConvergesWithROrder`.

## Deviations from the source

* **Algorithm 2.1** (reading). The analysis and Example 4.1 use only the approximate minimizer
  condition (2.1), not that $y_k$ is a local minimizer (the trial points of Example 4.1 are not);
  §§3–4 are stated for `WelzelLiuHauserCartis.algorithm_2_1_approx`, which every run of
  `WelzelLiuHauserCartis.algorithm_2_1` is.
* **Lemma 2.2 and the remark after it** (generalization). The convention $\eta_1 = \eta_2 = \eta$
  is dropped and $\eta$ is $\eta_2$. See `WelzelLiuHauserCartis.lemma_2_2` and
  `WelzelLiuHauserCartis.remark_2_2`.
* **Example 2.3** (reading). "$x_0$ close enough" is $f(x_0) \le -0.9$ and $y_k$ is a global
  minimizer of $m_k$. The convergence $x_k \to 1$, stated without proof in the source, is proved.
  See `WelzelLiuHauserCartis.example_2_3`.
* **Theorem 3.7** (correction). The two success counts in the bound are rounded up: the printed
  bound without rounding is false for $f(x) = x^2/2$. See
  `WelzelLiuHauserCartis.theorem_3_7_counterexample`,
  `WelzelLiuHauserCartis.theorem_3_7_sub_counterexample` and
  `WelzelLiuHauserCartis.theorem_3_7_norm_sub_counterexample`.
* **Theorem 3.7** (typo). The function-value tolerance is reached with $\le \varepsilon_f$, as
  the printed proof gives, instead of the printed $< \varepsilon_f$. See
  `WelzelLiuHauserCartis.theorem_3_7_sub`.
* **Theorem 3.13** (reading). The radii $r_x \le r_y$ are any radii with the success property of
  Lemma 3.11. See `WelzelLiuHauserCartis.theorem_3_13`.
* **Example 4.1** (reading). The tentative iterates satisfy (2.1) but are not local minimizers of
  $m_k$, so the run is one of `WelzelLiuHauserCartis.algorithm_2_1_approx`; the parameters other
  than $\theta = 3$ and $0 < \sigma_0 < 1/(p+1)$ are arbitrary. See
  `WelzelLiuHauserCartis.example_4_1`.
* **Theorem 4.3** (reading). $x_k \ne x_*$ is assumed (the standing assumption
  $\nabla f(x_k) \ne 0$). See `WelzelLiuHauserCartis.theorem_4_3`.
* **Theorem 4.4** (correction). $\sigma_0 \ne \sigma_*$ is strengthened to
  $\gamma_2^{c/b}\sigma_0 \ne \sigma_*$ for all $c \in \mathbb{Z}$, which the proof needs: the
  printed proof does not establish the printed form, and no counterexample to it is known. $a, b$
  need not be coprime. See `WelzelLiuHauserCartis.theorem_4_4`.

The section modules list further readings and generalizations.

## Not formalized

* (1.1a), (1.1b), the results of [doikov2022local] for a different algorithm.
* The variant of [birgin2020use] after Theorem 3.7, the Hölder extension after Theorem 3.13, and
  the discussion of subproblem solvers: remarks without proof.
* The specialization to [doikov2022local] in §6, the remark on $\sigma_{\min}$ in §6, and the
  conjecture relating persistent model minimizers to the right minimizers of §3.2.
* §5, numerical experiments.
-/
