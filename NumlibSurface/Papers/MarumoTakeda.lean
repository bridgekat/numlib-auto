/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.MarumoTakeda.Section01
import NumlibSurface.Papers.MarumoTakeda.Section02
import NumlibSurface.Papers.MarumoTakeda.Section03
import NumlibSurface.Papers.MarumoTakeda.Section04
import NumlibSurface.Papers.MarumoTakeda.Section05
import NumlibSurface.Papers.MarumoTakeda.AppendixA

/-!
# Marumo and Takeda, *Parameter-free accelerated gradient descent for nonconvex minimization*

This library formalizes the mathematical results of the paper [marumo2024parameter] by N. Marumo
and A. Takeda (SIAM J. Optim. 34, 2024). The paper minimizes a function
$f : \mathbb{R}^d \to \mathbb{R}$ that is bounded below and has an $L_f$-Lipschitz gradient and an
$M_f$-Lipschitz Hessian (Assumption 1.1). Its Algorithm 4.1 is an accelerated gradient descent with
two restart mechanisms and adaptive estimates of $L_f$ and $M_f$; it takes neither $L_f$, $M_f$ nor
the target accuracy $\varepsilon$ as input. The paper proves that the algorithm finds an
$\varepsilon$-stationary point in $O(\varepsilon^{-7/4})$ iterations (Theorem 5.7) and converges
globally (Corollary 5.8). The key tools are two inequalities that do not contain the Hessian: a
Jensen-type inequality for gradients (Lemma 3.1) and an error bound for the trapezoidal rule
(Lemma 3.2). The library formalizes Assumption 1.1, Algorithm 4.1 with the displayed formulas of
Section 4, and every numbered lemma, proposition, theorem and corollary. The proofs specialize the
backbone modules `Numlib.Analysis.InnerProductSpace.WeightedVariance`,
`Numlib.Analysis.Calculus.FDeriv.LipschitzAveraging`,
`Numlib.Optimization.AcceleratedGradient.Basic`,
`Numlib.Optimization.AcceleratedGradient.Potential`,
`Numlib.Optimization.AcceleratedGradient.AveragedGradient`,
`Numlib.Optimization.AcceleratedGradient.AdaptiveRestart` and
`Numlib.Optimization.AcceleratedGradient.AdaptiveRestart.Complexity` to $\mathbb{R}^d$.

## Coverage

The paper has eleven numbered results: Lemmas 2.1, 3.1, 3.2, 5.2, 5.3, 5.5 and 5.6, Propositions
5.1 and 5.4, Theorem 5.7 and Corollary 5.8. All eleven are formalized, Theorem 5.7 with a
correction. The library also formalizes Assumption 1.1, Algorithm 4.1, the displayed formulas
(4.1)–(4.11), (5.1)–(5.3), (5.8), (5.9), (5.13), (5.17)–(5.21), (5.25) and (5.26), the count of
function and gradient evaluations after Theorem 5.7, and the intermediate identities of the proofs
in Appendix A. The displayed inequalities that are only steps of proofs are proved inside the
backbone and are not restated. The survey of related work, the discussion of Section 5.5 and the
numerical experiments are out of scope.

## Contents

| Source | Module | Subject |
|---|---|---|
| §1 Introduction | `Section01` | Assumption 1.1, $\varepsilon$-stationary points |
| §2 Related work | `Section02` | Lemma 2.1 |
| §3 Two Hessian-free inequalities | `Section03` | Lemmas 3.1, 3.2 |
| §4 Algorithm | `Section04` | Algorithm 4.1, (4.1)–(4.11) |
| §5.1 Upper bound on $L$ | `Section05.LipschitzEstimate` | Proposition 5.1, Lemmas 5.2, 5.3 |
| §5.2 Upper bound on $M_k$ | `Section05.HessianEstimate` | Proposition 5.4, Lemma 5.5, (5.13) |
| §5.3 Upper bound on gradient norm | `Section05.GradientNorm` | Lemma 5.6, (5.17), (5.18) |
| §5.4 Main results | `Section05.MainResults` | Theorem 5.7, Corollary 5.8, (5.19)–(5.21) |
| Appendix A Proofs for Section 3 | `AppendixA` | the steps of the proofs of Lemmas 3.1, 3.2 |

## Conventions

* All declarations are in the namespace `MarumoTakeda`. A declaration is named for the item that
  it states: Lemma 3.1 is `MarumoTakeda.lemma_3_1`, Algorithm 4.1 is `MarumoTakeda.algorithm_4_1`
  and equation (4.3) is `MarumoTakeda.equation_4_3`. Where one item has two displayed parts, a
  letter tells them apart: (5.11) and (5.12) of Lemma 5.5 are `MarumoTakeda.lemma_5_5_a` and
  `MarumoTakeda.lemma_5_5_b`. The parts (a) and (b) of Assumption 1.1 are
  `MarumoTakeda.Assumption_1_1_a` and `MarumoTakeda.Assumption_1_1_b`. A symbol of the paper keeps
  its name: $x_k$, $S_k$, $M_k$, $\bar y_k$, $\Phi_k$, $\bar L$ are `MarumoTakeda.x`,
  `MarumoTakeda.S`, `MarumoTakeda.M`, `MarumoTakeda.ybar`, `MarumoTakeda.Phi`, `MarumoTakeda.Lbar`.
* The space $\mathbb{R}^d$ is `EuclideanSpace ℝ (Fin d)`, $\nabla f$ is `gradient f`, and the
  Hessian $\nabla^2 f(x)$ is `Optimization.hessianOperator f x`, with the operator norm. That $f$ is
  bounded below is `BddBelow (Set.range f)`.
* The objects of an epoch of Algorithm 4.1 carry the epoch data explicitly: $x_k$ is
  `MarumoTakeda.x f L x₀ k` in the epoch with the estimate $L$ of $L_f$ and the start $x_0$, and
  $M_k$ is `MarumoTakeda.M rule M₀ f L x₀ k`, where `rule` selects the update (4.9) or (4.10). The
  convention $x_{-1} = x_0$ is truncated subtraction of natural numbers.
* The estimate $M_k$ starts from the input $M_0$ in every epoch: a restart sets $k \leftarrow 0$,
  and $M_k$ of (4.9) or (4.10) is computed from $M_0$ within the epoch. The paper leaves this
  implicit; its Section 6.3.1 describes $M_k$ as returning to $M_0$ at each restart.
* The input $(L_{\rm init}, M_0, \alpha, \beta)$ of Algorithm 4.1 is
  `p : AcceleratedGradient.AdaptiveRestart.Params`. The state after $K$ iterations is the triple
  $s = (x_0, L, k - 1)$ of the epoch start, the estimate and the epoch counter, so that the next
  iteration has the counter $k$, which is `s.k + 1`.
* The averaged solution at the total iteration $K$ is $z_K$, `MarumoTakeda.z`, as in
  Corollary 5.8. "The first total iteration $K$ at which $\|\nabla f(z_K)\| \le \varepsilon$" is
  `Optimization.IsFirstHit` of the test that $K \ge 1$ and $z_K$ is $\varepsilon$-stationary
  (`MarumoTakeda.IsEpsStationary`).

## Deviations from the source

**Section 4**

* **(4.9), (4.10), zero denominators** (reading). A ratio with zero denominator is omitted from the
  maximum, as footnote 4 says for $k = 1$ in (4.10). See `MarumoTakeda.M`.
* **$M_k$ after a restart** (reading). The estimate $M_k$ restarts from $M_0$ in every epoch, as
  the reset $k \leftarrow 0$ of Lines 7 and 9 and Section 6.3.1 indicate. See `MarumoTakeda.M`.
* **$\theta_0$** (reading). $\theta_0 = \theta_1^2 = 1/4$, the value fixed before (5.3); it enters
  only $\Phi_0$ and (5.3). See `MarumoTakeda.theta`.
* **(4.7), (4.8)** (generalization). They are stated for every $k \ge 0$ and every $M_0$. See
  `MarumoTakeda.equation_4_7` and `MarumoTakeda.equation_4_8`.

**Section 5**

* **(5.2)** (reading). The printed equality $L^2 (1 - \theta_{k-1})^5 = L^2/k^5$ fails at $k = 1$,
  where $\theta_0 = 1/4$; both inequalities are stated separately. See `MarumoTakeda.equation_5_2`.
* **Lemma 5.5, (5.11)** (generalization). It is stated for every $k \ge 0$. See
  `MarumoTakeda.lemma_5_5_a`.
* **Lemma 5.5, (5.12)** (generalization). The bound also holds with $S_{k-1}$ in place of $S_k$.
  See `MarumoTakeda.lemma_5_5_b`.
* **Proposition 5.4** (generalization). The bound holds for every index $j$ of the current epoch,
  not only for the indices that the algorithm reaches. See `MarumoTakeda.proposition_5_4`.
* **Theorem 5.7** (correction). The bounds (5.20) and (5.21) tend to $0$ as
  $\varepsilon \to \infty$, while $K \ge 1$, so the theorem fails for large $\varepsilon$: for
  $f \equiv 0$ on $\mathbb{R}$, $L_{\rm init} = M_0 = 1$, $\alpha = 2$, $\beta = 1$, $L_f = 1/2$,
  $M_f = 1$ and $\varepsilon = 81$, the first hit is $K = 1$ and both bounds are $2/3$. The library
  adds $\varepsilon \le 4\bar L^2\bar M/M_0^2$ to (5.20) and $\varepsilon \le 4\bar L^2/M_0$ to
  (5.21). See `MarumoTakeda.theorem_5_7_counterexample`, `MarumoTakeda.theorem_5_7_a` and
  `MarumoTakeda.theorem_5_7_b`.
* **Proof of Lemma 5.3, term (C)** (typo). The reference "(by (4.8))" should be "(by (4.1))". No
  statement is affected.
* **Proof of (5.12)** (typo). The second line of the bound on $\|y_i - y_j\|$ is an inequality, not
  an equality. No statement is affected.
* **Proof of (5.15)** (typo). The factor $\frac{L M_f}{2 M_k}$ should be
  $\frac{L M_f}{2 M_{k-1}}$, and the last display should end with $M_0^2 k^4$, as in the
  statement, not $M_0 k^4$. See `MarumoTakeda.lemma_5_6_a`.

## Not formalized

* **Section 2 apart from Lemma 2.1.** It surveys related methods and contains no mathematical
  claim.
* **Remark 4.1.** It motivates the restart condition and contains no mathematical claim.
* **(5.4)–(5.7), (5.10), (5.14), (5.22)–(5.24), (5.27) and (5.28).** They are steps of proofs;
  the backbone proves them inside the theorems that the surface specializes.
* **Section 5.5.** It is a discussion without formal claims.
* **Section 6 and Appendix B.** They describe numerical experiments.
-/
