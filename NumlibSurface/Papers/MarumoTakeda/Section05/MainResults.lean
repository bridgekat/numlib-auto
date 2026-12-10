/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.AcceleratedGradient.AdaptiveRestart.Complexity
import Numlib.Optimization.Complexity.Basic
import NumlibSurface.Papers.MarumoTakeda.Section05.GradientNorm

/-!
# Marumo and Takeda, Section 5.4: Main results

This module formalizes Section 5.4 of [marumo2024parameter]. Theorem 5.7 bounds the total number
$K$ of iterations of Algorithm 4.1 until the averaged solution $z_K$ is $\varepsilon$-stationary
for the first time by $O(\varepsilon^{-7/4})$, with explicit constants in terms of
$\bar L = \max\{L_{\rm init}, \alpha L_f\}$, $\bar M = \max\{M_0, M_f\}$,
$\Delta = f(x_{\rm init}) - \inf f$ and the constants $c_1 = \log_\alpha(1/\beta)$ and
$c_2 = \log_\alpha(\bar L/L_{\rm init})$ of (5.19). Its proof counts the successful restarts
(5.25) and the unsuccessful restarts (5.26). Since the algorithm does not take $\varepsilon$ as
input, Corollary 5.8 follows: the smallest gradient norm among $z_1, \dots, z_K$ tends to $0$. The
proofs specialize `Numlib.Optimization.AcceleratedGradient.AdaptiveRestart.Complexity`.

As printed, Theorem 5.7 is false for large $\varepsilon$, and the library states it with an
upper bound on $\varepsilon$; see `MarumoTakeda.theorem_5_7_counterexample`.

## Main definitions

* (5.19), `MarumoTakeda.c1` and `MarumoTakeda.c2`: the constants $c_1$ and $c_2$.
* Theorem 5.7, `MarumoTakeda.Delta`: $\Delta = f(x_{\rm init}) - \inf f$.
* (5.20), `MarumoTakeda.iterationBound`: the bound of Theorem 5.7.
* (5.21), `MarumoTakeda.iterationBoundAveraged`: the bound of Theorem 5.7 under rule (4.10) and
  $\beta = 1$.

## Main results

* Theorem 5.7, (5.20), `MarumoTakeda.theorem_5_7_a`: the iteration complexity bound (5.20), for
  $\varepsilon \le 4\bar L^2\bar M/M_0^2$.
* Theorem 5.7, (5.21), `MarumoTakeda.theorem_5_7_b`: the bound (5.21) under rule (4.10) and
  $\beta = 1$, for $\varepsilon \le 4\bar L^2/M_0$.
* Theorem 5.7, `MarumoTakeda.theorem_5_7_counterexample`: the printed theorem fails for
  $\varepsilon = 81$ on $f \equiv 0$.
* (5.25), `MarumoTakeda.equation_5_25`: the bound on the number of successful restarts.
* (5.26), `MarumoTakeda.equation_5_26`: the bound on the number of unsuccessful restarts.
* Section 5.4, `MarumoTakeda.evaluation_count` and `MarumoTakeda.evaluation_count_averaged`: the
  length of the list of points at which $f$ and $\nabla f$ are evaluated.
* Corollary 5.8, `MarumoTakeda.corollary_5_8`: global convergence.

## Conventions

* "When $\bar y_k$ satisfies $\|\nabla f(\bar y_k)\| \le \varepsilon$ for the first time, the
  total iteration count $K$" is `Optimization.IsFirstHit` of the test
  $K \ge 1 \wedge \|\nabla f(z_K)\| \le \varepsilon$ at $K$, where $z_K$ is `MarumoTakeda.z`.
* The numbers $N_{\rm suc}$ and $N_{\rm unsuc}$ of successful and unsuccessful restarts among the
  first $K$ iterations are `AcceleratedGradient.AdaptiveRestart.numSuccessful` and
  `AcceleratedGradient.AdaptiveRestart.numUnsuccessful`.

## Deviations from the source

* **Theorem 5.7** (correction). The bounds (5.20) and (5.21) fail for large $\varepsilon$; the
  library adds $\varepsilon \le 4\bar L^2\bar M/M_0^2$, resp. $\varepsilon \le 4\bar L^2/M_0$.
  See `MarumoTakeda.theorem_5_7_counterexample`, `MarumoTakeda.theorem_5_7_a` and
  `MarumoTakeda.theorem_5_7_b`.

## Not formalized

* **(5.22)–(5.24), (5.27) and (5.28).** They are steps of the proof of Theorem 5.7; the backbone
  proves them in `Numlib.Optimization.AcceleratedGradient.AdaptiveRestart.Complexity`.
-/

open Finset Filter Topology

namespace MarumoTakeda

open AcceleratedGradient AcceleratedGradient.AdaptiveRestart

variable {d : ℕ}

/-! ### The constants -/

/-- **(5.19)** of [marumo2024parameter]. For an input of Algorithm 4.1, the constant
$$c_1 = \log_\alpha\Bigl(\frac{1}{\beta}\Bigr).$$
This is `AcceleratedGradient.AdaptiveRestart.Params.c₁`. -/
noncomputable abbrev c1 (p : Params) : ℝ := p.c₁

/-- **(5.19)** of [marumo2024parameter]. For an input of Algorithm 4.1 and $L_f \in \mathbb{R}$,
the constant
$$c_2 = \log_\alpha\Bigl(\frac{\bar L}{L_{\rm init}}\Bigr).$$
This is `AcceleratedGradient.AdaptiveRestart.Params.c₂`. -/
noncomputable abbrev c2 (p : Params) (Lf : ℝ) : ℝ := p.c₂ Lf

/-- **Theorem 5.7** of [marumo2024parameter], definition of $\Delta$. For
$f : \mathbb{R}^d \to \mathbb{R}$ and $x_{\rm init} \in \mathbb{R}^d$,
$$\Delta = f(x_{\rm init}) - \inf_{x \in \mathbb{R}^d} f(x).$$

The infimum is `⨅ x, f x`, which is the infimum of $f$ when $f$ is bounded below; every result
that uses $\Delta$ assumes this. -/
noncomputable abbrev Delta (f : EuclideanSpace ℝ (Fin d) → ℝ) (xinit : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  f xinit - ⨅ x, f x

/-- **(5.20)** of [marumo2024parameter]. For an input of Algorithm 4.1 and
$L_f, M_f, \Delta, \varepsilon \in \mathbb{R}$, the bound
$$\Bigl(70 + 108 c_1 \frac{\bar M^{1/4}}{M_0^{1/4}}\Bigr)
  \frac{\bar L^{1/2} \bar M^2 \Delta}{\varepsilon^{7/4} M_0^{7/4}}
  + 2(c_2 + 1)\frac{\bar L^{1/2}\bar M^{1/4}}{\varepsilon^{1/4} M_0^{1/2}}$$
of Theorem 5.7. It is `AcceleratedGradient.AdaptiveRestart.complexityBound`. -/
noncomputable abbrev iterationBound (p : Params) (Lf Mf Δ ε : ℝ) : ℝ :=
  (70 + 108 * c1 p * Mbar p Mf ^ (1 / 4 : ℝ) / p.M₀ ^ (1 / 4 : ℝ)) *
      (Lbar p Lf ^ (1 / 2 : ℝ) * Mbar p Mf ^ 2 * Δ / (ε ^ (7 / 4 : ℝ) * p.M₀ ^ (7 / 4 : ℝ))) +
    2 * (c2 p Lf + 1) *
      (Lbar p Lf ^ (1 / 2 : ℝ) * Mbar p Mf ^ (1 / 4 : ℝ) / (ε ^ (1 / 4 : ℝ) * p.M₀ ^ (1 / 2 : ℝ)))

/-- **(5.21)** of [marumo2024parameter]. For an input of Algorithm 4.1 and
$L_f, M_f, \Delta, \varepsilon \in \mathbb{R}$, the bound
$$70 \frac{\bar L^{1/2} \bar M^{1/4} \Delta}{\varepsilon^{7/4}}
  + 2(c_2 + 1)\frac{\bar L^{1/2}}{M_0^{1/4}\varepsilon^{1/4}}$$
of Theorem 5.7 under rule (4.10) and $\beta = 1$. It is
`AcceleratedGradient.AdaptiveRestart.complexityBoundAveraged`. -/
noncomputable abbrev iterationBoundAveraged (p : Params) (Lf Mf Δ ε : ℝ) : ℝ :=
  70 * (Lbar p Lf ^ (1 / 2 : ℝ) * Mbar p Mf ^ (1 / 4 : ℝ) * Δ / ε ^ (7 / 4 : ℝ)) +
    2 * (c2 p Lf + 1) * (Lbar p Lf ^ (1 / 2 : ℝ) / (p.M₀ ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ)))

/-! ### The number of restarts -/

section Run

variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {Lf Mf ε : ℝ} (p : Params) (rule : HessianRule)
  (xinit : EuclideanSpace ℝ (Fin d))

/-- **(5.25)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$ be bounded below and
satisfy Assumption 1.1 with the constants $L_f$ and $M_f$. In Algorithm 4.1 with any input,
$x_{\rm init} \in \mathbb{R}^d$ and rule (4.9) or (4.10), let $\varepsilon > 0$ and $K \ge 0$ be
such that none of $z_1, \dots, z_K$ is $\varepsilon$-stationary. Then the number $N_{\rm suc}$ of
successful restarts among the first $K$ iterations satisfies
$$N_{\rm suc} \le 2^{25/4}\frac{\bar M^2 \Delta}{\varepsilon^{3/2} M_0^{3/2}}.$$ -/
theorem equation_5_25 (hf : Assumption_1_1 f Lf Mf) (hbdd : BddBelow (Set.range f))
    (hε : 0 < ε) {K : ℕ}
    (hnot : ∀ i, 1 ≤ i → i ≤ K → ¬ IsEpsStationary f (z p rule f xinit i) ε) :
    (numSuccessful p rule f xinit K : ℝ) ≤
      2 ^ (25 / 4 : ℝ) * Mbar p Mf ^ 2 * Delta f xinit / (ε ^ (3 / 2 : ℝ) * p.M₀ ^ (3 / 2 : ℝ)) :=
  numSuccessful_le p rule xinit hf.b.differentiable hf.b.differentiable_gradient hf.b.lipschitz
    hbdd hε fun i hi hiK => not_le.1 (hnot i hi hiK)

/-- **(5.26)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$ satisfy
Assumption 1.1(a) with the constant $L_f$. In Algorithm 4.1 with any input,
$x_{\rm init} \in \mathbb{R}^d$ and rule (4.9) or (4.10), the numbers $N_{\rm suc}$ and
$N_{\rm unsuc}$ of successful and unsuccessful restarts among the first $K$ iterations satisfy,
for every $K$,
$$N_{\rm unsuc} \le c_1 N_{\rm suc} + c_2.$$

The proof combines $L = L_{\rm init}\alpha^{N_{\rm unsuc}}\beta^{N_{\rm suc}}$ with
Proposition 5.1. -/
theorem equation_5_26 (hf : Assumption_1_1_a f Lf) (K : ℕ) :
    (numUnsuccessful p rule f xinit K : ℝ) ≤ c1 p * numSuccessful p rule f xinit K + c2 p Lf :=
  numUnsuccessful_le p rule xinit hf.differentiable hf.lipschitz K

end Run

/-! ### Theorem 5.7 -/

/-- If $K$ is the first index with $K \ge 1$ and $g(K) \le \varepsilon$, then $K \ge 1$ and
$g(i) > \varepsilon$ for every $1 \le i < K$. -/
private theorem forall_lt_of_isFirstHit {g : ℕ → ℝ} {ε : ℝ} {K : ℕ}
    (h : Optimization.IsFirstHit (fun K => 1 ≤ K ∧ g K ≤ ε) K) :
    1 ≤ K ∧ ∀ i, 1 ≤ i → i < K → ε < g i :=
  ⟨h.test.1, fun _ hi hiK => not_le.1 fun h' => h.not_test_of_lt hiK ⟨hi, h'⟩⟩

section Complexity

variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {Lf Mf ε : ℝ} (p : Params)
  (xinit : EuclideanSpace ℝ (Fin d))

/-- **Theorem 5.7**, **(5.20)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$ be
bounded below and satisfy Assumption 1.1 with the constants $L_f$ and $M_f$. Run Algorithm 4.1
with any input, $x_{\rm init} \in \mathbb{R}^d$ and rule (4.9) or (4.10), and let
$$0 < \varepsilon \le \frac{4\bar L^2\bar M}{M_0^2}.$$
If $K$ is the total iteration count at which the averaged solution satisfies
$\|\nabla f(z_K)\| \le \varepsilon$ for the first time, then
$$K \le \Bigl(70 + 108 c_1 \frac{\bar M^{1/4}}{M_0^{1/4}}\Bigr)
  \frac{\bar L^{1/2} \bar M^2 \Delta}{\varepsilon^{7/4} M_0^{7/4}}
  + 2(c_2 + 1)\frac{\bar L^{1/2}\bar M^{1/4}}{\varepsilon^{1/4} M_0^{1/2}}.$$

**Correction.** The paper states the bound for every $\varepsilon > 0$. This is false: the bound
tends to $0$ as $\varepsilon \to \infty$, while $K \ge 1$; see
`MarumoTakeda.theorem_5_7_counterexample`. The proof bounds the length of an epoch that is not
successful by $(4\bar L^2\bar M/(\varepsilon M_0^2))^{1/4}$, which fails for an epoch of length
$1$ when this number is less than $1$. The added hypothesis
$\varepsilon \le 4\bar L^2\bar M/M_0^2$ excludes this case and does not affect the asymptotic
statement or Corollary 5.8.

The first-hit condition is `Optimization.IsFirstHit` of the test that $K \ge 1$ and $z_K$ is
$\varepsilon$-stationary (`MarumoTakeda.IsEpsStationary`). The proof is
`AcceleratedGradient.AdaptiveRestart.le_complexityBound`. -/
theorem theorem_5_7_a (hf : Assumption_1_1 f Lf Mf) (hbdd : BddBelow (Set.range f))
    (rule : HessianRule) (hε : 0 < ε) (hεle : ε ≤ 4 * Lbar p Lf ^ 2 * Mbar p Mf / p.M₀ ^ 2)
    {K : ℕ}
    (hK : Optimization.IsFirstHit (fun K => 1 ≤ K ∧ IsEpsStationary f (z p rule f xinit K) ε) K) :
    (K : ℝ) ≤ iterationBound p Lf Mf (Delta f xinit) ε :=
  have h := forall_lt_of_isFirstHit (g := fun i => ‖gradient f (z p rule f xinit i)‖) hK
  le_complexityBound p rule xinit hf.a.differentiable hf.a.lipschitz hf.b.differentiable_gradient
    hf.b.lipschitz hbdd hε hεle h.1 h.2

/-- **Theorem 5.7**, **(5.21)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$ be
bounded below and satisfy Assumption 1.1 with the constants $L_f$ and $M_f$. Run Algorithm 4.1
with an input with $\beta = 1$, $x_{\rm init} \in \mathbb{R}^d$ and rule (4.10), and let
$$0 < \varepsilon \le \frac{4\bar L^2}{M_0}.$$
If $K$ is the total iteration count at which the averaged solution satisfies
$\|\nabla f(z_K)\| \le \varepsilon$ for the first time, then
$$K \le 70 \frac{\bar L^{1/2} \bar M^{1/4} \Delta}{\varepsilon^{7/4}}
  + 2(c_2 + 1)\frac{\bar L^{1/2}}{M_0^{1/4}\varepsilon^{1/4}}.$$

**Correction.** The paper states the bound for every $\varepsilon > 0$. This is false for the same
reason as (5.20); see `MarumoTakeda.theorem_5_7_counterexample`, whose input has $\beta = 1$. The
added hypothesis $\varepsilon \le 4\bar L^2/M_0$ makes the per-epoch bound
$(4\bar L^2/(M_0\varepsilon))^{1/4}$ of the proof at least $1$.

The proof is `AcceleratedGradient.AdaptiveRestart.le_complexityBound_averaged`. -/
theorem theorem_5_7_b (hf : Assumption_1_1 f Lf Mf) (hbdd : BddBelow (Set.range f))
    (hβ : p.β = 1) (hε : 0 < ε) (hεle : ε ≤ 4 * Lbar p Lf ^ 2 / p.M₀) {K : ℕ}
    (hK : Optimization.IsFirstHit
      (fun K => 1 ≤ K ∧ IsEpsStationary f (z p .averaged f xinit K) ε) K) :
    (K : ℝ) ≤ iterationBoundAveraged p Lf Mf (Delta f xinit) ε :=
  have h := forall_lt_of_isFirstHit (g := fun i => ‖gradient f (z p .averaged f xinit i)‖) hK
  le_complexityBound_averaged p xinit hf.a.differentiable hf.a.lipschitz
    hf.b.differentiable_gradient hf.b.lipschitz hbdd hβ hε hεle h.1 h.2

/-- **Section 5.4** of [marumo2024parameter], the evaluation count after Theorem 5.7, for the
bound (5.20). Under the hypotheses of `MarumoTakeda.theorem_5_7_a`, let $K$ be the total iteration
count at which $\|\nabla f(z_K)\| \le \varepsilon$ for the first time. Then the list of points
evaluated by the first $K$ iterations has length at most $1 + nB$, where $B$ is the bound (5.20),
and $n = 2$ for rule (4.9) and $n = 3$ for rule (4.10).

The list is `AcceleratedGradient.AdaptiveRestart.evalPointsUpTo`: $x_{\rm init}$, then $x_k$ and
$y_k$ for each iteration, and under rule (4.10) also $\bar y_k$. These are the points at which the
algorithm queries $f$ and $\nabla f$: by `AcceleratedGradient.AdaptiveRestart.state_congr`, the
first $K$ iterations depend on $f$ only through the values of $f$ and $\nabla f$ there. -/
theorem evaluation_count (hf : Assumption_1_1 f Lf Mf) (hbdd : BddBelow (Set.range f))
    (rule : HessianRule) (hε : 0 < ε) (hεle : ε ≤ 4 * Lbar p Lf ^ 2 * Mbar p Mf / p.M₀ ^ 2)
    {K : ℕ}
    (hK : Optimization.IsFirstHit (fun K => 1 ≤ K ∧ IsEpsStationary f (z p rule f xinit K) ε) K) :
    ((evalPointsUpTo p rule f xinit K).length : ℝ) ≤
      1 + rule.numEvals * iterationBound p Lf Mf (Delta f xinit) ε :=
  have h := forall_lt_of_isFirstHit (g := fun i => ‖gradient f (z p rule f xinit i)‖) hK
  evalCount_le_complexityBound p rule xinit hf.a.differentiable hf.a.lipschitz
    hf.b.differentiable_gradient hf.b.lipschitz hbdd hε hεle h.1 h.2

/-- **Section 5.4** of [marumo2024parameter], the evaluation count after Theorem 5.7, for the
bound (5.21). Under the hypotheses of `MarumoTakeda.theorem_5_7_b`, let $K$ be the total iteration
count at which $\|\nabla f(z_K)\| \le \varepsilon$ for the first time. Then the list of points
evaluated by the first $K$ iterations has length at most $1 + 3B$, where $B$ is the bound (5.21).

See `MarumoTakeda.evaluation_count` for the list of evaluation points. -/
theorem evaluation_count_averaged (hf : Assumption_1_1 f Lf Mf) (hbdd : BddBelow (Set.range f))
    (hβ : p.β = 1) (hε : 0 < ε) (hεle : ε ≤ 4 * Lbar p Lf ^ 2 / p.M₀) {K : ℕ}
    (hK : Optimization.IsFirstHit
      (fun K => 1 ≤ K ∧ IsEpsStationary f (z p .averaged f xinit K) ε) K) :
    ((evalPointsUpTo p .averaged f xinit K).length : ℝ) ≤
      1 + 3 * iterationBoundAveraged p Lf Mf (Delta f xinit) ε :=
  have h := forall_lt_of_isFirstHit (g := fun i => ‖gradient f (z p .averaged f xinit i)‖) hK
  evalCount_le_complexityBoundAveraged p xinit hf.a.differentiable hf.a.lipschitz
    hf.b.differentiable_gradient hf.b.lipschitz hbdd hβ hε hεle h.1 h.2

/-- **Corollary 5.8** of [marumo2024parameter] (global convergence). Let
$f : \mathbb{R}^d \to \mathbb{R}$ be bounded below and satisfy Assumption 1.1 with the constants
$L_f$ and $M_f$. Run Algorithm 4.1 with any input, $x_{\rm init} \in \mathbb{R}^d$ and rule (4.9)
or (4.10), and let $z_K$ be the averaged solution at the total iteration $K$. Then
$$\lim_{K \to \infty} \min_{1 \le i \le K}\|\nabla f(z_i)\| = 0.$$

The minimum is the infimum over `Finset.Icc 1 K`, which is $0$ for $K = 0$. The proof is
`AcceleratedGradient.AdaptiveRestart.tendsto_iInf_norm_gradient_output`. -/
theorem corollary_5_8 (hf : Assumption_1_1 f Lf Mf) (hbdd : BddBelow (Set.range f))
    (rule : HessianRule) :
    Tendsto (fun K : ℕ => ⨅ i : Finset.Icc 1 K, ‖gradient f (z p rule f xinit i)‖) atTop (𝓝 0) :=
  tendsto_iInf_norm_gradient_output p rule xinit hf.a.differentiable hf.a.lipschitz
    hf.b.differentiable_gradient hf.b.lipschitz hbdd

end Complexity

/-! ### The counterexample to Theorem 5.7 as printed -/

/-- The input $L_{\rm init} = 1$, $M_0 = 1$, $\alpha = 2$, $\beta = 1$ of Algorithm 4.1, used in
`MarumoTakeda.theorem_5_7_counterexample`. -/
noncomputable def counterexampleParams : Params where
  Linit := 1
  M₀ := 1
  α := 2
  β := 1
  Linit_pos := one_pos
  M₀_pos := one_pos
  one_lt_α := one_lt_two
  β_pos := one_pos
  β_le_one := le_rfl

/-- **Theorem 5.7** of [marumo2024parameter] is false as printed. Let $d = 1$, $f \equiv 0$,
$x_{\rm init} = 0$, the input $L_{\rm init} = 1$, $M_0 = 1$, $\alpha = 2$, $\beta = 1$,
$L_f = 1/2$, $M_f = 1$ and $\varepsilon = 81$. Then $f$ is bounded below and satisfies
Assumption 1.1 with $L_f$ and $M_f$, $\beta = 1$ and $\Delta = 0$; for both rules (4.9) and
(4.10), $K = 1$ is the first total iteration count with $\|\nabla f(z_K)\| \le \varepsilon$; but
both bounds (5.20) and (5.21) equal $2/3 < 1$.

Here $\bar L = \max\{1, 2 \cdot \frac12\} = 1$, $\bar M = 1$, $c_1 = c_2 = \log_2 1 = 0$ and
$\varepsilon^{1/4} = 3$, so that both bounds are $2/\varepsilon^{1/4}$. More generally, for every
instance both bounds tend to $0$ as $\varepsilon \to \infty$, while $K \ge 1$. -/
theorem theorem_5_7_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ => 0
    Assumption_1_1 f (1 / 2) 1 ∧ BddBelow (Set.range f) ∧ counterexampleParams.β = 1 ∧
      Delta f 0 = 0 ∧
      (∀ rule, Optimization.IsFirstHit
        (fun K => 1 ≤ K ∧ IsEpsStationary f (z counterexampleParams rule f 0 K) 81) 1) ∧
      iterationBound counterexampleParams (1 / 2) 1 (Delta f 0) 81 = 2 / 3 ∧
      iterationBoundAveraged counterexampleParams (1 / 2) 1 (Delta f 0) 81 = 2 / 3 := by
  intro f
  have hg : gradient f = fun _ => 0 := gradient_fun_const' 0
  have hH (x : EuclideanSpace ℝ (Fin 1)) : Optimization.hessianOperator f x = 0 := by
    simp [Optimization.hessianOperator, hg]
  have hΔ : Delta f 0 = 0 := by simp [Delta, f]
  have h81 : (81 : ℝ) ^ (1 / 4 : ℝ) = 3 := by
    rw [show (81 : ℝ) = 3 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hLbar : Lbar counterexampleParams (1 / 2) = 1 := by
    simp [Lbar, Params.lbar, counterexampleParams]
  have hMbar : Mbar counterexampleParams 1 = 1 := by
    simp [Mbar, Params.mbar, counterexampleParams]
  have hc1 : c1 counterexampleParams = 0 := by simp [c1, Params.c₁, counterexampleParams]
  have hc2 : c2 counterexampleParams (1 / 2) = 0 := by
    simp only [c2, Params.c₂]
    rw [← Lbar, hLbar]
    simp [counterexampleParams]
  refine ⟨⟨⟨by norm_num, differentiable_const _, fun x y => by simp [hg]⟩,
      ⟨one_pos, differentiable_const _, hg ▸ differentiable_const _, fun x y => by
        simp [hH]⟩⟩,
    ⟨0, by rintro _ ⟨x, rfl⟩; simp [f]⟩, rfl, hΔ,
    fun rule => ⟨⟨le_rfl, by simp [IsEpsStationary, hg]⟩, fun j hj h => absurd h.1 (by omega)⟩,
    ?_, ?_⟩
  · simp only [iterationBound, hΔ, hLbar, hMbar, hc1, hc2, h81]
    norm_num [counterexampleParams]
  · simp only [iterationBoundAveraged, hΔ, hLbar, hMbar, hc2, h81]
    norm_num [counterexampleParams]

end MarumoTakeda
