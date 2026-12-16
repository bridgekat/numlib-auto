/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.NewtonMR.Complexity
import NumlibSurface.Papers.LiuRoostaNewtonMR.Section02

/-!
# Liu and Roosta, Section 3: Newton-MR, algorithms and complexity

Section 3 of [liu2023newton] analyzes two Newton-MR methods for minimizing a nonconvex $f$ of
class $C^2$ with Lipschitz Hessian. Algorithm 4 calls Algorithm 1 on
$(\nabla^2 f(x_k), \nabla f(x_k), \theta\sqrt{\varepsilon_g})$ and steps along the returned
inexact solution or nonpositive curvature direction with the largest step satisfying (17); under
Assumptions 1–4 it reaches $\|\nabla f\| \le \varepsilon_g$ within
$\mathcal{O}(\varepsilon_g^{-3/2})$ iterations (Lemmas 7–9, Theorem 3), and under Assumption 5
with a bounded number of Hessian-vector products per iteration (19), (20), Theorem 4.
Algorithm 5 adds a second-order step: at a first-order point it runs Algorithm 1 on
$(\nabla^2 f(x_k) + \frac{\varepsilon_H}{2}I, \tilde g, 0)$ for a random unit vector $\tilde g$ and
follows a detected direction of negative curvature with (21) (Lemma 10); it reaches an
$(\varepsilon_g, \varepsilon_H)$-approximate second-order point (Theorem 5) with high probability
within the operation counts of (22) and Theorem 6, and, under the benign saddle property
(Assumption 6), within those of (23), (24) and Corollary 4. The proofs specialize
`Numlib.Optimization.NewtonMR.Nonconvex` and `Numlib.Optimization.NewtonMR.Complexity`.

## Main definitions

* Assumptions 1–6: `LiuRoostaNewtonMR.Assumption1`, …, `LiuRoostaNewtonMR.Assumption6`, with
  `LiuRoostaNewtonMR.Assumption5Corrected` (strict bound on $\nu$).
* (17), (21): `LiuRoostaNewtonMR.equation_17`, `LiuRoostaNewtonMR.equation_21`.
* Algorithms 2–5: `LiuRoostaNewtonMR.algorithm_2`, `LiuRoostaNewtonMR.algorithm_3`,
  `LiuRoostaNewtonMR.algorithm_4`, `LiuRoostaNewtonMR.algorithm_5`.
* The counts $T$, $T_L$, $T_P$ and the constant $c(d)$: `LiuRoostaNewtonMR.countT`,
  `LiuRoostaNewtonMR.countTL`, `LiuRoostaNewtonMR.countTP`, `LiuRoostaNewtonMR.sphereConst`.

## Main results

* Corollary 3, `LiuRoostaNewtonMR.corollary_3`: the first-order lower bound on positive definite
  Krylov spaces.
* Lemmas 7–10, `LiuRoostaNewtonMR.lemma_7`, …, `LiuRoostaNewtonMR.lemma_10`: the step bound and
  the per-iteration decrease.
* Theorem 3, `LiuRoostaNewtonMR.theorem_3`: the iteration complexity of Algorithm 4.
* (19), (20), `LiuRoostaNewtonMR.equation_19`, `LiuRoostaNewtonMR.equation_20`: iteration counts
  of Algorithm 1; (19) and (20) as printed are false
  (`LiuRoostaNewtonMR.equation_19_counterexample`, `LiuRoostaNewtonMR.equation_20_counterexample`).
* Theorem 4, `LiuRoostaNewtonMR.theorem_4`: the operation complexity of Algorithm 4.
* Theorem 5, `LiuRoostaNewtonMR.theorem_5`: Algorithm 5 reaches an approximate second-order point
  with probability one.
* (22), Theorem 6, `LiuRoostaNewtonMR.equation_22`, `LiuRoostaNewtonMR.theorem_6`: the operation
  complexity of Algorithm 5.
* (23), (24), Corollary 4, `LiuRoostaNewtonMR.equation_23`, `LiuRoostaNewtonMR.equation_24`,
  `LiuRoostaNewtonMR.corollary_4`: the operation complexity under the benign saddle property.

## Conventions

The Hessian is `Optimization.hessianOperator f x` and $\lambda_{\min}(\nabla^2 f(x))$ is
`minCurvature (iteratedFDeriv ℝ 2 f x)`. Assumptions 1–4 together are
`NewtonMR.NonconvexAssumptions` (`LiuRoostaNewtonMR.nonconvexAssumptions_iff`). Algorithm 5 is
driven by a sequence $\xi$ of unit vectors; "with probability" refers to
`MeasureTheory.Measure.infinitePi` of `MeasureTheory.Measure.uniformSphere`. Each iteration of
Algorithm 1 costs one Hessian-vector product, and `LiuRoostaNewtonMR.algorithm_1_iterations`
counts the iterations of a call.

## Deviations from the source

* **Assumptions 1 and 3** (reading). Stated on the sublevel set $\{f \le f(x_0)\}$.
* **Corollary 3** (generalization). The restriction $1 \le t \le \mathfrak g$ is not needed.
* **Algorithm 4** (reading). The step is the largest one satisfying (17).
* **Lemma 7** (typo). $c_0$ is the value derived in the proof.
* **Lemmas 7–10** (reading). $L_H > 0$, and $f \ge f_{low}$ for the existence of the largest
  step.
* **Lemma 9** (generalization). Assumption 1 is not needed.
* **Theorem 3** (reading). "After at most $K$ iterations" is $k \le \lceil K\rceil$; $f^\star$ is
  any lower bound $f_{low}$.
* **Assumption 5** (reading, typo). The premises "if $\psi_+ \ge 1$" are part of the cases; in (i),
  "$1 \le j \le \psi_+$" is "$1 \le i \le \psi_+$".
* **Assumption 5** (reading). The bound on $\nu$ is strict, so that (20) is defined. The printed
  (20) fails under Assumption 5 (`LiuRoostaNewtonMR.equation_20_counterexample`).
* **(19)** (correction). False: the printed count can be $\le 0$
  (`LiuRoostaNewtonMR.equation_19_counterexample`); the count derived from Corollary 2 is stated.
  Its printed constants are not established; no counterexample is known.
* **(20)** (correction). False (`LiuRoostaNewtonMR.equation_20_counterexample`); rate $L_g/\mu$
  in case (i), and in case (ii) unless $\psi_- = 0$; cap $\mathfrak g + 1$.
* **Theorem 4** (reading). An explicit count, only $\tilde{\mathcal{O}}(\varepsilon_g^{-3/2})$.
* **Algorithm 5** (reading). Seeds from a sequence of unit vectors, $\operatorname{Sign}(0) = 1$,
  largest step satisfying (21).
* **Lemma 10** (typo). $c_4$ has no minus sign.
* **Lemma 10** (generalization). $\lambda_{\min}(\nabla^2 f(x_k)) \le -\varepsilon_H$ is not
  needed.
* **Theorems 5 and 6, Corollary 4** (reading). Outer measure; explicit counts.
* **(22), (24), Theorem 6 and Corollary 4** (correction). $\|\nabla^2 f(x)\| \le L_g$ on the full
  Hessian is a hypothesis; the printed proofs need it, and no counterexample is known without it.
* **Theorem 6** (correction). A gap condition at the first-order points is assumed; the printed
  proof needs it, and no counterexample is known without it.
* **(23), (24) and Corollary 4** (correction). Only the weaker (23) with the factor
  $1/\sqrt{1 - \nu}$ is proved, so $T_P$ has $\frac{4c(d)^2}{\delta^2}$ in place of
  $\frac{4c(d)^2}{\delta^2} - 1$; the printed constant is believed true.

## Not formalized

* The remark after Assumption 3 that it holds when the sublevel set is compact, which is false in
  general (see `LiuRoostaNewtonMR.Assumption3`).
-/

open Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace LiuRoostaNewtonMR

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {x₀ x d : E} {P : NewtonMR.NonconvexParams} {flow Lg LH σ ω : ℝ}

/-! ### §3.1: Assumptions 1–3 and Corollary 3 -/

/-- **Assumption 1** of [liu2023newton] on the sublevel set $\{f \le f(x_0)\}$: at every $x$ with
$f(x) \le f(x_0)$, every $\nabla f(x)$-relevant eigenvalue $\mu$ of $\nabla^2 f(x)$ has
$|\mu| \le L_g$, that is $\|\mathbf{U}^\top \nabla^2 f(x)\mathbf{U}\| \le L_g$
(`LiuRoostaNewtonMR.Assumption1_iff_norm`).

**Reading.** The source requires the bound at every $x \in \mathbb{R}^d$; the analysis only uses
it at the iterates, which lie in the sublevel set. This is the field `relevant_le` of
`NewtonMR.NonconvexAssumptions`. -/
def Assumption1 (f : E → ℝ) (x₀ : E) (Lg : ℝ) : Prop :=
  ∀ x, f x ≤ f x₀ → ∀ μ ∈ definition_4 (Optimization.hessianOperator f x) (gradient f x),
    |μ| ≤ Lg

/-- Assumption 1 as a bound on the operator norm of $\nabla^2 f(x)\,\mathbf{U}\mathbf{U}^\top$,
for $f$ of class $C^2$ and $L_g \ge 0$. -/
theorem Assumption1_iff_norm (hf : ContDiff ℝ 2 f) (hLg : 0 ≤ Lg) :
    Assumption1 f x₀ Lg ↔ ∀ x, f x ≤ f x₀ →
      ‖(Optimization.hessianOperator f x).comp (Krylov.relevantProjection
        (Optimization.hessianOperator f x : E →ₗ[ℝ] E) (gradient f x))‖ ≤ Lg := by
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [Krylov.norm_comp_relevantProjection_le_iff _
    (Optimization.hessianOperator_isSymmetric hf.contDiffAt) _ hLg]
  refine ⟨fun h μ hμ _ => h μ hμ, fun h μ hμ => ?_⟩
  rcases eq_or_ne μ 0 with rfl | h0
  · simpa using hLg
  · exact h μ hμ h0

/-- **Assumption 2** of [liu2023newton] and (16): $f$ is twice continuously differentiable and its
Hessian is $L_H$-Lipschitz, $\|\nabla^2 f(x) - \nabla^2 f(y)\| \le L_H\|x - y\|$
(`LiuRoostaNewtonMR.Assumption2.norm_hessianOperator_sub_le`); the Lipschitz condition is stated
on the second derivative `iteratedFDeriv ℝ 2 f`. -/
def Assumption2 (f : E → ℝ) (LH : ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ IteratedFDerivLipschitzOn f 2 LH univ

/-- (16) of [liu2023newton]: under Assumption 2,
$\|\nabla^2 f(x) - \nabla^2 f(y)\| \le L_H\|x - y\|$. -/
theorem Assumption2.norm_hessianOperator_sub_le (h : Assumption2 f LH) (x y : E) :
    ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤ LH * ‖x - y‖ :=
  Optimization.norm_hessianOperator_sub_le_of_iteratedFDerivLipschitzOn
    (fun _ _ => h.1.contDiffAt) h.2 (mem_univ x) (mem_univ y)

/-- **Assumption 3** of [liu2023newton] (Krylov subspace regularity) on the sublevel set: at every
$x$ with $f(x) \le f(x_0)$ and for every $t$, if $\mathbf{T}_t \succ 0$, that is
$\langle \nabla^2 f(x) z, z\rangle > 0$ on $\mathcal{K}_t(\nabla^2 f(x), \nabla f(x)) \setminus
\{0\}$, then $\mathbf{T}_t \succeq \sigma\mathbf{I}$:
$\langle \nabla^2 f(x) z, z\rangle \ge \sigma\|z\|^2$ on $\mathcal{K}_t$. By Lemma 12, $\mathbf{T}_t
\succ 0$ holds as long as the NPC condition (7) has not been detected.

**Reading.** Stated on the sublevel set, like Assumption 1.

**Not formalized.** The remark after Assumption 3 that it "trivially holds" when the sublevel set
is compact. It is false in general: the Krylov spaces do not depend continuously on $x$, and
$\min \operatorname{spec}\mathbf{T}_1 = \langle \nabla^2 f(x) g, g\rangle/\|g\|^2$ can take
arbitrarily small positive values near a point of the sublevel set where it vanishes with
$g \ne 0$ (for instance near the diagonal for $f(x, y) = \frac12(x^2 - y^2)$ plus a coercive
term vanishing to fourth order). -/
def Assumption3 (f : E → ℝ) (x₀ : E) (σ : ℝ) : Prop :=
  ∀ x, f x ≤ f x₀ → ∀ t,
    (Optimization.hessianOperator f x : E →ₗ[ℝ] E).IsStrictlyCopositiveOn
      (Krylov.subspace (Optimization.hessianOperator f x : E →ₗ[ℝ] E) (gradient f x) t) →
    ∀ z ∈ Krylov.subspace (Optimization.hessianOperator f x : E →ₗ[ℝ] E) (gradient f x) t,
      σ * ‖z‖ ^ 2 ≤ ⟪Optimization.hessianOperator f x z, z⟫

/-- **Corollary 3** of [liu2023newton]. Under Assumptions 2 and 3 with $\sigma > 0$, let $x$ be
in the sublevel set and $\mathbf{T}_t \succ 0$. Then $f(x + d) \ge f(x) + \langle \nabla f(x),
d\rangle$ for every $d \in \mathcal{K}_t(\nabla^2 f(x), \nabla f(x))$ with
$\|d\| \le 2\sigma/L_H$, written $L_H\|d\| \le 2\sigma$ (no bound if $L_H = 0$).

**Generalization.** The restriction $1 \le t \le \mathfrak g$ is not needed.

The proof specializes `NewtonMR.le_add_inner_of_mem_krylov`. -/
theorem corollary_3 (h2 : Assumption2 f LH) (h3 : Assumption3 f x₀ σ) (hσ : 0 < σ)
    (hx : f x ≤ f x₀) {t : ℕ}
    (ht : (Optimization.hessianOperator f x : E →ₗ[ℝ] E).IsStrictlyCopositiveOn
      (Krylov.subspace (Optimization.hessianOperator f x : E →ₗ[ℝ] E) (gradient f x) t))
    (hd : d ∈ Krylov.subspace (Optimization.hessianOperator f x : E →ₗ[ℝ] E) (gradient f x) t)
    (hdn : LH * ‖d‖ ≤ 2 * σ) :
    f x + ⟪gradient f x, d⟫ ≤ f (x + d) :=
  (NewtonMR.le_add_inner_of_mem_krylov h2.1 h2.2 hσ (h3 x hx t ht) hd hdn).2

/-! ### §3.2.1: line searches and Algorithm 4 -/

/-- The line-search condition (17) of [liu2023newton]:
$f(x + \alpha d) \le f(x) + \rho\alpha\langle \nabla f(x), d\rangle$
(`LiuRoostaNewtonMR.equation_17_iff`). It is the Armijo condition `LineSearch.Armijo`. -/
abbrev equation_17 (f : E → ℝ) (ρ : ℝ) (x d : E) (α : ℝ) : Prop :=
  LineSearch.Armijo f (fderiv ℝ f) ρ x d α

/-- (17) in terms of the gradient. -/
theorem equation_17_iff {ρ α : ℝ} :
    equation_17 f ρ x d α ↔ f (x + α • d) ≤ f x + ρ * α * ⟪gradient f x, d⟫ :=
  NewtonMR.armijo_iff

open Classical in
/-- **Algorithm 2** of [liu2023newton] (backward tracking line search) for an acceptance
condition $A$ (the line-search criterion), $0 < \zeta < 1$ and the initial trial step $\alpha$
(the source starts at $\alpha = 1$; Algorithm 3 calls it from its own $\alpha$): the first of
$\alpha, \zeta\alpha, \zeta^2\alpha, \dots$ that is accepted. When no trial step is accepted the
loop does not terminate; the value is then $0$. See `LiuRoostaNewtonMR.algorithm_2_spec`. -/
noncomputable def algorithm_2 (A : ℝ → Prop) (ζ α : ℝ) : ℝ :=
  if h : ∃ j : ℕ, A (ζ ^ j * α) then ζ ^ Nat.find h * α else 0

/-- The output of Algorithm 2 of [liu2023newton]. If $0 < \zeta < 1$, $\alpha > 0$ and some trial
step $\zeta^j\alpha$ is accepted, the output is accepted, and if every step in $(0, \bar\alpha]$
is accepted, then the output is at least $\min\{\alpha, \zeta\bar\alpha\}$. -/
theorem algorithm_2_spec {A : ℝ → Prop} {ζ α : ℝ} (hζ0 : 0 < ζ) (hα : 0 < α)
    (h : ∃ j : ℕ, A (ζ ^ j * α)) :
    A (algorithm_2 A ζ α) ∧
      ∀ αbar, (∀ β, 0 < β → β ≤ αbar → A β) → min α (ζ * αbar) ≤ algorithm_2 A ζ α := by
  classical
  have hdef : algorithm_2 A ζ α = ζ ^ Nat.find h * α := by
    rw [algorithm_2, dite_eq_left h]
  rw [hdef]
  refine ⟨Nat.find_spec h, fun αbar hall => ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | hpos
  · rw [h0, pow_zero, one_mul]; exact min_le_left _ _
  · have hnot := Nat.find_min h (Nat.sub_lt hpos one_pos)
    have hβ : 0 < ζ ^ (Nat.find h - 1) * α := by positivity
    have hgt : αbar < ζ ^ (Nat.find h - 1) * α := not_le.1 fun hle => hnot (hall _ hβ hle)
    have : ζ ^ Nat.find h * α = ζ * (ζ ^ (Nat.find h - 1) * α) := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]
    rw [this]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hgt.le hζ0.le)

open Classical in
/-- **Algorithm 3** of [liu2023newton] (forward/backward tracking line search) for an acceptance
condition $A$, $0 < \zeta < 1$ and the initial trial step $\alpha > 0$: if $\alpha$ is not
accepted, Algorithm 2 from $\alpha$; otherwise $\alpha$ is divided by $\zeta$ while it is accepted,
and the last accepted value $\zeta\cdot\alpha\zeta^{-j}$ is returned, $j$ the first index with
$\alpha\zeta^{-j}$ not accepted. When the loop does not terminate the value is $0$. See
`LiuRoostaNewtonMR.algorithm_3_spec`. The output need not be the largest accepted step. -/
noncomputable def algorithm_3 (A : ℝ → Prop) (ζ α : ℝ) : ℝ :=
  if A α then
    (if h : ∃ j : ℕ, ¬ A (α / ζ ^ j) then ζ * (α / ζ ^ Nat.find h) else 0)
  else algorithm_2 A ζ α

/-- The output of Algorithm 3 of [liu2023newton]. Let $0 < \zeta < 1$ and $\alpha > 0$. If
$\alpha$ is accepted and some forward trial $\alpha\zeta^{-j}$ is not (for (17) along a descent
direction, when $f$ is bounded below), or $\alpha$ is not accepted and some backward trial
$\zeta^j\alpha$ is, then the output is positive and accepted. -/
theorem algorithm_3_spec {A : ℝ → Prop} {ζ α : ℝ} (hζ0 : 0 < ζ) (hα : 0 < α)
    (hfwd : A α → ∃ j : ℕ, ¬ A (α / ζ ^ j)) (hbwd : ¬ A α → ∃ j : ℕ, A (ζ ^ j * α)) :
    A (algorithm_3 A ζ α) ∧ 0 < algorithm_3 A ζ α := by
  classical
  by_cases hA : A α
  · obtain h := hfwd hA
    have hdef : algorithm_3 A ζ α = ζ * (α / ζ ^ Nat.find h) := by
      rw [algorithm_3, ite_eq_left hA, dite_eq_left h]
    have hpos : 0 < Nat.find h := by
      by_contra h0
      have := Nat.find_spec h
      rw [show Nat.find h = 0 by omega, pow_zero, div_one] at this
      exact this hA
    have heq : ζ * (α / ζ ^ Nat.find h) = α / ζ ^ (Nat.find h - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
      field_simp
    rw [hdef, heq]
    exact ⟨not_not.1 (Nat.find_min h (Nat.sub_lt hpos one_pos)), by positivity⟩
  · have h := hbwd hA
    have hdef : algorithm_3 A ζ α = algorithm_2 A ζ α := by rw [algorithm_3, ite_eq_right hA]
    have h2 : algorithm_2 A ζ α = ζ ^ Nat.find h * α := by rw [algorithm_2, dite_eq_left h]
    rw [hdef]
    exact ⟨(algorithm_2_spec hζ0 hα h).1, by rw [h2]; positivity⟩

variable (f P) in
/-- **Algorithm 4** of [liu2023newton] (Newton-MR with first-order complexity guarantee), from
$x_0$ with the parameters $P$ ($\varepsilon_g$, $\theta$, and $\rho$ of (17) for SOL and NPC
steps): the iterates $x_k$. While $\|\nabla f(x_k)\| > \varepsilon_g$, Algorithm 1 is called with
$(\nabla^2 f(x_k), \nabla f(x_k), \theta\sqrt{\varepsilon_g})$, and $x_{k+1} = x_k + \alpha_k
d_k$, with $\alpha_k$ the largest step in $(0, 1]$ satisfying (17) after SOL and the largest
$\alpha_k > 0$ satisfying (17) after NPC; the output is $x_k$ at the first $k$ with
$\|\nabla f(x_k)\| \le \varepsilon_g$, after which the sequence is constant.

**Reading.** "Find the largest $\alpha_k$ satisfying (17) using Algorithm 2/3": the analysis uses
the largest step, `NewtonMR.largestStep`; Algorithms 2 and 3 (`LiuRoostaNewtonMR.algorithm_2`,
`LiuRoostaNewtonMR.algorithm_3`) need not return it.

This is `NewtonMR.runFirstOrder f P x₀`. -/
noncomputable abbrev algorithm_4 (x₀ : E) : ℕ → E := NewtonMR.runFirstOrder f P x₀

/-- **Lemma 7** of [liu2023newton]. Under Assumptions 1–3 with $L_g \ge 0$ and $L_H, \sigma > 0$
and valid parameters, let $x$ be in the sublevel set with $\nabla f(x) \ne 0$ (for instance an
iterate of Algorithm 4 with $\|\nabla f(x)\| > \varepsilon_g$), and let Algorithm 1 return
$(\mathrm{SOL}, d)$ for $(\nabla^2 f(x), \nabla f(x), \theta\sqrt{\varepsilon_g})$. Then
$$\|d\| \ge c_0\min\Big\{\frac{\|\nabla f(x + d)\|}{\sqrt{\varepsilon_g}},
\sqrt{\varepsilon_g}\Big\}.$$

**Typo.** $c_0$ = `NewtonMR.c0` $= \frac{2\sigma}{\theta L_g + \sqrt{\theta^2L_g^2 +
2\sigma^2L_H}}$ is the value derived in the proof; the source prints
$\frac{2\sigma}{\theta^2 L_g^2 + \sqrt{\theta L_g + 2\sigma^2 L_H}}$.

**Reading.** $L_H > 0$: the constants $c_0, \dots, c_4$ have $L_H$ in a denominator or are
meaningless for $L_H = 0$, and a Lipschitz constant can always be increased. -/
theorem lemma_7 (hP : P.Valid) (h1 : Assumption1 f x₀ Lg) (hLg : 0 ≤ Lg)
    (h2 : Assumption2 f LH) (hLH : 0 < LH) (h3 : Assumption3 f x₀ σ) (hσ : 0 < σ)
    (hx : f x ≤ f x₀) (hg : gradient f x ≠ 0)
    (h : algorithm_1 (Optimization.hessianOperator f x) (gradient f x) P.η = (.sol, d)) :
    NewtonMR.c0 P Lg LH σ * min (‖gradient f (x + d)‖ / Real.sqrt P.εg) (Real.sqrt P.εg) ≤
      ‖d‖ :=
  NewtonMR.norm_sol_ge_of_le hP h2.1 h2.2 hLH hLg hσ (h1 x hx) (h3 x hx) hg h

/-- **Lemma 8** of [liu2023newton]. Under Assumptions 1–3 (with the constants of Lemma 7), if
Algorithm 1 returns $(\mathrm{SOL}, d)$ at a point $x_k$ of the sublevel set with
$\|\nabla f(x_k)\| > \varepsilon_g$, the next iterate $x_{k+1}$ of Algorithm 4 satisfies
$$f(x_{k+1}) \le f(x_k) - \min\{c_1, c_2\varepsilon_g, c_2\|\nabla f(x_{k+1})\|^2/\varepsilon_g\}$$
with $c_1$ = `NewtonMR.c1`, $c_2$ = `NewtonMR.c2`.

**Reading.** $L_H > 0$, as in `LiuRoostaNewtonMR.lemma_7`. -/
theorem lemma_8 (hP : P.Valid) (h1 : Assumption1 f x₀ Lg) (hLg : 0 ≤ Lg)
    (h2 : Assumption2 f LH) (hLH : 0 < LH) (h3 : Assumption3 f x₀ σ) (hσ : 0 < σ)
    (hx : f x ≤ f x₀) (hgε : P.εg < ‖gradient f x‖)
    (h : algorithm_1 (Optimization.hessianOperator f x) (gradient f x) P.η = (.sol, d)) :
    f (NewtonMR.firstOrderStep f P x) ≤ f x - min (NewtonMR.c1 P LH σ)
      (min (NewtonMR.c2 P Lg LH σ * P.εg)
        (NewtonMR.c2 P Lg LH σ * (‖gradient f (NewtonMR.firstOrderStep f P x)‖ ^ 2 / P.εg))) := by
  rw [← mul_min_of_nonneg _ _ (NewtonMR.c2_pos hP hLg hLH hσ).le]
  exact (NewtonMR.decrease_sol_of_le hP h2.1 h2.2 hLH hLg hσ (h1 x hx) (h3 x hx) hgε h).1

/-- **Assumption 4** of [liu2023newton] (Krylov subspace regularity II) on the sublevel set: at
every $x$ with $f(x) \le f(x_0)$ and $\|\nabla f(x)\| > \varepsilon_g$, if Algorithm 1 returns
$(\mathrm{NPC}, d)$ for $(\nabla^2 f(x), \nabla f(x), \theta\sqrt{\varepsilon_g})$, then
$\|d\| \ge \omega\|\nabla f(x)\|$. -/
def Assumption4 (f : E → ℝ) (x₀ : E) (P : NewtonMR.NonconvexParams) (ω : ℝ) : Prop :=
  ∀ x, f x ≤ f x₀ → P.εg < ‖gradient f x‖ → ∀ d,
    algorithm_1 (Optimization.hessianOperator f x) (gradient f x) P.η = (.npc, d) →
      ω * ‖gradient f x‖ ≤ ‖d‖

/-- Assumptions 1–4 of [liu2023newton], with valid parameters and the lower bound
$f \ge f_{low}$, are `NewtonMR.NonconvexAssumptions` (with $L_g \ge 0$, $L_H, \sigma, \omega >
0$). -/
theorem nonconvexAssumptions_iff : NewtonMR.NonconvexAssumptions f x₀ P flow Lg LH σ ω ↔
    P.Valid ∧ (∀ x, flow ≤ f x) ∧ Assumption1 f x₀ Lg ∧ 0 ≤ Lg ∧ Assumption2 f LH ∧ 0 < LH ∧
      Assumption3 f x₀ σ ∧ 0 < σ ∧ Assumption4 f x₀ P ω ∧ 0 < ω :=
  ⟨fun h => ⟨h.valid, h.flow_le, h.relevant_le, h.Lg_nonneg, ⟨h.contDiff, h.lipschitz⟩,
      h.LH_pos, h.krylov_regular, h.σ_pos, h.npc_regular, h.ω_pos⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
      ⟨h0, h1, h4.1, h4.2, h5, h3, h2, h7, h6, h9, h8⟩⟩

/-- **Lemma 9** of [liu2023newton]. Under Assumptions 2 and 4 with $L_H, \omega > 0$, valid
parameters and $f \ge f_{low}$, if Algorithm 1 returns $(\mathrm{NPC}, d)$ at a point $x_k$ of the
sublevel set with $\|\nabla f(x_k)\| > \varepsilon_g$, the next iterate of Algorithm 4 satisfies
$f(x_{k+1}) - f(x_k) \le -c_3\|\nabla f(x_k)\|^{3/2}$, $c_3$ = `NewtonMR.c3`.

**Generalization.** The source assumes Assumptions 1, 2 and 4; Assumption 1 is not needed.

**Reading.** The lower bound $f \ge f_{low}$, implicit in the source ($f^\star = \min f$ in
Theorem 3), makes the largest step satisfying (17) exist; $L_H > 0$, as in
`LiuRoostaNewtonMR.lemma_7`. -/
theorem lemma_9 (hP : P.Valid) (hflow : ∀ y, flow ≤ f y) (h2 : Assumption2 f LH) (hLH : 0 < LH)
    (h4 : Assumption4 f x₀ P ω) (hω : 0 < ω) (hx : f x ≤ f x₀) (hgε : P.εg < ‖gradient f x‖)
    (h : algorithm_1 (Optimization.hessianOperator f x) (gradient f x) P.η = (.npc, d)) :
    f (NewtonMR.firstOrderStep f P x) - f x ≤
      -(NewtonMR.c3 P LH ω * ‖gradient f x‖ ^ (3 / 2 : ℝ)) := by
  have hsym := Optimization.hessianOperator_isSymmetric (h2.1.contDiffAt (x := x))
  obtain ⟨-, hd0, hHd, hdg, -⟩ := NewtonMR.subsolve_npc_spec hsym h
  have hdg' : ⟪gradient f x, d⟫ = -‖d‖ ^ 2 := by rw [real_inner_comm]; exact hdg
  obtain ⟨-, hdec⟩ := NewtonMR.decrease_npc_of h2.1 h2.2 hLH hflow hP.ρN_pos hP.ρN_lt_one hd0
    hdg' hHd
  rw [NewtonMR.firstOrderStep_of_npc h]
  have hω' := h4 x hx hgε d h
  have hpow : ω ^ (3 / 2 : ℝ) * ‖gradient f x‖ ^ (3 / 2 : ℝ) ≤ ‖d‖ ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow hω.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) hω' (by norm_num)
  have hk : 0 ≤ P.ρN * Real.sqrt (6 * (1 - P.ρN) / LH) := by
    have := hP.ρN_pos; positivity
  have := mul_le_mul_of_nonneg_left hpow hk
  unfold NewtonMR.c3
  nlinarith

/-- **Theorem 3** of [liu2023newton] (optimal iteration complexity of Algorithm 4). Under
Assumptions 1–4 and $f \ge f_{low}$, with
$$K = \frac{(f(x_0) - f_{low})\,\varepsilon_g^{-3/2}}{\min\{c_1, c_2, c_3\}},$$
Algorithm 4 reaches $\|\nabla f(x_k)\| \le \varepsilon_g$ at the first such index
$k \le \lceil K\rceil$.

**Reading.** "After at most $K$ iterations" is read as $k \le \lceil K\rceil$; $f^\star = \min f$
is replaced by any lower bound $f_{low}$. -/
theorem theorem_3 (hA : NewtonMR.NonconvexAssumptions f x₀ P flow Lg LH σ ω) :
    ∃ k ≤ ⌈(f x₀ - flow) * P.εg ^ (-(3 / 2 : ℝ)) /
        min (min (NewtonMR.c1 P LH σ) (NewtonMR.c2 P Lg LH σ)) (NewtonMR.c3 P LH ω)⌉₊,
      ‖gradient f (algorithm_4 f P x₀ k)‖ ≤ P.εg ∧
        ∀ l < k, P.εg < ‖gradient f (algorithm_4 f P x₀ l)‖ :=
  NewtonMR.exists_norm_gradient_le hA

/-! ### §3.2.2: Assumption 5, (19), (20) and Theorem 4 -/

section Counts

variable {H : E →L[ℝ] E} {g : E}

/-- A $\mathbf{g}$-relevant eigenvalue exists only for $\mathbf{g} \ne \mathbf{0}$. -/
theorem ne_zero_of_mem_definition_4 {μ : ℝ} (hμ : μ ∈ definition_4 H g) : g ≠ 0 := by
  rintro rfl
  exact Krylov.mem_relevantEigenvalues.1 hμ (by simp)

/-- $\|\mathbf{U}\mathbf{U}^\top\mathbf{g}\|^2$ is the sum of the squared spectral projections of
the nonzero $\mathbf{g}$-relevant eigenvalues. -/
theorem norm_relevantProjection_sq_eq (hH : (H : E →ₗ[ℝ] E).IsSymmetric) :
    ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2 = projNormSq H g (· ≠ 0) := by
  classical
  rw [Krylov.norm_relevantProjection_sq hH, projNormSq_eq]

/-- `LiuRoostaNewtonMR.projNormSq` is monotone in the predicate. -/
theorem projNormSq_le_sum {S Q : ℝ → Prop} [DecidablePred Q]
    (h : ∀ μ ∈ definition_4 H g, S μ → Q μ) :
    projNormSq H g S ≤ ∑ μ ∈ Krylov.relevantEigenvalues (H : E →ₗ[ℝ] E) g with Q μ,
      ‖(Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g‖ ^ 2 := by
  classical
  rw [projNormSq_eq]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun μ hμ => ?_) fun _ _ _ => by positivity
  simp only [Finset.mem_filter] at hμ ⊢
  exact ⟨hμ.1, h μ hμ.1 hμ.2⟩

/-- The comparison of the iteration counts of Corollary 2 and (19). -/
private theorem max_one_ceil_le {κ K X Y : ℝ} (hκ : 0 ≤ κ) (hK : κ + 1 ≤ K) (hX : 0 ≤ X)
    (hXY : X ≤ Y) :
    max 1 ⌈√(κ + 1) / 4 * Real.log X + 1⌉₊ ≤ max 1 ⌈√K / 4 * Real.log Y + 1⌉₊ := by
  rcases le_or_gt X 1 with hX1 | hX1
  · have : ⌈√(κ + 1) / 4 * Real.log X + 1⌉₊ ≤ 1 := by
      rw [Nat.ceil_le, Nat.cast_one]
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ √(κ + 1) / 4)
        (Real.log_nonpos hX hX1)
      linarith
    exact max_le (le_max_left _ _) (this.trans (le_max_left _ _))
  · have hl : Real.log X ≤ Real.log Y := Real.log_le_log (by linarith) hXY
    have hl0 : 0 ≤ Real.log X := (Real.log_pos hX1).le
    have hs : √(κ + 1) ≤ √K := Real.sqrt_le_sqrt hK
    refine max_le_max le_rfl (Nat.ceil_mono ?_)
    have : √(κ + 1) / 4 * Real.log X ≤ √K / 4 * Real.log Y :=
      mul_le_mul (by linarith) hl hl0 (by positivity)
    linarith

/-- **Assumption 5** of [liu2023newton] at $(\mathbf{H}, \mathbf{g})$ (with
$\mathbf{H} = \nabla^2 f(x)$, $\mathbf{g} = \nabla f(x)$ at a point $x$), for $L_g$, $\theta$,
$\varepsilon_g$, $\mu$ and $\nu$: $\mu > 0$, $L_g^2/(L_g^2 + \theta^2\varepsilon_g) \le \nu \le 1$,
and if $\mathbf{g} \notin \operatorname{Null}(\mathbf{H})$ one of the following holds, with
$\lambda_i > 0$ and $\lambda_j < 0$ elements of $\Psi(\mathbf{H}, \mathbf{g})$ and
$\|\mathbf{U}_S\mathbf{U}_S^\top\mathbf{g}\|^2$ = `LiuRoostaNewtonMR.projNormSq`:
* (i) $\min\{\lambda_i, |\lambda_j|\} \ge \mu$ (18a) and
  $\|(\mathbf{U}_{i+}\mathbf{U}_{i+}^\top + \mathbf{U}_{j-}\mathbf{U}_{j-}^\top)\mathbf{g}\|^2 \ge
  \nu\|\mathbf{U}\mathbf{U}^\top\mathbf{g}\|^2$ (18b);
* (ii) $\lambda_i \ge \mu$ (18c) and $\|\mathbf{U}_{i+}\mathbf{U}_{i+}^\top\mathbf{g}\|^2 \ge
  \nu\|\mathbf{U}\mathbf{U}^\top\mathbf{g}\|^2$ (18d);
* (iii) $|\lambda_j| \ge \mu$ (18e) and $\|\mathbf{U}_{j-}\mathbf{U}_{j-}^\top\mathbf{g}\|^2 \ge
  \nu\|\mathbf{U}\mathbf{U}^\top\mathbf{g}\|^2$ (18f).
Here $\mathbf{U}_{i+}$ spans the eigenspaces of the relevant eigenvalues $\ge \lambda_i$ and
$\mathbf{U}_{j-}$ those of the relevant eigenvalues $\le \lambda_j$.

**Reading.** The premises "if $\psi_+ \ge 1$ (and $\psi_- \ge 1$)" of the cases are read as part
of the case (the existence of $\lambda_i$, $\lambda_j$), since otherwise a case with a false
premise would make the assumption vacuous.

**Typo.** In (i), "$1 \le j \le \psi_+$" is "$1 \le i \le \psi_+$".

Under this assumption the printed count (20) fails
(`LiuRoostaNewtonMR.equation_20_counterexample` satisfies it, through case (i)). The statement
used in the analysis is `LiuRoostaNewtonMR.Assumption5Corrected`. -/
def Assumption5 (H : E →L[ℝ] E) (g : E) (Lg θ εg μ ν : ℝ) : Prop :=
  0 < μ ∧ Lg ^ 2 / (Lg ^ 2 + θ ^ 2 * εg) ≤ ν ∧ ν ≤ 1 ∧
    (H g ≠ 0 →
      (∃ lamI ∈ definition_4 H g, ∃ lamJ ∈ definition_4 H g, 0 < lamI ∧ lamJ < 0 ∧
        μ ≤ min lamI (-lamJ) ∧
        ν * ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2 ≤
          projNormSq H g (fun m => lamI ≤ m ∨ m ≤ lamJ)) ∨
      (∃ lamI ∈ definition_4 H g, 0 < lamI ∧ μ ≤ lamI ∧
        ν * ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2 ≤ projNormSq H g (lamI ≤ ·)) ∨
      (∃ lamJ ∈ definition_4 H g, lamJ < 0 ∧ μ ≤ -lamJ ∧
        ν * ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2 ≤ projNormSq H g (· ≤ lamJ)))

/-- **Assumption 5** of [liu2023newton] with a strict bound on $\nu$: as
`LiuRoostaNewtonMR.Assumption5`, with $\nu > L_g^2/(L_g^2 + \theta^2\varepsilon_g)$.

**Reading.** At $\nu = L_g^2/(L_g^2 + \theta^2\varepsilon_g)$ the count $T_S$ of (20) is
undefined: the argument of its logarithm is $4/0$. The strict bound keeps (20) meaningful. -/
def Assumption5Corrected (H : E →L[ℝ] E) (g : E) (Lg θ εg μ ν : ℝ) : Prop :=
  0 < μ ∧ Lg ^ 2 / (Lg ^ 2 + θ ^ 2 * εg) < ν ∧ ν ≤ 1 ∧
    (H g ≠ 0 →
      (∃ lamI ∈ definition_4 H g, ∃ lamJ ∈ definition_4 H g, 0 < lamI ∧ lamJ < 0 ∧
        μ ≤ min lamI (-lamJ) ∧
        ν * ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2 ≤
          projNormSq H g (fun m => lamI ≤ m ∨ m ≤ lamJ)) ∨
      (∃ lamI ∈ definition_4 H g, 0 < lamI ∧ μ ≤ lamI ∧
        ν * ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2 ≤ projNormSq H g (lamI ≤ ·)) ∨
      (∃ lamJ ∈ definition_4 H g, lamJ < 0 ∧ μ ≤ -lamJ ∧
        ν * ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2 ≤ projNormSq H g (· ≤ lamJ)))

/-- The eigencomponents of $\mathbf{g} = (1, 10)$ for `LiuRoostaNewtonMR.H₂`. -/
noncomputable def w₂ (ν : ℝ) : EuclideanSpace ℝ (Fin 2) := if ν = 1 then !₂[1, 0] else !₂[0, 10]

/-- $(1, 0)$ and $(0, 10)$ are eigenvectors of $\operatorname{diag}(1, -1)$. -/
theorem w₂_mem : ∀ ν ∈ ({1, -1} : Finset ℝ),
    w₂ ν ∈ Module.End.eigenspace (H₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) ν := by
  intro ν hν
  simp only [Finset.mem_insert, Finset.mem_singleton] at hν
  rw [Module.End.mem_eigenspace_iff]
  rcases hν with rfl | rfl <;> ext i <;> fin_cases i <;>
    simp [w₂, diagOp_apply, show (-1 : ℝ) ≠ 1 by norm_num]

/-- The eigencomponents of $(1, 10)$ for $\operatorname{diag}(1, -1)$ are nonzero. -/
theorem w₂_ne : ∀ ν ∈ ({1, -1} : Finset ℝ), w₂ ν ≠ 0 := by
  intro ν hν h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hν
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0 + x 1) h
  rcases hν with rfl | rfl <;> norm_num [w₂] at this

/-- $(1, 10) = (1, 0) + (0, 10)$. -/
theorem sum_w₂ : ∑ ν ∈ ({1, -1} : Finset ℝ), w₂ ν = !₂[1, 10] := by
  rw [Finset.sum_pair (by norm_num)]
  ext i; fin_cases i <;> simp [w₂, show (-1 : ℝ) ≠ 1 by norm_num]

/-- $\Psi(\operatorname{diag}(1, -1), (1, 10)) = \{1, -1\}$. -/
theorem relevantEigenvalues_H₂_w :
    Krylov.relevantEigenvalues (H₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) !₂[1, 10] = {1, -1} := by
  rw [← sum_w₂, relevantEigenvalues_sum (diagOp_isSymmetric _) w₂_mem w₂_ne]

/-- The squared spectral projections of $(1, 10)$ for $\operatorname{diag}(1, -1)$. -/
theorem projNormSq_H₂_w (S : ℝ → Prop) [DecidablePred S] :
    projNormSq H₂ !₂[1, 10] S = (if S 1 then 1 else 0) + if S (-1) then 100 else 0 := by
  rw [← sum_w₂, projNormSq_sum (diagOp_isSymmetric _) w₂_mem w₂_ne, Finset.sum_pair (by norm_num)]
  have h1 : ‖w₂ 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [w₂]
  have h2 : ‖w₂ (-1)‖ ^ 2 = 100 := by
    rw [EuclideanSpace.norm_sq_eq]; norm_num [w₂]
  rw [h1, h2]

variable (E) in
/-- **(19)** of [liu2023newton] as printed. Let $\mathbf{H}$ be symmetric, $\theta, \varepsilon_g
> 0$, $|\lambda| \le L_g$ for $\lambda \in \Psi(\mathbf{H}, \mathbf{g})$ (Assumption 1),
$\mu > 0$, $L_g^2/(L_g^2 + \theta^2\varepsilon_g) \le \nu \le 1$, and let Assumption 5 (iii)
hold: $\lambda_j \in \Psi(\mathbf{H}, \mathbf{g})$, $\lambda_j < 0$, $|\lambda_j| \ge \mu$ and
$\|\mathbf{U}_{j-}\mathbf{U}_{j-}^\top\mathbf{g}\|^2 \ge
\nu\|\mathbf{U}\mathbf{U}^\top\mathbf{g}\|^2$ (so $\psi_- \ge 1$). Then the NPC condition (7)
holds at some iteration $1 \le t \le T_N$ of Algorithm 1, where
$$T_N = \min\Big\{\Big\lceil\frac{\sqrt{2(L_g + \mu)/\mu}}{4}
\log\frac{2(L_g + \mu)(1 - \nu)}{\mu\nu} + 1\Big\rceil, \mathfrak g\Big\}.$$
The ceiling is `Nat.ceil`, which is $0$ where the printed integer ceiling is nonpositive.

This proposition is false (`LiuRoostaNewtonMR.equation_19_counterexample`); the count derived
from Corollary 2 is `LiuRoostaNewtonMR.equation_19`. -/
def equation_19_printed : Prop :=
  ∀ (H : E →L[ℝ] E) (g : E) (Lg θ εg μ ν lamJ : ℝ), (H : E →ₗ[ℝ] E).IsSymmetric → 0 < θ →
    0 < εg → (∀ m ∈ definition_4 H g, |m| ≤ Lg) → 0 < μ → Lg ^ 2 / (Lg ^ 2 + θ ^ 2 * εg) ≤ ν →
    ν ≤ 1 → lamJ ∈ definition_4 H g → lamJ < 0 → μ ≤ -lamJ →
    ν * ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2 ≤ projNormSq H g (· ≤ lamJ) →
    ∃ t, 1 ≤ t ∧ t ≤ min ⌈√(2 * (Lg + μ) / μ) / 4 *
        Real.log (2 * (Lg + μ) * (1 - ν) / (μ * ν)) + 1⌉₊ (Krylov.grade (H : E →ₗ[ℝ] E) g) ∧
      NewtonMR.IsNPCAt H g (t - 1)

/-- $\log 25 \ge 2$. -/
theorem two_le_log_twentyFive : 2 ≤ Real.log 25 := by
  have h1 : Real.exp (1 / 2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1 / 2))
    have hm : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1 / 2)]
  have h2 : Real.exp 2 = Real.exp (1 / 2) ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [Real.le_log_iff_exp_le (by norm_num), h2]
  calc Real.exp (1 / 2) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le h1 4
    _ ≤ 25 := by norm_num

/-- `LiuRoostaNewtonMR.equation_19_printed` is false: for $\mathbf{H} = \operatorname{diag}(1,
-1)$, $\mathbf{g} = (1, 10)$ (so $\psi_+ = \psi_- = 1$), $L_g = \mu = \theta = \varepsilon_g = 1$,
$\lambda_j = -1$ and $\nu = 100/101$, the hypotheses hold, but
$\frac{\sqrt{2(L_g + \mu)/\mu}}4\log\frac{2(L_g + \mu)(1 - \nu)}{\mu\nu} + 1 =
\frac12\log\frac1{25} + 1 < 0$, so $T_N \le 0$ and no iteration $1 \le t \le T_N$ exists.
The printed count lacks the lower bound $1$. -/
theorem equation_19_counterexample : ¬ equation_19_printed (EuclideanSpace ℝ (Fin 2)) := by
  intro h
  have hrel : definition_4 H₂ !₂[1, 10] = {1, -1} := relevantEigenvalues_H₂_w
  obtain ⟨t, ht1, ht2, -⟩ := h H₂ !₂[1, 10] 1 1 1 1 (100 / 101) (-1) (diagOp_isSymmetric _)
    one_pos one_pos
    (by
      rw [hrel]; intro m hm
      rcases Finset.mem_insert.1 hm with rfl | hm
      · norm_num
      · rw [Finset.mem_singleton.1 hm]; norm_num)
    one_pos (by norm_num) (by norm_num) (by rw [hrel]; simp) (by norm_num) (by norm_num)
    (by
      rw [norm_relevantProjection_sq_eq (diagOp_isSymmetric _), projNormSq_H₂_w, projNormSq_H₂_w]
      norm_num)
  have hc : ⌈√(2 * ((1 : ℝ) + 1) / 1) / 4 *
      Real.log (2 * (1 + 1) * (1 - 100 / 101) / (1 * (100 / 101))) + 1⌉₊ = 0 := by
    rw [Nat.ceil_eq_zero]
    have h4 : √(2 * ((1 : ℝ) + 1) / 1) = 2 := by
      rw [show 2 * ((1 : ℝ) + 1) / 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hl : Real.log (2 * (1 + 1) * (1 - 100 / 101) / (1 * (100 / 101))) = -Real.log 25 := by
      rw [show (2 * (1 + 1) * (1 - 100 / 101) / (1 * (100 / 101)) : ℝ) = (25)⁻¹ by norm_num,
        Real.log_inv]
    rw [h4, hl]
    linarith [two_le_log_twentyFive]
  rw [hc] at ht2
  omega

/-- **(19)** of [liu2023newton], as derived from Corollary 2. Let $\mathbf{H}$ be symmetric with
$|\lambda| \le L_g$ for $\lambda \in \Psi(\mathbf{H}, \mathbf{g})$ (Assumption 1), and let
Assumption 5 (iii) hold: $\lambda_j \in \Psi(\mathbf{H}, \mathbf{g})$, $\lambda_j < 0$,
$|\lambda_j| \ge \mu > 0$ and $\|\mathbf{U}_{j-}\mathbf{U}_{j-}^\top\mathbf{g}\|^2 \ge
\nu\|\mathbf{U}\mathbf{U}^\top\mathbf{g}\|^2$, $\nu > 0$. Then, for every $\eta$, Algorithm 1 stops
within
$$T_N' = \max\Big\{1, \min\Big\{\Big\lceil\frac{\sqrt{(L_g + \mu)/\mu}}{4}
\log\frac{4L_g(1 - \nu)}{\mu\nu} + 1\Big\rceil, \mathfrak g\Big\}\Big\}$$
iterations, and within one iteration if $\psi_+ = 0$.

**Correction.** The printed count is false (`LiuRoostaNewtonMR.equation_19_counterexample`): it can
be nonpositive, while Algorithm 1 runs at least one iteration; the count here is at least $1$.
Moreover, the printed constants $\sqrt{2(L_g + \mu)/\mu}$ and $2(L_g + \mu)(1 - \nu)/(\mu\nu)$
do not follow from Corollary 2, which gives the count above with $\kappa_j \le L_g/\mu$ (and the
backbone's threshold $4\kappa_j$); whether the printed constants hold once the count is at least
$1$ is not established, and no counterexample is known. -/
theorem equation_19 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hLg : ∀ m ∈ definition_4 H g, |m| ≤ Lg)
    {μ ν lamJ : ℝ} (hμ : 0 < μ) (hν0 : 0 < ν) (hJ : lamJ ∈ definition_4 H g) (hJ0 : lamJ < 0)
    (hJμ : μ ≤ -lamJ)
    (hνJ : ν * ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2 ≤
      projNormSq H g (· ≤ lamJ)) (η : ℝ) :
    algorithm_1_iterations H g η ≤
      max 1 (min ⌈√((Lg + μ) / μ) / 4 * Real.log (4 * Lg * (1 - ν) / (μ * ν)) + 1⌉₊
        (Krylov.grade (H : E →ₗ[ℝ] E) g)) ∧
    (psiPos H g = 0 → algorithm_1_iterations H g η = 1) := by
  classical
  have hg : g ≠ 0 := ne_zero_of_mem_definition_4 hJ
  have hLgJ : -lamJ ≤ Lg := by have := hLg _ hJ; rwa [abs_of_neg hJ0] at this
  have hLg0 : 0 < Lg := by linarith
  refine ⟨?_, fun hpos => ?_⟩
  · set w : ℝ → ℝ := fun m => ‖(Module.End.eigenspace (H : E →ₗ[ℝ] E) m).starProjection g‖ ^ 2
    set num := ∑ m ∈ Krylov.relevantEigenvalues (H : E →ₗ[ℝ] E) g with m ≤ lamJ, w m
    set den := ∑ m ∈ Krylov.relevantEigenvalues (H : E →ₗ[ℝ] E) g with m ≠ 0, w m
    have hw : ∀ m, 0 ≤ w m := fun _ => by positivity
    have hden : ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2 = den :=
      Krylov.norm_relevantProjection_sq hH g
    have hnumeq : projNormSq H g (· ≤ lamJ) = num := projNormSq_eq _ _ _
    have hnum0 : 0 < num := lt_of_lt_of_le
      (pow_pos (norm_pos_iff.2 (Krylov.mem_relevantEigenvalues.1 hJ)) 2)
      (Finset.single_le_sum (f := w) (fun m _ => hw m) (Finset.mem_filter.2 ⟨hJ, le_rfl⟩))
    have hnumden : num ≤ den := Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
      simp only [Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, (hm.2.trans_lt hJ0).ne⟩) fun _ _ _ => hw _
    have hden0 : 0 < den := hnum0.trans_le hnumden
    have hνJ1 : num / den ≤ 1 := (div_le_one hden0).2 hnumden
    have hνJ0 : 0 < num / den := div_pos hnum0 hden0
    have hννJ : ν ≤ num / den := by
      rw [le_div_iff₀ hden0]; rw [hden, hnumeq] at hνJ; linarith
    have h1 := NewtonMR.stopIndex_le_of_neg (η := η) hH hg hLg0
      (fun m hm => (le_abs_self m).trans (hLg m hm)) hJ hJ0 (κ := Lg / -lamJ) rfl rfl
    obtain ⟨m, hm, hN⟩ := (NewtonMR.exists_isNPCAt_iff hH).2 ⟨lamJ, hJ, hJ0.le⟩
    have h2 := NewtonMR.stopIndex_le_of_isNPCAt_or_isSOLAt (η := η) (Or.inl hN)
    have hκ0 : 0 ≤ Lg / -lamJ := div_nonneg hLg0.le (by linarith)
    have hκ : Lg / -lamJ ≤ Lg / μ := div_le_div_of_nonneg_left hLg0.le hμ hJμ
    have hK : Lg / -lamJ + 1 ≤ (Lg + μ) / μ := by
      rw [add_div, div_self hμ.ne']; linarith
    have hratio : (1 - num / den) / (num / den) ≤ (1 - ν) / ν := by
      rw [div_le_div_iff₀ hνJ0 hν0]; nlinarith
    have hX0 : 0 ≤ 4 * (Lg / -lamJ) * (1 - num / den) / (num / den) :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) hνJ0.le
    have hXY : 4 * (Lg / -lamJ) * (1 - num / den) / (num / den) ≤
        4 * Lg * (1 - ν) / (μ * ν) := by
      rw [mul_div_assoc, show 4 * Lg * (1 - ν) / (μ * ν) = 4 * (Lg / μ) * ((1 - ν) / ν) by
        field_simp]
      exact mul_le_mul (by linarith) hratio (div_nonneg (by linarith) hνJ0.le) (by positivity)
    have h3 := max_one_ceil_le hκ0 hK hX0 hXY
    unfold algorithm_1_iterations
    have : NewtonMR.stopIndex H g η + 1 ≤
        max 1 ⌈√((Lg + μ) / μ) / 4 * Real.log (4 * Lg * (1 - ν) / (μ * ν)) + 1⌉₊ := h1.trans h3
    omega
  · have hnp : ∀ m ∈ Krylov.relevantEigenvalues (H : E →ₗ[ℝ] E) g, m ≤ 0 := by
      intro m hm
      have := Finset.card_eq_zero.1 hpos
      by_contra hlt
      have : m ∈ (Krylov.relevantEigenvalues (H : E →ₗ[ℝ] E) g).filter (0 < ·) :=
        Finset.mem_filter.2 ⟨hm, not_le.1 hlt⟩
      simp_all
    unfold algorithm_1_iterations
    rw [(NewtonMR.stopIndex_eq_zero_of_forall_nonpos (η := η) hH hg hnp).2]

variable (E) in
/-- **(20)** of [liu2023newton] as printed. Let $\mathbf{H}$ be symmetric, $\theta, \varepsilon_g >
0$, $\eta = \theta\sqrt{\varepsilon_g}$, $|\lambda| \le L_g$ for $\lambda \in \Psi(\mathbf{H},
\mathbf{g})$ (Assumption 1), Assumption 5 and $\mathbf{H}\mathbf{g} \ne \mathbf{0}$. Then the
inexactness condition (6) holds at some iteration $1 \le t \le T_S$ of Algorithm 1 (without the
NPC test), where
$$T_S = \min\Big\{\Big\lceil\frac{\sqrt{L_g/\mu}}{4}\log\Big[4\Big/\Big(\frac{\eta^2}{L_g^2 +
\eta^2} - (1 - \nu)\Big)\Big] + 1\Big\rceil, \mathfrak g\Big\}.$$

This proposition is false (`LiuRoostaNewtonMR.equation_20_counterexample`); the corrected count is
`LiuRoostaNewtonMR.equation_20`. -/
def equation_20_printed : Prop :=
  ∀ (H : E →L[ℝ] E) (g : E) (Lg θ εg μ ν : ℝ), (H : E →ₗ[ℝ] E).IsSymmetric → 0 < θ → 0 < εg →
    (∀ m ∈ definition_4 H g, |m| ≤ Lg) → Assumption5 H g Lg θ εg μ ν → H g ≠ 0 →
    ∃ t, 1 ≤ t ∧ t ≤ min ⌈√(Lg / μ) / 4 * Real.log (4 / ((θ * √εg) ^ 2 /
        (Lg ^ 2 + (θ * √εg) ^ 2) - (1 - ν))) + 1⌉₊ (Krylov.grade (H : E →ₗ[ℝ] E) g) ∧
      NewtonMR.IsSOLAt H g (θ * √εg) (t - 1)

/-- `LiuRoostaNewtonMR.equation_20_printed` is false: for $\mathbf{H} = \operatorname{diag}(1,
-1)$, $\mathbf{g} = (1, 1)$ and $L_g = \mu = \nu = \theta = \varepsilon_g = 1$, Assumption 5 (i)
holds with $\lambda_i = 1$, $\lambda_j = -1$, and $T_S \le \mathfrak g = 2$; but
$\mathbf{H}\mathbf{g} \perp \mathbf{g}$ gives $\mathbf{s}_0 = \mathbf{s}_1 = \mathbf{0}$, so
$\|\mathbf{H}\mathbf{r}_{t-1}\| = \sqrt2 > 0 = \eta\|\mathbf{H}\mathbf{s}_{t-1}\|$ for $t = 1, 2$.
The cap $\min\{\cdot, \mathfrak g\}$ is wrong on its own, since (6) is only guaranteed for
$\mathbf{s}_{\mathfrak g}$, at iteration $\mathfrak g + 1$. The rate in $\sqrt{L_g/\mu}$ below
the cap comes from the false Lemma 4 and Corollary 1 and is not established. -/
theorem equation_20_counterexample : ¬ equation_20_printed (EuclideanSpace ℝ (Fin 2)) := by
  intro h
  have hrel : definition_4 H₂ !₂[1, 1] = {1, -1} := relevantEigenvalues_H₂
  have hgr : Krylov.grade (H₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) !₂[1, 1] = 2 := by
    rw [Krylov.grade_eq_card_relevantEigenvalues (diagOp_isSymmetric _), relevantEigenvalues_H₂,
      Finset.card_pair (by norm_num)]
  have hHg : H₂ !₂[(1 : ℝ), 1] ≠ 0 := by
    intro h0
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0
    simp [diagOp_apply] at this
  have hA : Assumption5 H₂ !₂[1, 1] 1 1 1 1 1 := by
    refine ⟨one_pos, by norm_num, le_rfl, fun _ => Or.inl ⟨1, by rw [hrel]; simp, -1,
      by rw [hrel]; simp, one_pos, by norm_num, by norm_num, ?_⟩⟩
    rw [norm_relevantProjection_sq_eq (diagOp_isSymmetric _), projNormSq_H₂, projNormSq_H₂]
    norm_num
  obtain ⟨t, ht1, ht2, hsol⟩ := h H₂ !₂[1, 1] 1 1 1 1 1 (diagOp_isSymmetric _) one_pos one_pos
    (by
      rw [hrel]; intro m hm
      rcases Finset.mem_insert.1 hm with rfl | hm
      · norm_num
      · rw [Finset.mem_singleton.1 hm]; norm_num) hA hHg
  rw [hgr] at ht2
  have hit : NewtonMR.iterate H₂ !₂[1, 1] (t - 1) = 0 := by
    rcases (show t - 1 = 0 ∨ t - 1 = 1 by omega) with h0 | h0 <;> rw [h0]
    · exact NewtonMR.iterate_zero
    · exact (NewtonMR.eq_iterate_of_lt_grade (by rw [hgr]; norm_num)
        isMinResidualIterate_H₂).symm
  have hr : NewtonMR.residual H₂ !₂[1, 1] (t - 1) = -!₂[1, 1] := by
    rw [NewtonMR.residual_def, hit, map_zero, sub_zero]
  rw [NewtonMR.IsSOLAt, hr, hit, map_zero, norm_zero, mul_zero, norm_le_zero_iff, map_neg,
    neg_eq_zero] at hsol
  exact hHg hsol

omit [FiniteDimensional ℝ E] in
/-- If $\mathbf{H}\mathbf{g} = \mathbf{0} \ne \mathbf{g}$, Algorithm 1 declares $\mathbf{g}$ a
zero-curvature direction at the first iteration. -/
theorem algorithm_1_iterations_eq_one_of_apply_eq_zero {H : E →L[ℝ] E} {g : E} (hg : g ≠ 0)
    (hHg : H g = 0) (η : ℝ) : algorithm_1_iterations H g η = 1 := by
  have hN : NewtonMR.IsNPCAt H g 0 := by
    refine ⟨by simpa using hg, ?_⟩
    simp [hHg]
  have := NewtonMR.stopIndex_le_of_isNPCAt_or_isSOLAt (η := η) (Or.inl hN)
  unfold algorithm_1_iterations
  omega

/-- **(20)** of [liu2023newton], corrected. Let $\mathbf{H}$ be symmetric with $|\lambda| \le L_g$
for $\lambda \in \Psi(\mathbf{H}, \mathbf{g})$ (Assumption 1), $\theta, \varepsilon_g > 0$,
$\eta = \theta\sqrt{\varepsilon_g}$, $\mathbf{H}\mathbf{g} \ne \mathbf{0}$, let
`LiuRoostaNewtonMR.Assumption5Corrected` hold, and let $\theta' = \frac{\eta^2}{L_g^2 + \eta^2} -
(1 - \nu) > 0$. Then Algorithm 1 stops within
* $\lceil\frac{L_g}{2\mu}\log\frac4{\theta'} + 2\rceil$ iterations in case (i), with (6)
  (`NewtonMR.stopIndex_le_of_abs_le`, from the corrected Lemma 4: the rate is in $L_g/\mu$, not
  $\sqrt{L_g/\mu}$);
* in case (ii), the printed $\lceil\frac{\sqrt{L_g/\mu}}{4}\log\frac4{\theta'} + 1\rceil$
  iterations if $\psi_- = 0$, with (6) (`NewtonMR.stopIndex_le_of_nonneg`, the corrected
  Corollary 1), and the count of case (i) otherwise;
* $T_N'$ of `LiuRoostaNewtonMR.equation_19` iterations in case (iii);
so within the maximum of the three counts; it always stops within $\mathfrak g + 1$
(`LiuRoostaNewtonMR.algorithm_1_le_grade`), not $\mathfrak g$.

**Correction.** The printed count is false (`LiuRoostaNewtonMR.equation_20_counterexample`). The
proved count has the rate $L_g/\mu$ in case (i), and in case (ii) unless $\psi_- = 0$, since the
printed Lemma 4 and Corollary 1 are false (`LiuRoostaNewtonMR.lemma_4_counterexample`,
`LiuRoostaNewtonMR.corollary_1_counterexample`); the cap is $\mathfrak g + 1$. -/
theorem equation_20 {H : E →L[ℝ] E} {g : E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hLg : ∀ m ∈ definition_4 H g, |m| ≤ Lg) {θ εg μ ν : ℝ} (hθ : 0 < θ) (hεg : 0 < εg)
    (h5 : Assumption5Corrected H g Lg θ εg μ ν) (hHg : H g ≠ 0) :
    algorithm_1_iterations H g (θ * √εg) ≤
      max (max ⌈Lg / (2 * μ) * Real.log (4 / ((θ * √εg) ^ 2 / (Lg ^ 2 + (θ * √εg) ^ 2) -
          (1 - ν))) + 2⌉₊
        ⌈√(Lg / μ) / 4 * Real.log (4 / ((θ * √εg) ^ 2 / (Lg ^ 2 + (θ * √εg) ^ 2) -
          (1 - ν))) + 1⌉₊)
      (max 1 ⌈√((Lg + μ) / μ) / 4 * Real.log (4 * Lg * (1 - ν) / (μ * ν)) + 1⌉₊) := by
  classical
  obtain ⟨hμ, hνlow, hν1, hcases⟩ := h5
  set η := θ * √εg with hηdef
  have hη : 0 < η := mul_pos hθ (Real.sqrt_pos.2 hεg)
  have hη2 : θ ^ 2 * εg = η ^ 2 := by rw [hηdef, mul_pow, Real.sq_sqrt hεg.le]
  rw [hη2] at hνlow
  have hD : 0 < Lg ^ 2 + η ^ 2 := by positivity
  have hsplit : η ^ 2 / (Lg ^ 2 + η ^ 2) = 1 - Lg ^ 2 / (Lg ^ 2 + η ^ 2) := by
    field_simp; ring
  set θ' := η ^ 2 / (Lg ^ 2 + η ^ 2) - (1 - ν) with hθ'def
  have hθ' : 0 < θ' := by rw [hθ'def, hsplit]; linarith
  have hθ'1 : θ' ≤ 1 := by
    have : 0 ≤ Lg ^ 2 / (Lg ^ 2 + η ^ 2) := by positivity
    rw [hθ'def, hsplit]; linarith
  have hlog : 0 ≤ Real.log (4 / θ') :=
    Real.log_nonneg (by rw [le_div_iff₀ hθ']; linarith)
  have hg : g ≠ 0 := fun h0 => hHg (by rw [h0, map_zero])
  rcases hcases hHg with ⟨lamI, hI, lamJ, hJ, hI0, hJ0, hmin, hν⟩ |
    ⟨lamI, hI, hI0, hIμ, hν⟩ | ⟨lamJ, hJ, hJ0, hJμ, hν⟩
  · have hIμ : μ ≤ lamI := hmin.trans (min_le_left _ _)
    have hJμ : μ ≤ -lamJ := hmin.trans (min_le_right _ _)
    have hμLg : μ ≤ Lg := hIμ.trans ((le_abs_self _).trans (hLg _ hI))
    have hsum := hν.trans (projNormSq_le_sum (Q := fun m => μ ≤ |m|) fun m _ hm => by
      rcases hm with hm | hm
      · exact hIμ.trans (hm.trans (le_abs_self m))
      · exact hJμ.trans ((neg_le_neg hm).trans (neg_le_abs m)))
    have h1 := NewtonMR.stopIndex_le_of_abs_le hH hHg hη hμ hμLg hLg hsum hθ'
    rw [← hθ'def] at h1
    have hx : 0 ≤ Lg / μ / 2 * Real.log (4 / θ') + 1 :=
      add_nonneg (mul_nonneg (div_nonneg (div_nonneg (hμ.le.trans hμLg) hμ.le) two_pos.le)
        hlog) one_pos.le
    have h2 : ⌈Lg / μ / 2 * Real.log (4 / θ') + 1⌉₊ + 1 =
        ⌈Lg / (2 * μ) * Real.log (4 / θ') + 2⌉₊ := by
      rw [← Nat.ceil_add_one hx]; congr 1; field_simp; ring
    unfold algorithm_1_iterations
    exact le_max_of_le_left (le_max_of_le_left (by omega))
  · have hμLg : μ ≤ Lg := hIμ.trans ((le_abs_self _).trans (hLg _ hI))
    by_cases hneg : psiNeg H g ≠ 0
    · have hsum := hν.trans (projNormSq_le_sum (Q := fun m => μ ≤ |m|) fun m _ hm =>
        hIμ.trans (hm.trans (le_abs_self m)))
      have h1 := NewtonMR.stopIndex_le_of_abs_le hH hHg hη hμ hμLg hLg hsum hθ'
      rw [← hθ'def] at h1
      have hx : 0 ≤ Lg / μ / 2 * Real.log (4 / θ') + 1 :=
        add_nonneg (mul_nonneg (div_nonneg (div_nonneg (hμ.le.trans hμLg) hμ.le) two_pos.le)
          hlog) one_pos.le
      have h2 : ⌈Lg / μ / 2 * Real.log (4 / θ') + 1⌉₊ + 1 =
          ⌈Lg / (2 * μ) * Real.log (4 / θ') + 2⌉₊ := by
        rw [← Nat.ceil_add_one hx]; congr 1; field_simp; ring
      unfold algorithm_1_iterations
      exact le_max_of_le_left (le_max_of_le_left (by omega))
    push Not at hneg
    have hnn : ∀ m ∈ definition_4 H g, 0 ≤ m := by
      intro m hm
      by_contra hlt
      have := one_le_psiNeg_iff.2 ⟨m, hm, not_le.1 hlt⟩
      omega
    have hsum := hν.trans (projNormSq_le_sum (Q := fun m => μ ≤ m) fun m _ hm => hIμ.trans hm)
    have h1 := NewtonMR.stopIndex_le_of_nonneg hH hHg hη hμ hμLg hnn
      (fun m hm => (le_abs_self m).trans (hLg m hm)) hsum hθ'
    rw [← hθ'def] at h1
    have hx : 0 ≤ √(Lg / μ) / 4 * Real.log (4 / θ') := mul_nonneg (by positivity) hlog
    have h2 := Nat.ceil_add_one hx
    unfold algorithm_1_iterations
    exact le_max_of_le_left (le_max_of_le_right (by omega))
  · have hν0 : 0 < ν := lt_of_le_of_lt (by positivity) hνlow
    have h1 := (equation_19 hH hLg hμ hν0 hJ hJ0 hJμ hν η).1
    exact le_max_of_le_right (h1.trans (max_le_max le_rfl (min_le_left _ _)))

/-- The per-call count $T$ of Theorems 4 and 6 of [liu2023newton]: the maximum of the three counts
of `LiuRoostaNewtonMR.equation_20` without the cap $\mathfrak g$, with
$\theta' = \frac{\eta^2}{L_g^2 + \eta^2} - (1 - \nu)$:
$$T = \max\Big\{\Big\lceil\frac{L_g}{2\mu}\log\frac4{\theta'} + 2\Big\rceil,
\Big\lceil\frac{\sqrt{L_g/\mu}}4\log\frac4{\theta'} + 1\Big\rceil, 1,
\Big\lceil\frac{\sqrt{(L_g + \mu)/\mu}}4\log\frac{4L_g(1 - \nu)}{\mu\nu} + 1\Big\rceil\Big\}.$$ -/
noncomputable def countT (Lg η μ ν : ℝ) : ℕ :=
  max (max ⌈Lg / (2 * μ) * Real.log (4 / (η ^ 2 / (Lg ^ 2 + η ^ 2) - (1 - ν))) + 2⌉₊
      ⌈√(Lg / μ) / 4 * Real.log (4 / (η ^ 2 / (Lg ^ 2 + η ^ 2) - (1 - ν))) + 1⌉₊)
    (max 1 ⌈√((Lg + μ) / μ) / 4 * Real.log (4 * Lg * (1 - ν) / (μ * ν)) + 1⌉₊)

/-- Under Assumptions 1–4 and `LiuRoostaNewtonMR.Assumption5Corrected` at the points of the
sublevel set with $\|\nabla f(x)\| > \varepsilon_g$, every call of Algorithm 1 made by
Algorithms 4 and 5 at such a point stops within `LiuRoostaNewtonMR.countT` iterations. -/
theorem algorithm_1_iterations_le_countT
    (hA : NewtonMR.NonconvexAssumptions f x₀ P flow Lg LH σ ω) {μ ν : ℝ}
    (h5 : ∀ x, f x ≤ f x₀ → P.εg < ‖gradient f x‖ →
      Assumption5Corrected (Optimization.hessianOperator f x) (gradient f x) Lg P.θ P.εg μ ν)
    (hx : f x ≤ f x₀) (hg : P.εg < ‖gradient f x‖) :
    algorithm_1_iterations (Optimization.hessianOperator f x) (gradient f x) P.η ≤
      countT Lg P.η μ ν := by
  by_cases hHg : Optimization.hessianOperator f x (gradient f x) = 0
  · have hg0 : gradient f x ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hg; linarith [hA.valid.εg_pos]
    rw [algorithm_1_iterations_eq_one_of_apply_eq_zero hg0 hHg P.η]
    exact le_max_of_le_right (le_max_left _ _)
  · exact equation_20 (Optimization.hessianOperator_isSymmetric hA.contDiff.contDiffAt)
      (hA.relevant_le x hx) hA.valid.θ_pos hA.valid.εg_pos (h5 x hx hg) hHg

/-- **Theorem 4** of [liu2023newton] (optimal operation complexity of Algorithm 4), explicit form.
Under Assumptions 1–4, $f \ge f_{low}$, and `LiuRoostaNewtonMR.Assumption5Corrected` with the same
$\mu$, $\nu$ at every point of the sublevel set with $\|\nabla f(x)\| > \varepsilon_g$: the first
index $k$ with $\|\nabla f(x_k)\| \le \varepsilon_g$ in Algorithm 4 satisfies $k \le \lceil K\rceil$
($K$ of Theorem 3), so at most $\lceil K\rceil + 1$ gradients are evaluated, and the calls of
Algorithm 1 at $x_0, \dots, x_{k-1}$ use at most $T\lceil K\rceil$ Hessian-vector products (one per
iteration of Algorithm 1), $T$ = `LiuRoostaNewtonMR.countT`.

**Reading.** The $\mathcal{O}$-bound is stated with an explicit count. The paper's split
$T_SK_S + T_NK_N$ is not used: an NPC call may cost the SOL count, which grows like
$\log(1/\varepsilon_g)$, so the bound is $\tilde{\mathcal{O}}(\varepsilon_g^{-3/2})$ rather than
the claimed $\mathcal{O}(\varepsilon_g^{-3/2})$ (`NewtonMR.cost_le_of_forall_stopIndex_le` also
gives the split with per-type bounds). -/
theorem theorem_4 (hA : NewtonMR.NonconvexAssumptions f x₀ P flow Lg LH σ ω) {μ ν : ℝ}
    (h5 : ∀ x, f x ≤ f x₀ → P.εg < ‖gradient f x‖ →
      Assumption5Corrected (Optimization.hessianOperator f x) (gradient f x) Lg P.θ P.εg μ ν) :
    ∃ k ≤ ⌈(f x₀ - flow) * P.εg ^ (-(3 / 2 : ℝ)) /
        min (min (NewtonMR.c1 P LH σ) (NewtonMR.c2 P Lg LH σ)) (NewtonMR.c3 P LH ω)⌉₊,
      ‖gradient f (algorithm_4 f P x₀ k)‖ ≤ P.εg ∧
      (∀ l < k, P.εg < ‖gradient f (algorithm_4 f P x₀ l)‖) ∧
      ∑ l ∈ Finset.range k, algorithm_1_iterations
          (Optimization.hessianOperator f (algorithm_4 f P x₀ l))
          (gradient f (algorithm_4 f P x₀ l)) P.η ≤
        countT Lg P.η μ ν * ⌈(f x₀ - flow) * P.εg ^ (-(3 / 2 : ℝ)) /
          min (min (NewtonMR.c1 P LH σ) (NewtonMR.c2 P Lg LH σ)) (NewtonMR.c3 P LH ω)⌉₊ := by
  obtain ⟨k, hk, hgk, hbig, hsum, -⟩ := NewtonMR.cost_le_of_forall_stopIndex_le hA
    fun x hx hg => algorithm_1_iterations_le_countT hA h5 hx hg
  exact ⟨k, hk, hgk, hbig, hsum⟩

end Counts

/-! ### §3.3.1: Algorithm 5, (21), Lemma 10 and Theorem 5 -/

variable (f P) in
/-- **Algorithm 5** of [liu2023newton] (Newton-MR with second-order complexity guarantee), from
$x_0$ with the parameters $P$ and a sequence $\xi$ of unit vectors: the iterates, `some x_k` while
the method runs and `none` after termination. While $\|\nabla f(x_k)\| > \varepsilon_g$ the step
is that of Algorithm 4. Otherwise Algorithm 1 is called with
$(\nabla^2 f(x_k) + \frac{\varepsilon_H}{2}I, \tilde g, 0)$ for $\tilde g = \xi_k$; on SOL the
method terminates with output $x_k$, and on NPC with direction $r$ the step is
$x_{k+1} = x_k + \alpha_k d_k$ with $d_k = -\operatorname{Sign}(\langle \nabla f(x_k), r\rangle)
r/\|r\|$ and $\alpha_k$ the largest step satisfying (21).

**Reading.** The random vectors $\tilde g$ are the entries of a sequence $\xi$ of unit vectors,
drawn independently and uniformly in Theorems 5 and 6; $\operatorname{Sign}(0)$, which the source
lets be chosen arbitrarily, is $1$; the step is the largest one satisfying (21), as in
`LiuRoostaNewtonMR.algorithm_4`.

This is `NewtonMR.runSecondOrder f P x₀ ξ`; termination at iteration $k$ at $x$ is
`NewtonMR.TerminatesAt f P x₀ ξ k x`. -/
noncomputable abbrev algorithm_5 (x₀ : E) (ξ : ℕ → Metric.sphere (0 : E) 1) : ℕ → Option E :=
  NewtonMR.runSecondOrder f P x₀ ξ

/-- The line-search condition (21) of [liu2023newton]:
$f(x + \alpha d) \le f(x) + \frac12\rho\alpha^2\langle d, \nabla^2 f(x) d\rangle$. It is
`NewtonMR.IsCurvatureDecrease`. -/
abbrev equation_21 (f : E → ℝ) (ρ : ℝ) (x d : E) (α : ℝ) : Prop :=
  NewtonMR.IsCurvatureDecrease f ρ x d α

/-- (21) unfolded. -/
theorem equation_21_iff {ρ α : ℝ} :
    equation_21 f ρ x d α ↔ f (x + α • d) ≤
      f x + 1 / 2 * ρ * α ^ 2 * ⟪d, Optimization.hessianOperator f x d⟫ := by
  rw [equation_21, NewtonMR.IsCurvatureDecrease, real_inner_comm]

/-- The display after (21) of [liu2023newton]: if the direction $d$ of Algorithm 5 at $x$ with
seed $\tilde g$ comes from the NPC direction $r$ returned by Algorithm 1 for
$(\tilde H, \tilde g, 0)$, $\tilde H = \nabla^2 f(x) + \frac{\varepsilon_H}{2}I$, then $\|d\| = 1$
and
$$\langle d, \nabla^2 f(x) d\rangle = \frac{\langle r, \tilde H r\rangle}{\|r\|^2} -
\frac{\varepsilon_H}{2} \le -\frac{\varepsilon_H}{2},$$
so that (21) needs no further Hessian-vector product. By (29c) (`LiuRoostaNewtonMR.lemma_11`)
the quotient is the MINRES quantity $-c_{t-1}\gamma_t$. -/
theorem equation_21_curvature {g' : E}
    (h : NewtonMR.secondOrderDirection f P x g' = some d) :
    ‖d‖ = 1 ∧ ⟪d, Optimization.hessianOperator f x d⟫ ≤ -(P.εH / 2) ∧
      ∃ r, r ≠ 0 ∧ algorithm_1 (Optimization.hessianOperator f x +
          (P.εH / 2) • (1 : E →L[ℝ] E)) g' 0 = (.npc, r) ∧
        ⟪d, Optimization.hessianOperator f x d⟫ =
          ⟪r, (Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E)) r⟫ / ‖r‖ ^ 2 -
            P.εH / 2 := by
  obtain ⟨hd1, -, hHd, r, hr0, hr, heq⟩ := NewtonMR.secondOrderDirection_spec h
  refine ⟨hd1, by rw [real_inner_comm]; exact hHd, r, hr0, hr, ?_⟩
  rw [real_inner_comm, heq, real_inner_comm]

/-- **Lemma 10** of [liu2023newton]. Under Assumption 2 with $L_H > 0$, valid parameters and
$f \ge f_{low}$, if the second-order branch of Algorithm 5 at $x_k$ returns an NPC direction
$d_k$ (`NewtonMR.secondOrderDirection f P x_k g̃ = some d_k`), the next iterate
$x_{k+1} = x_k + \alpha_k d_k$ satisfies
$$f(x_{k+1}) - f(x_k) \le -c_4\varepsilon_H^3, \qquad c_4 = \frac{9\rho(1 - \rho)^2}{16L_H^2},$$
$c_4$ = `NewtonMR.c4`, with $\rho = \rho_C$ the parameter of (21).

**Typo.** The source defines $c_4$ with a minus sign, which would make $c_4 < 0$ and the bound
an increase; the proof derives the positive constant.

**Generalization.** The hypothesis $\lambda_{\min}(\nabla^2 f(x_k)) \le -\varepsilon_H$ is not
needed: only $\langle d_k, \nabla^2 f(x_k) d_k\rangle \le -\varepsilon_H/2$ is used.

**Reading.** $f \ge f_{low}$, implicit in the source, makes the largest step satisfying (21)
exist; $L_H > 0$, as in `LiuRoostaNewtonMR.lemma_7`. -/
theorem lemma_10 (hP : P.Valid) (hflow : ∀ y, flow ≤ f y) (h2 : Assumption2 f LH)
    (hLH : 0 < LH) {g' : E} (h : NewtonMR.secondOrderDirection f P x g' = some d) :
    f (NewtonMR.secondOrderStep f P x d) - f x ≤ -(NewtonMR.c4 P LH * P.εH ^ 3) := by
  have := NewtonMR.decrease_secondOrder hP h2.1 h2.2 hLH hflow h
  linarith

section Random

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Theorem 5** of [liu2023newton] (optimal iteration complexity of Algorithm 5). Under
Assumptions 1–4 and $f \ge f_{low}$, with
$$K = \Big\lceil\frac{2(f(x_0) - f_{low})}{\min\{c_1, c_2, c_3, c_4\}}
\max\{\varepsilon_g^{-3/2}, \varepsilon_H^{-3}\} + 1\Big\rceil$$
(`NewtonMR.kBar2`), for seeds $\tilde g = \xi_k$ drawn independently and uniformly from the unit
sphere, with probability one Algorithm 5 terminates at some iteration $k < K$ at a point $x$
satisfying (3).

**Reading.** "With probability one" is stated for the outer measure of the event under
`MeasureTheory.Measure.infinitePi`, which is not shown to be measurable
(`NewtonMR.ae_exists_isApproxSecondOrder` gives the almost-everywhere form for a measurable
event); $f^\star$ is any lower bound $f_{low}$; the restriction
$\varepsilon_g, \varepsilon_H \le 1$ is not needed. The paper's final display budgets the
decrease of $\mathcal{K}_1$ and $\mathcal{K}_2$ separately, which would need the factor $3$
in $K$; with one shared budget (`NewtonMR.lt_kBar2_of_counts`) the printed factor $2$ holds. -/
theorem theorem_5 (hA : NewtonMR.NonconvexAssumptions f x₀ P flow Lg LH σ ω) :
    Measure.infinitePi (fun _ : ℕ => Measure.uniformSphere E)
      {ξ | ∃ k < NewtonMR.kBar2 P Lg LH σ ω (f x₀ - flow), ∃ x,
        NewtonMR.TerminatesAt f P x₀ ξ k x ∧ definition_3 f x P.εg P.εH} = 1 :=
  NewtonMR.measure_exists_isApproxSecondOrder_eq_one hA

end Random

/-! ### §3.3.2: (22), Theorem 6, Assumption 6, (23), (24) and Corollary 4 -/

/-- The iteration count $T_L$ of (22) of [liu2023newton]:
$$T_L = \min\Big\{\Big\lceil\frac{\sqrt{L_g/\varepsilon_H}}{2}\log\frac{2.75d}{\delta^2} +
1\Big\rceil, d\Big\}, \qquad d = \dim E.$$ -/
noncomputable def countTL (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Lg εH δ : ℝ) : ℕ :=
  min ⌈√(Lg / εH) / 2 * Real.log (2.75 * Module.finrank ℝ E / δ ^ 2) + 1⌉₊ (Module.finrank ℝ E)

/-- **(22)** of [liu2023newton]. Let $f$ be $C^2$ at $x$ with $\|\nabla^2 f(x)\| \le L_g$ and
$\lambda_{\min}(\nabla^2 f(x)) \le -\varepsilon_H$, $\varepsilon_H > 0$ and $\delta \in (0, 1)$.
For $\tilde g$ uniform on the unit sphere, Algorithm 1 applied to
$(\nabla^2 f(x) + \frac{\varepsilon_H}{2}I, \tilde g, 0)$ needs more than $T_L$ iterations
(`LiuRoostaNewtonMR.countTL`) with probability at most $\delta$; since it stops with SOL only when
$\nabla^2 f(x) + \frac{\varepsilon_H}{2}I$ is positive definite on the Krylov space, it detects
NPC within $T_L$ iterations with probability at least $1 - \delta$.

**Correction.** The source bounds $\lambda_{\max}(\tilde H) - \lambda_{\min}(\tilde H)$ by
$2L_g$, which needs $\|\nabla^2 f(x)\| \le L_g$ for the full Hessian; Assumption 1 only bounds the
$\nabla f(x)$-relevant eigenvalues, while for a random $\tilde g$ every eigenvalue is relevant.
The printed proof therefore does not establish (22) under Assumption 1 alone; no counterexample is
known. The full bound is a hypothesis.

The proof specializes `NewtonMR.measure_secondOrderCost_gt_le`, which rests on the randomized
Lanczos estimate `Lanczos.measure_minRitz_gt_le`. -/
theorem equation_22 [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (hf : ContDiffAt ℝ 2 f x)
    (hH : ‖Optimization.hessianOperator f x‖ ≤ Lg) (hεH : 0 < P.εH)
    (hneg : minCurvature (iteratedFDeriv ℝ 2 f x) ≤ -P.εH) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Measure.uniformSphere E {s : Metric.sphere (0 : E) 1 | countTL E Lg P.εH δ <
      algorithm_1_iterations (Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E))
        s 0} ≤ ENNReal.ofReal δ :=
  NewtonMR.measure_secondOrderCost_gt_le hf hH hεH hneg hδ0 hδ1

section Random

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Theorem 6** of [liu2023newton] (optimal operation complexity of Algorithm 5), explicit form.
Under Assumptions 1–4, $f \ge f_{low}$, `LiuRoostaNewtonMR.Assumption5Corrected` with the same
$\mu$, $\nu$ at every point of the sublevel set with $\|\nabla f(x)\| > \varepsilon_g$,
$\|\nabla^2 f(x)\| \le L_g$ on the sublevel set, $\delta \in (0, 1)$, and the gap condition below:
for seeds drawn independently and uniformly from the unit sphere, with probability at least
$(1 - \delta)^K$ ($K$ of Theorem 5, `NewtonMR.kBar2`; outer measure) Algorithm 5 terminates at
some iteration $k < K$ at a point satisfying (3), and the iterations before $k$ use at most
$$T(\lfloor K_1\rfloor + \lfloor K_2\rfloor + 1) + T_L\lfloor K_2\rfloor$$
Hessian-vector products, with $T$ = `LiuRoostaNewtonMR.countT`, $T_L$ =
`LiuRoostaNewtonMR.countTL` of (22), $K_1 = (f(x_0) - f_{low})\varepsilon_g^{-3/2}/\min\{c_1, c_2,
c_3\}$ and $K_2 = (f(x_0) - f_{low})\varepsilon_H^{-3}/c_4$.

**Correction.** The proof bounds the cost of every second-order iteration by $T_L$, but (22) only
covers points with $\lambda_{\min}(\nabla^2 f(x)) \le -\varepsilon_H$; when
$-\varepsilon_H < \lambda_{\min}(\nabla^2 f(x)) \le -\varepsilon_H/2$ the solver may still return
a direction of negative curvature, at a cost $T_L$ does not bound. The statement assumes the gap
condition: at every point of the sublevel set with $\|\nabla f(x)\| \le \varepsilon_g$,
$\lambda_{\min}(\nabla^2 f(x)) \le -\varepsilon_H$ or $\lambda_{\min}(\nabla^2 f(x)) >
-\varepsilon_H/2$. Without it the bound holds with $\dim E + 1$ in place of $T_L$
(`NewtonMR.measure_cost_le_ge_of_le`). The full Hessian bound $\|\nabla^2 f(x)\| \le L_g$ is
assumed, as in `LiuRoostaNewtonMR.equation_22`. The printed proof does not establish the printed
statement without these two hypotheses; no counterexample is known.

**Reading.** The $\tilde{\mathcal{O}}$-bound is stated with explicit counts; the probability is
that of the outer measure, as in `LiuRoostaNewtonMR.theorem_5`. -/
theorem theorem_6 (hA : NewtonMR.NonconvexAssumptions f x₀ P flow Lg LH σ ω) {μ ν : ℝ}
    (h5 : ∀ x, f x ≤ f x₀ → P.εg < ‖gradient f x‖ →
      Assumption5Corrected (Optimization.hessianOperator f x) (gradient f x) Lg P.θ P.εg μ ν)
    (hH : ∀ x, f x ≤ f x₀ → ‖Optimization.hessianOperator f x‖ ≤ Lg)
    (hgap : ∀ x, f x ≤ f x₀ → ‖gradient f x‖ ≤ P.εg →
      minCurvature (iteratedFDeriv ℝ 2 f x) ≤ -P.εH ∨
        -(P.εH / 2) < minCurvature (iteratedFDeriv ℝ 2 f x))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 - ENNReal.ofReal δ) ^ NewtonMR.kBar2 P Lg LH σ ω (f x₀ - flow) ≤
      Measure.infinitePi (fun _ : ℕ => Measure.uniformSphere E)
        {ξ | ∃ k < NewtonMR.kBar2 P Lg LH σ ω (f x₀ - flow), ∃ x,
          NewtonMR.TerminatesAt f P x₀ ξ k x ∧ definition_3 f x P.εg P.εH ∧
          NewtonMR.runCost f P x₀ ξ k ≤
            countT Lg P.η μ ν * (⌊NewtonMR.kBar1 P Lg LH σ ω (f x₀ - flow)⌋₊ +
              ⌊(f x₀ - flow) * P.εH ^ (-3 : ℝ) / NewtonMR.c4 P LH⌋₊ + 1) +
            countTL E Lg P.εH δ *
              ⌊(f x₀ - flow) * P.εH ^ (-3 : ℝ) / NewtonMR.c4 P LH⌋₊} :=
  NewtonMR.measure_cost_le_ge hA
    (fun _ hx hg => algorithm_1_iterations_le_countT hA h5 hx hg) hH hgap hδ0 hδ1

end Random

/-- **Assumption 6** of [liu2023newton], the $(\iota, \mu, \varsigma)$-benign saddle property:
$\iota > 0$, $\mu > 0$, $0 \le \varsigma < \mu$, and every $x$ has $\|\nabla f(x)\| \ge \iota$,
$\lambda_{\min}(\nabla^2 f(x)) \le -\mu$ or $\lambda_{\min}(\nabla^2 f(x)) \ge -\varsigma$. -/
def Assumption6 (f : E → ℝ) (ι μ ς : ℝ) : Prop :=
  0 < ι ∧ 0 < μ ∧ 0 ≤ ς ∧ ς < μ ∧ ∀ x, ι ≤ ‖gradient f x‖ ∨
    minCurvature (iteratedFDeriv ℝ 2 f x) ≤ -μ ∨ -ς ≤ minCurvature (iteratedFDeriv ℝ 2 f x)

/-- The constant $c(d) = \Gamma(\frac d2)/(\sqrt\pi\,\Gamma(\frac{d-1}2))$ of (23) of
[liu2023newton], $d = \dim E$. -/
noncomputable def sphereConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
  Real.Gamma (Module.finrank ℝ E / 2) /
    (√Real.pi * Real.Gamma ((Module.finrank ℝ E - 1) / 2))

section Random

variable [MeasurableSpace E] [BorelSpace E]

/-- **(23)** of [liu2023newton], with a weaker constant. Let $d = \dim E \ge 2$, $u$ a unit vector
and $0 \le \nu < 1$. For $\tilde g$ uniform on the unit sphere,
$$\mathbb{P}(\langle u, \tilde g\rangle^2 \le \nu) \le 2c(d)\sqrt{\frac{\nu}{1 - \nu}},$$
$c(d)$ = `LiuRoostaNewtonMR.sphereConst`.

**Correction.** The source prints $2c(d)\sqrt\nu$ (for $d \ge 3$), which follows from the exact
density $c(d)(1 - s^2)^{(d-3)/2}$ of $\langle u, \tilde g\rangle$. That density is not
formalized; the bound here, from the slab estimate
`MeasureTheory.Measure.uniformSphere_inner_sq_le`, has the extra factor $1/\sqrt{1 - \nu}$. The
printed bound is believed true; only the weaker one is proved. The consequence used in (24),
$\langle u, \tilde g\rangle^2 \ge \delta^2/(4c(d)^2 + \delta^2)$ with probability at least
$1 - \delta$ (in place of the printed $\delta^2/(4c(d)^2)$), is the case
$\nu = \delta^2/(4c(d)^2 + \delta^2)$. -/
theorem equation_23 (hn : 2 ≤ Module.finrank ℝ E) {u : E} (hu : ‖u‖ = 1) {ν : ℝ} (hν0 : 0 ≤ ν)
    (hν1 : ν < 1) :
    Measure.uniformSphere E {b | ⟪u, (b : E)⟫ ^ 2 ≤ ν} ≤
      ENNReal.ofReal (2 * sphereConst E * √(ν / (1 - ν))) := by
  have := Measure.uniformSphere_inner_sq_le hn hu hν0 hν1
  rw [sphereConst, ← mul_div_assoc]
  exact this

end Random

/-- The iteration count $T_P$ of (24) of [liu2023newton], with the constant of
`LiuRoostaNewtonMR.equation_23`:
$$T_P = \min\Big\{\max\Big\{\Big\lceil\frac14\sqrt{\frac{L_g + \mu}{\mu - \varepsilon_H/2}}
\log\Big[\frac{4(L_g + \mu)}{\mu - \varepsilon_H/2}\cdot\frac{4c(d)^2}{\delta^2}\Big] +
1\Big\rceil, 3\Big\}, d\Big\}, \qquad d = \dim E.$$ -/
noncomputable def countTP (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Lg μ εH δ : ℝ) : ℕ :=
  min (max ⌈1 / 4 * √((Lg + μ) / (μ - εH / 2)) *
      Real.log (4 * (Lg + μ) / (μ - εH / 2) * (4 * sphereConst E ^ 2 / δ ^ 2)) + 1⌉₊ 3)
    (Module.finrank ℝ E)

section Random

variable [MeasurableSpace E] [BorelSpace E]

/-- **(24)** of [liu2023newton]. Let $f$ be $C^2$ at $x$ with $\|\nabla^2 f(x)\| \le L_g$,
$L_g \ge 0$, $\lambda_{\min}(\nabla^2 f(x)) \le -\mu$ where $\varepsilon_H/2 < \mu$,
$\varepsilon_H > 0$, $d = \dim E \ge 3$ and $\delta \in (0, 1)$. For $\tilde g$ uniform on the
unit sphere, Algorithm 1 applied to $(\nabla^2 f(x) + \frac{\varepsilon_H}{2}I, \tilde g, 0)$ needs
more than $T_P$ iterations (`LiuRoostaNewtonMR.countTP`) with probability at most $\delta$. Under
Assumption 6 this applies at every $x$ with $\|\nabla f(x)\| < \iota$ and
$\lambda_{\min}(\nabla^2 f(x)) < -\varsigma$.

**Correction.** $T_P$ has $\frac{4c(d)^2}{\delta^2}$ in place of the printed
$\frac{4c(d)^2}{\delta^2} - 1$, from the weaker constant of `LiuRoostaNewtonMR.equation_23` (the
printed constant is believed true, but it is not proved here). As in
`LiuRoostaNewtonMR.equation_22`, the bound $\|\nabla^2 f(x)\| \le L_g$ on the full Hessian is a
hypothesis, since the printed proof does not establish (24) without it; no counterexample is
known. -/
theorem equation_24 (hf : ContDiffAt ℝ 2 f x) (hH : ‖Optimization.hessianOperator f x‖ ≤ Lg)
    (hLg : 0 ≤ Lg) (hεH : 0 < P.εH) {μ : ℝ} (hμ : P.εH / 2 < μ)
    (hneg : minCurvature (iteratedFDeriv ℝ 2 f x) ≤ -μ) (hn : 3 ≤ Module.finrank ℝ E) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Measure.uniformSphere E {s : Metric.sphere (0 : E) 1 | countTP E Lg μ P.εH δ <
      algorithm_1_iterations (Optimization.hessianOperator f x + (P.εH / 2) • (1 : E →L[ℝ] E))
        s 0} ≤ ENNReal.ofReal δ :=
  NewtonMR.measure_secondOrderCost_gt_le_of_le_neg hf hH hLg hεH hμ hneg hn hδ0 hδ1

end Random

section Random

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Corollary 4** of [liu2023newton] (operation complexity under the benign saddle property),
explicit form. Under the hypotheses of `LiuRoostaNewtonMR.theorem_6` without the gap condition,
Assumption 6 with constants $(\iota, \mu, \varsigma)$, $d = \dim E \ge 3$,
$\varepsilon_g < \iota$ and $\varsigma < \varepsilon_H/2 < \mu$: for seeds drawn independently and
uniformly from the unit sphere, with probability at least $(1 - \delta)^K$ ($K$ of Theorem 5;
outer measure) Algorithm 5 terminates at some iteration $k < K$ at a point $x$ with
$\lambda_{\min}(\nabla^2 f(x)) \ge -\varsigma$ (and $\|\nabla f(x)\| \le \varepsilon_g$, by
termination), and the iterations before $k$ use at most
$$T(\lfloor K_1\rfloor + \lfloor K_2\rfloor + 1) + T_P\lfloor K_2\rfloor$$
Hessian-vector products, $T_P$ = `LiuRoostaNewtonMR.countTP` of (24).

**Correction.** $T_P$ is that of `LiuRoostaNewtonMR.equation_24`, with
$\frac{4c(d)^2}{\delta^2}$ in place of the printed $\frac{4c(d)^2}{\delta^2} - 1$, and the full
Hessian bound $\|\nabla^2 f(x)\| \le L_g$ is assumed. The printed proof does not establish the
printed form; no counterexample is known.

**Reading.** The $\tilde{\mathcal{O}}$-bound is stated with explicit counts; the probability is
that of the outer measure, as in `LiuRoostaNewtonMR.theorem_5`; the final MINRES call, at the
terminating iteration, is not counted (it may need up to $d + 1$ iterations), as in the source. -/
theorem corollary_4 (hA : NewtonMR.NonconvexAssumptions f x₀ P flow Lg LH σ ω) {μ ν : ℝ}
    (h5 : ∀ x, f x ≤ f x₀ → P.εg < ‖gradient f x‖ →
      Assumption5Corrected (Optimization.hessianOperator f x) (gradient f x) Lg P.θ P.εg μ ν)
    (hH : ∀ x, f x ≤ f x₀ → ‖Optimization.hessianOperator f x‖ ≤ Lg) {ι μ' ς : ℝ}
    (h6 : Assumption6 f ι μ' ς) (hι : P.εg < ι) (hς : ς < P.εH / 2) (hμ : P.εH / 2 < μ')
    (hn : 3 ≤ Module.finrank ℝ E) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 - ENNReal.ofReal δ) ^ NewtonMR.kBar2 P Lg LH σ ω (f x₀ - flow) ≤
      Measure.infinitePi (fun _ : ℕ => Measure.uniformSphere E)
        {ξ | ∃ k < NewtonMR.kBar2 P Lg LH σ ω (f x₀ - flow), ∃ x,
          NewtonMR.TerminatesAt f P x₀ ξ k x ∧
          -ς ≤ minCurvature (iteratedFDeriv ℝ 2 f x) ∧
          NewtonMR.runCost f P x₀ ξ k ≤
            countT Lg P.η μ ν * (⌊NewtonMR.kBar1 P Lg LH σ ω (f x₀ - flow)⌋₊ +
              ⌊(f x₀ - flow) * P.εH ^ (-3 : ℝ) / NewtonMR.c4 P LH⌋₊ + 1) +
            countTP E Lg μ' P.εH δ *
              ⌊(f x₀ - flow) * P.εH ^ (-3 : ℝ) / NewtonMR.c4 P LH⌋₊} :=
  NewtonMR.measure_cost_le_ge_of_benignSaddle hA
    (fun _ hx hg => algorithm_1_iterations_le_countT hA h5 hx hg) hH
    (fun x _ => h6.2.2.2.2 x) hι hς hμ hn hδ0 hδ1

end Random

end LiuRoostaNewtonMR
