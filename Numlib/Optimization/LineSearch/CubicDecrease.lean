/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Numlib.Analysis.Calculus.MultivariateTaylor.Remainder
import Numlib.Optimization.ModelBased.QuadraticModel

/-!
# Backtracking with a cubic sufficient-decrease condition

Let $f : E \to \mathbb{R}$ on a real Hilbert space $E$, let $x, d \in E$, $\eta > 0$ and
$\theta \in (0, 1)$. The backtracking line search of the second-order line-search methods of
[royer2018complexity] and [royer2020newton] (Algorithm 3, (10)) accepts the first step
$\alpha = \theta^j$, $j = 0, 1, \dots$, with
$$f(x + \alpha d) < f(x) - \frac{\eta}{6} \alpha^3 \|d\|^3.$$
This file defines the accepted index and bounds it. If every rejected trial step satisfies
$\tau \le \alpha^k$ for some $\tau > 0$ and $k \ge 1$, the search stops after at most
$\lceil \log_\theta(\tau)/k \rceil_+ + 1$ trials. The main application is the negative-curvature
lemma of [royer2018complexity], Lemma 1 (used as Lemmas 5 and 6 of [royer2020newton]): along a
direction with $\langle \nabla^2 f(x) d, d\rangle = -\|d\|^3$ and $\langle \nabla f(x), d\rangle
\le 0$, with an $L$-Lipschitz Hessian on a convex set containing $x$ and $x + d$, the search stops
after at most $j_{nc} + 1$ trials, $j_{nc} = \lceil \log_\theta(3/(L + \eta)) \rceil_+$, and
decreases $f$ by at least $\frac{\eta}{6}\min\{1, 27\theta^3/(L + \eta)^3\}\|d\|^3$.

## Main definitions

* `LineSearch.IsCubicDecrease`: the step $\alpha$ satisfies the cubic decrease condition (10).
* `LineSearch.cubicBacktrackingIndex`: the least $j$ such that $\theta^j$ satisfies (10).

## Main results

* `LineSearch.cubicBacktrackingIndex_le`: the index is at most every accepted index, the condition
  holds at the index, and fails before it.
* `LineSearch.cubicBacktrackingIndex_le_of_rejected`: if every rejected trial step satisfies
  $\tau \le \alpha^k$, the search stops and its index is at most
  $\lceil \log_\theta(\tau)/k \rceil_+ + 1$.
* `LineSearch.le_add_inner_add_hessian_add_cube`: the cubic upper bound (4) of [royer2020newton],
  $f(x + d) \le f(x) + \langle \nabla f(x), d\rangle + \frac12 \langle \nabla^2 f(x) d, d\rangle +
  \frac{L}{6}\|d\|^3$.
* `LineSearch.norm_gradient_add_sub_sub_le`: the gradient bound
  $\|\nabla f(x + d) - \nabla f(x) - \nabla^2 f(x) d\| \le \frac{L}{2}\|d\|^2$.
* `LineSearch.cubicBacktracking_negativeCurvature`: the negative-curvature step,
  [royer2018complexity], Lemma 1.

## Implementation notes

* Smoothness is expressed as in `Numlib.Analysis.Calculus.MultivariateTaylor.Remainder`:
  `∀ y ∈ C, ContDiffAt ℝ 2 f y` and `IteratedFDerivLipschitzOn f 2 L C` for a convex set $C$. The
  gradient is `gradient f x` and the Hessian is `Optimization.hessianOperator f x`.
* If no trial step is accepted, `LineSearch.cubicBacktrackingIndex` is $0$. The ceiling
  $\lceil \cdot \rceil_+$ is `Nat.ceil`, which is $0$ for a negative argument.
-/

open Set
open scoped RealInnerProductSpace

namespace LineSearch

section Index

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {η θ : ℝ} {x d : E}

/-- The **cubic decrease condition** (10) of [royer2020newton]: the step $\alpha$ along $d$ from
$x$ satisfies
$$f(x + \alpha d) < f(x) - \frac{\eta}{6} \alpha^3 \|d\|^3.$$
-/
def IsCubicDecrease (f : E → ℝ) (η : ℝ) (x d : E) (α : ℝ) : Prop :=
  f (x + α • d) < f x - η / 6 * α ^ 3 * ‖d‖ ^ 3

/-- The cubic decrease condition, unfolded. -/
theorem isCubicDecrease_iff {α : ℝ} :
    IsCubicDecrease f η x d α ↔ f (x + α • d) < f x - η / 6 * α ^ 3 * ‖d‖ ^ 3 :=
  Iff.rfl

open Classical in
/-- The **cubic backtracking index** of Algorithm 3 of [royer2020newton]: the least
$j \in \mathbb{N}$ such that $\theta^j$ satisfies the cubic decrease condition (10),
$$f(x + \theta^j d) < f(x) - \frac{\eta}{6} \theta^{3j} \|d\|^3,$$
and $0$ if no $j$ satisfies it.

The condition is `LineSearch.IsCubicDecrease f η x d (θ ^ j)`. The accepted step is $\theta^j$, and
the search evaluates $f$ at $j + 1$ trial points. -/
noncomputable def cubicBacktrackingIndex (f : E → ℝ) (η θ : ℝ) (x d : E) : ℕ :=
  if h : ∃ j : ℕ, IsCubicDecrease f η x d (θ ^ j) then Nat.find h else 0

/-- If some trial step is accepted, the cubic backtracking index is given by `Nat.find`. -/
theorem cubicBacktrackingIndex_eq_find (h : ∃ j : ℕ, IsCubicDecrease f η x d (θ ^ j))
    [DecidablePred fun j : ℕ => IsCubicDecrease f η x d (θ ^ j)] :
    cubicBacktrackingIndex f η θ x d = Nat.find h := by
  rw [cubicBacktrackingIndex, dite_eq_left_of_eq_true (eq_true h)]
  congr

/-- If some trial step is accepted, the step at the cubic backtracking index is accepted. -/
theorem isCubicDecrease_cubicBacktrackingIndex (h : ∃ j : ℕ, IsCubicDecrease f η x d (θ ^ j)) :
    IsCubicDecrease f η x d (θ ^ cubicBacktrackingIndex f η θ x d) := by
  classical
  rw [cubicBacktrackingIndex_eq_find h]
  exact Nat.find_spec h

/-- Every trial step before the cubic backtracking index is rejected. -/
theorem not_isCubicDecrease_of_lt_cubicBacktrackingIndex {j : ℕ}
    (hj : j < cubicBacktrackingIndex f η θ x d) : ¬ IsCubicDecrease f η x d (θ ^ j) := by
  classical
  by_cases h : ∃ j : ℕ, IsCubicDecrease f η x d (θ ^ j)
  · rw [cubicBacktrackingIndex_eq_find h] at hj
    exact Nat.find_min h hj
  · exact fun hj' => h ⟨j, hj'⟩

/-- The cubic backtracking index is at most every index whose trial step is accepted. -/
theorem cubicBacktrackingIndex_le_of_isCubicDecrease {j : ℕ}
    (hj : IsCubicDecrease f η x d (θ ^ j)) : cubicBacktrackingIndex f η θ x d ≤ j :=
  not_lt.1 fun h => not_isCubicDecrease_of_lt_cubicBacktrackingIndex h hj

/-- Let $f : E \to \mathbb{R}$, $\eta, \theta \in \mathbb{R}$ and $x, d \in E$. If the cubic
decrease condition (10) of [royer2020newton] holds at the trial step $\theta^{j_0}$, then the
cubic backtracking index $j$ = `LineSearch.cubicBacktrackingIndex f η θ x d` satisfies
$j \le j_0$, the condition holds at $\theta^j$,
$$f(x + \theta^j d) < f(x) - \frac{\eta}{6} \theta^{3j} \|d\|^3,$$
and it fails at $\theta^i$ for every $i < j$.

No condition on $\theta$ is needed. The condition at $\theta^i$ is
`LineSearch.IsCubicDecrease f η x d (θ ^ i)`. -/
theorem cubicBacktrackingIndex_le {j₀ : ℕ} (h : IsCubicDecrease f η x d (θ ^ j₀)) :
    cubicBacktrackingIndex f η θ x d ≤ j₀ ∧
      IsCubicDecrease f η x d (θ ^ cubicBacktrackingIndex f η θ x d) ∧
      ∀ i < cubicBacktrackingIndex f η θ x d, ¬ IsCubicDecrease f η x d (θ ^ i) :=
  ⟨cubicBacktrackingIndex_le_of_isCubicDecrease h,
    isCubicDecrease_cubicBacktrackingIndex ⟨j₀, h⟩,
    fun _ hi => not_isCubicDecrease_of_lt_cubicBacktrackingIndex hi⟩

/-- Let $0 < \theta < 1$, $\tau > 0$ and $k \ge 1$. If $\tau \le (\theta^j)^k$, then
$j \le \lceil \log_\theta(\tau) / k \rceil_+$. -/
theorem le_ceil_logb_div_of_le_pow {τ : ℝ} {k j : ℕ} (hk : 0 < k) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hτ : 0 < τ) (h : τ ≤ (θ ^ j) ^ k) : j ≤ ⌈Real.logb θ τ / k⌉₊ := by
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have h1 : Real.log τ ≤ ((j : ℝ) * k) * Real.log θ := by
    calc Real.log τ ≤ Real.log ((θ ^ j) ^ k) := Real.log_le_log hτ h
      _ = _ := by rw [← pow_mul, Real.log_pow]; push_cast; ring
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (j : ℝ) ≤ Real.logb θ τ / k := by
    rw [Real.logb, le_div_iff₀ hk', le_div_iff_of_neg hlogθ]
    exact h1
  exact_mod_cast h2.trans (Nat.le_ceil _)

/-- Let $0 < \theta < 1$, $\tau > 0$ and $k \ge 1$. If every rejected trial step $\theta^j$
satisfies $\tau \le (\theta^j)^k$, then some trial step is accepted. -/
theorem exists_isCubicDecrease_of_rejected {τ : ℝ} {k : ℕ} (hk : 0 < k) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hτ : 0 < τ)
    (h : ∀ j : ℕ, ¬ IsCubicDecrease f η x d (θ ^ j) → τ ≤ (θ ^ j) ^ k) :
    ∃ j : ℕ, IsCubicDecrease f η x d (θ ^ j) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hτ hθ1
  refine ⟨n, by_contra fun hrej => ?_⟩
  have h1 := h n hrej
  have h2 : (θ ^ n) ^ k ≤ θ ^ n :=
    pow_le_of_le_one (by positivity) (pow_le_one₀ hθ0.le hθ1.le) hk.ne'
  linarith

/-- **Termination of the cubic backtracking search.** Let $0 < \theta < 1$, $\tau > 0$ and
$k \ge 1$, and suppose that every rejected trial step $\alpha = \theta^j$ satisfies
$\tau \le \alpha^k$. Then the index $j$ = `LineSearch.cubicBacktrackingIndex f η θ x d` satisfies
the cubic decrease condition (10) at $\theta^j$,
$$j \le \Big\lceil \frac{\log_\theta \tau}{k} \Big\rceil_+ + 1,$$
and, if $j = i + 1$, then $\tau \le (\theta^i)^k$.

The ceiling is `Nat.ceil`. -/
theorem cubicBacktrackingIndex_le_of_rejected {τ : ℝ} {k : ℕ} (hk : 0 < k) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hτ : 0 < τ)
    (h : ∀ j : ℕ, ¬ IsCubicDecrease f η x d (θ ^ j) → τ ≤ (θ ^ j) ^ k) :
    IsCubicDecrease f η x d (θ ^ cubicBacktrackingIndex f η θ x d) ∧
      cubicBacktrackingIndex f η θ x d ≤ ⌈Real.logb θ τ / k⌉₊ + 1 ∧
      ∀ i : ℕ, cubicBacktrackingIndex f η θ x d = i + 1 → τ ≤ (θ ^ i) ^ k := by
  have hlast : ∀ i : ℕ, cubicBacktrackingIndex f η θ x d = i + 1 → τ ≤ (θ ^ i) ^ k :=
    fun i hi => h i (not_isCubicDecrease_of_lt_cubicBacktrackingIndex (by omega))
  refine ⟨isCubicDecrease_cubicBacktrackingIndex
    (exists_isCubicDecrease_of_rejected hk hθ0 hθ1 hτ h), ?_, hlast⟩
  rcases Nat.eq_zero_or_pos (cubicBacktrackingIndex f η θ x d) with h0 | hpos
  · omega
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hpos
    rw [zero_add] at hi
    have := le_ceil_logb_div_of_le_pow hk hθ0 hθ1 hτ (hlast i hi)
    omega

end Index

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {C : Set E} {L η θ : ℝ} {x d : E}

/-- The **cubic upper bound** (4) of [royer2020newton]. Let $E$ be a real Hilbert space,
$C \subseteq E$ convex, and $f : E \to \mathbb{R}$ twice continuously differentiable at every point
of $C$, with $\nabla^2 f$ Lipschitz on $C$ with constant $L$. Then for $x, x + d \in C$,
$$f(x + d) \le f(x) + \langle \nabla f(x), d\rangle + \tfrac12 \langle \nabla^2 f(x) d, d\rangle
+ \tfrac{L}{6}\|d\|^3.$$

The Lipschitz condition is `IteratedFDerivLipschitzOn f 2 L C`, and $\nabla^2 f(x)$ is
`Optimization.hessianOperator f x`. The proof specializes `le_taylorPolynomial_add_of_lipschitz`
with $p = 2$. The companion gradient bound is `LineSearch.norm_gradient_add_sub_sub_le`. -/
theorem le_add_inner_add_hessian_add_cube (hC : Convex ℝ C) (hf : ∀ y ∈ C, ContDiffAt ℝ 2 f y)
    (hL : IteratedFDerivLipschitzOn f 2 L C) (hx : x ∈ C) (hxd : x + d ∈ C) :
    f (x + d) ≤ f x + ⟪gradient f x, d⟫ + 1 / 2 * ⟪Optimization.hessianOperator f x d, d⟫ +
      L / 6 * ‖d‖ ^ 3 := by
  have h := le_taylorPolynomial_add_of_lipschitz (p := 2) hC (by simpa using hf) hL hx hxd le_rfl
  rw [Optimization.taylorPolynomial_two_eq_quadModel (hf x hx), Subproblem.quadModel_def] at h
  rw [real_inner_comm d (Optimization.hessianOperator f x d)]
  refine h.trans (le_of_eq ?_)
  simp only [Nat.factorial]
  push_cast
  ring

/-- The **gradient bound** companion to the cubic upper bound (4) of [royer2020newton], used in the
proof of its Lemma 4. Let $E$ be a real Hilbert space,
$C \subseteq E$ convex, and $f : E \to \mathbb{R}$ twice continuously differentiable at every point
of $C$, with $\nabla^2 f$ Lipschitz on $C$ with constant $L$. Then for $x, x + d \in C$,
$$\|\nabla f(x + d) - \nabla f(x) - \nabla^2 f(x) d\| \le \frac{L}{2}\|d\|^2.$$
-/
theorem norm_gradient_add_sub_sub_le (hC : Convex ℝ C) (hf : ∀ y ∈ C, ContDiffAt ℝ 2 f y)
    (hL : IteratedFDerivLipschitzOn f 2 L C) (hx : x ∈ C) (hxd : x + d ∈ C) :
    ‖gradient f (x + d) - gradient f x - Optimization.hessianOperator f x d‖ ≤
      L / 2 * ‖d‖ ^ 2 := by
  have hfx := hf x hx
  have hT := norm_iteratedFDeriv_sub_taylorPolynomial_le_of_lipschitz (p := 2) hC
    (by simpa using hf) hL hx hxd (j := 1) (by norm_num)
  rw [norm_iteratedFDeriv_one_sub] at hT
  have hTe : taylorPolynomial f 2 x = fun s => f x +
      Subproblem.quadModel (gradient f x) (Optimization.hessianOperator f x) s :=
    funext fun s => Optimization.taylorPolynomial_two_eq_quadModel hfx s
  have hd : fderiv ℝ (taylorPolynomial f 2 x) d =
      innerSL ℝ (gradient f x + Optimization.hessianOperator f x d) := by
    rw [hTe]
    exact ((Subproblem.hasFDerivAt_quadModel
      (Optimization.hessianOperator_isSymmetric hfx) d).const_add (f x)).fderiv
  have hg : fderiv ℝ f (x + d) = innerSL ℝ (gradient f (x + d)) := by
    ext v
    rw [innerSL_apply_apply, gradient, InnerProductSpace.toDual_symm_apply]
  rw [hd, hg, ← map_sub, innerSL_apply_norm] at hT
  norm_num [Nat.factorial] at hT
  rw [sub_sub]
  exact hT

/-- The cubic upper bound along a segment. Under the hypotheses of
`LineSearch.le_add_inner_add_hessian_add_cube`, for $x, x + d \in C$ and $\alpha \in [0, 1]$,
$$f(x + \alpha d) \le f(x) + \alpha \langle \nabla f(x), d\rangle + \frac{\alpha^2}{2}
\langle \nabla^2 f(x) d, d\rangle + \frac{L}{6} \alpha^3 \|d\|^3.$$
-/
theorem le_add_smul_inner_add_hessian_add_cube (hC : Convex ℝ C)
    (hf : ∀ y ∈ C, ContDiffAt ℝ 2 f y) (hL : IteratedFDerivLipschitzOn f 2 L C) (hx : x ∈ C)
    (hxd : x + d ∈ C) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    f (x + α • d) ≤ f x + α * ⟪gradient f x, d⟫ +
      α ^ 2 / 2 * ⟪Optimization.hessianOperator f x d, d⟫ + L / 6 * α ^ 3 * ‖d‖ ^ 3 := by
  have h := le_add_inner_add_hessian_add_cube hC hf hL hx (hC.add_smul_mem hx hxd ⟨hα0, hα1⟩)
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg hα0] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- A rejected step along a direction of negative curvature is long. Let $E$ be a real Hilbert
space, $C \subseteq E$ convex, $f : E \to \mathbb{R}$ twice continuously differentiable at every
point of $C$ with $\nabla^2 f$ Lipschitz on $C$ with constant $L \ge 0$, and $\eta > 0$. Let
$x, x + d \in C$ with $d \ne 0$, $\langle \nabla f(x), d\rangle \le 0$ and
$\langle \nabla^2 f(x) d, d\rangle = -\|d\|^3$. If $\alpha \in (0, 1]$ fails the cubic decrease
condition (10), then $\alpha \ge 3/(L + \eta)$. -/
theorem le_of_not_isCubicDecrease_of_negativeCurvature (hC : Convex ℝ C)
    (hf : ∀ y ∈ C, ContDiffAt ℝ 2 f y) (hL : IteratedFDerivLipschitzOn f 2 L C) (hL0 : 0 ≤ L)
    (hη : 0 < η) (hx : x ∈ C) (hxd : x + d ∈ C) (hd : d ≠ 0) (hgd : ⟪gradient f x, d⟫ ≤ 0)
    (hHd : ⟪Optimization.hessianOperator f x d, d⟫ = -‖d‖ ^ 3) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hrej : ¬ IsCubicDecrease f η x d α) : 3 / (L + η) ≤ α := by
  have hup := le_add_smul_inner_add_hessian_add_cube hC hf hL hx hxd hα0.le hα1
  rw [hHd] at hup
  rw [isCubicDecrease_iff, not_lt] at hrej
  have ht : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hαA : α * ⟪gradient f x, d⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα0.le hgd
  have hpos : 0 < α ^ 2 * ‖d‖ ^ 3 := by positivity
  have key : α ^ 2 * ‖d‖ ^ 3 * 3 ≤ α ^ 2 * ‖d‖ ^ 3 * ((L + η) * α) := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith [le_of_mul_le_mul_left key hpos]

/-- **Negative-curvature step.** Let $E$ be a real Hilbert space, $C \subseteq E$ convex, and $f : E
\to \mathbb{R}$ twice continuously differentiable at every point of $C$, with $\nabla^2 f$ Lipschitz
on $C$ with constant $L \ge 0$. Let $\eta > 0$, $\theta \in (0, 1)$, $x, x + d \in C$, $d \ne 0$,
$\langle \nabla f(x), d\rangle \le 0$ and $\langle \nabla^2 f(x) d, d\rangle = -\|d\|^3$. Then $j$ =
`LineSearch.cubicBacktrackingIndex f η θ x d` satisfies $j \le j_{nc} + 1$ with $j_{nc} = \lceil
\log_\theta(3/(L + \eta)) \rceil_+$, and
$$f(x) - f(x + \theta^j d) \ge \frac{\eta}{6}\min\Big\{1, \frac{27\theta^3}{(L + \eta)^3}\Big\}
\|d\|^3.$$

The ceiling is `Nat.ceil`. A rejected trial step $\alpha$ satisfies $\alpha \ge 3/(L + \eta)$
(`LineSearch.le_of_not_isCubicDecrease_of_negativeCurvature`), which bounds the index and, when
$j \ge 1$, gives $\theta^j \ge 3\theta/(L + \eta)$.

This is Lemma 1 of [royer2018complexity], used as Lemmas 5 and 6 of [royer2020newton]. -/
theorem cubicBacktracking_negativeCurvature (hC : Convex ℝ C)
    (hf : ∀ y ∈ C, ContDiffAt ℝ 2 f y) (hL : IteratedFDerivLipschitzOn f 2 L C) (hL0 : 0 ≤ L)
    (hη : 0 < η) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : x ∈ C) (hxd : x + d ∈ C) (hd : d ≠ 0)
    (hgd : ⟪gradient f x, d⟫ ≤ 0) (hHd : ⟪Optimization.hessianOperator f x d, d⟫ = -‖d‖ ^ 3) :
    cubicBacktrackingIndex f η θ x d ≤ ⌈Real.logb θ (3 / (L + η))⌉₊ + 1 ∧
      η / 6 * min 1 (27 * θ ^ 3 / (L + η) ^ 3) * ‖d‖ ^ 3 ≤
        f x - f (x + θ ^ cubicBacktrackingIndex f η θ x d • d) := by
  have hLη : 0 < L + η := by linarith
  have hτ : 0 < 3 / (L + η) := by positivity
  have hrej : ∀ j : ℕ, ¬ IsCubicDecrease f η x d (θ ^ j) → 3 / (L + η) ≤ (θ ^ j) ^ 1 :=
    fun j hj => by
      rw [pow_one]
      exact le_of_not_isCubicDecrease_of_negativeCurvature hC hf hL hL0 hη hx hxd hd hgd hHd
        (by positivity) (pow_le_one₀ hθ0.le hθ1.le) hj
  obtain ⟨hdec, hle, hlast⟩ := cubicBacktrackingIndex_le_of_rejected one_pos hθ0 hθ1 hτ hrej
  refine ⟨by simpa using hle, ?_⟩
  set j := cubicBacktrackingIndex f η θ x d
  rw [isCubicDecrease_iff] at hdec
  have ht : 0 ≤ ‖d‖ ^ 3 := by positivity
  have hm : 0 ≤ min 1 (27 * θ ^ 3 / (L + η) ^ 3) := le_min zero_le_one (by positivity)
  suffices h : min 1 (27 * θ ^ 3 / (L + η) ^ 3) ≤ (θ ^ j) ^ 3 by
    have : η / 6 * min 1 (27 * θ ^ 3 / (L + η) ^ 3) * ‖d‖ ^ 3 ≤
        η / 6 * (θ ^ j) ^ 3 * ‖d‖ ^ 3 := by gcongr
    linarith
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · rw [h0]; simp
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hpos
    rw [zero_add] at hi
    have hτi := hlast i hi
    rw [pow_one] at hτi
    refine min_le_of_right_le ?_
    have hθi : θ * (3 / (L + η)) ≤ θ ^ j := by
      rw [hi, pow_succ, mul_comm (θ ^ i)]
      exact mul_le_mul_of_nonneg_left hτi hθ0.le
    calc 27 * θ ^ 3 / (L + η) ^ 3 = (θ * (3 / (L + η))) ^ 3 := by
          rw [mul_pow, div_pow]; ring
      _ ≤ (θ ^ j) ^ 3 := by gcongr

end Taylor

end LineSearch
