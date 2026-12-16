/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Upstreaming candidate: general material with no numerical-analysis-specific content, written
to Mathlib conventions with a view to contributing it to Mathlib.
Natural home: `Mathlib.Analysis.Convex.Strong`.
Keep it free of dependencies on the rest of `Numlib` other than other upstreaming candidates.
-/
import Mathlib.Analysis.Convex.Uniform.Function
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.MeanInequalities

/-!
# First-order uniform convexity of differentiable functions

Mathlib's `UniformConvexOn s φ f` is the zeroth-order notion
$f(a x + b y) \le a f(x) + b f(y) - a b\, \varphi(\|x - y\|)$. For a function
$f \colon E \to \mathbb{R}$ on a real normed space $E$, with derivative $f'(x)$ (a continuous
linear functional), a set $K \subseteq E$ and a modulus $\varphi \colon \mathbb{R} \to \mathbb{R}$,
this file adds the two first-order notions
$$f(x) + f'(x)(y - x) + \varphi(\|y - x\|) \le f(y) \quad\text{and}\quad
  \varphi(\|x - y\|) \le (f'(x) - f'(y))(x - y) \qquad (x, y \in K).$$
The power moduli $\varphi(r) = \mu r^q$ give uniform convexity of degree $q$ in the sense of
[nesterov2018lectures, §4.2.1] and [doikov2022local]; $q = 2$ is strong convexity.

The file proves the implications between the three notions: zeroth order implies first order,
first order with $\varphi$ implies a monotone derivative with $2\varphi$, and a monotone derivative
with $\mu r^q$ implies first order with $\frac{\mu}{q} r^q$ (Lemma 4.2.1 of
[nesterov2018lectures]). At a critical point $x_*$ it proves the growth bound
$\frac{\mu}{q}\|x - x_*\|^q \le f(x) - f(x_*)$, the gradient lower bound
$\mu\|x - x_*\|^{q-1} \le \|f'(x)\|$ and the gradient domination (Łojasiewicz) inequality
$f(x) - f(x_*) \le \frac{q-1}{q}\mu^{-1/(q-1)}\|f'(x)\|^{q/(q-1)}$ (Lemma 4.2.2 of
[nesterov2018lectures]). These are (3.2)–(3.5) and Lemma 3.2 of [welzel2025local]. All statements
are on a set $K$, typically a closed ball, so they cover local uniform convexity.

## Main definitions

* `UniformConvexFDerivOn K φ f`: $f(x) + f'(x)(y - x) + \varphi(\|y - x\|) \le f(y)$ for
  $x, y \in K$.
* `UniformMonotoneFDerivOn K φ f`: $\varphi(\|x - y\|) \le (f'(x) - f'(y))(x - y)$ for
  $x, y \in K$.
* `IsUniformConvexMinOn f K xs q μ`: $x_* \in K$ is a critical point of $f$, $f$ is
  differentiable on $K$, and $f'$ is uniformly monotone on $K$ with modulus $\mu r^q$, where
  $q > 1$ and $\mu > 0$.

## Main results

* `UniformConvexOn.uniformConvexFDerivOn`: zeroth order implies first order.
* `UniformConvexFDerivOn.uniformMonotoneFDerivOn`: first order implies a uniformly monotone
  derivative with the doubled modulus.
* `UniformMonotoneFDerivOn.uniformConvexFDerivOn_rpow`: a derivative that is uniformly monotone
  with modulus $\mu r^q$ on a convex set gives first-order uniform convexity with modulus
  $\frac{\mu}{q} r^q$.
* `UniformConvexFDerivOn.le_sub_of_fderiv_eq_zero`: growth
  $\varphi(\|x - x_*\|) \le f(x) - f(x_*)$ at a critical point.
* `UniformMonotoneFDerivOn.le_norm_fderiv_mul`:
  $\varphi(\|x - x_*\|) \le \|f'(x)\|\,\|x - x_*\|$ at a critical point.
* `UniformConvexFDerivOn.mul_rpow_le_norm_fderiv_of_le`: a point $y$ with $f(y) \le f(x)$ has
  $\frac{\mu}{q}\|y - x\|^{q-1} \le \|f'(x)\|$.
* `UniformConvexFDerivOn.sub_le_rpow_norm_fderiv`: gradient domination.
* `IsUniformConvexMinOn.le_sub`, `IsUniformConvexMinOn.mul_rpow_le_norm_fderiv`,
  `IsUniformConvexMinOn.sub_le_rpow_norm_fderiv`: (3.3)–(3.5) of [welzel2025local].

## Implementation notes

* The derivative is `fderiv ℝ f`, so no inner product is needed: $f'(x)(y - x)$ is
  $\nabla f(x)^T (y - x)$ in an inner product space, and $\|f'(x)\| = \|\nabla f(x)\|$.
  Exponents are real (`Real.rpow`).
* The moduli are arbitrary functions where the proof allows it, and powers where an integration
  or Young's inequality is needed.
* Lemma 4.2.1 of [nesterov2018lectures] is proved on the segment from $x$ to $y$: the function
  $h(t) = f(x + t(y - x)) - f(x) - t f'(x)(y - x) - \frac{\mu}{q} t^q\|y - x\|^q$ has a
  nonnegative derivative on $(0, 1)$, so $h(1) \ge h(0) = 0$.
* `IsUniformConvexMinOn` bundles the hypotheses that every local-rate theorem for regularized
  tensor methods repeats; smoothness hypotheses beyond differentiability stay unbundled.
-/

open Set Filter Topology

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **First-order uniform convexity** with modulus $\varphi$ on a set. Let $E$ be a real normed
space, $K \subseteq E$, $\varphi \colon \mathbb{R} \to \mathbb{R}$ and $f \colon E \to \mathbb{R}$.
Then $f$ is first-order uniformly convex on $K$ with modulus $\varphi$ if
$$f(x) + f'(x)(y - x) + \varphi(\|y - x\|) \le f(y) \qquad \text{for all } x, y \in K.$$
With $\varphi(r) = \frac{\mu}{q} r^q$ this is (3.2) of [welzel2025local] and (4.2.11) of
[nesterov2018lectures].

The derivative $f'(x)$ is `fderiv ℝ f x`, which is $0$ where $f$ is not differentiable. The
argument order follows `UniformConvexOn`. -/
def UniformConvexFDerivOn (K : Set E) (φ : ℝ → ℝ) (f : E → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → f x + fderiv ℝ f x (y - x) + φ ‖y - x‖ ≤ f y

/-- **Uniformly monotone derivative** with modulus $\varphi$ on a set. Let $E$ be a real normed
space, $K \subseteq E$, $\varphi \colon \mathbb{R} \to \mathbb{R}$ and $f \colon E \to \mathbb{R}$.
Then $f$ has a uniformly monotone derivative on $K$ with modulus $\varphi$ if
$$\varphi(\|x - y\|) \le (f'(x) - f'(y))(x - y) \qquad \text{for all } x, y \in K.$$
With $\varphi(r) = \mu r^q$ this is (3.1) of [welzel2025local].

The derivative $f'(x)$ is `fderiv ℝ f x`. In an inner product space the right-hand side is
$(\nabla f(x) - \nabla f(y))^T (x - y)$. -/
def UniformMonotoneFDerivOn (K : Set E) (φ : ℝ → ℝ) (f : E → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → φ ‖x - y‖ ≤ (fderiv ℝ f x - fderiv ℝ f y) (x - y)

/-- **Definition 3.1** of [welzel2025local] (local uniform convexity of degree $q$ around a
critical point), on a set. Let $E$ be a real normed space, $f \colon E \to \mathbb{R}$,
$K \subseteq E$, $x_* \in E$ and $q, \mu \in \mathbb{R}$. An element of
`IsUniformConvexMinOn f K xs q μ` consists of the facts that $x_* \in K$, $q > 1$, $\mu > 0$, $f$
is differentiable at every point of $K$, $f'(x_*) = 0$, and
$$\mu\|x - y\|^q \le (f'(x) - f'(y))(x - y) \qquad \text{for all } x, y \in K.$$

With $K = \bar B(x_*, r_q)$ this is $x_* \in M^q(f)$ of [welzel2025local], where the source
requires $q \ge 2$ and calls $x_*$ a local minimizer; here $q > 1$ suffices, and $x_*$ minimizes
$f$ on $K$ when $K$ is convex (`IsUniformConvexMinOn.isMinOn`). -/
structure IsUniformConvexMinOn (f : E → ℝ) (K : Set E) (xs : E) (q μ : ℝ) : Prop where
  /-- The critical point lies in $K$. -/
  mem : xs ∈ K
  /-- The degree satisfies $q > 1$. -/
  one_lt : 1 < q
  /-- The constant satisfies $\mu > 0$. -/
  pos : 0 < μ
  /-- $f$ is differentiable at every point of $K$. -/
  differentiableAt : ∀ x ∈ K, DifferentiableAt ℝ f x
  /-- $x_*$ is a critical point: $f'(x_*) = 0$. -/
  fderiv_eq_zero : fderiv ℝ f xs = 0
  /-- The derivative is uniformly monotone of degree $q$ on $K$. -/
  uniformMonotone : UniformMonotoneFDerivOn K (fun r => μ * r ^ q) f

end Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K K' : Set E} {φ ψ : ℝ → ℝ}
  {f : E → ℝ} {μ q : ℝ} {x y xs : E}

/-! ### Monotonicity in the modulus and the set -/

/-- First-order uniform convexity with modulus $\varphi$ implies it with any modulus
$\psi \le \varphi$. -/
theorem UniformConvexFDerivOn.mono (hψφ : ψ ≤ φ) (h : UniformConvexFDerivOn K φ f) :
    UniformConvexFDerivOn K ψ f := fun x hx y hy => by
  have := h hx hy
  have := hψφ ‖y - x‖
  linarith

/-- First-order uniform convexity on $K$ implies it on every subset $K' \subseteq K$. -/
theorem UniformConvexFDerivOn.subset (hK' : K' ⊆ K) (h : UniformConvexFDerivOn K φ f) :
    UniformConvexFDerivOn K' φ f := fun _ hx _ hy => h (hK' hx) (hK' hy)

/-- A derivative that is uniformly monotone with modulus $\varphi$ is uniformly monotone with any
modulus $\psi \le \varphi$. -/
theorem UniformMonotoneFDerivOn.mono (hψφ : ψ ≤ φ) (h : UniformMonotoneFDerivOn K φ f) :
    UniformMonotoneFDerivOn K ψ f :=
  fun _ hx _ hy => (hψφ _).trans (h hx hy)

/-- A derivative that is uniformly monotone on $K$ is uniformly monotone on every subset
$K' \subseteq K$. -/
theorem UniformMonotoneFDerivOn.subset (hK' : K' ⊆ K) (h : UniformMonotoneFDerivOn K φ f) :
    UniformMonotoneFDerivOn K' φ f := fun _ hx _ hy => h (hK' hx) (hK' hy)

/-! ### Implications between the notions -/

/-- The derivative of $f$ along the segment $t \mapsto x + t(y - x)$. -/
private lemma hasDerivAt_comp_lineMap {t : ℝ} (hf : DifferentiableAt ℝ f (x + t • (y - x))) :
    HasDerivAt (fun s : ℝ => f (x + s • (y - x))) (fderiv ℝ f (x + t • (y - x)) (y - x)) t := by
  have hl : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt t hl

/-- Zeroth-order uniform convexity implies first-order uniform convexity. Let $E$ be a real
normed space, $K \subseteq E$, $\varphi \colon \mathbb{R} \to \mathbb{R}$, and let
$f \colon E \to \mathbb{R}$ be differentiable at every point of $K$ and uniformly convex on $K$
with modulus $\varphi$ (`UniformConvexOn K φ f`, which includes the convexity of $K$). Then
$$f(x) + f'(x)(y - x) + \varphi(\|y - x\|) \le f(y) \qquad \text{for all } x, y \in K.$$

The proof divides $f(x + t(y - x)) \le f(x) + t(f(y) - f(x)) - t(1 - t)\varphi(\|y - x\|)$ by
$t$ and lets $t \to 0^+$. -/
theorem UniformConvexOn.uniformConvexFDerivOn
    (hf : ∀ x ∈ K, DifferentiableAt ℝ f x) (h : UniformConvexOn K φ f) :
    UniformConvexFDerivOn K φ f := by
  intro x hx y hy
  have hd : HasDerivAt (fun s : ℝ => f (x + s • (y - x))) (fderiv ℝ f x (y - x)) 0 := by
    simpa using hasDerivAt_comp_lineMap (t := 0) (x := x) (y := y) (by simpa using hf x hx)
  have hrhs : Tendsto (fun t : ℝ => f y - f x - (1 - t) * φ ‖y - x‖) (𝓝[>] 0)
      (𝓝 (f y - f x - (1 - 0) * φ ‖y - x‖)) :=
    ((by fun_prop : Continuous fun t : ℝ => f y - f x - (1 - t) * φ ‖y - x‖).tendsto
      0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (f (x + (0 + t) • (y - x)) - f (x + (0 : ℝ) • (y - x)))
      ≤ f y - f x - (1 - t) * φ ‖y - x‖ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hc := h.2 hx hy (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring : 1 - t + t = 1)
    have he : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [he, norm_sub_rev] at hc
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [inv_mul_le_iff₀ ht.1]
    simp only [smul_eq_mul] at hc
    nlinarith
  have := le_of_tendsto_of_tendsto hd.tendsto_slope_zero_right hrhs hev
  linarith

/-- First-order uniform convexity implies a uniformly monotone derivative with the doubled
modulus. Let $E$ be a real normed space, $K \subseteq E$, $\varphi \colon \mathbb{R} \to
\mathbb{R}$ and $f \colon E \to \mathbb{R}$ with
$f(x) + f'(x)(y - x) + \varphi(\|y - x\|) \le f(y)$ for all $x, y \in K$. Then
$$2\varphi(\|x - y\|) \le (f'(x) - f'(y))(x - y) \qquad \text{for all } x, y \in K.$$
With $\varphi(r) = \frac{\mu}{q} r^q$ this is the remark of [welzel2025local] that (3.2) implies
(3.1) with a different constant.

The proof adds the inequalities at $(x, y)$ and at $(y, x)$. -/
theorem UniformConvexFDerivOn.uniformMonotoneFDerivOn (h : UniformConvexFDerivOn K φ f) :
    UniformMonotoneFDerivOn K (fun r => 2 * φ r) f := by
  intro x hx y hy
  have h1 := h hx hy
  have h2 := h hy hx
  rw [norm_sub_rev] at h1
  have e : y - x = -(x - y) := (neg_sub x y).symm
  simp only [sub_apply, e, map_neg] at h1 ⊢
  linarith

/-- **Lemma 4.2.1** of [nesterov2018lectures], on a set. Let $E$ be a real normed space,
$K \subseteq E$ convex, $q > 0$, $\mu \in \mathbb{R}$, and let $f \colon E \to \mathbb{R}$ be
differentiable at every point of $K$ with
$\mu\|x - y\|^q \le (f'(x) - f'(y))(x - y)$ for all $x, y \in K$. Then
$$f(x) + f'(x)(y - x) + \frac{\mu}{q}\|y - x\|^q \le f(y) \qquad \text{for all } x, y \in K.$$
This is the implication (3.1) $\Rightarrow$ (3.2) of [welzel2025local].

The proof shows that $h(t) = f(x + t(y - x)) - f(x) - t f'(x)(y - x) - \frac{\mu}{q} t^q
\|y - x\|^q$ has a nonnegative derivative on $(0, 1)$, so $h(1) \ge h(0) = 0$. -/
theorem UniformMonotoneFDerivOn.uniformConvexFDerivOn_rpow (hK : Convex ℝ K)
    (hf : ∀ x ∈ K, DifferentiableAt ℝ f x) (hq : 0 < q)
    (h : UniformMonotoneFDerivOn K (fun r => μ * r ^ q) f) :
    UniformConvexFDerivOn K (fun r => μ / q * r ^ q) f := by
  intro x hx y hy
  set v := y - x
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ K := fun t ht => by
    simpa using hK.add_smul_sub_mem hx hy ht
  have hg : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t :=
    fun t ht => hasDerivAt_comp_lineMap (hf _ (hmem t ht))
  set H : ℝ → ℝ := fun t => f (x + t • v) - f x - t * fderiv ℝ f x v - μ / q * t ^ q * ‖v‖ ^ q
  have hH : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt H
      (fderiv ℝ f (x + t • v) v - fderiv ℝ f x v - μ * t ^ (q - 1) * ‖v‖ ^ q) t := by
    intro t ht
    have h1 := ((((hg t (Ioo_subset_Icc_self ht)).sub_const (f x)).sub
      ((hasDerivAt_id t).mul_const (fderiv ℝ f x v))).sub
      (((Real.hasDerivAt_rpow_const (p := q) (Or.inl ht.1.ne')).const_mul (μ / q)).mul_const
        (‖v‖ ^ q)))
    convert h1 using 1
    · rfl
    · field_simp
  have hmono : MonotoneOn H (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun t => fderiv ℝ f (x + t • v) v - fderiv ℝ f x v - μ * t ^ (q - 1) * ‖v‖ ^ q)
      ?_ ?_ ?_
    · intro t ht
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun s : ℝ => f (x + s • v)) t := (hg t ht).continuousAt
      have h2 : ContinuousAt (fun s : ℝ => s ^ q) t :=
        Real.continuousAt_rpow_const _ _ (Or.inr hq.le)
      exact ((h1.sub continuousAt_const).sub (continuousAt_id.mul continuousAt_const)).sub
        ((continuousAt_const.mul h2).mul continuousAt_const)
    · intro t ht
      rw [interior_Icc] at ht
      exact (hH t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hm := h (hmem t (Ioo_subset_Icc_self ht)) hx
      simp only [add_sub_cancel_left, sub_apply, map_smul, smul_eq_mul,
        norm_smul, Real.norm_of_nonneg ht.1.le] at hm
      rw [Real.mul_rpow ht.1.le (norm_nonneg v)] at hm
      have e : t * (μ * t ^ (q - 1) * ‖v‖ ^ q) = μ * (t ^ q * ‖v‖ ^ q) := by
        have ht0 : t ≠ 0 := ht.1.ne'
        rw [Real.rpow_sub_one ht0]; field_simp
      have := le_of_mul_le_mul_left (e ▸ hm) ht.1
      linarith
  have := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [H, zero_smul, add_zero, sub_self, zero_mul, Real.zero_rpow hq.ne', mul_zero,
    one_smul, one_mul, Real.one_rpow, v, add_sub_cancel] at this
  simp only [v]
  linarith

/-! ### Consequences at a critical point -/

/-- Growth at a critical point, (3.3) of [welzel2025local] for a general modulus. Let $E$ be a
real normed space, $K \subseteq E$, $\varphi \colon \mathbb{R} \to \mathbb{R}$, and let
$f \colon E \to \mathbb{R}$ satisfy $f(x) + f'(x)(y - x) + \varphi(\|y - x\|) \le f(y)$ for all
$x, y \in K$. If $x_*, x \in K$ and $f'(x_*) = 0$, then
$$\varphi(\|x - x_*\|) \le f(x) - f(x_*).$$ -/
theorem UniformConvexFDerivOn.le_sub_of_fderiv_eq_zero (h : UniformConvexFDerivOn K φ f)
    (hxs : xs ∈ K) (hx : x ∈ K) (h0 : fderiv ℝ f xs = 0) : φ ‖x - xs‖ ≤ f x - f xs := by
  have := h hxs hx
  rw [h0, zero_apply, add_zero] at this
  linarith

/-- If $f$ is first-order uniformly convex on $K$ with a modulus $\varphi \ge 0$ on
$[0, \infty)$, then a critical point $x_* \in K$ minimizes $f$ on $K$. -/
theorem UniformConvexFDerivOn.isMinOn_of_fderiv_eq_zero (h : UniformConvexFDerivOn K φ f)
    (hφ : ∀ r, 0 ≤ r → 0 ≤ φ r) (hxs : xs ∈ K) (h0 : fderiv ℝ f xs = 0) : IsMinOn f K xs :=
  fun x hx => by
    have := h.le_sub_of_fderiv_eq_zero hxs hx h0
    have := hφ _ (norm_nonneg (x - xs))
    change f xs ≤ f x
    linarith

/-- If $f$ is first-order uniformly convex on $K$ with a modulus $\varphi > 0$ on $(0, \infty)$,
then a critical point $x_* \in K$ is a strict minimizer of $f$ on $K$: $f(x_*) < f(x)$ for every
$x \in K$ with $x \ne x_*$. -/
theorem UniformConvexFDerivOn.lt_of_fderiv_eq_zero (h : UniformConvexFDerivOn K φ f)
    (hφ : ∀ r, 0 < r → 0 < φ r) (hxs : xs ∈ K) (hx : x ∈ K) (hne : x ≠ xs)
    (h0 : fderiv ℝ f xs = 0) : f xs < f x := by
  have := h.le_sub_of_fderiv_eq_zero hxs hx h0
  have := hφ _ (norm_pos_iff.2 (sub_ne_zero.2 hne))
  linarith

/-- Division of $c r^q \le a r$ by $r$, also valid at $r = 0$ because $0^{q-1} = 0$. -/
private lemma mul_rpow_sub_one_le {a c r q : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hq : 1 < q)
    (h : c * r ^ q ≤ a * r) : c * r ^ (q - 1) ≤ a := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [Real.zero_rpow (by linarith), mul_zero]; exact ha
  · rw [Real.rpow_sub_one hr.ne', ← mul_div_assoc, div_le_iff₀ hr]; exact h

/-- Gradient lower bound at a critical point, (3.4) of [welzel2025local] for a general modulus.
Let $E$ be a real normed space, $K \subseteq E$, $\varphi \colon \mathbb{R} \to \mathbb{R}$, and
let $f \colon E \to \mathbb{R}$ satisfy $\varphi(\|x - y\|) \le (f'(x) - f'(y))(x - y)$ for all
$x, y \in K$. If $x_*, x \in K$ and $f'(x_*) = 0$, then
$$\varphi(\|x - x_*\|) \le \|f'(x)\|\,\|x - x_*\|.$$ -/
theorem UniformMonotoneFDerivOn.le_norm_fderiv_mul (h : UniformMonotoneFDerivOn K φ f)
    (hxs : xs ∈ K) (hx : x ∈ K) (h0 : fderiv ℝ f xs = 0) :
    φ ‖x - xs‖ ≤ ‖fderiv ℝ f x‖ * ‖x - xs‖ := by
  have := h hx hxs
  rw [h0, sub_zero] at this
  exact this.trans ((le_abs_self _).trans ((fderiv ℝ f x).le_opNorm _))

/-- (3.4) of [welzel2025local]. If $f$ has a uniformly monotone derivative on $K$ with modulus
$\mu r^q$, $q > 1$, $x_*, x \in K$ and $f'(x_*) = 0$, then
$\mu\|x - x_*\|^{q-1} \le \|f'(x)\|$. -/
theorem UniformMonotoneFDerivOn.mul_rpow_le_norm_fderiv
    (h : UniformMonotoneFDerivOn K (fun r => μ * r ^ q) f) (hq : 1 < q) (hxs : xs ∈ K)
    (hx : x ∈ K) (h0 : fderiv ℝ f xs = 0) : μ * ‖x - xs‖ ^ (q - 1) ≤ ‖fderiv ℝ f x‖ :=
  mul_rpow_sub_one_le (norm_nonneg _) (norm_nonneg _) hq (h.le_norm_fderiv_mul hxs hx h0)

/-- Step-length bound from a decrease, used in the proof of Lemma 3.3 of [welzel2025local]. Let
$E$ be a real normed space, $K \subseteq E$, $q > 1$, $\mu \in \mathbb{R}$, and let
$f \colon E \to \mathbb{R}$ satisfy
$f(x) + f'(x)(y - x) + \frac{\mu}{q}\|y - x\|^q \le f(y)$ for all $x, y \in K$. If $x, y \in K$
and $f(y) \le f(x)$, then
$$\frac{\mu}{q}\|y - x\|^{q-1} \le \|f'(x)\|.$$

The proof bounds $\frac{\mu}{q}\|y - x\|^q \le f(x) - f(y) + f'(x)(x - y) \le
\|f'(x)\|\,\|y - x\|$ and divides by $\|y - x\|$. -/
theorem UniformConvexFDerivOn.mul_rpow_le_norm_fderiv_of_le
    (h : UniformConvexFDerivOn K (fun r => μ / q * r ^ q) f) (hq : 1 < q) (hx : x ∈ K)
    (hy : y ∈ K) (hfy : f y ≤ f x) : μ / q * ‖y - x‖ ^ (q - 1) ≤ ‖fderiv ℝ f x‖ := by
  refine mul_rpow_sub_one_le (norm_nonneg _) (norm_nonneg _) hq ?_
  have h1 := h hx hy
  have h2 := (neg_le_abs (fderiv ℝ f x (y - x))).trans ((fderiv ℝ f x).le_opNorm (y - x))
  dsimp only at h1
  linarith

/-! ### Gradient domination -/

/-- The scalar inequality behind gradient domination: for $a, r \ge 0$, $\mu > 0$ and $q > 1$,
$a r - \frac{\mu}{q} r^q \le \frac{q-1}{q}\mu^{-1/(q-1)} a^{q/(q-1)}$, by Young's inequality. -/
private lemma young_rpow {a r μ q : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hμ : 0 < μ) (hq : 1 < q) :
    a * r - μ / q * r ^ q ≤ (q - 1) / q * (1 / μ) ^ (1 / (q - 1)) * a ^ (q / (q - 1)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hμ' : 0 ≤ 1 / μ := one_div_nonneg.2 hμ.le
  have hY := Real.young_inequality_of_nonneg (p := q) (q := q / (q - 1))
    (mul_nonneg (Real.rpow_nonneg hμ.le (1 / q)) hr)
    (mul_nonneg ha (Real.rpow_nonneg hμ' (1 / q))) (Real.HolderConjugate.conjExponent hq)
  have e1 : (μ ^ (1 / q) * r) * (a * (1 / μ) ^ (1 / q)) = a * r := by
    rw [show μ ^ (1 / q) * r * (a * (1 / μ) ^ (1 / q)) = a * r * (μ ^ (1 / q) * (1 / μ) ^ (1 / q))
      by ring, ← Real.mul_rpow hμ.le hμ', mul_one_div_cancel hμ.ne', Real.one_rpow, mul_one]
  have e2 : (μ ^ (1 / q) * r) ^ q = μ * r ^ q := by
    rw [Real.mul_rpow (Real.rpow_nonneg hμ.le _) hr, ← Real.rpow_mul hμ.le,
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  have e3 : (a * (1 / μ) ^ (1 / q)) ^ (q / (q - 1)) =
      (1 / μ) ^ (1 / (q - 1)) * a ^ (q / (q - 1)) := by
    rw [Real.mul_rpow ha (Real.rpow_nonneg hμ' _), ← Real.rpow_mul hμ', mul_comm]
    congr 2
    field_simp
  rw [e1, e2, e3] at hY
  have e4 : (1 / μ) ^ (1 / (q - 1)) * a ^ (q / (q - 1)) / (q / (q - 1)) =
      (q - 1) / q * (1 / μ) ^ (1 / (q - 1)) * a ^ (q / (q - 1)) := by
    field_simp
  have e5 : μ * r ^ q / q = μ / q * r ^ q := by ring
  linarith

/-- **Gradient domination**, (3.5) of [welzel2025local] and Lemma 4.2.2 of
[nesterov2018lectures], on a set. Let $E$ be a real normed space, $K \subseteq E$, $\mu > 0$,
$q > 1$, and let $f \colon E \to \mathbb{R}$ satisfy
$f(x) + f'(x)(y - x) + \frac{\mu}{q}\|y - x\|^q \le f(y)$ for all $x, y \in K$. Then for all
$x, x_* \in K$
$$f(x) - f(x_*) \le \frac{q-1}{q}\Bigl(\frac{1}{\mu}\Bigr)^{\frac{1}{q-1}}
  \|f'(x)\|^{\frac{q}{q-1}}.$$

No criticality of $x_*$ is needed. The proof bounds
$f(x) - f(x_*) \le \|f'(x)\| r - \frac{\mu}{q} r^q$ with $r = \|x - x_*\|$ and maximizes over
$r \ge 0$ by Young's inequality. -/
theorem UniformConvexFDerivOn.sub_le_rpow_norm_fderiv
    (h : UniformConvexFDerivOn K (fun r => μ / q * r ^ q) f) (hμ : 0 < μ) (hq : 1 < q)
    (hx : x ∈ K) (hxs : xs ∈ K) :
    f x - f xs ≤ (q - 1) / q * (1 / μ) ^ (1 / (q - 1)) * ‖fderiv ℝ f x‖ ^ (q / (q - 1)) := by
  have h1 := h hx hxs
  have h2 := (neg_le_abs (fderiv ℝ f x (xs - x))).trans ((fderiv ℝ f x).le_opNorm (xs - x))
  have h3 := young_rpow (norm_nonneg (fderiv ℝ f x)) (norm_nonneg (xs - x)) hμ hq
  dsimp only at h1
  linarith

/-! ### The bundled hypothesis -/

namespace IsUniformConvexMinOn

variable (h : IsUniformConvexMinOn f K xs q μ)
include h

/-- The hypothesis `IsUniformConvexMinOn f K xs q μ` passes to every subset $K' \subseteq K$
that contains $x_*$. -/
theorem mono (hK' : K' ⊆ K) (hxs : xs ∈ K') : IsUniformConvexMinOn f K' xs q μ where
  mem := hxs
  one_lt := h.one_lt
  pos := h.pos
  differentiableAt x hx := h.differentiableAt x (hK' hx)
  fderiv_eq_zero := h.fderiv_eq_zero
  uniformMonotone := h.uniformMonotone.subset hK'

/-- **Equation (3.2)** of [welzel2025local]. If `IsUniformConvexMinOn f K xs q μ` holds and $K$
is convex, then
$$f(x) + f'(x)(y - x) + \frac{\mu}{q}\|y - x\|^q \le f(y) \qquad \text{for all } x, y \in K.$$

This specializes `UniformMonotoneFDerivOn.uniformConvexFDerivOn_rpow`. -/
theorem uniformConvexFDerivOn (hK : Convex ℝ K) :
    UniformConvexFDerivOn K (fun r => μ / q * r ^ q) f :=
  h.uniformMonotone.uniformConvexFDerivOn_rpow hK h.differentiableAt (by linarith [h.one_lt])

/-- **Lemma 3.2** of [welzel2025local], growth (3.3). If `IsUniformConvexMinOn f K xs q μ` holds
and $K$ is convex, then for every $x \in K$
$$\frac{\mu}{q}\|x - x_*\|^q \le f(x) - f(x_*).$$ -/
theorem le_sub (hK : Convex ℝ K) (hx : x ∈ K) : μ / q * ‖x - xs‖ ^ q ≤ f x - f xs :=
  (h.uniformConvexFDerivOn hK).le_sub_of_fderiv_eq_zero h.mem hx h.fderiv_eq_zero

/-- If `IsUniformConvexMinOn f K xs q μ` holds and $K$ is convex, then $x_*$ minimizes $f$
on $K$. -/
theorem isMinOn (hK : Convex ℝ K) : IsMinOn f K xs :=
  (h.uniformConvexFDerivOn hK).isMinOn_of_fderiv_eq_zero
    (fun _ hr => mul_nonneg (div_pos h.pos (by linarith [h.one_lt])).le (Real.rpow_nonneg hr _))
    h.mem h.fderiv_eq_zero

/-- If `IsUniformConvexMinOn f K xs q μ` holds and $K$ is convex, then $x_*$ is a strict
minimizer of $f$ on $K$: $f(x_*) < f(x)$ for every $x \in K$ with $x \ne x_*$. -/
theorem lt (hK : Convex ℝ K) (hx : x ∈ K) (hne : x ≠ xs) : f xs < f x :=
  (h.uniformConvexFDerivOn hK).lt_of_fderiv_eq_zero
    (fun _ hr => mul_pos (div_pos h.pos (by linarith [h.one_lt])) (Real.rpow_pos_of_pos hr _))
    h.mem hx hne h.fderiv_eq_zero

/-- **Lemma 3.2** of [welzel2025local], gradient lower bound (3.4). If
`IsUniformConvexMinOn f K xs q μ` holds, then for every $x \in K$
$$\mu\|x - x_*\|^{q-1} \le \|f'(x)\|.$$
No convexity of $K$ is needed. -/
theorem mul_rpow_le_norm_fderiv (hx : x ∈ K) : μ * ‖x - xs‖ ^ (q - 1) ≤ ‖fderiv ℝ f x‖ :=
  h.uniformMonotone.mul_rpow_le_norm_fderiv h.one_lt h.mem hx h.fderiv_eq_zero

/-- **Lemma 3.2** of [welzel2025local], gradient domination (3.5). If
`IsUniformConvexMinOn f K xs q μ` holds and $K$ is convex, then for every $x \in K$
$$f(x) - f(x_*) \le \frac{q-1}{q}\Bigl(\frac{1}{\mu}\Bigr)^{\frac{1}{q-1}}
  \|f'(x)\|^{\frac{q}{q-1}}.$$ -/
theorem sub_le_rpow_norm_fderiv (hK : Convex ℝ K) (hx : x ∈ K) :
    f x - f xs ≤ (q - 1) / q * (1 / μ) ^ (1 / (q - 1)) * ‖fderiv ℝ f x‖ ^ (q / (q - 1)) :=
  (h.uniformConvexFDerivOn hK).sub_le_rpow_norm_fderiv h.pos h.one_lt hx h.mem

/-- The distance estimate (3.4) of [welzel2025local] solved for $\|x - x_*\|$: if $f$ is
uniformly convex of degree $q$ with constant $\mu$ around the critical point $x_*$ on $K$, then
every $x \in K$ satisfies $\|x - x_*\| \le (\|\nabla f(x)\| / \mu)^{1/(q-1)}$. -/
theorem norm_sub_le_rpow_norm_fderiv (hx : x ∈ K) :
    ‖x - xs‖ ≤ (‖fderiv ℝ f x‖ / μ) ^ (q - 1)⁻¹ := by
  have hq1 : 0 < q - 1 := sub_pos.2 h.one_lt
  calc ‖x - xs‖ = (‖x - xs‖ ^ (q - 1)) ^ (q - 1)⁻¹ :=
        (Real.rpow_rpow_inv (norm_nonneg _) hq1.ne').symm
    _ ≤ (‖fderiv ℝ f x‖ / μ) ^ (q - 1)⁻¹ := by
      gcongr
      rw [le_div_iff₀ h.pos, mul_comm]
      exact h.mul_rpow_le_norm_fderiv hx

/-- `IsUniformConvexMinOn.norm_sub_le_rpow_norm_fderiv` with the constant split off:
$\|x - x_*\| \le \mu^{-1/(q-1)} \|\nabla f(x)\|^{1/(q-1)}$. -/
theorem norm_sub_le_inv_rpow_mul_rpow_norm_fderiv (hx : x ∈ K) :
    ‖x - xs‖ ≤ μ⁻¹ ^ (q - 1)⁻¹ * ‖fderiv ℝ f x‖ ^ (q - 1)⁻¹ := by
  rw [← Real.mul_rpow (inv_nonneg.2 h.pos.le) (norm_nonneg _), inv_mul_eq_div]
  exact h.norm_sub_le_rpow_norm_fderiv hx

end IsUniformConvexMinOn
