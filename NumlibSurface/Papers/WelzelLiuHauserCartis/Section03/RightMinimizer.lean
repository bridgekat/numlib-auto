/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Optimality.CurveConditions
import NumlibSurface.Papers.WelzelLiuHauserCartis.Section03.ArbitraryMinimizer

/-!
# Welzel, Liu, Hauser and Cartis, Section 3.2: Choosing the right minimizer

This module formalizes §3.2 of [welzel2025local]. Near a minimizer $x_*$ around which $f$ is
locally uniformly convex of order $q < p + 1$, the Taylor expansion $t_x$ satisfies the
uniform convexity inequality (3.2) when one of the two points is the expansion point
(Lemma 3.9), although $t_x$ need not be convex near $x_*$ (footnote 5). Boundary points of a
sublevel set of a continuous function, and of its connected components, lie on the level set
(Lemma 3.10). For $x_k$ close to $x_*$ and every $\sigma_k \ge 0$, the model $m_k$ has a local
minimizer close to $x_*$ (Lemma 3.11) and one in the connected component $\mathcal{C}_k$ of the
sublevel set $\{y \mid m_k(y) \le m_k(x_k)\}$ that contains $x_k$ (Lemma 3.12), and every
approximate minimizer there gives a successful iteration. Choosing the trial points there makes
all iterations successful, with Q-order $p/(q-1)$ (Theorem 3.13).

The proofs specialize `Numlib.Optimization.ModelBased.LocalConvergence.ModelMinimizer`,
`Numlib.Optimization.ModelBased.LocalConvergence.Basin` and
`Numlib.Topology.Connected.LocallyConnected`. The standing hypotheses are those of
`NumlibSurface.Papers.WelzelLiuHauserCartis.Section03.ArbitraryMinimizer`.

## Main definitions

* Lemma 3.12, `WelzelLiuHauserCartis.sublevelComponent`: the connected component
  $\mathcal{C}_k$ of $\{y \mid m_k(y) \le m_k(x_k)\}$ that contains $x_k$.

## Main results

* Lemma 3.9, `WelzelLiuHauserCartis.lemma_3_9`: (3.17) and (3.18) for $x, y$ near $x_*$ with
  $\mu_q' = \mu_q/2$.
* Footnote 5, `WelzelLiuHauserCartis.footnote_5`: for $f(x) = x^4 + x^5$ and $x_k < 0$, the
  fourth-order Taylor expansion at $x_k$ has $t_k''(0) = 20x_k^3 < 0$ and is not convex on any
  neighbourhood of $x_* = 0 \in M^4(f)$.
* Lemma 3.10, `WelzelLiuHauserCartis.lemma_3_10`: $f = c$ on the frontier of
  $\{f \le c\}$ and of its connected components.
* Lemma 3.11, `WelzelLiuHauserCartis.lemma_3_11`: radii $r_x \le r_y$ such that $m_k$ has a local
  minimizer in $B(x_*, r_y)$ and every approximate minimizer there is successful.
* Lemma 3.12, `WelzelLiuHauserCartis.lemma_3_12`: a radius $r_c$ such that $m_k$ has a local
  minimizer in $\mathcal{C}_k$, every approximate minimizer in $\mathcal{C}_k$ is successful,
  and (3.24) $\mathcal{C}_k \subseteq B(x_*, r_y)$.
* Theorem 3.13, `WelzelLiuHauserCartis.theorem_3_13`: with trial points in $B(x_*, r_y)$ or in
  $\mathcal{C}_k$, all iterations are successful and the rates are Q-order $p/(q-1)$.

## Implementation notes

* The source works in absolute coordinates, the backbone in step coordinates $s = y - x_k$.
  `WelzelLiuHauserCartis.mem_sublevelComponent_iff` translates $y \in \mathcal{C}_k$ into
  $y - x_k$ lying in the component of $\{s \mid m(s) \le m(0)\}$ that contains $0$, through the
  translation homeomorphism `Homeomorph.subRight`.

## Deviations from the source

* **Lemma 3.9** (reading). The constants satisfy $0 < \mu_q' < \mu_q$ and $0 < r_q' \le r_q$;
  the source leaves the positivity implicit.
* **Footnote 5** (reading). "$t_k$ is not locally convex around $x_*$" is: $t_k$ is not convex on
  any neighbourhood of $0$.
* **Lemma 3.10** (generalization). Stated for a continuous function on any locally connected
  space.
* **Lemmas 3.11 and 3.12** (generalization). They hold for every $\sigma_k \ge 0$, as remarked
  after Theorem 3.13, every $\theta \ge 0$ and every $\eta < 1$; the local minimizer is an
  approximate minimizer when $\nabla f(x_k) \ne 0$.
* **Lemma 3.12** (reading). Of (3.24) only $\mathcal{C}_k \subseteq B(x_*, r_y)$ is stated.
* **Theorem 3.13** (reading). The radii $r_x \le r_y$ are any radii with the success property of
  Lemma 3.11; "$y_k$ is always chosen in $B(x_*, r_y)$ or always in $\mathcal{C}_k$" is a
  hypothesis on the run; "$x_0$ close enough" is $\|x_0 - x_*\| \le \delta$ with $\delta$
  depending on the data and $\sigma_0$.

## Not formalized

* **The discussion after Theorem 3.13** of the results of [silina2022unregularized] and of
  monotone subproblem solvers: cited results and heuristics.
* **The extension to Hölder continuous $p$th derivatives** (the methods AR$p,r$ and the order
  $\frac{p + \beta_p - 1}{q-1}$): stated without proof.
-/

open Set Metric Filter Optimization Topology
open scoped Nat

namespace WelzelLiuHauserCartis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {p : ℕ} {L q μ r : ℝ} {xs : E}

/-! ### Lemma 3.9 and footnote 5 -/

/-- **Lemma 3.9** of [welzel2025local]. Let `WelzelLiuHauserCartis.definition_2_1 p L f`, let
$f$ be locally uniformly convex of order $q$ around $x_*$ with the parameters $\mu_q$ and $r_q$,
and let $q - 1 < p$. There are $0 < \mu_q' < \mu_q$ and $0 < r_q' \le r_q$ such that for all
$x, y \in B(x_*, r_q')$
$$t_x(x) \ge t_x(y) + \nabla t_x(y)^T(x - y) + \frac{\mu_q'}{q}\|x - y\|^q, \tag{3.17}$$
$$t_x(y) \ge t_x(x) + \nabla t_x(x)^T(y - x) + \frac{\mu_q'}{q}\|y - x\|^q, \tag{3.18}$$
where $t_x$ is the Taylor expansion (2.2a) of order $p$ at $x$.

**Reading.** The source leaves $\mu_q' > 0$ and $r_q' > 0$ implicit.

As in the source, $\mu_q' = \mu_q/2$ and $r_q'$ makes
$(\frac{L_p}{(p+1)!} + \frac{L_p}{p!})\|x - y\|^{p+1-q} \le \frac{\mu_q}{2q}$; the proof
specializes `Optimization.taylorPolynomial_uniformConvex_of_norm_le`. -/
theorem lemma_3_9 (hf : definition_2_1 p L f) (hq : definition_3_1 f q xs μ r)
    (hqp : q - 1 < p) :
    ∃ μ' r', 0 < μ' ∧ μ' < μ ∧ 0 < r' ∧ r' ≤ r ∧
      ∀ x ∈ closedBall xs r', ∀ y ∈ closedBall xs r',
        taylorExpansion f p x y + fderiv ℝ (taylorExpansion f p x) y (x - y) +
            μ' / q * ‖x - y‖ ^ q ≤ taylorExpansion f p x x ∧
          taylorExpansion f p x x + fderiv ℝ (taylorExpansion f p x) x (y - x) +
            μ' / q * ‖y - x‖ ^ q ≤ taylorExpansion f p x y := by
  have hμ := hq.pos
  have hq1 := hq.one_lt
  have hL := hf.pos
  set c : ℝ := L / ((p + 1)! : ℝ) + L / p ! with hc_def
  have hc : 0 < c := by positivity
  set e : ℝ := (p : ℝ) + 1 - q with he_def
  have he : 0 < e := by linarith
  set ρ : ℝ := (μ / (2 * q) / c) ^ e⁻¹
  have hρ : 0 < ρ := by positivity
  refine ⟨μ / 2, min r (ρ / 2), by positivity, by linarith, lt_min hq.radius_pos (by positivity),
    min_le_left _ _, fun x hx y hy => ?_⟩
  have hxr : x ∈ closedBall xs r := closedBall_subset_closedBall (min_le_left _ _) hx
  have hyr : y ∈ closedBall xs r := closedBall_subset_closedBall (min_le_left _ _) hy
  have hdist : ‖y - x‖ ≤ ρ := by
    have h1 : ‖y - x‖ ≤ ‖y - xs‖ + ‖x - xs‖ := by
      simpa using norm_sub_le (y - xs) (x - xs)
    have h2 := mem_closedBall_iff_norm.1 hx
    have h3 := mem_closedBall_iff_norm.1 hy
    have h4 := min_le_right r (ρ / 2)
    linarith
  have hs : c * ‖y - x‖ ^ e ≤ μ / (2 * q) := by
    calc c * ‖y - x‖ ^ e ≤ c * ρ ^ e := by gcongr
      _ = μ / (2 * q) := by
        rw [Real.rpow_inv_rpow (by positivity) he.ne']; field_simp
  have H := taylorPolynomial_uniformConvex_of_norm_le (convex_closedBall xs r)
    (fun z _ => hf.contDiff.contDiffAt) hf.one_le (hf.lipschitz.mono (subset_univ _))
    hq.uniformConvexFDerivOn hq1 hxr (by rwa [add_sub_cancel]) hs
  have hd : ∀ z, fderiv ℝ (taylorExpansion f p x) z = fderiv ℝ (taylorPolynomial f p x) (z - x) :=
    fun z => fderiv_comp_sub (f := taylorPolynomial f p x) x
  rw [hd y, hd x, sub_self]
  simp only [taylorExpansion_eq_comp, sub_self]
  rw [show μ / 2 / q = μ / (2 * q) by ring, norm_sub_rev x y]
  refine ⟨?_, H.1⟩
  have := H.2
  rwa [neg_sub] at this

/-- Footnote 5 of [welzel2025local]: $f(x) = x^4 + x^5$ is locally uniformly convex of order
$4$ around $x_* = 0$, that is $0 \in M^4(f)$, with $\mu_4 = \frac12$ and $r_4 = \frac1{10}$. -/
theorem footnote_5_mem_Mq : (0 : ℝ) ∈ Mq (fun x : ℝ => x ^ 4 + x ^ 5) 4 := by
  have hD : ∀ x v : ℝ, fderiv ℝ (fun x : ℝ => x ^ 4 + x ^ 5) x v =
      (4 * x ^ 3 + 5 * x ^ 4) * v := by
    intro x v
    have hd : HasDerivAt (fun x : ℝ => x ^ 4 + x ^ 5) (4 * x ^ 3 + 5 * x ^ 4) x := by
      convert (hasDerivAt_pow 4 x).add (hasDerivAt_pow 5 x) using 1
    rw [hd.hasFDerivAt.fderiv]
    simp
    ring
  refine ⟨1 / 2, 1 / 10, ⟨by norm_num, ?_, by norm_num, by norm_num, fun x _ => by fun_prop, ?_⟩⟩
  · filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    have : 0 ≤ x ^ 4 * (1 + x) := mul_nonneg (by positivity) (by linarith [mem_Ioi.1 hx])
    nlinarith
  · intro x hx y hy
    simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx hy
    have h4 : |x - y| ^ (4 : ℝ) = (x - y) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Even.pow_abs ⟨2, rfl⟩]
    simp only [sub_apply, hD, Real.norm_eq_abs, h4]
    have key : (4 * x ^ 3 + 5 * x ^ 4) * (x - y) - (4 * y ^ 3 + 5 * y ^ 4) * (x - y) =
        (x - y) ^ 2 * (4 * (x ^ 2 + x * y + y ^ 2) + 5 * (x + y) * (x ^ 2 + y ^ 2)) := by ring
    have hB : (x - y) ^ 2 / 2 ≤ 4 * (x ^ 2 + x * y + y ^ 2) + 5 * (x + y) * (x ^ 2 + y ^ 2) := by
      nlinarith [mul_nonneg (show 0 ≤ x + y + 1 / 5 by linarith)
        (add_nonneg (sq_nonneg x) (sq_nonneg y)), sq_nonneg (x + y)]
    rw [key]
    nlinarith [mul_le_mul_of_nonneg_left hB (sq_nonneg (x - y))]

/-- Footnote 5 of [welzel2025local]: the fourth-order Taylor expansion of $f(x) = x^4 + x^5$
at $x_k$ is $t_k(y) = y^4 + y^5 - (y - x_k)^5$. -/
theorem footnote_5_taylorExpansion (xk y : ℝ) :
    taylorExpansion (fun x : ℝ => x ^ 4 + x ^ 5) 4 xk y = y ^ 4 + y ^ 5 - (y - xk) ^ 5 := by
  simp only [taylorExpansion_eq_comp]
  have h := taylorPolynomial_eq_of_poly (f := fun x : ℝ => x ^ 4 + x ^ 5) (x := xk) (d := y - xk)
    (N := 5) (a := fun i => ((Nat.choose 4 i : ℝ) * xk ^ (4 - i) +
      (Nat.choose 5 i : ℝ) * xk ^ (5 - i)) * (y - xk) ^ i)
    (by fun_prop) (Eventually.of_forall fun t => by
      simp [Finset.sum_Icc_succ_top, Nat.choose]
      ring) (p := 4) (by norm_num)
  rw [h]
  simp [Finset.sum_Icc_succ_top, Nat.choose]
  ring

/-- Footnote 5 of [welzel2025local]: the fourth-order Taylor expansion $t_k$ of
$f(x) = x^4 + x^5$ at $x_k$ has $t_k''(0) = 20x_k^3$. -/
theorem footnote_5_deriv_deriv (xk : ℝ) :
    deriv (deriv (taylorExpansion (fun x : ℝ => x ^ 4 + x ^ 5) 4 xk)) 0 = 20 * xk ^ 3 := by
  have h1 : taylorExpansion (fun x : ℝ => x ^ 4 + x ^ 5) 4 xk =
      fun y => y ^ 4 + y ^ 5 - (y - xk) ^ 5 := funext (footnote_5_taylorExpansion xk)
  have h2 : deriv (fun y : ℝ => y ^ 4 + y ^ 5 - (y - xk) ^ 5) =
      fun y => 4 * y ^ 3 + 5 * y ^ 4 - 5 * (y - xk) ^ 4 := by
    funext y
    refine ((((hasDerivAt_pow 4 y).add (hasDerivAt_pow 5 y)).sub
      (((hasDerivAt_id y).sub_const xk).pow 5))).deriv.trans ?_
    simp
  rw [h1, h2]
  refine ((((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4).add
    ((hasDerivAt_pow 4 (0 : ℝ)).const_mul 5)).sub
    ((((hasDerivAt_id (0 : ℝ)).sub_const xk).pow 4).const_mul 5)).deriv.trans ?_
  simp
  ring

/-- Footnote 5 of [welzel2025local]: if $x_k < 0$, the fourth-order Taylor expansion $t_k$ of
$f(x) = x^4 + x^5$ at $x_k$ is not convex on any neighbourhood $U$ of $0$. -/
theorem footnote_5_not_convexOn {xk : ℝ} (hxk : xk < 0) {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ)) :
    ¬ ConvexOn ℝ U (taylorExpansion (fun x : ℝ => x ^ 4 + x ^ 5) 4 xk) := by
  intro hc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hu : 0 < -xk := by linarith
  set h := min (ε / 2) (min ((-xk) ^ 3) 1) with hh_def
  have hh : 0 < h := lt_min (by positivity) (lt_min (by positivity) one_pos)
  have hhε : h < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hh1 : h ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hhu : h ≤ (-xk) ^ 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hmem : ∀ z : ℝ, |z| < ε → z ∈ U := fun z hz =>
    hball (by simpa [mem_ball, Real.dist_eq] using hz)
  have H := hc.2 (hmem h (by rw [abs_of_pos hh]; exact hhε))
    (hmem (-h) (by rw [abs_neg, abs_of_pos hh]; exact hhε))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, footnote_5_taylorExpansion] at H
  have key : 1 / 2 * (h ^ 4 + h ^ 5 - (h - xk) ^ 5) +
      1 / 2 * ((-h) ^ 4 + (-h) ^ 5 - (-h - xk) ^ 5) -
      ((1 / 2 * h + 1 / 2 * -h) ^ 4 + (1 / 2 * h + 1 / 2 * -h) ^ 5 -
        (1 / 2 * h + 1 / 2 * -h - xk) ^ 5) =
      h ^ 4 + 10 * xk ^ 3 * h ^ 2 + 5 * xk * h ^ 4 := by ring
  have h2 : h ^ 2 ≤ -xk ^ 3 := by nlinarith
  have h4 : h ^ 4 ≤ h ^ 2 * -xk ^ 3 := by nlinarith [pow_pos hh 2]
  nlinarith [pow_pos hh 2, pow_pos hh 4, pow_pos hu 3, mul_pos (pow_pos hh 2) (pow_pos hu 3),
    mul_pos hu (pow_pos hh 4)]

/-- **Footnote 5** of [welzel2025local]. Let $f(x) = x^4 + x^5$ on $\mathbb{R}$. Then
$0 \in M^4(f)$, and for every $x_k < 0$ the fourth-order Taylor expansion $t_k$ of $f$ at $x_k$
satisfies $t_k''(0) = 20x_k^3 < 0$ and is not convex on any neighbourhood of $x_* = 0$, however
close $x_k$ is to $x_*$.

**Reading.** "$t_k$ is not locally convex around $x_*$" is: $t_k$ is not convex on any
neighbourhood of $0$.

The second derivative is `deriv (deriv _)`. Non-convexity is witnessed by
$t_k(h) + t_k(-h) - 2t_k(0) = 2h^4 + 20x_k^3h^2 + 10x_kh^4 < 0$ for small $h > 0$. -/
theorem footnote_5 :
    (0 : ℝ) ∈ Mq (fun x : ℝ => x ^ 4 + x ^ 5) 4 ∧
      ∀ xk : ℝ, xk < 0 →
        deriv (deriv (taylorExpansion (fun x : ℝ => x ^ 4 + x ^ 5) 4 xk)) 0 = 20 * xk ^ 3 ∧
          20 * xk ^ 3 < 0 ∧
          ∀ U ∈ 𝓝 (0 : ℝ), ¬ ConvexOn ℝ U (taylorExpansion (fun x : ℝ => x ^ 4 + x ^ 5) 4 xk) :=
  ⟨footnote_5_mem_Mq, fun xk hxk => ⟨footnote_5_deriv_deriv xk,
    by have : 0 < (-xk) ^ 3 := pow_pos (by linarith) 3; nlinarith,
    fun _ hU => footnote_5_not_convexOn hxk hU⟩⟩

/-! ### Lemma 3.10 -/

/-- **Lemma 3.10** of [welzel2025local]. Let $X$ be a locally connected topological space, let
$g : X \to \mathbb{R}$ be continuous, let $c \in \mathbb{R}$ and $\mathcal{L} = \{y \mid
g(y) \le c\}$. Every $y$ on the frontier of $\mathcal{L}$ satisfies $g(y) = c$, and for every
$x$, every $y$ on the frontier of the connected component of $\mathcal{L}$ containing $x$
satisfies $g(y) = c$.

**Generalization.** The source takes $X = \mathbb{R}^n$.

The component is `connectedComponentIn`, which is empty when $x \notin \mathcal{L}$. The
proof specializes `frontier_le_subset_eq` and
`frontier_connectedComponentIn_setOf_le_subset`. -/
theorem lemma_3_10 {α : Type*} [TopologicalSpace α] [LocallyConnectedSpace α] {g : α → ℝ}
    (hg : Continuous g) (c : ℝ) :
    (∀ y ∈ frontier {y | g y ≤ c}, g y = c) ∧
      ∀ x, ∀ y ∈ frontier (connectedComponentIn {y | g y ≤ c} x), g y = c :=
  ⟨fun _ hy => frontier_le_subset_eq hg continuous_const hy,
    fun _ _ hy => frontier_connectedComponentIn_setOf_le_subset hg c hy⟩

/-! ### The component $\mathcal{C}_k$ -/

/-- The connected component $\mathcal{C}$ of the sublevel set
$\{y \mid m_{x,\sigma}(y) \le m_{x,\sigma}(x)\}$ that contains $x$ (Lemma 3.12 of
[welzel2025local]). -/
noncomputable def sublevelComponent (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) : Set E :=
  connectedComponentIn {y | model f p x σ y ≤ model f p x σ x} x

/-- $y \in \mathcal{C}$ if and only if the step $y - x$ lies in the connected component of the
sublevel set $\{s \mid m(s) \le m(0)\}$ of the backbone model that contains $0$. -/
theorem mem_sublevelComponent_iff {x y : E} {σ : ℝ} :
    y ∈ sublevelComponent f p x σ ↔
      y - x ∈ connectedComponentIn
        {t | regularizedModel (ftaylorSeries ℝ f x) p ((p + 1)! * σ) t ≤
          regularizedModel (ftaylorSeries ℝ f x) p ((p + 1)! * σ) 0} 0 := by
  have hx : x ∈ {y | model f p x σ y ≤ model f p x σ x} := le_refl (model f p x σ x)
  have himg := (Homeomorph.subRight x).image_connectedComponentIn hx
  have hset : (Homeomorph.subRight x) '' {y | model f p x σ y ≤ model f p x σ x} =
      {t | regularizedModel (ftaylorSeries ℝ f x) p ((p + 1)! * σ) t ≤
        regularizedModel (ftaylorSeries ℝ f x) p ((p + 1)! * σ) 0} := by
    ext t
    simp only [Homeomorph.subRight_apply, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [model_eq_regularizedModel, model_eq_regularizedModel, sub_self] at hz
    · intro ht
      refine ⟨t + x, ?_, add_sub_cancel_right t x⟩
      rwa [model_eq_regularizedModel, model_eq_regularizedModel, sub_self, add_sub_cancel_right]
  rw [hset, Homeomorph.subRight_apply, sub_self] at himg
  rw [sublevelComponent, ← himg, ← Homeomorph.subRight_apply,
    (Homeomorph.subRight x).injective.mem_set_image]

/-! ### Lemmas 3.11 and 3.12 -/

/-- A local minimizer of the backbone model in step coordinates is a local minimizer of $m_k$, and
an approximate minimizer when it decreases the model. -/
private theorem isLocalMin_model_of {θ : ℝ} (hθ : 0 ≤ θ) {x s : E} {σ : ℝ}
    (hs : IsLocalMin (regularizedModel (ftaylorSeries ℝ f x) p ((p + 1)! * σ)) s) :
    IsLocalMin (model f p x σ) (x + s) ∧
      (regularizedModel (ftaylorSeries ℝ f x) p ((p + 1)! * σ) s <
          regularizedModel (ftaylorSeries ℝ f x) p ((p + 1)! * σ) 0 →
        IsApproximateMinimizer f p θ x σ (x + s)) := by
  refine ⟨?_, fun hdec => isApproximateMinimizer_iff.2 ?_⟩
  · rw [model_eq_comp]
    have hs' : IsLocalMin (regularizedModel (ftaylorSeries ℝ f x) p ((p + 1)! * σ))
        (x + s - x) := by
      rwa [add_sub_cancel_left]
    exact IsLocalMin.comp_continuous (g := fun y : E ↦ y - x) (b := x + s) hs'
      (continuous_sub_right x).continuousAt
  · rw [add_sub_cancel_left]
    refine ⟨hdec, ?_⟩
    rw [hs.fderiv_eq_zero, norm_zero]
    positivity

/-- **Lemma 3.11** of [welzel2025local]. Let $E$ be finite-dimensional, let
`WelzelLiuHauserCartis.definition_2_1 p L f`, let $f$ be locally uniformly convex of order $q$
around $x_*$ with the parameters $\mu_q$ and $r_q$, let $q - 1 < p$, $\theta \ge 0$ and
$\eta < 1$. There are radii $0 < r_x \le r_y \le r_q$ such that for every
$x_k \in B(x_*, r_x)$ and every $\sigma_k \ge 0$:
* $m_k = m_{x_k,\sigma_k}$ has a local minimizer $y \in B(x_*, r_y)$, which is an approximate
  minimizer (2.1) of $m_k$ with the constant $\theta$ if $\nabla f(x_k) \ne 0$;
* every approximate minimizer $y_k \in B(x_*, r_y)$ of $m_k$ with the constant $\theta$ has
  $\rho_k \ge \eta$.

**Generalization.** The source states the lemma for the parameters $\theta$, $\eta$ of
Algorithm 2.1 and, by the remark after Theorem 3.13, every $\sigma_k \ge 0$; the statement
holds for every $\theta \ge 0$ and $\eta < 1$.

The proof specializes `Optimization.exists_radii_isLocalMin_regularizedModel`. -/
theorem lemma_3_11 [FiniteDimensional ℝ E] (hf : definition_2_1 p L f)
    (hq : definition_3_1 f q xs μ r) (hqp : q - 1 < p) {θ η : ℝ} (hθ : 0 ≤ θ) (hη : η < 1) :
    ∃ rx ry : ℝ, 0 < rx ∧ rx ≤ ry ∧ ry ≤ r ∧
      ∀ x ∈ closedBall xs rx, ∀ σ : ℝ, 0 ≤ σ →
        (∃ y ∈ closedBall xs ry, IsLocalMin (model f p x σ) y ∧
          (fderiv ℝ f x ≠ 0 → IsApproximateMinimizer f p θ x σ y)) ∧
        ∀ y ∈ closedBall xs ry, IsApproximateMinimizer f p θ x σ y → η ≤ ratio f p x y := by
  obtain ⟨rx, ry, hrx, hrxy, hry, H⟩ := exists_radii_isLocalMin_regularizedModel hf.contDiff
    hf.one_le hf.lipschitz hq.isUniformConvexMinOn hq.radius_pos hqp hθ hη
  refine ⟨rx, ry, hrx, by linarith, hry, fun x hx σ hσ => ?_⟩
  obtain ⟨⟨s, hs, hmin, hdec⟩, hsucc⟩ := H x hx ((p + 1)! * σ) (by positivity)
  obtain ⟨hloc, happ⟩ := isLocalMin_model_of (f := f) hθ hmin
  refine ⟨⟨x + s, hs, hloc, fun h0 => happ (hdec h0)⟩, fun y hy happ' => ?_⟩
  rw [ratio_eq_reductionRatio]
  exact hsucc _ (isApproximateMinimizer_iff.1 happ') (by rwa [add_sub_cancel])

/-- **Lemma 3.12** of [welzel2025local]. Let $E$ be finite-dimensional, let
`WelzelLiuHauserCartis.definition_2_1 p L f`, let $f$ be locally uniformly convex of order $q$
around $x_*$ with the parameters $\mu_q$ and $r_q$, let $q - 1 < p$, $\theta \ge 0$ and
$\eta < 1$. There are radii $r_c > 0$ and $0 < r_y \le r_q$ such that for every
$x_k \in B(x_*, r_c)$ and every $\sigma_k \ge 0$, with $\mathcal{C}_k$ the connected component
of $\{y \mid m_k(y) \le m_k(x_k)\}$ that contains $x_k$:
* $m_k$ has a local minimizer $y \in \mathcal{C}_k$, which is an approximate minimizer (2.1) of
  $m_k$ with the constant $\theta$ if $\nabla f(x_k) \ne 0$;
* every approximate minimizer $y_k \in \mathcal{C}_k$ of $m_k$ with the constant $\theta$ has
  $\rho_k \ge \eta$;
* $\mathcal{C}_k \subseteq B(x_*, r_y)$, the second inclusion of (3.24).

**Generalization.** As for `WelzelLiuHauserCartis.lemma_3_11`, the statement holds for every
$\sigma_k \ge 0$, $\theta \ge 0$ and $\eta < 1$.

**Reading.** Of (3.24), $\mathcal{C}_k \subseteq B(x_k, \sqrt[q-1]{q\|\nabla t_k(x_k)\|/\mu_q'})
\subseteq B(x_*, r_y)$, only the inclusion in $B(x_*, r_y)$ is stated.

The component is `WelzelLiuHauserCartis.sublevelComponent`. The proof specializes
`Optimization.exists_radius_connectedComponentIn_regularizedModel` through
`WelzelLiuHauserCartis.mem_sublevelComponent_iff`. -/
theorem lemma_3_12 [FiniteDimensional ℝ E] (hf : definition_2_1 p L f)
    (hq : definition_3_1 f q xs μ r) (hqp : q - 1 < p) {θ η : ℝ} (hθ : 0 ≤ θ) (hη : η < 1) :
    ∃ rc ry : ℝ, 0 < rc ∧ 0 < ry ∧ ry ≤ r ∧
      ∀ x ∈ closedBall xs rc, ∀ σ : ℝ, 0 ≤ σ →
        (∃ y ∈ sublevelComponent f p x σ, IsLocalMin (model f p x σ) y ∧
          (fderiv ℝ f x ≠ 0 → IsApproximateMinimizer f p θ x σ y)) ∧
        (∀ y ∈ sublevelComponent f p x σ, IsApproximateMinimizer f p θ x σ y →
          η ≤ ratio f p x y) ∧
        sublevelComponent f p x σ ⊆ closedBall xs ry := by
  obtain ⟨rc, ry, hrc, hry0, hry, H⟩ := exists_radius_connectedComponentIn_regularizedModel
    hf.contDiff hf.one_le hf.lipschitz hq.isUniformConvexMinOn hq.radius_pos hqp hθ hη
  refine ⟨rc, ry, hrc, hry0, hry, fun x hx σ hσ => ?_⟩
  obtain ⟨hsub, ⟨s, hs, hmin, hdec⟩, hsucc⟩ := H x hx ((p + 1)! * σ) (by positivity)
  obtain ⟨hloc, happ⟩ := isLocalMin_model_of (f := f) hθ hmin
  refine ⟨⟨x + s, ?_, hloc, fun h0 => happ (hdec h0)⟩, fun y hy happ' => ?_, fun y hy => ?_⟩
  · rwa [mem_sublevelComponent_iff, add_sub_cancel_left]
  · rw [ratio_eq_reductionRatio]
    exact hsucc _ (mem_sublevelComponent_iff.1 hy) (isApproximateMinimizer_iff.1 happ')
  · have := hsub _ (mem_sublevelComponent_iff.1 hy)
    rwa [add_sub_cancel] at this

/-! ### Theorem 3.13 -/

/-- **Theorem 3.13** of [welzel2025local]. Let $E$ be finite-dimensional, let
`WelzelLiuHauserCartis.definition_2_1 p L f`, let $f$ be locally uniformly convex of order $q$
around $x_*$ with the parameters $\mu_q$ and $r_q$, let $q - 1 < p$, let $P$ be parameters of
Algorithm 2.1 and $\sigma_0 > 0$. Let $0 < r_x \le r_y \le r_q$ have the success property of
Lemma 3.11: for all $x' \in B(x_*, r_x)$ and $\sigma' \ge 0$, every approximate minimizer
$y' \in B(x_*, r_y)$ of $m_{x',\sigma'}$ with the constant $\theta$ has $\rho \ge \eta_1$. There
is $\delta > 0$ such that every run of Algorithm 2.1 with initial weight $\sigma_0$ and
$\|x_0 - x_*\| \le \delta$, in which either $y_k \in B(x_*, r_y)$ for all $k$ or
$y_k \in \mathcal{C}_k$ for all $k$, has all iterations successful, $\|\nabla f(x_k)\| \to 0$
and $f(x_k) \to f(x_*)$ with Q-order $\frac{p}{q-1}$, and $x_k \to x_*$ with R-order
$\frac{p}{q-1}$.

**Reading.** The radii $r_x \le r_y$ are any radii with the success property of Lemma 3.11
(such radii exist by `WelzelLiuHauserCartis.lemma_3_11`). The choice of $y_k$ is a hypothesis on
the run, and "$x_0$ close enough to $x_*$" is $\|x_0 - x_*\| \le \delta$, with $\delta$
depending on the data and $\sigma_0$.

The proof specializes `Optimization.IsFirstOrderARpRun.rates_of_mem_closedBall` and
`Optimization.IsFirstOrderARpRun.rates_of_mem_connectedComponentIn`. -/
theorem theorem_3_13 [FiniteDimensional ℝ E] (hf : definition_2_1 p L f)
    (hq : definition_3_1 f q xs μ r) (hqp : q - 1 < p) (P : Parameters) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) {rx ry : ℝ} (hrx : 0 < rx) (hrxy : rx ≤ ry) (hry : ry ≤ r)
    (hsucc : ∀ x' ∈ closedBall xs rx, ∀ σ' : ℝ, 0 ≤ σ' → ∀ y' ∈ closedBall xs ry,
      IsApproximateMinimizer f p P.θ x' σ' y' → P.η₁ ≤ ratio f p x' y') :
    ∃ δ > 0, ∀ (x y : ℕ → E) (σ : ℕ → ℝ), algorithm_2_1_approx f p P σ₀ x y σ →
      ‖x 0 - xs‖ ≤ δ →
      ((∀ k, y k ∈ closedBall xs ry) ∨ ∀ k, y k ∈ sublevelComponent f p (x k) (σ k)) →
      (∀ k, P.η₁ ≤ ratio f p (x k) (y k)) ∧
        ConvergesWithOrder (fun k => ‖fderiv ℝ f (x k)‖) 0 ((p : ℝ) / (q - 1)) ∧
        ConvergesWithOrder (fun k => f (x k)) (f xs) ((p : ℝ) / (q - 1)) ∧
        ConvergesWithROrder x xs ((p : ℝ) / (q - 1)) := by
  have hsucc' : ∀ x' ∈ closedBall xs rx, ∀ σ' : ℝ, 0 ≤ σ' → ∀ s' : E,
      IsFirstOrderARpStep f p P.θ x' σ' s' → x' + s' ∈ closedBall xs ry →
      (P.toARParams p σ₀ hσ₀).η₁ ≤
        reductionRatio f x' s' ((ftaylorSeries ℝ f x').taylorDecrement p s') := by
    intro x' hx' σ' hσ' s' hs' hy'
    have hfac : ((p + 1)! : ℝ) ≠ 0 := by positivity
    have hstep : IsFirstOrderARpStep f p P.θ x' ((p + 1)! * (σ' / (p + 1)!)) (x' + s' - x') := by
      rwa [mul_div_cancel₀ _ hfac, add_sub_cancel_left]
    have := hsucc x' hx' _ (by positivity) _ hy' (isApproximateMinimizer_iff.2 hstep)
    rwa [ratio_eq_reductionRatio, add_sub_cancel_left] at this
  obtain ⟨δ₁, hδ₁, H₁⟩ := IsFirstOrderARpRun.rates_of_mem_closedBall hf.contDiff hf.one_le
    hf.lipschitz hq.isUniformConvexMinOn hqp (P.toARParams p σ₀ hσ₀) P.θ hrx hrxy hry hsucc'
  obtain ⟨δ₂, hδ₂, H₂⟩ := IsFirstOrderARpRun.rates_of_mem_connectedComponentIn hf.contDiff
    hf.one_le hf.lipschitz hq.isUniformConvexMinOn hq.radius_pos hqp
    (P.toARParams p σ₀ hσ₀) P.θ_pos.le
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x y σ h h0 hy => ?_⟩
  have hR := h.isFirstOrderARpRun
  rcases hy with hy | hy
  · have := H₁ x _ _ hR (h0.trans (min_le_left _ _)) fun k => by
      rw [add_sub_cancel]; exact hy k
    simp only [taylorRatio_sub_eq_ratio] at this
    exact this
  · have := H₂ x _ _ hR (h0.trans (min_le_right _ _)) fun k => mem_sublevelComponent_iff.1 (hy k)
    simp only [taylorRatio_sub_eq_ratio] at this
    exact this

end WelzelLiuHauserCartis
