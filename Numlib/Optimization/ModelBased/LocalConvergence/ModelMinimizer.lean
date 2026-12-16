/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.ModelBased.LocalConvergence.Step
import Numlib.Topology.Connected.LocallyConnected
import Numlib.Topology.Order.LocalExtr

/-!
# Successful local minimizers of the ARp model near a uniformly convex minimizer

Let $E$ be a finite-dimensional real inner product space and $f \colon E \to \mathbb{R}$ of class
$C^p$, $p \ge 1$, with $\nabla^p f$ Lipschitz with constant $L$. Let $x_*$ be a critical point
around which $f$ is uniformly convex of degree $q > 1$ with constant $\mu > 0$ on the closed ball
$\bar B(x_*, r_q)$ (`IsUniformConvexMinOn`), and let $q - 1 < p$. At an expansion point $x$, the
ARp model in step coordinates is
$$m(s) = T(s) + \frac{\sigma}{(p+1)!}\|s\|^{p+1}, \qquad T = T_{f,p}(x, \cdot),$$
which is `Optimization.regularizedModel (ftaylorSeries ℝ f x) p σ`, for a weight $\sigma \ge 0$.

The Taylor polynomial $T$ need not be convex near $x_*$, but it satisfies the first-order
uniform convexity inequality with the halved modulus $\frac{\mu}{2q}\|s\|^q$ when one of the two
points is the expansion point (Lemma 3.9 of [welzel2025local]). Hence near $x_*$ the model is
bounded below by $f(x) + \nabla f(x) s + \frac{\mu}{2q}\|s\|^q$. From this the module proves that
for $x$ close to $x_*$ the model has a local minimizer close to $x_*$, which lies in the connected
component $\mathcal{C}$ of $0$ in the sublevel set $\{s \mid m(s) \le m(0)\}$, that this component
stays close to $x_*$, and that every first-order step ending close to $x_*$ gives a reduction
ratio of at least $\eta$ (Lemmas 3.11 and 3.12 of [welzel2025local]).

## Main results

* `Optimization.taylorPolynomial_uniformConvex_of_norm_le`: Lemma 3.9 of [welzel2025local], the
  inequalities (3.17) and (3.18) for the Taylor polynomial.
* `Optimization.exists_radii_isLocalMin_regularizedModel`: Lemma 3.11 of [welzel2025local], a
  local model minimizer near $x_*$, and success of every first-order step near $x_*$.
* `Optimization.exists_radius_connectedComponentIn_regularizedModel`: Lemma 3.12 of
  [welzel2025local], the same for the connected component $\mathcal{C}$, which is trapped near
  $x_*$ (3.24).
* `Optimization.exists_norm_fderiv_le_mul_norm_sub`: the bound
  $\|\nabla f(x)\| \le \nu \|x - x_*\|$ (3.7) for a $C^2$ function on a ball.

## Proof outline

On $\|s\| \le r_y / 2$ the model is at least $m(0) + \nabla f(x) s + \frac{\mu}{2q}\|s\|^q$, which
exceeds $m(0)$ on the sphere $\|s\| = r_y/2$ once $\|\nabla f(x)\|$ is small, that is, once $x$ is
close to $x_*$. The component $\mathcal{C}$ is connected and misses that sphere, so it lies inside
it; it is compact, and $m = m(0)$ on its frontier. If $\nabla f(x) \neq 0$, the component contains
a point of strictly smaller model value, so a minimizer of $m$ on $\mathcal{C}$ is an interior
point and a local minimizer. For the ratio, the decrease $T(0) - T(s)$ of a first-order step is
at least $\frac{\mu}{4q}\|s\|^q$ by (3.17), while $|f(x+s) - T(s)| \le
\frac{L}{(p+1)!}\|s\|^{p+1}$, and $p + 1 > q$.

## Implementation notes

* Steps are in coordinates $s = y - x$: the paper's conditions $y \in B(x_*, r_y)$ and
  $y \in \mathcal{C}_k$ are `x + s ∈ closedBall xs ry` and membership of $s$ in
  `connectedComponentIn {t | m t ≤ m 0} 0`.
* The weight $\sigma$ of the model is the paper's $\sigma_k$ times $(p+1)!$. All results allow
  every $\sigma \ge 0$, including $\sigma = 0$.
* The radii are existential. The radius $r_c$ of Lemma 3.12 can be taken equal to $r_x$ of
  Lemma 3.11, and $r_x \le r_y / 2$.
-/

open Set Metric Filter Topology
open scoped Nat RealInnerProductSpace

namespace Optimization

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

/-- Let $E$ be a finite-dimensional real normed space and $f \colon E \to \mathbb{R}$ twice
continuously differentiable, and let $x_* \in E$ and $r \in \mathbb{R}$. Then there is $\nu > 0$
with $\|\nabla f(x) - \nabla f(x_*)\| \le \nu \|x - x_*\|$ for every $x \in \bar B(x_*, r)$.

The constant bounds the second derivative on the compact ball. -/
theorem exists_norm_fderiv_sub_le_mul_norm_sub [FiniteDimensional ℝ E] (hf : ContDiff ℝ 2 f)
    (xs : E) (r : ℝ) :
    ∃ ν, 0 < ν ∧ ∀ x ∈ closedBall xs r, ‖fderiv ℝ f x - fderiv ℝ f xs‖ ≤ ν * ‖x - xs‖ := by
  have hg : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_closedBall xs r).exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C 1, by positivity, fun x hx => ?_⟩
  have hxs : xs ∈ closedBall xs r := mem_closedBall_self (dist_nonneg.trans hx)
  exact (convex_closedBall xs r).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hg.differentiable one_ne_zero y) (fun y hy => (hC y hy).trans (le_max_left _ _))
    hxs hx

/-- The bound (3.7) of Lemma 3.2 of [welzel2025local]. Let $E$ be a finite-dimensional real
normed space, $f \colon E \to \mathbb{R}$ twice continuously differentiable, $x_*$ a critical
point of $f$ and $r \in \mathbb{R}$. Then there is $\nu > 0$ with
$$\|\nabla f(x)\| \le \nu \|x - x_*\| \quad \text{for every } x \in \bar B(x_*, r).$$ -/
theorem exists_norm_fderiv_le_mul_norm_sub [FiniteDimensional ℝ E] (hf : ContDiff ℝ 2 f)
    {xs : E} (h0 : fderiv ℝ f xs = 0) (r : ℝ) :
    ∃ ν, 0 < ν ∧ ∀ x ∈ closedBall xs r, ‖fderiv ℝ f x‖ ≤ ν * ‖x - xs‖ := by
  simpa [h0] using exists_norm_fderiv_sub_le_mul_norm_sub hf xs r

/-- Let $E$ be a real normed space and $g \colon E \to \mathbb{R}$ differentiable at $a$ with
nonzero derivative. Then the connected component of $a$ in the sublevel set
$\{y \mid g(y) \le g(a)\}$ contains a point $y$ with $g(y) < g(a)$.

The point lies on a short segment from $a$ in a descent direction; the whole segment lies in the
sublevel set. -/
theorem exists_mem_connectedComponentIn_setOf_le_lt {g : E → ℝ} {g' : E →L[ℝ] ℝ} {a : E}
    (hg : HasFDerivAt g g' a) (hg' : g' ≠ 0) :
    ∃ y ∈ connectedComponentIn {y | g y ≤ g a} a, g y < g a := by
  obtain ⟨v, hv⟩ : ∃ v, g' v < 0 := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hg'
    rcases hv.lt_or_gt with h | h
    · exact ⟨v, h⟩
    · exact ⟨-v, by simpa using h⟩
  have hφ : HasDerivAt (fun t : ℝ => g (a + t • v)) (g' v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
    have h2 : HasFDerivAt g g' (a + (0 : ℝ) • v) := by simpa using hg
    exact HasFDerivAt.comp_hasDerivAt (l := g) (l' := g') (f := fun t : ℝ => a + t • v)
      (f' := v) (x := 0) h2 h1
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (a + t • v) < g a := by
    filter_upwards [hφ.tendsto_slope_zero_right.eventually (gt_mem_nhds hv),
      self_mem_nhdsWithin] with t ht htpos
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
    have htpos : (0 : ℝ) < t := htpos
    nlinarith [inv_pos.2 htpos, mul_inv_cancel₀ htpos.ne']
  obtain ⟨ε, hε, hεs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hε : 0 < ε := hε
  have hεs : ∀ t ∈ Ioo 0 ε, g (a + t • v) < g a := fun t ht => hεs ht
  have hseg : (fun t : ℝ => a + t • v) '' Icc 0 (ε / 2) ⊆
      connectedComponentIn {y | g y ≤ g a} a := by
    refine (isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop)))
      |>.subset_connectedComponentIn ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩ ?_
    rintro _ ⟨t, ⟨ht0, htε⟩, rfl⟩
    rcases ht0.eq_or_lt with rfl | ht0
    · simp
    · exact (hεs t ⟨ht0, by linarith⟩).le
  exact ⟨_, hseg ⟨ε / 2, ⟨by positivity, le_rfl⟩, rfl⟩, hεs _ ⟨by positivity, by linarith⟩⟩

/-- Let $E$ be a finite-dimensional real normed space, $m \colon E \to \mathbb{R}$ continuous
and differentiable at $0$ with derivative $g$, and let $\rho > 0$, $a \ge 0$ and
$q \in \mathbb{R}$. Suppose that $m$ has the lower bound
$m(s) \ge m(0) + g(s) + a \|s\|^q$ for $\|s\| \le \rho$, and that $m(s) > m(0)$ for
$\|s\| = \rho$. Let $\mathcal{C}$ be the connected component of $0$ in the sublevel set
$\{t \mid m(t) \le m(0)\}$. Then $\mathcal{C}$ is contained in the open ball of radius $\rho$
about $0$, and some $s \in \mathcal{C}$ is a local minimizer of $m$, with $m(s) < m(0)$ if
$g \neq 0$.

For $g = 0$ the point $s = 0$ is a local minimizer by the lower bound. For $g \neq 0$, the
component is compact and $m = m(0)$ on its frontier, so a minimizer of $m$ on the component lies
in its interior. -/
theorem exists_isLocalMin_mem_connectedComponentIn [FiniteDimensional ℝ E] {m : E → ℝ}
    (hm : Continuous m) {g : E →L[ℝ] ℝ} (hg : HasFDerivAt m g 0) {ρ a q : ℝ} (hρ : 0 < ρ)
    (ha : 0 ≤ a) (hlow : ∀ s ∈ closedBall (0 : E) ρ, m 0 + g s + a * ‖s‖ ^ q ≤ m s)
    (hsph : ∀ s ∈ sphere (0 : E) ρ, m 0 < m s) :
    connectedComponentIn {t | m t ≤ m 0} 0 ⊆ ball 0 ρ ∧
      ∃ s ∈ connectedComponentIn {t | m t ≤ m 0} 0, IsLocalMin m s ∧ (g ≠ 0 → m s < m 0) := by
  have h0 : (0 : E) ∈ connectedComponentIn {t | m t ≤ m 0} 0 :=
    mem_connectedComponentIn (le_refl (m 0))
  have hsub : connectedComponentIn {t | m t ≤ m 0} 0 ⊆ ball 0 ρ := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_ball
      isClosed_closedBall.isOpen_compl (disjoint_compl_right.mono_left ball_subset_closedBall)
      (fun t ht => ?_) ⟨0, h0, mem_ball_self hρ⟩
    have htm : m t ≤ m 0 := connectedComponentIn_subset _ _ ht
    rcases lt_trichotomy ‖t‖ ρ with h | h | h
    · exact Or.inl (mem_ball_zero_iff.2 h)
    · exact absurd htm (not_le.2 (hsph t (mem_sphere_zero_iff_norm.2 h)))
    · exact Or.inr fun ht' => (mem_closedBall_zero_iff.1 ht').not_gt h
  refine ⟨hsub, ?_⟩
  by_cases hg0 : g = 0
  · refine ⟨0, h0, Filter.eventually_of_mem (closedBall_mem_nhds 0 hρ) fun s hs => ?_,
      fun h => absurd hg0 h⟩
    have h1 := hlow s hs
    have h2 : 0 ≤ a * ‖s‖ ^ q := mul_nonneg ha (Real.rpow_nonneg (norm_nonneg _) q)
    rw [hg0, zero_apply] at h1
    linarith
  · obtain ⟨t, htC, htlt⟩ := exists_mem_connectedComponentIn_setOf_le_lt hg hg0
    have hK : IsCompact (connectedComponentIn {t | m t ≤ m 0} 0) :=
      isCompact_of_isClosed_isBounded (isClosed_le hm continuous_const).connectedComponentIn
        (isBounded_ball.subset hsub)
    obtain ⟨z, hz, hzmin, hzlt, -⟩ := hK.exists_isLocalMin_lt_of_le_on_frontier hm.continuousOn
      (fun y hy => (frontier_connectedComponentIn_setOf_le_subset hm (m 0) hy.2).ge) htC htlt
    exact ⟨z, interior_subset hz, hzmin, fun _ => hzlt⟩

omit [NormedSpace ℝ E] in
private theorem add_mem_closedBall_of_norm_le {r : ℝ} {x xs s : E} (hx : ‖x - xs‖ ≤ r / 2)
    (hs : ‖s‖ ≤ r / 2) : x + s ∈ closedBall xs r := by
  rw [mem_closedBall_iff_norm, add_sub_right_comm]
  linarith [norm_add_le (x - xs) s]

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {p : ℕ}
  {L q μ rq : ℝ} {xs : E}

/-- Let $f$ be of class $C^p$ at $x$ with $p \ge 1$. Then the derivative of the Taylor
polynomial $T_{f,p}(x, \cdot)$ at $0$ is the derivative of $f$ at $x$. -/
theorem fderiv_taylorPolynomial_zero {x : E} (hf : ContDiffAt ℝ p f x) (hp : 1 ≤ p) :
    fderiv ℝ (taylorPolynomial f p x) 0 = fderiv ℝ f x := by
  ext v
  have h := congrArg (fun A => A (fun _ => v)) (iteratedFDeriv_taylorPolynomial_zero hf hp)
  simpa [iteratedFDeriv_one_apply] using h

private theorem rpow_sub_mul_rpow {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : n ≠ 0) (q : ℝ) :
    t ^ ((n : ℝ) - q) * t ^ q = t ^ n := by
  rw [← Real.rpow_add' ht (by simpa using hn), sub_add_cancel, Real.rpow_natCast]

/-- Let $E$ be a real inner product space, $C \subseteq E$ convex, and $f \colon E \to \mathbb{R}$
of class $C^p$ at every point of $C$, with $p \ge 1$ and $\nabla^p f$ Lipschitz on $C$ with
constant $L$. Let $q > 1$ and suppose that $f$ satisfies the first-order uniform convexity
inequality (3.2) on $C$:
$$f(y) \ge f(x) + \nabla f(x)(y - x) + \frac{\mu}{q}\|y - x\|^q \quad (x, y \in C).$$
Let $x, x + s \in C$ with
$$\Bigl(\frac{L}{(p+1)!} + \frac{L}{p!}\Bigr)\|s\|^{p+1-q} \le \frac{\mu}{2q}.$$
Then the Taylor polynomial $T = T_{f,p}(x, \cdot)$ satisfies
$$T(0) + \nabla T(0)\, s + \frac{\mu}{2q}\|s\|^q \le T(s) \quad \text{(3.18)}, \qquad
  T(s) + \nabla T(s)(-s) + \frac{\mu}{2q}\|s\|^q \le T(0) \quad \text{(3.17)}.$$
This is Lemma 3.9 of [welzel2025local].

The source states the inequalities with $\mu_q' = \mu_q / 2$ for all $x, y$ in a ball
$B(x_*, r_q')$ small enough; the condition on $\|s\|$ above is the one that its proof uses. The
derivative of $T$ is `fderiv ℝ (taylorPolynomial f p x)` and the power with exponent $q$ is
`Real.rpow`. -/
theorem taylorPolynomial_uniformConvex_of_norm_le {C : Set E} (hC : Convex ℝ C)
    (hf : ∀ y ∈ C, ContDiffAt ℝ p f y) (hp : 1 ≤ p) (hL : IteratedFDerivLipschitzOn f p L C)
    (hu : UniformConvexFDerivOn C (fun r => μ / q * r ^ q) f) (hq : 1 < q) {x s : E}
    (hx : x ∈ C) (hxs : x + s ∈ C)
    (hs : (L / ((p + 1)! : ℝ) + L / p !) * ‖s‖ ^ ((p : ℝ) + 1 - q) ≤ μ / (2 * q)) :
    taylorPolynomial f p x 0 + fderiv ℝ (taylorPolynomial f p x) 0 s + μ / (2 * q) * ‖s‖ ^ q ≤
        taylorPolynomial f p x s ∧
      taylorPolynomial f p x s + fderiv ℝ (taylorPolynomial f p x) s (-s) +
          μ / (2 * q) * ‖s‖ ^ q ≤ taylorPolynomial f p x 0 := by
  rw [taylorPolynomial_zero_right, fderiv_taylorPolynomial_zero (hf x hx) hp]
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [Real.zero_rpow (by linarith : q ≠ 0)]
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have hL0 : 0 ≤ L := by
    have h := iteratedFDerivLipschitzOn_iff.1 hL (x + s) hxs x hx
    rw [add_sub_cancel_left] at h
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) hsn
  have hq0 : 0 < q := by linarith
  have key : (L / ((p + 1)! : ℝ) + L / p !) * ‖s‖ ^ (p + 1) ≤ μ / (2 * q) * ‖s‖ ^ q := by
    rw [← rpow_sub_mul_rpow hsn.le (Nat.succ_ne_zero p) q, ← mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  have hLp : 0 ≤ L / p ! * ‖s‖ ^ (p + 1) := by positivity
  have hLp1 : 0 ≤ L / ((p + 1)! : ℝ) * ‖s‖ ^ (p + 1) := by positivity
  have hrem := abs_sub_taylorPolynomial_le_of_lipschitz hC hf hL hx hxs
  have hgrad : ‖fderiv ℝ f (x + s) - fderiv ℝ (taylorPolynomial f p x) s‖ ≤
      L / p ! * ‖s‖ ^ p := by
    have h := norm_iteratedFDeriv_sub_taylorPolynomial_le_of_lipschitz hC hf hL hx hxs hp
    rwa [norm_iteratedFDeriv_one_sub, Nat.sub_add_cancel hp] at h
  have hdir : fderiv ℝ (taylorPolynomial f p x) s (-s) ≤
      fderiv ℝ f (x + s) (-s) + L / p ! * ‖s‖ ^ (p + 1) := by
    have h1 := (le_abs_self _).trans
      ((fderiv ℝ (taylorPolynomial f p x) s - fderiv ℝ f (x + s)).le_opNorm (-s))
    rw [sub_apply, norm_neg, norm_sub_rev] at h1
    have h2 := mul_le_mul_of_nonneg_right hgrad hsn.le
    rw [mul_assoc, ← pow_succ] at h2
    linarith
  have hu1 := hu hx hxs
  have hu2 := hu hxs hx
  simp only [add_sub_cancel_left, sub_add_cancel_left, norm_neg] at hu1 hu2
  have hμq : μ / q * ‖s‖ ^ q = μ / (2 * q) * ‖s‖ ^ q + μ / (2 * q) * ‖s‖ ^ q := by
    field_simp; ring
  rw [abs_le] at hrem
  constructor <;> nlinarith

/-- The lower bound (3.21) of [welzel2025local] for the regularized model. Under the hypotheses of
`Optimization.taylorPolynomial_uniformConvex_of_norm_le`, for every $\sigma \ge 0$ the model
$m(s) = T_{f,p}(x, s) + \frac{\sigma}{(p+1)!}\|s\|^{p+1}$ satisfies
$$f(x) + \nabla f(x)\, s + \frac{\mu}{2q}\|s\|^q \le m(s).$$ -/
theorem le_regularizedModel_of_norm_le {C : Set E} (hC : Convex ℝ C)
    (hf : ∀ y ∈ C, ContDiffAt ℝ p f y) (hp : 1 ≤ p) (hL : IteratedFDerivLipschitzOn f p L C)
    (hu : UniformConvexFDerivOn C (fun r => μ / q * r ^ q) f) (hq : 1 < q) {x s : E}
    (hx : x ∈ C) (hxs : x + s ∈ C)
    (hs : (L / ((p + 1)! : ℝ) + L / p !) * ‖s‖ ^ ((p : ℝ) + 1 - q) ≤ μ / (2 * q)) {σ : ℝ}
    (hσ : 0 ≤ σ) :
    f x + fderiv ℝ f x s + μ / (2 * q) * ‖s‖ ^ q ≤
      regularizedModel (ftaylorSeries ℝ f x) p σ s := by
  have h := (taylorPolynomial_uniformConvex_of_norm_le hC hf hp hL hu hq hx hxs hs).1
  rw [taylorPolynomial_zero_right, fderiv_taylorPolynomial_zero (hf x hx) hp] at h
  rw [regularizedModel_def, ← taylorPolynomial_eq_taylorSum]
  have : 0 ≤ σ / ((p + 1)! : ℝ) * ‖s‖ ^ (p + 1) := by positivity
  linarith

/-- The ratio estimate in the proof of Lemma 3.11 of [welzel2025local]. Assume the hypotheses of
`Optimization.taylorPolynomial_uniformConvex_of_norm_le` with $\mu > 0$, let $\sigma \ge 0$, and
let $s$ be a first-order step (`Optimization.IsFirstOrderARpStep`) for the model with weight
$\sigma$ and tolerance $\theta$. If moreover
$$\theta \|s\|^{p+1-q} \le \frac{\mu}{4q} \quad \text{and} \quad
  \frac{L}{(p+1)!}\|s\|^{p+1-q} \le (1 - \eta)\frac{\mu}{4q},$$
then the reduction ratio $\rho = (f(x) - f(x+s)) / (T(0) - T(s))$ satisfies $\rho \ge \eta$.

The decrease $T(0) - T(s)$ is at least $\frac{\mu}{4q}\|s\|^q$ by (3.17) and the gradient
condition of the step. -/
theorem IsFirstOrderARpStep.le_reductionRatio_of_uniformConvex {θ σ : ℝ} {x s : E}
    (hstep : IsFirstOrderARpStep f p θ x σ s) {C : Set E} (hC : Convex ℝ C)
    (hf : ∀ y ∈ C, ContDiffAt ℝ p f y) (hp : 1 ≤ p) (hL : IteratedFDerivLipschitzOn f p L C)
    (hu : UniformConvexFDerivOn C (fun r => μ / q * r ^ q) f) (hμ : 0 < μ) (hq : 1 < q)
    (hx : x ∈ C) (hxs : x + s ∈ C)
    (hs : (L / ((p + 1)! : ℝ) + L / p !) * ‖s‖ ^ ((p : ℝ) + 1 - q) ≤ μ / (2 * q))
    (hσ : 0 ≤ σ) (hθs : θ * ‖s‖ ^ ((p : ℝ) + 1 - q) ≤ μ / (4 * q)) {η : ℝ}
    (hηs : L / ((p + 1)! : ℝ) * ‖s‖ ^ ((p : ℝ) + 1 - q) ≤ (1 - η) * (μ / (4 * q))) :
    η ≤ reductionRatio f x s ((ftaylorSeries ℝ f x).taylorDecrement p s) := by
  have hs0 := ne_zero_of_regularizedModel_lt hstep.decrease
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have hq0 : 0 < q := by linarith
  have h17 := (taylorPolynomial_uniformConvex_of_norm_le hC hf hp hL hu hq hx hxs hs).2
  rw [taylorPolynomial_zero_right] at h17
  have hdir : -(θ * ‖s‖ ^ (p + 1)) ≤ fderiv ℝ (taylorPolynomial f p x) s (-s) := by
    have hm := fderiv_regularizedModel (D := ftaylorSeries ℝ f x) (σ := σ) hp s
    have h1 := congrArg (fun A : E →L[ℝ] ℝ => A (-s)) hm
    simp only [add_apply, smul_apply, innerSL_apply_apply,
      inner_neg_right, real_inner_self_eq_norm_sq, smul_eq_mul] at h1
    rw [← taylorPolynomial_eq_taylorSum] at h1
    set A := fderiv ℝ (regularizedModel (ftaylorSeries ℝ f x) p σ) s
    have h2 : -(‖A‖ * ‖s‖) ≤ A (-s) := by
      have := A.le_opNorm (-s)
      rw [norm_neg, Real.norm_eq_abs] at this
      linarith [neg_abs_le (A (-s))]
    have h4 : ‖A‖ * ‖s‖ ≤ θ * ‖s‖ ^ (p + 1) := by
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hstep.gradient hsn.le
    have h5 : 0 ≤ σ / (p ! : ℝ) * ‖s‖ ^ (p - 1) * ‖s‖ ^ 2 := by positivity
    linarith
  have hL0 : 0 ≤ L := by
    have h := iteratedFDerivLipschitzOn_iff.1 hL (x + s) hxs x hx
    rw [add_sub_cancel_left] at h
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) hsn
  have hsq : 0 < ‖s‖ ^ q := Real.rpow_pos_of_pos hsn q
  have hsplit : ‖s‖ ^ (p + 1) = ‖s‖ ^ ((p : ℝ) + 1 - q) * ‖s‖ ^ q := by
    rw [← rpow_sub_mul_rpow hsn.le (Nat.succ_ne_zero p) q]; push_cast; rfl
  have hθ' : θ * ‖s‖ ^ (p + 1) ≤ μ / (4 * q) * ‖s‖ ^ q := by
    rw [hsplit, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hθs hsq.le
  have hL' : L / ((p + 1)! : ℝ) * ‖s‖ ^ (p + 1) ≤ (1 - η) * (μ / (4 * q) * ‖s‖ ^ q) := by
    rw [hsplit, ← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hηs hsq.le
  have hη : 0 ≤ 1 - η := by
    have : 0 ≤ L / ((p + 1)! : ℝ) * ‖s‖ ^ ((p : ℝ) + 1 - q) := by positivity
    have h4q : 0 < μ / (4 * q) := by positivity
    by_contra h
    nlinarith
  set Δ := (ftaylorSeries ℝ f x).taylorDecrement p s with hΔdef
  rw [ftaylorSeries_taylorDecrement_eq] at hΔdef
  have hΔ : μ / (4 * q) * ‖s‖ ^ q ≤ Δ := by
    have : μ / (2 * q) * ‖s‖ ^ q = 2 * (μ / (4 * q) * ‖s‖ ^ q) := by field_simp; ring
    linarith
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hrem := abs_sub_taylorPolynomial_le_of_lipschitz hC hf hL hx hxs
  have h := abs_reductionRatio_sub_one_le (f := f) (x := x) (s := s) hΔpos (c := 1 - η) (by
    rw [show f (x + s) - (f x - Δ) = f (x + s) - taylorPolynomial f p x s by rw [hΔdef]; ring]
    exact hrem.trans (hL'.trans (mul_le_mul_of_nonneg_left hΔ hη)))
  linarith [neg_abs_le (reductionRatio f x s Δ - 1)]

end InnerProduct

section Radii

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {p : ℕ} {L q μ rq θ η : ℝ} {xs : E}

private theorem exists_radii_aux (hf : ContDiff ℝ p f) (hp : 1 ≤ p)
    (hL : IteratedFDerivLipschitzOn f p L univ)
    (hxs : IsUniformConvexMinOn f (closedBall xs rq) xs q μ) (hrq : 0 < rq) (hqp : q - 1 < p)
    (hθ : 0 ≤ θ) (hη : η < 1) :
    ∃ rx ry : ℝ, 0 < rx ∧ rx ≤ ry / 2 ∧ ry ≤ rq ∧
      ∀ x ∈ closedBall xs rx, ∀ σ : ℝ, 0 ≤ σ →
        (connectedComponentIn {t | regularizedModel (ftaylorSeries ℝ f x) p σ t ≤
            regularizedModel (ftaylorSeries ℝ f x) p σ 0} 0 ⊆ ball 0 (ry / 2) ∧
          ∃ s ∈ connectedComponentIn {t | regularizedModel (ftaylorSeries ℝ f x) p σ t ≤
              regularizedModel (ftaylorSeries ℝ f x) p σ 0} 0,
            IsLocalMin (regularizedModel (ftaylorSeries ℝ f x) p σ) s ∧
            (fderiv ℝ f x ≠ 0 → regularizedModel (ftaylorSeries ℝ f x) p σ s <
              regularizedModel (ftaylorSeries ℝ f x) p σ 0)) ∧
        ∀ s, IsFirstOrderARpStep f p θ x σ s → x + s ∈ closedBall xs ry →
          η ≤ reductionRatio f x s ((ftaylorSeries ℝ f x).taylorDecrement p s) := by
  obtain ⟨L', hL'0, hL'⟩ : ∃ L', 0 ≤ L' ∧ IteratedFDerivLipschitzOn f p L' univ :=
    ⟨max L 0, le_max_right _ _, IteratedFDerivHolderOn.mono_const hL (le_max_left _ _)⟩
  have hq := hxs.one_lt
  have hμ := hxs.pos
  have hq0 : 0 < q := by linarith
  have he : 0 < (p : ℝ) + 1 - q := by linarith
  have hu := hxs.uniformConvexFDerivOn (convex_closedBall xs rq)
  have hLC := hL'.mono (subset_univ (closedBall xs rq))
  have hfC : ∀ y ∈ closedBall xs rq, ContDiffAt ℝ p f y := fun y _ => hf.contDiffAt
  -- the radius `ry`
  have hlim : ∀ K : ℝ,
      Tendsto (fun r : ℝ => K * (2 * r) ^ ((p : ℝ) + 1 - q)) (𝓝[>] 0) (𝓝 0) := by
    intro K
    have hc : Continuous (fun r : ℝ => K * (2 * r) ^ ((p : ℝ) + 1 - q)) :=
      continuous_const.mul ((continuous_const.mul continuous_id).rpow_const
        fun _ => Or.inr he.le)
    have := hc.tendsto 0
    simp only [mul_zero, Real.zero_rpow he.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h4q : 0 < μ / (4 * q) := by positivity
  have h1η : 0 < 1 - η := by linarith
  obtain ⟨ry, hry0, hryq, h1, h2, h3⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ rq ∧
      (L' / ((p + 1)! : ℝ) + L' / p !) * (2 * r) ^ ((p : ℝ) + 1 - q) ≤ μ / (2 * q) ∧
      θ * (2 * r) ^ ((p : ℝ) + 1 - q) ≤ μ / (4 * q) ∧
      L' / ((p + 1)! : ℝ) * (2 * r) ^ ((p : ℝ) + 1 - q) ≤ (1 - η) * (μ / (4 * q)) :=
    (eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds hrq)).and
      (((hlim _).eventually (eventually_le_nhds (by positivity))).and
      (((hlim θ).eventually (eventually_le_nhds h4q)).and
      ((hlim _).eventually (eventually_le_nhds (by positivity))))))).exists
  -- the radius `rx`
  set ε := μ / (2 * q) * (ry / 2) ^ (q - 1) with hεdef
  have hε : 0 < ε := by positivity
  have hcont : Continuous (fderiv ℝ f) :=
    hf.continuous_fderiv (by exact_mod_cast (by omega : p ≠ 0))
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuous_iff.1 hcont xs ε hε
  refine ⟨min (δ / 2) (ry / 2), ry, by positivity, min_le_right _ _, hryq, fun x hx σ hσ => ?_⟩
  have hx' := mem_closedBall_iff_norm.1 hx
  have hxx : ‖x - xs‖ ≤ ry / 2 := hx'.trans (min_le_right _ _)
  have hgx : ‖fderiv ℝ f x‖ < ε := by
    have := hδε x (by rw [dist_eq_norm]; linarith [min_le_left (δ / 2) (ry / 2)])
    rwa [dist_eq_norm, hxs.fderiv_eq_zero, sub_zero] at this
  have hC : ∀ y ∈ closedBall xs ry, y ∈ closedBall xs rq := fun y hy =>
    closedBall_subset_closedBall hryq hy
  have hxry : x ∈ closedBall xs ry := mem_closedBall_iff_norm.2 (by linarith)
  have hs39 : ∀ s, x + s ∈ closedBall xs ry →
      (L' / ((p + 1)! : ℝ) + L' / p !) * ‖s‖ ^ ((p : ℝ) + 1 - q) ≤ μ / (2 * q) ∧
      θ * ‖s‖ ^ ((p : ℝ) + 1 - q) ≤ μ / (4 * q) ∧
      L' / ((p + 1)! : ℝ) * ‖s‖ ^ ((p : ℝ) + 1 - q) ≤ (1 - η) * (μ / (4 * q)) := by
    intro s hs
    have hn : ‖s‖ ≤ 2 * ry := by
      have := norm_sub_le (x + s - xs) (x - xs)
      rw [show x + s - xs - (x - xs) = s by abel] at this
      linarith [mem_closedBall_iff_norm.1 hs]
    have hpow := Real.rpow_le_rpow (norm_nonneg s) hn he.le
    exact ⟨(mul_le_mul_of_nonneg_left hpow (by positivity)).trans h1,
      (mul_le_mul_of_nonneg_left hpow hθ).trans h2,
      (mul_le_mul_of_nonneg_left hpow (by positivity)).trans h3⟩
  have hm0 : regularizedModel (ftaylorSeries ℝ f x) p σ 0 = f x :=
    regularizedModel_ftaylorSeries_zero_right p σ f x
  have hmd : HasFDerivAt (regularizedModel (ftaylorSeries ℝ f x) p σ) (fderiv ℝ f x) 0 := by
    have := hasFDerivAt_regularizedModel (D := ftaylorSeries ℝ f x) (σ := σ) hp 0
    rwa [← fderiv_regularizedModel hp, fderiv_regularizedModel_ftaylorSeries_zero hf.contDiffAt hp]
      at this
  have hlow : ∀ s ∈ closedBall (0 : E) (ry / 2),
      regularizedModel (ftaylorSeries ℝ f x) p σ 0 + fderiv ℝ f x s + μ / (2 * q) * ‖s‖ ^ q ≤
        regularizedModel (ftaylorSeries ℝ f x) p σ s := by
    intro s hs
    have hxs' := add_mem_closedBall_of_norm_le hxx (mem_closedBall_zero_iff.1 hs)
    rw [hm0]
    exact le_regularizedModel_of_norm_le (convex_closedBall _ _) hfC hp hLC hu hq (hC x hxry)
      (hC _ hxs') (hs39 s hxs').1 hσ
  have hsph : ∀ s ∈ sphere (0 : E) (ry / 2),
      regularizedModel (ftaylorSeries ℝ f x) p σ 0 <
        regularizedModel (ftaylorSeries ℝ f x) p σ s := by
    intro s hs
    rw [mem_sphere_zero_iff_norm] at hs
    have h1 := hlow s (mem_closedBall_zero_iff.2 hs.le)
    have h2 : -(‖fderiv ℝ f x‖ * ‖s‖) ≤ fderiv ℝ f x s := by
      have := (fderiv ℝ f x).le_opNorm s
      rw [Real.norm_eq_abs] at this
      linarith [neg_abs_le (fderiv ℝ f x s)]
    have h3 : ‖fderiv ℝ f x‖ * ‖s‖ < μ / (2 * q) * ‖s‖ ^ q := by
      have hr : 0 < ry / 2 := by positivity
      rw [hs]
      calc ‖fderiv ℝ f x‖ * (ry / 2) < ε * (ry / 2) := mul_lt_mul_of_pos_right hgx hr
        _ = μ / (2 * q) * (ry / 2) ^ q := by
          rw [hεdef, Real.rpow_sub_one hr.ne']
          field_simp
    linarith
  refine ⟨exists_isLocalMin_mem_connectedComponentIn (continuous_regularizedModel _ _ _) hmd
    (by positivity) (by positivity) hlow hsph, fun s hstep hs => ?_⟩
  obtain ⟨h1', h2', h3'⟩ := hs39 s hs
  exact hstep.le_reductionRatio_of_uniformConvex (convex_closedBall _ _) hfC hp hLC hu hμ hq
    (hC x hxry) (hC _ hs) h1' hσ h2' h3'

/-- Let $E$ be a finite-dimensional real inner product space
and $f \colon E \to \mathbb{R}$ of class $C^p$ with $p \ge 1$ and $\nabla^p f$ Lipschitz on $E$
with constant $L$. Let $r_q > 0$ and let $f$ be uniformly convex of degree $q$ with constant $\mu$
around the critical point $x_*$ on $\bar B(x_*, r_q)$ (`IsUniformConvexMinOn`), with $q - 1 < p$.
Let $\theta \ge 0$ and $\eta < 1$. Then there are radii $0 < r_x \le r_y / 2$ and $r_y \le r_q$
such that for every $x \in \bar B(x_*, r_x)$ and every $\sigma \ge 0$, with the model
$m(s) = T_{f,p}(x, s) + \frac{\sigma}{(p+1)!}\|s\|^{p+1}$:
* there is a local minimizer $s$ of $m$ with $x + s \in \bar B(x_*, r_y)$, and $m(s) < m(0)$ if
  $\nabla f(x) \neq 0$;
* every first-order step $s$ (`Optimization.IsFirstOrderARpStep`) with tolerance $\theta$ and
  $x + s \in \bar B(x_*, r_y)$ has reduction ratio
  $\rho = (f(x) - f(x+s)) / (T_{f,p}(x, 0) - T_{f,p}(x, s)) \ge \eta$.

This is Lemma 3.11 of [welzel2025local], for every weight $\sigma \ge 0$ as remarked after its
Theorem 3.13. The source's explicit radii are (3.20) and (3.23).

The model is `Optimization.regularizedModel (ftaylorSeries ℝ f x) p σ`, whose weight $\sigma$
is $(p+1)!$ times the source's $\sigma_k$. -/
theorem exists_radii_isLocalMin_regularizedModel (hf : ContDiff ℝ p f) (hp : 1 ≤ p)
    (hL : IteratedFDerivLipschitzOn f p L univ)
    (hxs : IsUniformConvexMinOn f (closedBall xs rq) xs q μ) (hrq : 0 < rq) (hqp : q - 1 < p)
    (hθ : 0 ≤ θ) (hη : η < 1) :
    ∃ rx ry : ℝ, 0 < rx ∧ rx ≤ ry / 2 ∧ ry ≤ rq ∧
      ∀ x ∈ closedBall xs rx, ∀ σ : ℝ, 0 ≤ σ →
        (∃ s, x + s ∈ closedBall xs ry ∧
          IsLocalMin (regularizedModel (ftaylorSeries ℝ f x) p σ) s ∧
          (fderiv ℝ f x ≠ 0 → regularizedModel (ftaylorSeries ℝ f x) p σ s <
            regularizedModel (ftaylorSeries ℝ f x) p σ 0)) ∧
        ∀ s, IsFirstOrderARpStep f p θ x σ s → x + s ∈ closedBall xs ry →
          η ≤ reductionRatio f x s ((ftaylorSeries ℝ f x).taylorDecrement p s) := by
  obtain ⟨rx, ry, hrx, hrxy, hryq, h⟩ := exists_radii_aux hf hp hL hxs hrq hqp hθ hη
  refine ⟨rx, ry, hrx, hrxy, hryq, fun x hx σ hσ => ⟨?_, (h x hx σ hσ).2⟩⟩
  obtain ⟨⟨hsub, s, hs, hmin, hlt⟩, -⟩ := h x hx σ hσ
  exact ⟨s, add_mem_closedBall_of_norm_le ((mem_closedBall_iff_norm.1 hx).trans hrxy)
    (mem_ball_zero_iff.1 (hsub hs)).le, hmin, hlt⟩

/-- Under the hypotheses of
`Optimization.exists_radii_isLocalMin_regularizedModel` there are radii $r_c > 0$ and
$0 < r_y \le r_q$ such that for every $x \in \bar B(x_*, r_c)$ and every $\sigma \ge 0$, with the
model $m$ and the connected component $\mathcal{C}$ of $0$ in the sublevel set
$\{s \mid m(s) \le m(0)\}$:
* $x + s \in \bar B(x_*, r_y)$ for every $s \in \mathcal{C}$ (3.24);
* some $s \in \mathcal{C}$ is a local minimizer of $m$, with $m(s) < m(0)$ if
  $\nabla f(x) \neq 0$;
* every first-order step $s \in \mathcal{C}$ with tolerance $\theta$ has reduction ratio
  $\rho \ge \eta$.

This is Lemma 3.12 of [welzel2025local] together with (3.24), for every weight $\sigma \ge 0$.

The component is `connectedComponentIn {t | m t ≤ m 0} 0` in step coordinates; it corresponds to
the source's component $\mathcal{C}_k$ of $\{y \mid m_k(y) \le m_k(x_k)\}$ containing $x_k$. -/
theorem exists_radius_connectedComponentIn_regularizedModel (hf : ContDiff ℝ p f) (hp : 1 ≤ p)
    (hL : IteratedFDerivLipschitzOn f p L univ)
    (hxs : IsUniformConvexMinOn f (closedBall xs rq) xs q μ) (hrq : 0 < rq) (hqp : q - 1 < p)
    (hθ : 0 ≤ θ) (hη : η < 1) :
    ∃ rc ry : ℝ, 0 < rc ∧ 0 < ry ∧ ry ≤ rq ∧
      ∀ x ∈ closedBall xs rc, ∀ σ : ℝ, 0 ≤ σ →
        (∀ s ∈ connectedComponentIn {t | regularizedModel (ftaylorSeries ℝ f x) p σ t ≤
            regularizedModel (ftaylorSeries ℝ f x) p σ 0} 0, x + s ∈ closedBall xs ry) ∧
        (∃ s ∈ connectedComponentIn {t | regularizedModel (ftaylorSeries ℝ f x) p σ t ≤
            regularizedModel (ftaylorSeries ℝ f x) p σ 0} 0,
          IsLocalMin (regularizedModel (ftaylorSeries ℝ f x) p σ) s ∧
          (fderiv ℝ f x ≠ 0 → regularizedModel (ftaylorSeries ℝ f x) p σ s <
            regularizedModel (ftaylorSeries ℝ f x) p σ 0)) ∧
        ∀ s ∈ connectedComponentIn {t | regularizedModel (ftaylorSeries ℝ f x) p σ t ≤
            regularizedModel (ftaylorSeries ℝ f x) p σ 0} 0,
          IsFirstOrderARpStep f p θ x σ s →
          η ≤ reductionRatio f x s ((ftaylorSeries ℝ f x).taylorDecrement p s) := by
  obtain ⟨rx, ry, hrx, hrxy, hryq, h⟩ := exists_radii_aux hf hp hL hxs hrq hqp hθ hη
  refine ⟨rx, ry, hrx, by linarith, hryq, fun x hx σ hσ => ?_⟩
  obtain ⟨⟨hsub, hex⟩, hsucc⟩ := h x hx σ hσ
  have hmem : ∀ s ∈ connectedComponentIn {t | regularizedModel (ftaylorSeries ℝ f x) p σ t ≤
      regularizedModel (ftaylorSeries ℝ f x) p σ 0} 0, x + s ∈ closedBall xs ry := fun s hs =>
    add_mem_closedBall_of_norm_le ((mem_closedBall_iff_norm.1 hx).trans hrxy)
      (mem_ball_zero_iff.1 (hsub hs)).le
  exact ⟨hmem, hex, fun s hs hstep => hsucc s hstep (hmem s hs)⟩

end Radii

end Optimization
