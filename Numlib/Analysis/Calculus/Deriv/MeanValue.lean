/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Numlib.Analysis.Calculus.Deriv.RootMultiplicity
import Numlib.Approximation.Interpolation.DividedDifference

/-!
# Mean value inequalities with explicit constants

This module proves mean value statements that the error analyses of this library need and that
Mathlib does not have. The first is the first-order inequality with the derivative frozen at a third
point: if $f$ has derivative $f'(w)$ on a convex set $s$ that contains $x$ and $y$, and
$\|f'(w) - f'(z)\| \le L \|w - z\|$ on $s$, then
$$\|f(y) - f(x) - f'(z)(y - x)\| \le \frac{L}{2} \big(\|x - z\| + \|y - z\|\big) \|y - x\|.$$
This is Lemma 4.1.15 of [dennis1996numerical], and the first step of each superlinear convergence
proof for a quasi-Newton method. The second is the second-order inequality with the sharp constant,
$\|f(y) - f(x) - f'(x)(y - x)\| \le \frac{C}{2} \|y - x\|^2$. The last two are local statements: a
difference quotient of a $C^1$ function is uniformly close to the derivative near a point, and a
second divided difference of a $C^2$ function is uniformly close to half the second derivative.

## Main results

* `Convex.norm_image_sub_sub_le_of_norm_hasFDerivAt_sub_le_add`: the first-order inequality with the
  derivative frozen at a third point $z$, not necessarily in $s$.
* `Convex.norm_image_sub_sub_le_of_norm_hasFDerivAt_sub_le`: the sharp second-order inequality.
* `exists_ball_abs_slope_sub_deriv_le`: for $h$ of class $C^1$ at $a$, $|(h(y) - h(x))/(y - x) -
  h'(a)| \le \varepsilon$ on a ball around $a$.
* `exists_ball_abs_newton_three_sub_le`: for $f$ of class $C^2$ at $a$,
  $|f[x, y, z] - f''(a)/2| \le \eta$ at pairwise distinct nodes of a ball around $a$.
* `abs_sub_le_of_hasDerivAt`: a function $\mathbb{R} \to \mathbb{R}$ with derivative bounded by $C$
  everywhere satisfies $|g(x) - g(y)| \le C |x - y|$.
* `contDiff_one_of_hasDerivAt`: a function $\mathbb{R} \to \mathbb{R}$ with a continuous derivative
  everywhere is $C^1$.

## Implementation notes

* Mathlib's `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'` bounds the same quantity as the
  sharp second-order inequality with a constant bound of $\|f'(z) - f'(x)\|$, which loses the factor
  $1/2$. The sharp form integrates the variable bound along the segment. This makes the quadratic
  convergence rate of Newton's method come out with the textbook constant.
* The first local statement is the mean value inequality applied to $h - h'(a) \cdot \mathrm{id}$.
  The second is a mean value theorem, not an inequality (`DividedDifference.exists_newton_three_eq`,
  Rolle's theorem twice), because no node can be singled out to lower the order through `dslope`.
  Both give the control of divided differences that a local convergence proof of a derivative-free
  rootfinder needs (`Numlib.NumericalAnalysis.Nonlinear.Secant`). Neither has content about
  rootfinding.
-/

/-! ### The mean value inequality with the derivative taken at a third point -/

section ThirdPoint

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Mean value inequality with the derivative frozen at a third point**, Lemma 4.1.15 of
[dennis1996numerical]. Let $E$ and $F$ be real normed spaces, let $s \subseteq E$ be convex, and
let $f : E \to F$ have the derivative $f'(w)$ at every $w \in s$. Let $x, y \in s$, let
$z \in E$, not necessarily in $s$, and let $\|f'(w) - f'(z)\| \le L \|w - z\|$ for all
$w \in s$. Then
$$\|f(y) - f(x) - f'(z)(y - x)\| \le \frac{L}{2} \big(\|x - z\| + \|y - z\|\big) \|y - x\|.$$

The case $z = x$ is `Convex.norm_image_sub_sub_le_of_norm_hasFDerivAt_sub_le`, and the proof
follows its proof. Along the segment, the derivative of $t \mapsto f(x + t(y - x)) - f(x) - t
f'(z)(y - x)$ is bounded by $L \|y - x\| ((1 - t) \|x - z\| + t \|y - z\|)$. This is the
derivative of the bounding function $t \mapsto L \|y - x\| (\|x - z\| t + (\|y - z\| - \|x -
z\|) t^2 / 2)$. -/
theorem Convex.norm_image_sub_sub_le_of_norm_hasFDerivAt_sub_le_add {f : E → F}
    {f' : E → E →L[ℝ] F} {s : Set E} (hs : Convex ℝ s) (hf : ∀ w ∈ s, HasFDerivAt f (f' w) w)
    {L : ℝ} {x y z : E} (hx : x ∈ s) (hy : y ∈ s) (hL : ∀ w ∈ s, ‖f' w - f' z‖ ≤ L * ‖w - z‖) :
    ‖f y - f x - f' z (y - x)‖ ≤ L / 2 * (‖x - z‖ + ‖y - z‖) * ‖y - x‖ := by
  set a : ℝ := ‖x - z‖ with ha
  set b : ℝ := ‖y - z‖ with hb
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ s := by
    intro t ht
    have h := hs hx hy (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1 (by ring)
    have he : x + t • (y - x) = (1 - t) • x + t • y := by module
    rw [he]
    exact h
  have hcd : ∀ t : ℝ, HasDerivAt (fun v : ℝ => x + v • (y - x)) (y - x) t := fun t => by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => f (x + v • (y - x)) - f x - v • (f' z (y - x)))
        (f' (x + t • (y - x)) (y - x) - f' z (y - x)) t := by
    intro t ht
    have h1 := (hf _ (hmem t ht)).comp_hasDerivAt t (hcd t)
    have h2 : HasDerivAt (fun v : ℝ => v • (f' z (y - x))) (f' z (y - x)) t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (f' z (y - x))
    exact (h1.sub_const (f x)).sub h2
  have hB : ∀ t : ℝ,
      HasDerivAt (fun v : ℝ => L * ‖y - x‖ * (a * v + (b - a) * (v ^ 2 / 2)))
        (L * ‖y - x‖ * (a + (b - a) * t)) t := by
    intro t
    have h1 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have h2 : HasDerivAt (fun v : ℝ => a * v + (b - a) * (v ^ 2 / 2)) (a * 1 + (b - a) * t) t :=
      ((hasDerivAt_id' t).const_mul a).add (h1.const_mul (b - a))
    have h3 : HasDerivAt (fun v : ℝ => L * ‖y - x‖ * (a * v + (b - a) * (v ^ 2 / 2)))
        (L * ‖y - x‖ * (a * 1 + (b - a) * t)) t := h2.const_mul (L * ‖y - x‖)
    rwa [mul_one] at h3
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖f' (x + t • (y - x)) (y - x) - f' z (y - x)‖ ≤ L * ‖y - x‖ * (a + (b - a) * t) := by
    intro t ht
    have h1 : f' (x + t • (y - x)) (y - x) - f' z (y - x)
        = (f' (x + t • (y - x)) - f' z) (y - x) := by simp
    have h3 : ‖f' (x + t • (y - x)) - f' z‖ ≤ L * ‖x + t • (y - x) - z‖ :=
      hL _ (hmem t ⟨ht.1, ht.2.le⟩)
    have h4 : ‖x + t • (y - x) - z‖ ≤ (1 - t) * a + t * b := by
      have he : x + t • (y - x) - z = (1 - t) • (x - z) + t • (y - z) := by module
      rw [he]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1,
        abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)]
    have hL0 : 0 ≤ L * ‖x + t • (y - x) - z‖ := (norm_nonneg _).trans h3
    have h5 : L * ‖x + t • (y - x) - z‖ ≤ L * ((1 - t) * a + t * b) := by
      rcases le_or_gt 0 L with hL' | hL'
      · exact mul_le_mul_of_nonneg_left h4 hL'
      · -- `L < 0` forces `x = y = z`, and then both sides vanish
        have hxz : ‖x - z‖ = 0 := by
          have h := hL x hx
          have := norm_nonneg (f' x - f' z)
          have := norm_nonneg (x - z)
          nlinarith
        have hyz : ‖y - z‖ = 0 := by
          have h := hL y hy
          have := norm_nonneg (f' y - f' z)
          have := norm_nonneg (y - z)
          nlinarith
        have h0 : ‖x + t • (y - x) - z‖ = 0 := by
          have := norm_nonneg (x + t • (y - x) - z)
          nlinarith
        have ha0 : a = 0 := hxz
        have hb0 : b = 0 := hyz
        rw [h0, ha0, hb0]
        simp
    rw [h1]
    calc ‖(f' (x + t • (y - x)) - f' z) (y - x)‖
        ≤ ‖f' (x + t • (y - x)) - f' z‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * ((1 - t) * a + t * b) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (h3.trans h5) (norm_nonneg _)
      _ = L * ‖y - x‖ * (a + (b - a) * t) := by ring
  have hzero : ‖f (x + (0 : ℝ) • (y - x)) - f x - (0 : ℝ) • (f' z (y - x))‖
      ≤ L * ‖y - x‖ * (a * 0 + (b - a) * ((0 : ℝ) ^ 2 / 2)) := by simp
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun v : ℝ => f (x + v • (y - x)) - f x - v • (f' z (y - x)))
    (f' := fun v : ℝ => f' (x + v • (y - x)) (y - x) - f' z (y - x)) (a := 0) (b := 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hzero hB hbound
    (Set.right_mem_Icc.2 zero_le_one)
  have hx1 : x + (1 : ℝ) • (y - x) = y := by module
  rw [hx1, one_smul] at key
  calc ‖f y - f x - f' z (y - x)‖ ≤ L * ‖y - x‖ * (a * 1 + (b - a) * ((1 : ℝ) ^ 2 / 2)) := key
    _ = L / 2 * (a + b) * ‖y - x‖ := by ring

end ThirdPoint

/-! ### The sharp second-order inequality -/

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Second-order mean value inequality with the sharp constant.** Let $\mathbb{K}$ be $\mathbb{R}$
or $\mathbb{C}$, let $E$ and $F$ be normed spaces over $\mathbb{K}$, let $s \subseteq E$ be
convex, and let $f : E \to F$ have the derivative $f'(z)$ at every $z \in s$. Let $x, y \in s$,
and let $\|f'(z) - f'(x)\| \le C \|z - x\|$ for all $z \in s$. Then
$$\|f(y) - f(x) - f'(x)(y - x)\| \le \frac{C}{2} \|y - x\|^2.$$

Mathlib's `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'` bounds the same quantity by
$C' \|y - x\|$ for a constant bound $C'$ of $\|f'(z) - f'(x)\|$, which loses the factor $1/2$.
The sharp form integrates the variable bound along the segment, by
`image_norm_le_of_norm_deriv_right_le_deriv_boundary` with the bounding function
$t \mapsto C \|y - x\|^2 t^2 / 2$. As in the first-order inequality of Mathlib, the scalar field
must be $\mathbb{R}$ or $\mathbb{C}$ (`IsRCLikeNormedField`), because the proof restricts
scalars along the real segment from $x$ to $y$. Convexity is convexity over $\mathbb{R}$. -/
theorem Convex.norm_image_sub_sub_le_of_norm_hasFDerivAt_sub_le {f : E → F} {f' : E → E →L[𝕜] F}
    {s : Set E} (hs : Convex ℝ s) (hf : ∀ z ∈ s, HasFDerivAt f (f' z) z) {C : ℝ} {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) (hC : ∀ z ∈ s, ‖f' z - f' x‖ ≤ C * ‖z - x‖) :
    ‖f y - f x - f' x (y - x)‖ ≤ C / 2 * ‖y - x‖ ^ 2 := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let _ : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ s := by
    intro t ht
    have h := hs hx hy (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1 (by ring)
    have he : x + t • (y - x) = (1 - t) • x + t • y := by module
    rw [he]
    exact h
  have hcd : ∀ t : ℝ, HasDerivAt (fun v : ℝ => x + v • (y - x)) (y - x) t := fun t => by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => f (x + v • (y - x)) - f x - v • (f' x (y - x)))
        (f' (x + t • (y - x)) (y - x) - f' x (y - x)) t := by
    intro t ht
    have h1 := ((hf _ (hmem t ht)).restrictScalars ℝ).comp_hasDerivAt t (hcd t)
    have h2 : HasDerivAt (fun v : ℝ => v • (f' x (y - x))) (f' x (y - x)) t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (f' x (y - x))
    exact (h1.sub_const (f x)).sub h2
  have hB : ∀ t : ℝ,
      HasDerivAt (fun v : ℝ => C * ‖y - x‖ ^ 2 * (v ^ 2 / 2)) (C * ‖y - x‖ ^ 2 * t) t := by
    intro t
    have h : HasDerivAt (fun v : ℝ => v ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    simpa using h.const_mul (C * ‖y - x‖ ^ 2)
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖f' (x + t • (y - x)) (y - x) - f' x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have h1 : f' (x + t • (y - x)) (y - x) - f' x (y - x)
        = (f' (x + t • (y - x)) - f' x) (y - x) := by simp
    have h3 : ‖f' (x + t • (y - x)) - f' x‖ ≤ C * ‖x + t • (y - x) - x‖ :=
      hC _ (hmem t ⟨ht.1, ht.2.le⟩)
    have h4 : ‖x + t • (y - x) - x‖ = t * ‖y - x‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    rw [h4] at h3
    rw [h1]
    calc ‖(f' (x + t • (y - x)) - f' x) (y - x)‖
        ≤ ‖f' (x + t • (y - x)) - f' x‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * (t * ‖y - x‖) * ‖y - x‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = C * ‖y - x‖ ^ 2 * t := by ring
  have hzero : ‖f (x + (0 : ℝ) • (y - x)) - f x - (0 : ℝ) • (f' x (y - x))‖
      ≤ C * ‖y - x‖ ^ 2 * ((0 : ℝ) ^ 2 / 2) := by simp
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun v : ℝ => f (x + v • (y - x)) - f x - v • (f' x (y - x)))
    (f' := fun v : ℝ => f' (x + v • (y - x)) (y - x) - f' x (y - x)) (a := 0) (b := 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hzero hB hbound
    (Set.right_mem_Icc.2 zero_le_one)
  have hx1 : x + (1 : ℝ) • (y - x) = y := by module
  rw [hx1, one_smul] at key
  calc ‖f y - f x - f' x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 * ((1 : ℝ) ^ 2 / 2) := key
    _ = C / 2 * ‖y - x‖ ^ 2 := by ring

/-- **Difference quotients of a $C^1$ function are close to its derivative** near a point. Let
$h : \mathbb{R} \to \mathbb{R}$ be $C^1$ at $a$, and let $\varepsilon > 0$. Then there is
$\delta > 0$ such that for all $x \neq y$ in the ball of radius $\delta$ about $a$
$$\left| \frac{h(y) - h(x)}{y - x} - h'(a) \right| \le \varepsilon.$$

The proof is the mean value inequality for $h - h'(a) \cdot \mathrm{id}$, whose derivative is
small on the ball. -/
theorem exists_ball_abs_slope_sub_deriv_le {h : ℝ → ℝ} {a : ℝ} (hh : ContDiffAt ℝ 1 h a) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ x ∈ Metric.ball a δ, ∀ y ∈ Metric.ball a δ, x ≠ y →
      |(h y - h x) / (y - x) - deriv h a| ≤ ε := by
  have hd := hh.eventually_hasDerivAt
  have hc := hh.continuousAt_deriv.eventually (Metric.closedBall_mem_nhds (deriv h a) hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hd.and hc)
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  have hne : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  have key : ‖(h y - deriv h a * y) - (h x - deriv h a * x)‖ ≤ ε * ‖y - x‖ := by
    refine (convex_ball a δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => h z - deriv h a * z) (f' := fun z => deriv h z - deriv h a)
      (fun z hz => ?_) (fun z hz => ?_) hx hy
    · exact ((hball (Metric.mem_ball.1 hz)).1.sub ((hasDerivAt_id z).const_mul _)).hasDerivWithinAt
        |>.congr_deriv (by ring)
    · have := (hball (Metric.mem_ball.1 hz)).2
      rwa [dist_eq_norm] at this
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
  rw [show (h y - h x) / (y - x) - deriv h a =
      ((h y - deriv h a * y) - (h x - deriv h a * x)) / (y - x) by field_simp; ring, abs_div,
    div_le_iff₀ (abs_pos.2 hne)]
  exact key

/-- **Second divided differences of a $C^2$ function are close to $f''(a)/2$** near a point. Let
$f : \mathbb{R} \to \mathbb{R}$ be $C^2$ at $a$, and let $\eta > 0$. Then there is $\delta > 0$
such that for all pairwise distinct $x, y, z$ in the ball of radius $\delta$ about $a$
$$\left| f[x, y, z] - \frac{f''(a)}{2} \right| \le \eta.$$

The divided difference is `DividedDifference.newton f ![x, y, z]`. This is the three-node
analogue of `exists_ball_abs_slope_sub_deriv_le`. Unlike that result, its proof uses a mean
value theorem (`DividedDifference.exists_newton_three_eq`, Rolle's theorem twice) and not a mean
value inequality, because no node can be singled out to lower the order through `dslope`. -/
theorem exists_ball_abs_newton_three_sub_le {f : ℝ → ℝ} {a : ℝ} (hf : ContDiffAt ℝ 2 f a)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x ∈ Metric.ball a δ, ∀ y ∈ Metric.ball a δ, ∀ z ∈ Metric.ball a δ,
      x ≠ y → x ≠ z → y ≠ z →
      |DividedDifference.newton f ![x, y, z] - iteratedDeriv 2 f a / 2| ≤ η := by
  obtain ⟨r, hr, hd, hc⟩ :=
    ContDiffAt.exists_ball_hasDerivAt_iteratedDeriv (N := 2) (by exact_mod_cast hf)
  have hca : ContinuousAt (iteratedDeriv 2 f) a := hc.continuousAt (Metric.ball_mem_nhds a hr)
  obtain ⟨δ₁, hδ₁, hb⟩ := Metric.eventually_nhds_iff.1
    (hca.eventually (Metric.closedBall_mem_nhds (iteratedDeriv 2 f a) hη))
  refine ⟨min r δ₁, lt_min hr hδ₁, fun x hx y hy z hz hxy hxz hyz => ?_⟩
  have hsub : Metric.ball a (min r δ₁) ⊆ Metric.ball a r :=
    Metric.ball_subset_ball (min_le_left _ _)
  obtain ⟨ξ, hξ, hv⟩ := DividedDifference.exists_newton_three_eq
    (f₁ := iteratedDeriv 1 f) (f₂ := iteratedDeriv 2 f)
    (convex_ball a (min r δ₁)) hx hy hz hxy hxz hyz
    (fun u hu => by
      simpa only [iteratedDeriv_zero, zero_add] using hd 0 (by norm_num) u (hsub hu))
    (fun u hu => hd 1 (by norm_num) u (hsub hu))
  have hξ' : |iteratedDeriv 2 f ξ - iteratedDeriv 2 f a| ≤ η := by
    have h := hb (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right r δ₁) hξ))
    rwa [Real.dist_eq] at h
  rw [hv, show iteratedDeriv 2 f ξ / 2 - iteratedDeriv 2 f a / 2
    = (iteratedDeriv 2 f ξ - iteratedDeriv 2 f a) / 2 by ring, abs_div, abs_two]
  linarith

/-! ### Real functions on the whole line -/

section Line

open Set

/-- **Mean value bound on the line.** Let $g : \mathbb{R} \to \mathbb{R}$ have the derivative
$g'(x)$ at every $x$, with $|g'(x)| \le C$ for all $x$. Then $|g(x) - g(y)| \le C |x - y|$ for
all $x, y \in \mathbb{R}$. -/
theorem abs_sub_le_of_hasDerivAt {g g' : ℝ → ℝ} {C : ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hC : ∀ x, |g' x| ≤ C) (x y : ℝ) : |g x - g y| ≤ C * |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (s := univ)
    (fun x _ => (hg x).hasDerivWithinAt) (fun x _ => hC x) convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using this

/-- A function $g : \mathbb{R} \to \mathbb{R}$ that has the derivative $g'(x)$ at every $x$, with
$g'$ continuous, is $C^1$. -/
theorem contDiff_one_of_hasDerivAt {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hc : Continuous g') : ContDiff ℝ 1 g := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hg x).differentiableAt, ?_⟩
  rwa [show deriv g = g' from funext fun x => (hg x).deriv]

end Line
