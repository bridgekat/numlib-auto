/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Subproblem.MinimizerCurve
import Numlib.Optimization.Subproblem.Regularization
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section01

/-!
# Cartis, Hauser, Liu, Welzel and Zhu, §4.1: Discontinuity in the ARp subproblem solutions

§4.1 of [cartis2026efficient] compares the AR$p$ subproblems
$\min_s m^p_{x,\sigma}(s) = t^p_x(s) + \frac{\sigma}{p+1}\|s\|^{p+1}$ for $p = 1, 2, 3$. For
$p = 1$ the only local minimizer is the scaled negative gradient $-\sigma^{-1}\nabla f(x)$, and it
is the global minimizer. For $p = 2$ the global minimizer is a descent direction. For $p = 3$ the
global minimizer need not be a descent direction (Example 2), and when $\nabla^3 f(x) \ne 0$ the
third-order Taylor expansion is not convex and not bounded below.

The proofs specialize `Subproblem.isLocalMin_regularized_affine_iff` and
`Subproblem.isMinOn_regularized_affine` (AR1), `Subproblem.inner_lt_zero_of_isMinOn_regModel`
(AR2), and the polarization lemma `ContDiffAt.iteratedFDeriv_apply_eq_zero_of_forall_mem` together
with the ray polynomial `FormalMultilinearSeries.taylorRayPoly` (AR3).

## Main results

* §4.1, AR1, `CartisHauserLiuWelzelZhu.ar1_subproblem_solution`: the local minimizers of
  $m^1_{x,\sigma}$ are exactly $-\sigma^{-1}\nabla f(x)$, which is the global minimizer.
* §4.1, AR2, `CartisHauserLiuWelzelZhu.ar2_global_minimizer_descent`: a global minimizer $s$ of
  $m^2_{x,\sigma}$ satisfies $\nabla f(x)^\top s < 0$.
* Example 2, `CartisHauserLiuWelzelZhu.example_2`: for $t(s) = s^3 + s^2 - s$ and small $\sigma$,
  the global minimizers of $t(s) + \frac{\sigma}{4}s^4$ are negative although $t'(0) < 0$.
* §4.1, AR3, `CartisHauserLiuWelzelZhu.ar3_taylor_unbounded`: if $\nabla^3 f(x) \ne 0$, then
  $t^3_x$ is a cubic with nonzero leading coefficient along some line, not convex, and not bounded
  below.

## Deviations from the source

* **§4.1, the AR3 Taylor expansion** (reading). "The third derivative of $f$ at $x_k$ is nonzero"
  is read as $\nabla^3 f(x_k) \ne 0$ for $f$ of class $C^3$ at $x_k$; polarization gives a
  direction $d$ with $\nabla^3 f(x_k)[d]^3 \ne 0$. See
  `CartisHauserLiuWelzelZhu.ar3_taylor_unbounded`.

## Not formalized

* §4.1, the characterization of the global AR2 minimizer: Theorem 8.2.8 of [cartis2022evaluation],
  `Subproblem.isMinOn_regModel_iff`, not restated.
* §4.1, the discussion of Figure 6: formalized as footnote 11 in
  `NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section04.Persistence`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace Nat

namespace CartisHauserLiuWelzelZhu

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The AR1 and AR2 subproblems -/

/-- The AR1 model is a regularized affine function:
$m^1_{x,\sigma}(s) = f(x) + \langle \nabla f(x), s \rangle + \frac{\sigma}{2}\|s\|^2$. -/
theorem eq_2_one_eq (f : E → ℝ) (x : E) (σ : ℝ) :
    eq_2 f 1 x σ = Subproblem.regularized (fun s => f x + ⟪gradient f x, s⟫) 1 σ := by
  funext s
  simp only [eq_2, Subproblem.regularized_def]
  rw [show eq_1 f 1 x s = taylorPolynomial f 1 x s from rfl,
    Optimization.taylorPolynomial_one_eq_inner]

/-- If $f$ is $C^2$ at $x$, the AR2 model is $f(x)$ plus the regularized quadratic model:
$m^2_{x,\sigma}(s) = f(x) + q(s) + \frac{\sigma}{3}\|s\|^3$ with
$q(s) = \langle \nabla f(x), s \rangle + \frac12 \langle s, \nabla^2 f(x) s \rangle$. -/
theorem eq_2_two_eq {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (σ : ℝ) (s : E) :
    eq_2 f 2 x σ s = f x +
      Subproblem.regularized
        (Subproblem.quadModel (gradient f x) (Optimization.hessianOperator f x)) 2 σ s := by
  simp only [eq_2, Subproblem.regularized_def]
  rw [show eq_1 f 2 x s = taylorPolynomial f 2 x s from rfl,
    Optimization.taylorPolynomial_two_eq_quadModel hf]
  ring

/-- **Section 4.1** of [cartis2026efficient], the AR1 subproblem. Let $f : E \to \mathbb{R}$,
$x \in E$ and $\sigma > 0$. A point $s$ is a local minimizer of the AR1 model
$$m^1_{x,\sigma}(s) = f(x) + \nabla f(x)^\top s + \frac{\sigma}{2}\|s\|^2$$
if and only if $s = -\sigma^{-1}\nabla f(x)$, and this point is the global minimizer of
$m^1_{x,\sigma}$. So the AR1 step is a scaled negative gradient.

No differentiability of $f$ is assumed: where $f$ is not differentiable, Lean's gradient and
first derivative are both $0$, and the statement still holds. The proof specializes
`Subproblem.isLocalMin_regularized_affine_iff` and `Subproblem.isMinOn_regularized_affine`. -/
theorem ar1_subproblem_solution (f : E → ℝ) (x : E) {σ : ℝ} (hσ : 0 < σ) :
    (∀ s, IsLocalMin (eq_2 f 1 x σ) s ↔ s = -σ⁻¹ • gradient f x) ∧
      IsMinOn (eq_2 f 1 x σ) univ (-σ⁻¹ • gradient f x) := by
  rw [eq_2_one_eq]
  exact ⟨fun _ => Subproblem.isLocalMin_regularized_affine_iff _ _ hσ,
    Subproblem.isMinOn_regularized_affine _ _ hσ⟩

/-- **Section 4.1** of [cartis2026efficient], the AR2 subproblem. Let $f : E \to \mathbb{R}$ be
twice continuously differentiable at $x$ with $\nabla f(x) \ne 0$, let $\sigma > 0$, and let $s$
be a global minimizer of the AR2 model $m^2_{x,\sigma}$. Then $s$ is a descent direction:
$$\nabla f(x)^\top s < 0.$$

The smoothness makes the Hessian $\nabla^2 f(x)$ (`Optimization.hessianOperator f x`)
symmetric. The proof specializes `Subproblem.inner_lt_zero_of_isMinOn_regModel`. -/
theorem ar2_global_minimizer_descent {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : gradient f x ≠ 0) {σ : ℝ} (hσ : 0 < σ) {s : E} (hs : IsMinOn (eq_2 f 2 x σ) univ s) :
    ⟪gradient f x, s⟫ < 0 := by
  refine Subproblem.inner_lt_zero_of_isMinOn_regModel (Optimization.hessianOperator_isSymmetric hf)
    hσ (r := 3) (by norm_num) hg ?_
  have key : Subproblem.regModel (gradient f x) (Optimization.hessianOperator f x) σ 3 =
      Subproblem.regularized
        (Subproblem.quadModel (gradient f x) (Optimization.hessianOperator f x)) 2 σ := by
    rw [Subproblem.regularized_quadModel_eq_regModel]; norm_num
  rw [key, isMinOn_iff]
  intro y _
  have := isMinOn_iff.1 hs y (mem_univ y)
  rw [eq_2_two_eq hf, eq_2_two_eq hf] at this
  linarith

/-! ### Example 2 -/

/-- The AR3 model of $t(s) = s^3 + s^2 - s$ is $s^3 + s^2 - s + \frac{\sigma}{4}s^4$. -/
theorem example_2_regularized_eq {t : ℝ → ℝ} (ht : ∀ s, t s = s ^ 3 + s ^ 2 - s) (σ s : ℝ) :
    Subproblem.regularized t 3 σ s = s ^ 3 + s ^ 2 - s + σ / 4 * s ^ 4 := by
  rw [Subproblem.regularized_def, ht, Real.norm_eq_abs, Even.pow_abs (by decide)]
  norm_num

/-- **Example 2** of [cartis2026efficient] (the global AR3 model minimizer is not a descent
direction). Let $t(s) = s^3 + s^2 - s$ on $\mathbb{R}$, the one-dimensional Taylor expansion of
order $p = 3$. Then:
* $t'(0) = -1$, so every $s > 0$ is a descent direction;
* $\min_{s \ge 0} t(s) = t(1/3) = -5/27$;
* $t(s) \to -\infty$ as $s \to -\infty$;
* there is $\bar\sigma > 0$ such that for every $\sigma \in (0, \bar\sigma)$ the model
  $m_\sigma(s) = t(s) + \frac{\sigma}{4}s^4$ has a global minimizer, and every global minimizer
  of $m_\sigma$ is negative, hence not a descent direction.

The model $m_\sigma$ is `Subproblem.regularized t 3 σ`. The proof takes $\bar\sigma = 1/4$:
then $m_\sigma(-2) = -2 + 4\sigma < -1 < -5/27 \le t(s) \le m_\sigma(s)$ for every $s \ge 0$. -/
theorem example_2 {t : ℝ → ℝ} (ht : ∀ s, t s = s ^ 3 + s ^ 2 - s) :
    HasDerivAt t (-1) 0 ∧ IsMinOn t (Ici 0) (1 / 3) ∧ t (1 / 3) = -5 / 27 ∧
      Tendsto t atBot atBot ∧
      ∃ σbar > 0, ∀ σ ∈ Ioo 0 σbar,
        (∃ s, IsMinOn (Subproblem.regularized t 3 σ) univ s) ∧
          ∀ s, IsMinOn (Subproblem.regularized t 3 σ) univ s → s < 0 := by
  have htf : t = fun s => s ^ 3 + s ^ 2 - s := funext ht
  have hlow : ∀ s, 0 ≤ s → -5 / 27 ≤ t s := fun s hs => by
    rw [ht]; nlinarith [mul_nonneg (sq_nonneg (s - 1 / 3)) (by linarith : (0 : ℝ) ≤ s + 5 / 3)]
  refine ⟨?_, ?_, ?_, ?_, 1 / 4, by norm_num, fun σ hσ => ⟨?_, ?_⟩⟩
  · rw [htf]
    have := ((hasDerivAt_pow 3 (0 : ℝ)).add (hasDerivAt_pow 2 (0 : ℝ))).sub (hasDerivAt_id (0 : ℝ))
    convert this using 1
    · funext s; simp
    · norm_num
  · rw [isMinOn_iff]
    intro s hs
    have := hlow s hs
    rw [ht]; norm_num; linarith
  · rw [ht]; norm_num
  · refine tendsto_atBot_mono' atBot ?_ tendsto_id
    filter_upwards [eventually_le_atBot (-2 : ℝ)] with s hs
    rw [ht, id]
    have h1 : 0 ≤ s * (s + 2) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h1 (by linarith : s - 1 ≤ 0)]
  · obtain ⟨hσ0, -⟩ := hσ
    have hcont : Continuous (Subproblem.regularized t 3 σ) := by
      rw [show Subproblem.regularized t 3 σ = fun s => s ^ 3 + s ^ 2 - s + σ / 4 * s ^ 4 from
        funext (example_2_regularized_eq ht σ)]
      fun_prop
    have hev : ∀ᶠ s in cocompact ℝ,
        Subproblem.regularized t 3 σ 0 ≤ Subproblem.regularized t 3 σ s := by
      rw [cocompact_eq_atBot_atTop, eventually_sup]
      simp only [example_2_regularized_eq ht]
      constructor
      · filter_upwards [eventually_le_atBot (-4 / σ)] with s hs
        have h1 : s * σ ≤ -4 := (le_div_iff₀ hσ0).1 hs
        have hs0 : s ≤ 0 := by nlinarith
        have h2 : 0 ≤ s ^ 3 * (σ * s / 4 + 1) :=
          mul_nonneg_of_nonpos_of_nonpos (by nlinarith [sq_nonneg s]) (by linarith)
        nlinarith [sq_nonneg s]
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        have : 0 ≤ σ / 4 * s ^ 4 := by positivity
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ s) 3]
    obtain ⟨s, hs⟩ := hcont.exists_forall_le' 0 hev
    exact ⟨s, fun y _ => hs y⟩
  · intro s hs
    obtain ⟨hσ0, hσ1⟩ := hσ
    have h := isMinOn_iff.1 hs (-2) (mem_univ _)
    rw [example_2_regularized_eq ht, example_2_regularized_eq ht] at h
    by_contra hneg
    push Not at hneg
    have := hlow s hneg
    rw [ht] at this
    have : 0 ≤ σ / 4 * s ^ 4 := by positivity
    norm_num at h
    linarith

/-! ### The AR3 Taylor expansion -/

/-- A real cubic $c_0 + c_1\alpha + c_2\alpha^2 + a\alpha^3$ with $a \ne 0$ is not bounded
below. -/
theorem not_bddBelow_cubic {c₀ c₁ c₂ a : ℝ} (ha : a ≠ 0) :
    ¬ BddBelow (range fun α : ℝ => c₀ + c₁ * α + c₂ * α ^ 2 + a * α ^ 3) := by
  rintro ⟨B, hB⟩
  have ha' : 0 < |a| := abs_pos.2 ha
  set K := |c₀| + |c₁| + |c₂| + |B| with hK
  set α := K / |a| + 1 with hα
  have hα1 : 1 ≤ α := le_add_of_nonneg_left (by positivity)
  have hαK : |a| * α = K + |a| := by rw [hα]; field_simp
  obtain ⟨s, hs, hs3⟩ : ∃ s, |s| = α ∧ a * s ^ 3 = -(|a| * α ^ 3) := by
    rcases lt_or_gt_of_ne ha with h | h
    · exact ⟨α, abs_of_pos (by linarith), by rw [abs_of_neg h]; ring⟩
    · exact ⟨-α, by rw [abs_neg, abs_of_pos (by linarith)], by rw [abs_of_pos h]; ring⟩
  have hB' := hB ⟨s, rfl⟩
  simp only at hB'
  have e1 : c₁ * s ≤ |c₁| * α := by rw [← hs, ← abs_mul]; exact le_abs_self _
  have hs2 : s ^ 2 = α ^ 2 := by rw [← sq_abs, hs]
  have e2 : c₂ * s ^ 2 ≤ |c₂| * α ^ 2 := by
    rw [hs2]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  have hα2 : α ≤ α ^ 2 := by nlinarith
  have f0 : |c₀| ≤ |c₀| * α ^ 2 := le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
  have f1 : |c₁| * α ≤ |c₁| * α ^ 2 := mul_le_mul_of_nonneg_left hα2 (abs_nonneg _)
  have fB : |B| ≤ |B| * α ^ 2 := le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
  have fa : 0 < |a| * α ^ 2 := by positivity
  have h3 : |a| * α ^ 3 = |c₀| * α ^ 2 + |c₁| * α ^ 2 + |c₂| * α ^ 2 + |B| * α ^ 2 +
      |a| * α ^ 2 := by
    rw [show |a| * α ^ 3 = (|a| * α) * α ^ 2 by ring, hαK, hK]; ring
  linarith [le_abs_self c₀, neg_abs_le B]

/-- A real cubic $c_0 + c_1\alpha + c_2\alpha^2 + a\alpha^3$ with $a \ne 0$ is not convex on
$\mathbb{R}$. -/
theorem not_convexOn_cubic {c₀ c₁ c₂ a : ℝ} (ha : a ≠ 0) :
    ¬ ConvexOn ℝ univ (fun α : ℝ => c₀ + c₁ * α + c₂ * α ^ 2 + a * α ^ 3) := by
  intro hconv
  set h := -(|c₂| + 1) / (3 * a) with hh
  have h3 : 3 * a * h = -(|c₂| + 1) := by rw [hh]; field_simp
  have hne : h ≠ 0 := by
    intro h0; rw [h0] at h3; linarith [abs_nonneg c₂]
  have key := hconv.2 (mem_univ 0) (mem_univ (2 * h)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at key
  rw [show (1 / 2 : ℝ) * 0 + 1 / 2 * (2 * h) = h by ring] at key
  have hpos : 0 < h ^ 2 := by positivity
  have e : 3 * a * h ^ 3 = -(|c₂| + 1) * h ^ 2 := by rw [← h3]; ring
  have e2 : c₂ * h ^ 2 ≤ |c₂| * h ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) hpos.le
  nlinarith

omit [FiniteDimensional ℝ E] in
/-- **Section 4.1** of [cartis2026efficient], the AR3 Taylor expansion. Let $f : E \to \mathbb{R}$
be three times continuously differentiable at $x$ with $\nabla^3 f(x) \ne 0$. Then:
* there is a direction $d$ with $\nabla^3 f(x)[d]^3 \ne 0$, along which the third-order Taylor
  expansion is a cubic with nonzero leading coefficient: for some $c_0, c_1, c_2 \in \mathbb{R}$,
  $$t^3_x(\alpha d) = c_0 + c_1\alpha + c_2\alpha^2 + \frac{\nabla^3 f(x)[d]^3}{6}\alpha^3
    \quad \text{for all } \alpha \in \mathbb{R};$$
* $t^3_x$ is not convex on $E$;
* $t^3_x$ is not bounded below.

**Reading.** The source says "the third derivative of $f$ at $x_k$ is nonzero". This is read as
$\nabla^3 f(x) \ne 0$ (the trilinear map `iteratedFDeriv ℝ 3 f x`) for $f$ of class $C^3$ at
$x$, so that $\nabla^3 f(x)$ is symmetric; polarization
(`ContDiffAt.iteratedFDeriv_apply_eq_zero_of_forall_mem`) then gives the direction $d$.

The cubic is the ray polynomial `FormalMultilinearSeries.taylorRayPoly` of the jet of $f$
at $x$. -/
theorem ar3_taylor_unbounded {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x)
    (h3 : iteratedFDeriv ℝ 3 f x ≠ 0) :
    (∃ d : E, iteratedFDeriv ℝ 3 f x (fun _ => d) ≠ 0 ∧ ∃ c₀ c₁ c₂ : ℝ, ∀ α : ℝ,
      eq_1 f 3 x (α • d) =
        c₀ + c₁ * α + c₂ * α ^ 2 + iteratedFDeriv ℝ 3 f x (fun _ => d) / 6 * α ^ 3) ∧
      ¬ ConvexOn ℝ univ (eq_1 f 3 x) ∧ ¬ BddBelow (range (eq_1 f 3 x)) := by
  obtain ⟨d, hd⟩ : ∃ d : E, iteratedFDeriv ℝ 3 f x (fun _ => d) ≠ 0 := by
    by_contra hall
    push Not at hall
    refine h3 (ContinuousMultilinearMap.ext fun v => ?_)
    exact (hf.iteratedFDeriv_apply_eq_zero_of_forall_mem ⊤ (fun d _ => hall d)
      (fun _ => Submodule.mem_top))
  set D := ftaylorSeries ℝ f x
  set P := D.taylorRayPoly 3 d
  have hcub : ∀ α : ℝ, eq_1 f 3 x (α • d) = P.coeff 0 + P.coeff 1 * α + P.coeff 2 * α ^ 2 +
      iteratedFDeriv ℝ 3 f x (fun _ => d) / 6 * α ^ 3 := by
    intro α
    rw [show eq_1 f 3 x (α • d) = D.taylorSum 3 (α • d) from rfl, ← D.eval_taylorRayPoly,
      Polynomial.eval_eq_sum_range' (n := 4)
        (lt_of_le_of_lt (D.natDegree_taylorRayPoly_le 3 d) (by norm_num))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, P, D.coeff_taylorRayPoly]
    norm_num [Nat.factorial, D, ftaylorSeries]
    exact Or.inl (by ring)
  have ha : iteratedFDeriv ℝ 3 f x (fun _ => d) / 6 ≠ 0 := div_ne_zero hd (by norm_num)
  refine ⟨⟨d, hd, _, _, _, hcub⟩, fun hconv => ?_, fun hbdd => ?_⟩
  · have := hconv.comp_linearMap (LinearMap.toSpanSingleton ℝ E d)
    rw [preimage_univ] at this
    refine not_convexOn_cubic (c₀ := P.coeff 0) (c₁ := P.coeff 1) (c₂ := P.coeff 2) ha ?_
    convert this using 1
    funext α
    simp [hcub]
  · obtain ⟨B, hB⟩ := hbdd
    refine not_bddBelow_cubic (c₀ := P.coeff 0) (c₁ := P.coeff 1) (c₂ := P.coeff 2) ha ⟨B, ?_⟩
    rintro _ ⟨α, rfl⟩
    simp only
    rw [← hcub]
    exact hB ⟨_, rfl⟩

end CartisHauserLiuWelzelZhu
