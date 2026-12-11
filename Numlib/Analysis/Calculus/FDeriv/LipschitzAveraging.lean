/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Numlib.Analysis.Calculus.Deriv.Taylor
import Numlib.Analysis.InnerProductSpace.WeightedVariance

/-!
# Averaging errors of maps with a Lipschitz derivative

Let $E, F$ be real normed spaces, $C \subseteq E$ convex, and $g : E \to F$ with derivative
$g'(x) : E \to_L F$ at every $x \in C$, where $g'$ is $M$-Lipschitz on $C$:
$\|g'(x) - g'(y)\| \le M \|x - y\|$. This module bounds the error of replacing the value of $g$ at
an average by the average of its values (a **Jensen-type inequality**), and the error of the
**trapezoidal rule** along a segment for a real function whose second derivative is
$M$-Lipschitz. These are the two "Hessian-free" inequalities, Lemmas 3.1 and 3.2, of
[marumo2024parameter]. Applied with $g = \nabla f$, they involve the Lipschitz constant of the
Hessian but not the Hessian itself.

## Main results

* `nonneg_of_forall_norm_sub_le_mul_norm_sub`: a map $g$ with $\|g(x) - g(y)\| \le M \|x - y\|$
  on a nontrivial normed group has $M \ge 0$.
* `Convex.norm_image_sub_image_sub_apply_le`: the first-order remainder bound
  $\|g(y) - g(x) - g'(x)(y - x)\| \le \frac M2 \|y - x\|^2$ for $x, y \in C$.
* `Convex.norm_sum_smul_image_sub_image_sum_smul_le`: for weights $w_i \ge 0$ with
  $\sum_i w_i = 1$ and points $z_i \in C$, with $\bar z = \sum_i w_i z_i$,
  $\|\sum_i w_i g(z_i) - g(\bar z)\| \le \frac M2 \sum_i w_i \|z_i - \bar z\|^2$.
* `Convex.norm_smul_add_smul_image_sub_image_le`: the two-point case
  $\|(1-t) g(x) + t g(y) - g((1-t)x + ty)\| \le \frac M2 t(1-t)\|x - y\|^2$.
* `Convex.norm_image_sum_smul_sub_sum_smul_image_le`: in an inner product space, the pairwise
  bound $\frac M2 \sum_{i<j} w_i w_j \|z_i - z_j\|^2$, Lemma 3.1 of [marumo2024parameter];
  `Convex.norm_image_sum_smul_sub_sum_smul_image_le'` is its form for a `Finset` of indices.
* `Convex.abs_sub_sub_half_add_apply_le`: the trapezoidal bound
  $|f(x) - f(y) - \frac12 (f'(x) + f'(y))(x - y)| \le \frac M{12} \|x - y\|^3$ when $f''$ is
  $M$-Lipschitz on $C$.
* `abs_sub_sub_inner_gradient_add_le`: its gradient form on a real Hilbert space, Lemma 3.2 of
  [marumo2024parameter].

## Proof outline

The Jensen-type inequality sums the first-order remainder bounds
$\|g(z_i) - g(\bar z) - g'(\bar z)(z_i - \bar z)\| \le \frac M2 \|z_i - \bar z\|^2$ with weights
$w_i$; the linear terms cancel. The pairwise form follows from the weighted variance identity of
`Numlib.Analysis.InnerProductSpace.WeightedVariance`. The trapezoidal bound is the
one-dimensional bound `norm_sub_sub_smul_add_le_mul_pow_three_div_twelve_of_lipschitz` for
$t \mapsto f(y + t(x - y))$ on $[0, 1]$. No integrals are used.

## Implementation notes

* The derivatives are explicit functions `g'`, `f'`, `f''` with `HasFDerivAt` hypotheses on $C$,
  so nothing is assumed outside $C$. The Lipschitz constant $M$ carries no sign condition.
* In the gradient form, the derivative of $\nabla f$ is `fderiv ℝ (gradient f)`, the Hessian
  operator `Optimization.hessianOperator f`.
-/

open Finset

open scoped RealInnerProductSpace

/-- A Lipschitz bound forces a nonnegative constant: if $\alpha$ is a nontrivial normed group and
$\|g(x) - g(y)\| \le M \|x - y\|$ for all $x, y \in \alpha$, then $M \ge 0$. -/
theorem nonneg_of_forall_norm_sub_le_mul_norm_sub {α β : Type*} [NormedAddCommGroup α]
    [Nontrivial α] [SeminormedAddCommGroup β] {g : α → β} {M : ℝ}
    (h : ∀ x y, ‖g x - g y‖ ≤ M * ‖x - y‖) : 0 ≤ M := by
  obtain ⟨x, hx⟩ := exists_ne (0 : α)
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h x 0))
    (norm_pos_iff.2 (by simpa using hx))

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {C : Set E} {g : E → F} {g' : E → E →L[ℝ] F} {M : ℝ}

/-- The **first-order remainder** of a map with a Lipschitz derivative on a convex set. Let $E$
and $F$ be real normed spaces, $C \subseteq E$ convex, and $g : E \to F$ with derivative $g'(x)$
at every $x \in C$ such that $\|g'(x) - g'(y)\| \le M \|x - y\|$ for $x, y \in C$. Then for
$x, y \in C$,
$$\|g(y) - g(x) - g'(x)(y - x)\| \le \frac M2 \|y - x\|^2.$$
-/
theorem Convex.norm_image_sub_image_sub_apply_le (hC : Convex ℝ C)
    (hg : ∀ x ∈ C, HasFDerivAt g (g' x) x)
    (hM : ∀ x ∈ C, ∀ y ∈ C, ‖g' x - g' y‖ ≤ M * ‖x - y‖) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    ‖g y - g x - g' x (y - x)‖ ≤ M / 2 * ‖y - x‖ ^ 2 := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ C := fun t ht =>
    hC.add_smul_sub_mem hx hy ht
  have h := norm_sub_firstOrder_le_of_lipschitz_on_segment (f := g) (x := x) (s := y - x) (γ := M)
    (fun t ht => (hg _ (hseg t ht)).differentiableAt) fun t ht => by
      rw [(hg _ (hseg t ht)).fderiv, (hg x hx).fderiv]
      simpa [norm_smul, abs_of_nonneg ht.1] using hM _ (hseg t ht) x hx
  rw [add_sub_cancel, (hg x hx).fderiv] at h
  rw [sub_sub]
  linarith

/-- **Jensen-type inequality for maps with a Lipschitz derivative.** Let $E, F$ be real normed
spaces, $C \subseteq E$ convex, and $g : E \to F$ with derivative $g'(x)$ at every $x \in C$ such
that $\|g'(x) - g'(y)\| \le M \|x - y\|$ for $x, y \in C$. Let $s$ be a finite index set, let
$w_i \ge 0$ for $i \in s$ with $\sum_{i \in s} w_i = 1$, and let $z_i \in C$ for $i \in s$. Put
$\bar z = \sum_{i \in s} w_i z_i$. Then
$$\Bigl\| \sum_{i \in s} w_i g(z_i) - g(\bar z) \Bigr\|
  \le \frac M2 \sum_{i \in s} w_i \|z_i - \bar z\|^2.$$

This is the first step of the proof of Lemma 3.1 of [marumo2024parameter] (Appendix A). -/
theorem Convex.norm_sum_smul_image_sub_image_sum_smul_le (hC : Convex ℝ C)
    (hg : ∀ x ∈ C, HasFDerivAt g (g' x) x)
    (hM : ∀ x ∈ C, ∀ y ∈ C, ‖g' x - g' y‖ ≤ M * ‖x - y‖) {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} {z : ι → E} (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, z i ∈ C) :
    ‖∑ i ∈ s, w i • g (z i) - g (∑ i ∈ s, w i • z i)‖ ≤
      M / 2 * ∑ i ∈ s, w i * ‖z i - ∑ j ∈ s, w j • z j‖ ^ 2 := by
  set m := ∑ i ∈ s, w i • z i with hm_def
  have hm : m ∈ C := hC.sum_mem hw₀ hw₁ hz
  have hlin : ∑ i ∈ s, w i • g' m (z i - m) = 0 := by
    simp_rw [← (g' m).map_smul, ← map_sum, smul_sub, sum_sub_distrib, ← sum_smul, hw₁, one_smul,
      ← hm_def, sub_self, map_zero]
  have heq : ∑ i ∈ s, w i • g (z i) - g m =
      ∑ i ∈ s, w i • (g (z i) - g m - g' m (z i - m)) := by
    simp only [smul_sub, sum_sub_distrib, hlin, ← sum_smul, hw₁, one_smul, sub_zero]
  rw [heq, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hw₀ i hi)]
  have := mul_le_mul_of_nonneg_left
    (hC.norm_image_sub_image_sub_apply_le hg hM hm (hz i hi)) (hw₀ i hi)
  linarith

/-- **Two-point Jensen-type inequality.** Let $E, F$ be real normed spaces, $C \subseteq E$ convex,
and $g : E \to F$ with derivative $g'(x)$ at every $x \in C$ such that
$\|g'(x) - g'(y)\| \le M \|x - y\|$ for $x, y \in C$. Then for $x, y \in C$ and $t \in [0, 1]$,
$$\|(1 - t) g(x) + t g(y) - g((1 - t) x + t y)\| \le \frac M2 \, t (1 - t) \|x - y\|^2.$$

This is Lemma 3.1 of [marumo2024parameter] for two points, in any normed space. -/
theorem Convex.norm_smul_add_smul_image_sub_image_le (hC : Convex ℝ C)
    (hg : ∀ x ∈ C, HasFDerivAt g (g' x) x)
    (hM : ∀ x ∈ C, ∀ y ∈ C, ‖g' x - g' y‖ ≤ M * ‖x - y‖) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ‖(1 - t) • g x + t • g y - g ((1 - t) • x + t • y)‖ ≤ M / 2 * (t * (1 - t)) * ‖x - y‖ ^ 2 := by
  have h := hC.norm_sum_smul_image_sub_image_sum_smul_le hg hM univ (w := ![1 - t, t])
    (z := ![x, y]) (by simp [Fin.forall_fin_two, ht₀, ht₁]) (by simp)
    (by simp [Fin.forall_fin_two, hx, hy])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have e₁ : x - ((1 - t) • x + t • y) = t • (x - y) := by module
  have e₂ : y - ((1 - t) • x + t • y) = (1 - t) • (y - x) := by module
  rw [e₁, e₂, norm_smul, norm_smul, Real.norm_of_nonneg ht₀,
    Real.norm_of_nonneg (sub_nonneg.2 ht₁), norm_sub_rev y x] at h
  refine h.trans_eq ?_
  ring

/-- **Error bound of the trapezoidal rule** along a segment. Let $E$ be a real normed space,
$C \subseteq E$ convex, and $f : E \to \mathbb{R}$ with first derivative $f'(x)$ and second
derivative $f''(x)$ (the derivative of $f'$) at every $x \in C$, such that
$\|f''(x) - f''(y)\| \le M \|x - y\|$ for $x, y \in C$. Then for $x, y \in C$,
$$\Bigl| f(x) - f(y) - \frac12 \bigl(f'(x) + f'(y)\bigr)(x - y) \Bigr|
  \le \frac M{12} \|x - y\|^3.$$

This is Lemma 3.2 of [marumo2024parameter] in a normed space. The proof applies
`norm_sub_sub_smul_add_le_mul_pow_three_div_twelve_of_lipschitz` to $t \mapsto f(y + t(x - y))$ on
$[0, 1]$, whose second derivative is $M \|x - y\|^3$-Lipschitz. -/
theorem Convex.abs_sub_sub_half_add_apply_le (hC : Convex ℝ C) {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} {f'' : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hf : ∀ x ∈ C, HasFDerivAt f (f' x) x) (hf' : ∀ x ∈ C, HasFDerivAt f' (f'' x) x)
    (hM : ∀ x ∈ C, ∀ y ∈ C, ‖f'' x - f'' y‖ ≤ M * ‖x - y‖) {x y : E} (hx : x ∈ C)
    (hy : y ∈ C) :
    |f x - f y - (1 / 2) * (f' x + f' y) (x - y)| ≤ M / 12 * ‖x - y‖ ^ 3 := by
  set d := x - y
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, y + t • d ∈ C := fun t ht => hC.add_smul_sub_mem hy hx ht
  have hseg (t : ℝ) : HasDerivAt (fun t : ℝ => y + t • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add y
  have h := norm_sub_sub_smul_add_le_mul_pow_three_div_twelve_of_lipschitz
    (y := fun t => f (y + t • d)) (y' := fun t => f' (y + t • d) d)
    (y'' := fun t => f'' (y + t • d) d d) (K := M * ‖d‖ ^ 3) zero_le_one
    (fun t ht => ((hf _ (hmem t ht)).comp_hasDerivAt t (hseg t)).hasDerivWithinAt)
    (fun t ht => (((hf' _ (hmem t ht)).comp_hasDerivAt t (hseg t)).clm_apply
      (hasDerivAt_const t d)).hasDerivWithinAt.congr_deriv (by simp))
    fun s hs t ht => by
      calc ‖f'' (y + s • d) d d - f'' (y + t • d) d d‖
          = ‖(f'' (y + s • d) - f'' (y + t • d)) d d‖ := by simp
        _ ≤ ‖f'' (y + s • d) - f'' (y + t • d)‖ * ‖d‖ * ‖d‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ M * ‖(y + s • d) - (y + t • d)‖ * ‖d‖ * ‖d‖ := by
          gcongr; exact hM _ (hmem s hs) _ (hmem t ht)
        _ = M * ‖d‖ ^ 3 * |s - t| := by
          rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]; ring
  simp only [zero_smul, add_zero, one_smul, sub_zero, d, add_sub_cancel, Real.norm_eq_abs] at h
  convert h using 2
  · simp only [add_apply]; ring
  · ring

end Normed

section Inner

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {C : Set E} {g : E → F} {g' : E → E →L[ℝ] F} {M : ℝ}

/-- **Jensen-type inequality, pairwise form over a finite set.** Let $E$ be a real inner product
space and $F$ a real normed space, $C \subseteq E$ convex, and $g : E \to F$ with derivative
$g'(x)$ at every $x \in C$ such that $\|g'(x) - g'(y)\| \le M \|x - y\|$ for $x, y \in C$. Let
$s$ be a finite subset of a linearly ordered index type, $w_i \ge 0$ for $i \in s$ with
$\sum_{i \in s} w_i = 1$, and $z_i \in C$ for $i \in s$. Then
$$\Bigl\| g\Bigl(\sum_{i \in s} w_i z_i\Bigr) - \sum_{i \in s} w_i g(z_i) \Bigr\|
  \le \frac M2 \sum_{i \in s} \sum_{j \in s, \, i < j} w_i w_j \|z_i - z_j\|^2.$$
-/
theorem Convex.norm_image_sum_smul_sub_sum_smul_image_le' (hC : Convex ℝ C)
    (hg : ∀ x ∈ C, HasFDerivAt g (g' x) x)
    (hM : ∀ x ∈ C, ∀ y ∈ C, ‖g' x - g' y‖ ≤ M * ‖x - y‖) {ι : Type*} [LinearOrder ι]
    (s : Finset ι) {w : ι → ℝ} {z : ι → E} (hw₀ : ∀ i ∈ s, 0 ≤ w i)
    (hw₁ : ∑ i ∈ s, w i = 1) (hz : ∀ i ∈ s, z i ∈ C) :
    ‖g (∑ i ∈ s, w i • z i) - ∑ i ∈ s, w i • g (z i)‖ ≤
      M / 2 * ∑ i ∈ s, ∑ j ∈ s with i < j, w i * w j * ‖z i - z j‖ ^ 2 := by
  rw [norm_sub_rev, ← sum_mul_norm_sub_sum_smul_sq_eq_sum_filter_lt s hw₁]
  exact hC.norm_sum_smul_image_sub_image_sum_smul_le hg hM s hw₀ hw₁ hz

/-- **Jensen-type inequality, pairwise form.** Let $E$ be a real inner product space and $F$ a real
normed space, $C \subseteq E$ convex, and $g : E \to F$ with derivative $g'(x)$ at every $x \in C$
such that $\|g'(x) - g'(y)\| \le M \|x - y\|$ for $x, y \in C$. Let $\iota$ be a finite linearly
ordered type, $\lambda_i \ge 0$ with $\sum_i \lambda_i = 1$, and $z_i \in C$. Then
$$\Bigl\| g\Bigl(\sum_i \lambda_i z_i\Bigr) - \sum_i \lambda_i g(z_i) \Bigr\|
  \le \frac M2 \sum_i \sum_{j > i} \lambda_i \lambda_j \|z_i - z_j\|^2.$$

With `Fin n` as the index type, $g = \nabla f$ and $g' = \nabla^2 f$, this is Lemma 3.1 of
[marumo2024parameter]. The inner sum is over `Finset.Ioi i`. -/
theorem Convex.norm_image_sum_smul_sub_sum_smul_image_le (hC : Convex ℝ C)
    (hg : ∀ x ∈ C, HasFDerivAt g (g' x) x)
    (hM : ∀ x ∈ C, ∀ y ∈ C, ‖g' x - g' y‖ ≤ M * ‖x - y‖) {ι : Type*} [Fintype ι]
    [LinearOrder ι] [LocallyFiniteOrderTop ι] {w : ι → ℝ} {z : ι → E} (hw₀ : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i, w i = 1) (hz : ∀ i, z i ∈ C) :
    ‖g (∑ i, w i • z i) - ∑ i, w i • g (z i)‖ ≤
      M / 2 * ∑ i, ∑ j ∈ Ioi i, w i * w j * ‖z i - z j‖ ^ 2 := by
  rw [norm_sub_rev, ← sum_mul_norm_sub_sum_smul_sq_eq_sum_lt hw₁]
  exact hC.norm_sum_smul_image_sub_image_sum_smul_le hg hM univ (fun i _ => hw₀ i) hw₁
    fun i _ => hz i

end Inner

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {M : ℝ}

/-- **Trapezoidal bound, gradient form.** Let $E$ be a real Hilbert space and $f : E \to \mathbb{R}$
differentiable, with differentiable gradient $\nabla f$, such that
$\|D(\nabla f)(x) - D(\nabla f)(y)\| \le M \|x - y\|$ for all $x, y \in E$. Then for all
$x, y \in E$,
$$\Bigl| f(x) - f(y) - \frac12 \langle \nabla f(x) + \nabla f(y), x - y \rangle \Bigr|
  \le \frac M{12} \|x - y\|^3.$$

This is Lemma 3.2 of [marumo2024parameter], with an absolute value. $D(\nabla f)(x)$ is
`fderiv ℝ (gradient f) x`, the Hessian operator. The proof is
`Convex.abs_sub_sub_half_add_apply_le` on $E$, with $f'(x) = \langle \nabla f(x), \cdot \rangle$. -/
theorem abs_sub_sub_inner_gradient_add_le (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ (gradient f))
    (hM : ∀ x y, ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ ≤ M * ‖x - y‖) (x y : E) :
    |f x - f y - (1 / 2) * ⟪gradient f x + gradient f y, x - y⟫| ≤ M / 12 * ‖x - y‖ ^ 3 := by
  have hf₁ : ∀ x ∈ Set.univ, HasFDerivAt f (innerSL ℝ (gradient f x)) x := fun x _ => by
    convert (hf x).hasGradientAt.hasFDerivAt using 1
    ext v
    simp
  have hf₂ : ∀ x ∈ Set.univ, HasFDerivAt (fun x => innerSL ℝ (gradient f x))
      ((innerSL ℝ).comp (fderiv ℝ (gradient f) x)) x := fun x _ =>
    (innerSL ℝ).hasFDerivAt.comp x (hg x).hasFDerivAt
  have hM' : ∀ x ∈ Set.univ, ∀ y ∈ Set.univ, ‖(innerSL ℝ).comp (fderiv ℝ (gradient f) x) -
      (innerSL ℝ).comp (fderiv ℝ (gradient f) y)‖ ≤ M * ‖x - y‖ := fun x _ y _ => by
    rw [← ContinuousLinearMap.comp_sub]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_left
      (norm_nonneg _) (norm_innerSL_le ℝ)).trans (hM x y))
  have h := convex_univ.abs_sub_sub_half_add_apply_le hf₁ hf₂ hM' (Set.mem_univ x)
    (Set.mem_univ y)
  simpa [inner_add_left] using h

end Gradient
