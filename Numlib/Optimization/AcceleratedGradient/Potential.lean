/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.AcceleratedGradient.Basic
import Numlib.Optimization.LineSearch.Backtracking

/-!
# A potential function for accelerated gradient descent on nonconvex functions

For the AGD iterates $x_k$, $y_k$ of `Numlib.Optimization.AcceleratedGradient.Basic` with inverse
step $L > 0$ and momentum $\theta$ (with $x_{-1} = x_0$), the potential (5.1) of
[marumo2024parameter] is
$$\Phi_k = f(x_k) + \frac{\theta_k^2}{2} \Bigl( \langle \nabla f(x_{k-1}), x_k - x_{k-1} \rangle
  + \frac1{2L} \|\nabla f(x_{k-1})\|^2 + L \|x_k - x_{k-1}\|^2 \Bigr).$$
If $\nabla f$ is $L_f$-Lipschitz with $L_f \le L$, and if at iteration $k$ the two Hessian-free
inequalities (4.7) and (4.8) hold with some constant $M_k \ge 0$,
$$f(y_k) - f(x_k) \le \tfrac12 \langle \nabla f(y_k) + \nabla f(x_k), y_k - x_k \rangle
  + \tfrac{M_k}{12} \|y_k - x_k\|^3, \qquad
  \|\nabla f(y_k) + \theta_k \nabla f(x_{k-1}) - (1 + \theta_k) \nabla f(x_k)\|
  \le \theta_k M_k \|x_k - x_{k-1}\|^2,$$
then $\Phi$ nearly decreases (Lemma 5.3). Summing over an epoch in which the restart condition
(5.2) $M_{k-1}^2 S_{k-1} \le L^2 (1 - \theta_{k-1})^5$ holds gives the sufficient decrease (4.3),
$f(x_k) - f(x_0) \le -\frac{1 - \theta_k}{2} L S_k$, where
$S_k = \sum_{i=1}^k \|x_i - x_{i-1}\|^2$ (Lemma 5.2).

The results hold for every momentum with $0 \le \theta_k \le 1$ and (5.3)
$\theta_{k+1}^2 \le \theta_k \le \theta_{k+1}$, and for any constants $M_k$; nothing here uses a
Lipschitz Hessian. In Algorithm 4.1 of [marumo2024parameter], (4.7) and (4.8) hold by the
construction of $M_k$; see `Numlib.Optimization.AcceleratedGradient.AdaptiveRestart`.

## Main definitions

* `AcceleratedGradient.potential`: the potential $\Phi_k$ of (5.1).
* `AcceleratedGradient.HessianFreeBounds`: the inequalities (4.7) and (4.8) at one index.

## Main results

* `AcceleratedGradient.potential_sub_self_eq`, `AcceleratedGradient.le_potential`: (5.8),
  $\Phi_k - f(x_k)$ is a nonnegative sum of squares.
* `AcceleratedGradient.potential_zero`: (5.9), $\Phi_0 - f(x_0) = \frac{\theta_0^2}{4L}
  \|\nabla f(x_0)\|^2$.
* `AcceleratedGradient.potential_sub_le`: Lemma 5.3, the near decrease of $\Phi$.
* `AcceleratedGradient.sub_le_neg_mul_sqStepSum`: the epoch descent bound (4.3) behind Lemma 5.2.

## Proof outline

Lemma 5.3 combines the descent lemma at $y_k$, which gives
$f(x_{k+1}) - f(y_k) \le -\frac1{2L} \|\nabla f(y_k)\|^2$, with (4.7), and splits the inner
product of (4.7) into four terms; (4.8) bounds one of them directly and, squared, bounds
$-\langle \nabla f(x_k), \nabla f(y_k) \rangle$. For Lemma 5.2, (5.2) gives
$M_{k-1} \|x_i - x_{i-1}\| \le L (1 - \theta_{k-1})^2$ for $i \le k - 1$, so the cubic and quartic
terms of the summed Lemma 5.3 are bounded by $\frac14 \theta_{k-1}(1 - \theta_{k-1}) L S_{k-1}$.
This termwise bound replaces the bounds $\sum_i \|x_i - x_{i-1}\|^3 \le S_{k-1}^{3/2}$ and
$\sum_i \|x_i - x_{i-1}\|^4 \le S_{k-1}^2$ of (5.7) and avoids fractional powers.

## Implementation notes

* Standing hypotheses on $f$: `Differentiable ℝ f` and
  `∀ x y, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖`, with `Lf ≤ L` and `0 < L`. The descent
  lemma is `LineSearch.le_add_inner_add_of_lipschitz_gradient`.
* The index $k - 1$ is truncated subtraction of natural numbers, so $x_{0-1} = x_0$ as in the
  convention $x_{-1} = x_0$ of [marumo2024parameter].
* The constants $M_k$ enter only through `AcceleratedGradient.HessianFreeBounds`.
-/

open Finset

open scoped RealInnerProductSpace

namespace AcceleratedGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The **potential** (5.1) of [marumo2024parameter]: for the AGD iterates $x_k$ of
`AcceleratedGradient.xIter` with parameters $L$ and $\theta$,
$$\Phi_k = f(x_k) + \frac{\theta_k^2}{2} \Bigl( \langle \nabla f(x_{k-1}), x_k - x_{k-1} \rangle
  + \frac1{2L} \|\nabla f(x_{k-1})\|^2 + L \|x_k - x_{k-1}\|^2 \Bigr).$$

The index $k - 1$ is truncated, so $x_{-1} = x_0$ at $k = 0$. -/
noncomputable def potential (f : E → ℝ) (L : ℝ) (θ : ℕ → ℝ) (x₀ : E) (k : ℕ) : ℝ :=
  f (xIter f L θ x₀ k) + θ k ^ 2 / 2 *
    (⟪gradient f (xIter f L θ x₀ (k - 1)), xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)⟫ +
      1 / (2 * L) * ‖gradient f (xIter f L θ x₀ (k - 1))‖ ^ 2 +
      L * ‖xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)‖ ^ 2)

/-- The two Hessian-free inequalities (4.7) and (4.8) of [marumo2024parameter] at index $k$ with
the constant $M \ge 0$:
$$f(y_k) - f(x_k) \le \tfrac12 \langle \nabla f(y_k) + \nabla f(x_k), y_k - x_k \rangle
  + \tfrac{M}{12} \|y_k - x_k\|^3,$$
$$\|\nabla f(y_k) + \theta_k \nabla f(x_{k-1}) - (1 + \theta_k) \nabla f(x_k)\|
  \le \theta_k M \|x_k - x_{k-1}\|^2.$$

Both follow from an $M$-Lipschitz Hessian (Lemmas 3.2 and 5.5 of [marumo2024parameter]), but they
are only assumed here. -/
structure HessianFreeBounds (f : E → ℝ) (L : ℝ) (θ : ℕ → ℝ) (x₀ : E) (M : ℝ) (k : ℕ) : Prop where
  /-- The constant is nonnegative, $M \ge 0$. -/
  nonneg : 0 ≤ M
  /-- The trapezoidal-rule bound (4.7). -/
  trapezoid : f (yIter f L θ x₀ k) - f (xIter f L θ x₀ k) ≤
    1 / 2 * ⟪gradient f (yIter f L θ x₀ k) + gradient f (xIter f L θ x₀ k),
      yIter f L θ x₀ k - xIter f L θ x₀ k⟫ +
    M / 12 * ‖yIter f L θ x₀ k - xIter f L θ x₀ k‖ ^ 3
  /-- The extrapolation bound (4.8). -/
  extrapolation : ‖gradient f (yIter f L θ x₀ k) + θ k • gradient f (xIter f L θ x₀ (k - 1)) -
      (1 + θ k) • gradient f (xIter f L θ x₀ k)‖ ≤
    θ k * M * ‖xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)‖ ^ 2

variable {f : E → ℝ} {L Lf : ℝ} {θ : ℕ → ℝ} {x₀ : E}

/-! ### The identities (5.8) and (5.9) -/

omit [CompleteSpace E] in
/-- For vectors $a, d$ and $L \ne 0$,
$\langle a, d \rangle + \frac1{2L} \|a\|^2 + L \|d\|^2
= \frac1{2L} \|a + L d\|^2 + \frac L2 \|d\|^2$. -/
private theorem inner_add_add_eq_norm_add_smul_sq {L : ℝ} (hL : L ≠ 0) (a d : E) :
    ⟪a, d⟫ + 1 / (2 * L) * ‖a‖ ^ 2 + L * ‖d‖ ^ 2 =
      1 / (2 * L) * ‖a + L • d‖ ^ 2 + L / 2 * ‖d‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- The potential minus the objective is a sum of squares: for $L > 0$ and every $k$,
$$\Phi_k - f(x_k) = \frac{\theta_k^2}{2} \Bigl( \frac1{2L}
  \|\nabla f(x_{k-1}) + L (x_k - x_{k-1})\|^2 + \frac L2 \|x_k - x_{k-1}\|^2 \Bigr).$$
This is the identity (5.8) of [marumo2024parameter]. -/
theorem potential_sub_self_eq (hL : 0 < L) (k : ℕ) :
    potential f L θ x₀ k - f (xIter f L θ x₀ k) = θ k ^ 2 / 2 *
      (1 / (2 * L) * ‖gradient f (xIter f L θ x₀ (k - 1)) +
          L • (xIter f L θ x₀ k - xIter f L θ x₀ (k - 1))‖ ^ 2 +
        L / 2 * ‖xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)‖ ^ 2) := by
  rw [potential, add_sub_cancel_left, inner_add_add_eq_norm_add_smul_sq hL.ne']

/-- The inequality in (5.8) of [marumo2024parameter]: for $L > 0$, $f(x_k) \le \Phi_k$. -/
theorem le_potential (hL : 0 < L) (k : ℕ) : f (xIter f L θ x₀ k) ≤ potential f L θ x₀ k := by
  have h := potential_sub_self_eq (f := f) (θ := θ) (x₀ := x₀) hL k
  have : 0 ≤ θ k ^ 2 / 2 *
      (1 / (2 * L) * ‖gradient f (xIter f L θ x₀ (k - 1)) +
          L • (xIter f L θ x₀ k - xIter f L θ x₀ (k - 1))‖ ^ 2 +
        L / 2 * ‖xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)‖ ^ 2) := by
    have := hL.le
    positivity
  linarith

/-- The initial potential: $\Phi_0 - f(x_0) = \frac{\theta_0^2}{4L} \|\nabla f(x_0)\|^2$, since
$x_{-1} = x_0$. This holds for every $L$ (for $L = 0$ both sides vanish, as $1/0 = 0$ in Lean). This
is (5.9) of [marumo2024parameter]. -/
theorem potential_zero :
    potential f L θ x₀ 0 - f x₀ = θ 0 ^ 2 / (4 * L) * ‖gradient f x₀‖ ^ 2 := by
  simp only [potential, zero_tsub, xIter_zero, sub_self, inner_zero_right, norm_zero]
  ring

/-! ### One iteration: Lemma 5.3 -/

private theorem lipschitz_of_le (hLf : ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖)
    (hLfL : Lf ≤ L) (x y : E) : ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  (hLf x y).trans (mul_le_mul_of_nonneg_right hLfL (norm_nonneg _))

/-- The descent lemma along the AGD step: if $\nabla f$ is $L_f$-Lipschitz, $L_f \le L$ and $L > 0$,
then $f(x_{k+1}) - f(y_k) \le -\frac1{2L} \|\nabla f(y_k)\|^2$. -/
theorem sub_le_neg_sq_norm_gradient_yIter (hf : Differentiable ℝ f)
    (hLf : ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖) (hL : 0 < L) (hLfL : Lf ≤ L)
    (k : ℕ) :
    f (xIter f L θ x₀ (k + 1)) - f (yIter f L θ x₀ k) ≤
      -(1 / (2 * L)) * ‖gradient f (yIter f L θ x₀ k)‖ ^ 2 := by
  have h := LineSearch.le_add_inner_add_of_lipschitz_gradient hf (lipschitz_of_le hLf hLfL)
    (yIter f L θ x₀ k) (-L⁻¹ • gradient f (yIter f L θ x₀ k))
  rw [neg_smul, ← sub_eq_add_neg, ← xIter_succ, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le),
    mul_pow] at h
  have : -(L⁻¹ * ‖gradient f (yIter f L θ x₀ k)‖ ^ 2) +
      L / 2 * (L⁻¹ ^ 2 * ‖gradient f (yIter f L θ x₀ k)‖ ^ 2) =
      -(1 / (2 * L)) * ‖gradient f (yIter f L θ x₀ k)‖ ^ 2 := by
    field_simp
    ring
  linarith

omit [CompleteSpace E] in
/-- The squared form of (4.8) used in the proof of Lemma 5.3 of [marumo2024parameter]: for
vectors $a, b, c$ and $\theta \ge 0$, if $\|c + \theta a - (1 + \theta) b\| \le \theta m$, then
$$-\langle b, c \rangle \le \frac\theta2 \|a\|^2 - \frac{1 + \theta}{2} \|b\|^2
  + \frac{\theta^2}{2} m^2.$$ -/
private theorem neg_inner_le_of_norm_add_smul_sub_le {a b c : E} {θ m : ℝ} (hθ : 0 ≤ θ)
    (h : ‖c + θ • a - (1 + θ) • b‖ ≤ θ * m) :
    -⟪b, c⟫ ≤ θ / 2 * ‖a‖ ^ 2 - (1 + θ) / 2 * ‖b‖ ^ 2 + θ ^ 2 / 2 * m ^ 2 := by
  have h₁ : ‖c - (1 + θ) • b‖ ≤ θ * (‖a‖ + m) := by
    calc ‖c - (1 + θ) • b‖ = ‖(c + θ • a - (1 + θ) • b) - θ • a‖ := by congr 1; abel
      _ ≤ ‖c + θ • a - (1 + θ) • b‖ + ‖θ • a‖ := norm_sub_le _ _
      _ ≤ θ * m + θ * ‖a‖ := by
        rw [norm_smul, Real.norm_of_nonneg hθ]; exact add_le_add h le_rfl
      _ = θ * (‖a‖ + m) := by ring
  have h₂ : ‖c - (1 + θ) • b‖ ^ 2 ≤ (θ * (‖a‖ + m)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by linarith),
    real_inner_comm] at h₂
  have h₃ := mul_nonneg hθ (sq_nonneg (‖a‖ - θ * m))
  have h₄ := sq_nonneg ‖c‖
  have h₅ : 0 < 2 * (1 + θ) := by linarith
  refine le_of_mul_le_mul_left ?_ h₅
  nlinarith

omit [CompleteSpace E] in
/-- The inequality (5.6) of [marumo2024parameter] for abstract vectors $a = \nabla f(x_{k-1})$,
$b = \nabla f(x_k)$, $c = \nabla f(y_k)$, $d = x_k - x_{k-1}$, $e = x_{k+1} - x_k$ and values
$f_x = f(x_k)$, $f_y = f(y_k)$, $f_{x'} = f(x_{k+1})$. -/
private theorem sub_le_of_hessianFree_aux {a b c d e : E} {θ L M fx fy fx' : ℝ} (hL : 0 < L)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hM : 0 ≤ M) (he : e = θ • d - L⁻¹ • c)
    (h₁ : fx' - fy ≤ -(1 / (2 * L)) * ‖c‖ ^ 2)
    (h₂ : fy - fx ≤ 1 / 2 * ⟪c + b, θ • d⟫ + M / 12 * ‖θ • d‖ ^ 3)
    (h₃ : ‖c + θ • a - (1 + θ) • b‖ ≤ θ * M * ‖d‖ ^ 2) :
    fx' - fx ≤ θ ^ 2 / 2 * (⟪a, d⟫ + 1 / (2 * L) * ‖a‖ ^ 2 + L * ‖d‖ ^ 2) -
      θ / 2 * (⟪b, e⟫ + 1 / (2 * L) * ‖b‖ ^ 2) - L / 2 * ‖e‖ ^ 2 +
      (7 * θ ^ 2 / 12 * M * ‖d‖ ^ 3 + θ ^ 3 / (4 * L) * M ^ 2 * ‖d‖ ^ 4 -
        θ ^ 2 / (4 * L) * ‖b‖ ^ 2) := by
  -- (4.7) with `‖y - x‖ = θ ‖d‖ ≤ ‖d‖`
  rw [inner_add_left, real_inner_smul_right, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg hθ₀, mul_pow] at h₂
  have hθ₃ : θ ^ 3 * (M * ‖d‖ ^ 3) ≤ θ ^ 2 * (M * ‖d‖ ^ 3) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ₀ hθ₁ (by norm_num)) (by positivity)
  -- (D)
  set r := c + θ • a - (1 + θ) • b with hr
  have hD : -(θ * M * ‖d‖ ^ 3) ≤ ⟪r, d⟫ := by
    have h₄ := abs_real_inner_le_norm r d
    have h₅ := mul_le_mul_of_nonneg_right h₃ (norm_nonneg d)
    have h₆ := neg_abs_le ⟪r, d⟫
    nlinarith
  have hrd : ⟪r, d⟫ = ⟪c, d⟫ + θ * ⟪a, d⟫ - (1 + θ) * ⟪b, d⟫ := by
    rw [hr, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  -- (A) and (C)
  have hE : L * ‖e‖ ^ 2 = L * θ ^ 2 * ‖d‖ ^ 2 - 2 * θ * ⟪c, d⟫ + ‖c‖ ^ 2 / L := by
    rw [he, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg hθ₀, Real.norm_of_nonneg (inv_nonneg.2 hL.le), real_inner_comm]
    field_simp
  have hP : ⟪b, e⟫ = θ * ⟪b, d⟫ - ⟪b, c⟫ / L := by
    rw [he, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    ring
  -- the squared (4.8)
  have hbc := neg_inner_le_of_norm_add_smul_sub_le hθ₀ (h₃.trans_eq (mul_assoc _ _ _))
  have hbc' := mul_le_mul_of_nonneg_left hbc (div_nonneg hθ₀ (by positivity : 0 ≤ 2 * L))
  have hD' := mul_le_mul_of_nonneg_left (hD.trans_eq hrd) (div_nonneg hθ₀ two_pos.le)
  rw [hP]
  linear_combination h₁ + h₂ + (1 / 12) * hθ₃ + hD' + hbc' + (1 / 2) * hE

omit [CompleteSpace E] in
/-- The last step of the proof of Lemma 5.3 of [marumo2024parameter]: (5.6) rewritten with the
potential, using $\theta_{k+1}^2 \le \theta_k$ and Young's inequality. -/
private theorem potential_step_aux {a b d e : E} {θ θ' L fx fx' X : ℝ} (hL : 0 < L)
    (hθ : θ' ^ 2 ≤ θ)
    (h : fx' - fx ≤ θ ^ 2 / 2 * (⟪a, d⟫ + 1 / (2 * L) * ‖a‖ ^ 2 + L * ‖d‖ ^ 2) -
      θ / 2 * (⟪b, e⟫ + 1 / (2 * L) * ‖b‖ ^ 2) - L / 2 * ‖e‖ ^ 2 + X) :
    fx' + θ' ^ 2 / 2 * (⟪b, e⟫ + 1 / (2 * L) * ‖b‖ ^ 2 + L * ‖e‖ ^ 2) -
        (fx + θ ^ 2 / 2 * (⟪a, d⟫ + 1 / (2 * L) * ‖a‖ ^ 2 + L * ‖d‖ ^ 2)) ≤
      (θ' ^ 2 + θ - 2) / 4 * L * ‖e‖ ^ 2 + X := by
  have hY := inner_add_add_eq_norm_add_smul_sq hL.ne' b e
  have h₀ : 0 ≤ 1 / (2 * L) * ‖b + L • e‖ ^ 2 := by have := hL.le; positivity
  have h₁ := mul_nonneg (sub_nonneg.2 hθ)
    (by linarith : 0 ≤ ⟪b, e⟫ + 1 / (2 * L) * ‖b‖ ^ 2 + L / 2 * ‖e‖ ^ 2)
  linear_combination h + (1 / 2) * h₁

/-- The near decrease of the potential. Let $f$ be differentiable with $L_f$-Lipschitz
gradient, let $0 < L$ and $L_f \le L$, and let $k \ge 0$. Assume $0 \le \theta_k \le 1$,
$\theta_{k+1}^2 \le \theta_k$, and that (4.7) and (4.8) hold at index $k$ with a constant
$M \ge 0$ (`AcceleratedGradient.HessianFreeBounds`). Then
$$\Phi_{k+1} - \Phi_k \le \frac{\theta_{k+1}^2 + \theta_k - 2}{4} L \|x_{k+1} - x_k\|^2
  + \frac{7\theta_k^2}{12} M \|x_k - x_{k-1}\|^3 + \frac{\theta_k^3}{4L} M^2 \|x_k - x_{k-1}\|^4
  - \frac{\theta_k^2}{4L} \|\nabla f(x_k)\|^2.$$
This is Lemma 5.3 of [marumo2024parameter].

Only the half $\theta_{k+1}^2 \le \theta_k$ of (5.3) is used, and no Lipschitz Hessian is
assumed: $M$ is any constant for which (4.7) and (4.8) hold. -/
theorem potential_sub_le (hf : Differentiable ℝ f)
    (hLf : ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖) (hL : 0 < L) (hLfL : Lf ≤ L)
    {k : ℕ} (hθ₀ : 0 ≤ θ k) (hθ₁ : θ k ≤ 1) (hθ : θ (k + 1) ^ 2 ≤ θ k) {M : ℝ}
    (hB : HessianFreeBounds f L θ x₀ M k) :
    potential f L θ x₀ (k + 1) - potential f L θ x₀ k ≤
      (θ (k + 1) ^ 2 + θ k - 2) / 4 * L * ‖xIter f L θ x₀ (k + 1) - xIter f L θ x₀ k‖ ^ 2 +
        7 * θ k ^ 2 / 12 * M * ‖xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)‖ ^ 3 +
        θ k ^ 3 / (4 * L) * M ^ 2 * ‖xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)‖ ^ 4 -
        θ k ^ 2 / (4 * L) * ‖gradient f (xIter f L θ x₀ k)‖ ^ 2 := by
  have he : xIter f L θ x₀ (k + 1) - xIter f L θ x₀ k =
      θ k • (xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)) -
        L⁻¹ • gradient f (yIter f L θ x₀ k) := by
    rw [xIter_succ, ← yIter_sub_xIter]; abel
  have h₂ := hB.trapezoid
  rw [yIter_sub_xIter] at h₂
  have h := sub_le_of_hessianFree_aux hL hθ₀ hθ₁ hB.nonneg he
    (sub_le_neg_sq_norm_gradient_yIter hf hLf hL hLfL k) h₂ hB.extrapolation
  have := potential_step_aux hL hθ h
  simp only [potential, Nat.add_sub_cancel]
  linarith

/-! ### Summation over an epoch: Lemma 5.2 -/

/-- For $0 \le t \le 1$,
$\frac7{12} t^2 (1 - t)^2 + \frac14 t^3 (1 - t)^5 \le \frac14 t (1 - t)$. -/
private theorem mul_sq_one_sub_sq_add_le {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    7 / 12 * t ^ 2 * (1 - t) ^ 2 + 1 / 4 * t ^ 3 * (1 - t) ^ 5 ≤ 1 / 4 * t * (1 - t) := by
  set p := t * (1 - t) with hp
  have hp₀ : 0 ≤ p := mul_nonneg ht₀ (by linarith)
  have hp₁ : p ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hq : (1 - t) ^ 2 ≤ 1 := by nlinarith
  have h₁ : p ^ 3 * (1 - t) ^ 2 ≤ p ^ 3 := mul_le_of_le_one_right (by positivity) hq
  have h₂ : p ^ 3 ≤ p ^ 2 / 4 := by nlinarith [sq_nonneg p]
  have h₃ : p ^ 2 ≤ p / 4 := by nlinarith
  have e₁ : t ^ 2 * (1 - t) ^ 2 = p ^ 2 := by ring
  have e₂ : t ^ 3 * (1 - t) ^ 5 = p ^ 3 * (1 - t) ^ 2 := by ring
  nlinarith

/-- The cubic and quartic terms of Lemma 5.3 under (5.2): if $0 \le \theta \le \theta' \le 1$,
$0 \le M \le M'$, $s \ge 0$ and $M'^2 s^2 \le L^2 (1 - \theta')^5$ with $L > 0$, then
$$\frac{7\theta^2}{12} M s^3 + \frac{\theta^3}{4L} M^2 s^4
  \le \frac14 \theta' (1 - \theta') L s^2.$$ -/
private theorem cubic_add_quartic_le {θ θ' M M' s L : ℝ} (hL : 0 < L) (hθ₀ : 0 ≤ θ) (hθθ' : θ ≤ θ')
    (hθ'₁ : θ' ≤ 1) (hM₀ : 0 ≤ M) (hMM' : M ≤ M') (hs : 0 ≤ s)
    (h : M' ^ 2 * s ^ 2 ≤ L ^ 2 * (1 - θ') ^ 5) :
    7 * θ ^ 2 / 12 * M * s ^ 3 + θ ^ 3 / (4 * L) * M ^ 2 * s ^ 4 ≤
      1 / 4 * θ' * (1 - θ') * L * s ^ 2 := by
  have hθ'₀ : 0 ≤ θ' := hθ₀.trans hθθ'
  have hM'₀ : 0 ≤ M' := hM₀.trans hMM'
  have h₁ : 0 ≤ 1 - θ' := by linarith
  have h₅ : (1 - θ') ^ 5 ≤ (1 - θ') ^ 4 := pow_le_pow_of_le_one h₁ (by linarith) (by norm_num)
  have hMs : M' * s ≤ L * (1 - θ') ^ 2 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity)]
    calc (M' * s) ^ 2 = M' ^ 2 * s ^ 2 := by ring
      _ ≤ L ^ 2 * (1 - θ') ^ 5 := h
      _ ≤ L ^ 2 * (1 - θ') ^ 4 := by gcongr
      _ = (L * (1 - θ') ^ 2) ^ 2 := by ring
  have h₃ : 7 * θ ^ 2 / 12 * M * s ^ 3 ≤ 7 / 12 * θ' ^ 2 * (1 - θ') ^ 2 * L * s ^ 2 :=
    calc 7 * θ ^ 2 / 12 * M * s ^ 3 ≤ 7 * θ' ^ 2 / 12 * (M' * s) * s ^ 2 := by
          have : θ ^ 2 ≤ θ' ^ 2 := by gcongr
          have : M * s ≤ M' * s := by gcongr
          have : θ ^ 2 * (M * s) ≤ θ' ^ 2 * (M' * s) := by gcongr
          nlinarith [sq_nonneg s]
      _ ≤ 7 * θ' ^ 2 / 12 * (L * (1 - θ') ^ 2) * s ^ 2 := by gcongr
      _ = _ := by ring
  have h₄ : θ ^ 3 / (4 * L) * M ^ 2 * s ^ 4 ≤ 1 / 4 * θ' ^ 3 * (1 - θ') ^ 5 * L * s ^ 2 :=
    calc θ ^ 3 / (4 * L) * M ^ 2 * s ^ 4 ≤ θ' ^ 3 / (4 * L) * (M' ^ 2 * s ^ 2) * s ^ 2 := by
          have : θ ^ 3 ≤ θ' ^ 3 := by gcongr
          have : M ^ 2 ≤ M' ^ 2 := by gcongr
          have : θ ^ 3 * M ^ 2 ≤ θ' ^ 3 * M' ^ 2 := by gcongr
          calc θ ^ 3 / (4 * L) * M ^ 2 * s ^ 4 = θ ^ 3 * M ^ 2 / (4 * L) * s ^ 4 := by ring
            _ ≤ θ' ^ 3 * M' ^ 2 / (4 * L) * s ^ 4 := by gcongr
            _ = _ := by ring
      _ ≤ θ' ^ 3 / (4 * L) * (L ^ 2 * (1 - θ') ^ 5) * s ^ 2 := by gcongr
      _ = _ := by field_simp
  have key := mul_le_mul_of_nonneg_right (mul_sq_one_sub_sq_add_le hθ'₀ hθ'₁)
    (by positivity : 0 ≤ L * s ^ 2)
  linarith

/-- One step of (5.10) of [marumo2024parameter], with the coefficients bounded by those at the
end of the epoch. -/
private theorem potential_succ_sub_le_of_epoch (hf : Differentiable ℝ f)
    (hLf : ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖) (hL : 0 < L) (hLfL : Lf ≤ L)
    {k : ℕ} (hθ₀ : ∀ i ≤ k, 0 ≤ θ i) (hθ₁ : ∀ i ≤ k, θ i ≤ 1)
    (hθ : ∀ i < k, θ (i + 1) ^ 2 ≤ θ i ∧ θ i ≤ θ (i + 1)) {M : ℕ → ℝ}
    (hM : ∀ i ≤ k - 1, M i ≤ M (k - 1)) (hB : ∀ i ≤ k - 1, HessianFreeBounds f L θ x₀ (M i) i)
    (h52 : M (k - 1) ^ 2 * sqStepSum f L θ x₀ (k - 1) ≤ L ^ 2 * (1 - θ (k - 1)) ^ 5)
    {i : ℕ} (hi : i < k) :
    potential f L θ x₀ (i + 1) - potential f L θ x₀ i ≤
      (θ k ^ 2 + θ (k - 1) - 2) / 4 * L * ‖xIter f L θ x₀ (i + 1) - xIter f L θ x₀ i‖ ^ 2 +
        1 / 4 * θ (k - 1) * (1 - θ (k - 1)) * L *
          ‖xIter f L θ x₀ i - xIter f L θ x₀ (i - 1)‖ ^ 2 -
        θ i ^ 2 / (4 * L) * ‖gradient f (xIter f L θ x₀ i)‖ ^ 2 := by
  have hmono : ∀ {a b : ℕ}, a ≤ b → b ≤ k → θ a ≤ θ b := fun hab hb =>
    monotoneOn_of_le_succ Set.ordConnected_Iic
      (fun j _ _ hj => (hθ j (Order.succ_le_iff.1 hj)).2) (Set.mem_Iic.2 (hab.trans hb)) hb hab
  have h := potential_sub_le hf hLf hL hLfL (hθ₀ i hi.le) (hθ₁ i hi.le) (hθ i hi).1
    (hB i (by omega))
  -- the quadratic term
  have hc : θ (i + 1) ^ 2 + θ i - 2 ≤ θ k ^ 2 + θ (k - 1) - 2 := by
    have := pow_le_pow_left₀ (hθ₀ _ (by omega))
      (hmono (a := i + 1) (b := k) (by omega) le_rfl) 2
    have := hmono (a := i) (b := k - 1) (by omega) (by omega)
    linarith
  have h₁ := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hc (by norm_num : (0 : ℝ) ≤ 4))
    (by positivity : 0 ≤ L * ‖xIter f L θ x₀ (i + 1) - xIter f L θ x₀ i‖ ^ 2)
  -- the cubic and quartic terms
  have hS : ‖xIter f L θ x₀ i - xIter f L θ x₀ (i - 1)‖ ^ 2 ≤ sqStepSum f L θ x₀ (k - 1) :=
    (sq_norm_xIter_sub_le_sqStepSum f L θ x₀ i).trans (sqStepSum_mono f L θ x₀ (by omega))
  have h₂ := cubic_add_quartic_le hL (hθ₀ i hi.le) (hmono (b := k - 1) (by omega) (by omega))
    (hθ₁ _ (by omega)) (hB i (by omega)).nonneg (hM i (by omega)) (norm_nonneg _)
    ((mul_le_mul_of_nonneg_left hS (sq_nonneg _)).trans h52)
  linarith

/-- The sufficient decrease (4.3) during an epoch. Let $f$ be differentiable with
$L_f$-Lipschitz gradient, $0 < L$, $L_f \le L$, and $k \ge 1$. Assume $0 \le \theta_i \le 1$ for
$i \le k$; $\theta_{i+1}^2 \le \theta_i \le \theta_{i+1}$ for $i < k$ (5.3);
$M : \mathbb{N} \to \mathbb{R}$ with $M_i \le M_{k-1}$ for $i \le k - 1$; (4.7) and (4.8) hold at
every index $i \le k - 1$ with the constant $M_i \ge 0$; and (5.2) holds at $k - 1$:
$M_{k-1}^2 S_{k-1} \le L^2 (1 - \theta_{k-1})^5$. Then
$$f(x_k) - f(x_0) \le -\frac{1 - \theta_k}{2} L S_k.$$
This is the core of Lemma 5.2 of [marumo2024parameter].

The source states Lemma 5.2 for the epochs of Algorithm 4.1 with $L \ge L_f$; there the
hypotheses above hold by construction. The proof sums Lemma 5.3
(`AcceleratedGradient.potential_sub_le`) over $i < k$ and uses (5.8) and (5.9); the cubic and
quartic terms are bounded termwise by (5.2) instead of through (5.7). -/
theorem sub_le_neg_mul_sqStepSum (hf : Differentiable ℝ f)
    (hLf : ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lf * ‖x - y‖) (hL : 0 < L) (hLfL : Lf ≤ L)
    {k : ℕ} (hk : 1 ≤ k) (hθ₀ : ∀ i ≤ k, 0 ≤ θ i) (hθ₁ : ∀ i ≤ k, θ i ≤ 1)
    (hθ : ∀ i < k, θ (i + 1) ^ 2 ≤ θ i ∧ θ i ≤ θ (i + 1)) {M : ℕ → ℝ}
    (hM : ∀ i ≤ k - 1, M i ≤ M (k - 1)) (hB : ∀ i ≤ k - 1, HessianFreeBounds f L θ x₀ (M i) i)
    (h52 : M (k - 1) ^ 2 * sqStepSum f L θ x₀ (k - 1) ≤ L ^ 2 * (1 - θ (k - 1)) ^ 5) :
    f (xIter f L θ x₀ k) - f x₀ ≤ -((1 - θ k) / 2) * L * sqStepSum f L θ x₀ k := by
  set θ' := θ (k - 1)
  -- (5.10): telescoping
  have hsum : potential f L θ x₀ k - potential f L θ x₀ 0 ≤
      (θ k ^ 2 + θ' - 2) / 4 * L * sqStepSum f L θ x₀ k +
        1 / 4 * θ' * (1 - θ') * L * sqStepSum f L θ x₀ (k - 1) -
        θ 0 ^ 2 / (4 * L) * ‖gradient f x₀‖ ^ 2 := by
    rw [← sum_range_sq_norm_xIter_succ_sub f L θ x₀ k, sqStepSum_eq_sum_range f L θ x₀ (k - 1),
      Nat.sub_add_cancel hk, mul_sum, mul_sum]
    have ht := sum_range_sub (fun i => potential f L θ x₀ i) k
    have h₀ : θ 0 ^ 2 / (4 * L) * ‖gradient f x₀‖ ^ 2 ≤
        ∑ i ∈ range k, θ i ^ 2 / (4 * L) * ‖gradient f (xIter f L θ x₀ i)‖ ^ 2 := by
      have := single_le_sum
        (f := fun i => θ i ^ 2 / (4 * L) * ‖gradient f (xIter f L θ x₀ i)‖ ^ 2)
        (fun i _ => by have := hL.le; positivity) (mem_range.2 hk)
      simpa using this
    have := sum_le_sum fun i hi => potential_succ_sub_le_of_epoch hf hLf hL hLfL hθ₀ hθ₁ hθ hM
      hB h52 (mem_range.1 hi)
    simp only [sum_sub_distrib, sum_add_distrib] at this ht
    linarith
  -- (5.8), (5.9)
  have h₈ := le_potential (f := f) (θ := θ) (x₀ := x₀) hL k
  have h₉ := potential_zero (f := f) (L := L) (θ := θ) (x₀ := x₀)
  -- `S_{k-1} ≤ S_k`, and `(1 - θ_k)^2 ≤ (1 - θ_{k-1})^2`
  have hS := sqStepSum_mono f L θ x₀ (Nat.sub_le k 1)
  have hθ'₀ : 0 ≤ θ' := hθ₀ _ (Nat.sub_le k 1)
  have hθ'₁ : θ' ≤ 1 := hθ₁ _ (Nat.sub_le k 1)
  have hθ'k : θ' ≤ θ k := by
    have := (hθ (k - 1) (by omega)).2; rwa [Nat.sub_add_cancel hk] at this
  have h₁ := mul_le_mul_of_nonneg_left hS
    (by positivity : 0 ≤ 1 / 4 * θ' * (1 - θ') * L)
  have h₂ : 0 ≤ ((1 - θ') ^ 2 - (1 - θ k) ^ 2) * (L * sqStepSum f L θ x₀ k) := by
    have : 0 ≤ 1 - θ k := sub_nonneg.2 (hθ₁ k le_rfl)
    have : (1 - θ k) ^ 2 ≤ (1 - θ') ^ 2 := by gcongr
    have := sqStepSum_nonneg f L θ x₀ k
    have := hL.le
    positivity
  linear_combination hsum + h₈ + h₉ + h₁ + (1 / 4) * h₂

end AcceleratedGradient
