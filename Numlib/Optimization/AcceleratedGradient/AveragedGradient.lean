/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LipschitzAveraging
import Numlib.Optimization.AcceleratedGradient.Basic
import Numlib.Optimization.Optimality.Approximate

/-!
# Gradient bounds at the averaged iterate under a Lipschitz Hessian

Let $E$ be a real Hilbert space and $f : E \to \mathbb{R}$ with differentiable gradient $\nabla f$
and $M_f$-Lipschitz Hessian operator, $\|\nabla^2 f(x) - \nabla^2 f(y)\| \le M_f \|x - y\|$ for all
$x, y$, where $\nabla^2 f$ is `Optimization.hessianOperator f`, the derivative of $\nabla f$. For
the iterates $x_k$, $y_k$ of accelerated gradient descent with step $1/L$ and momentum
$\theta_k \in [0, 1]$ (`AcceleratedGradient.xIter`, `AcceleratedGradient.yIter`), the normalizer
$Z_k$, the averaged iterate $\bar y_k$ and the squared step sum
$S_k = \sum_{i=1}^k \|x_i - x_{i-1}\|^2$ of `Numlib.Optimization.AcceleratedGradient.Basic`, this
module proves the two inequalities of Lemma 5.5 of [marumo2024parameter],
$$\|\nabla f(y_k) + \theta_k \nabla f(x_{k-1}) - (1+\theta_k) \nabla f(x_k)\| \le \theta_k M_f
  \|x_k - x_{k-1}\|^2, \tag{5.11}$$
$$\|\nabla f(\bar y_k)\| \le \frac{L}{Z_k} \|x_k - x_{k-1}\| + \frac{(k-1)(k+5)^2}{16 Z_k^2} M_f
  S_{k-1}, \tag{5.12}$$
the second with $S_{k-1}$ in place of the larger $S_k$ of the source. It then proves the averaging
argument of Lemma 5.6 for the momentum $\theta_k = k/(k+1)$: if a bound of the form (5.12) holds
at every $1 \le i < k$ with a constant $c \ge 0$ in place of $M_f$ and $S_i$ in place of
$S_{i-1}$, then
$$\min_{1 \le i < k} \|\nabla f(\bar y_i)\| \le L \sqrt{12 S_{k-1}/k^3} + \frac k2 c S_{k-1}.$$

## Main results

* `AcceleratedGradient.norm_gradient_extrapolate_le`: (5.11) for arbitrary points $x, x'$ and
  $\theta \in [0, 1]$.
* `AcceleratedGradient.norm_gradient_yIter_add_sub_le`: (5.11) for the iterates.
* `AcceleratedGradient.norm_gradient_avgIter_le`: (5.12).
* `AcceleratedGradient.sum_Ico_cubic_div_sixteen_le`: the sum (5.17),
  $\sum_{i=1}^{k-1} (i-1)(i+5)^2/16 \le k^3(k+1)/24$.
* `AcceleratedGradient.le_sum_Ico_sq_avgNormalizer`: the sum (5.18),
  $\sum_{i=1}^{k-1} Z_i^2 \ge k^2(k+1)/12$ for $\theta_k = k/(k+1)$.
* `AcceleratedGradient.exists_norm_gradient_avgIter_le_of_forall`: the averaging step of
  Lemma 5.6.

## Proof outline

(5.11) is the two-point Jensen bound for $\nabla f$ applied to
$x = \frac1{1+\theta} y + \frac\theta{1+\theta} x'$. For (5.12), $\nabla f(\bar y_k)$ splits into
the Jensen error $\nabla f(\sum_i p_{k,i} y_i) - \sum_i p_{k,i} \nabla f(y_i)$, bounded by the
pairwise form of the Jensen bound together with $p_{k,i} \le 1/Z_k$ and the pairwise distance
bound of the iterates, and the telescoping sum
$\sum_i p_{k,i} \nabla f(y_i) = -\frac{L}{Z_k}(x_k - x_{k-1})$. For Lemma 5.6, the $i$-th bound is
multiplied by $Z_i^2$ and summed; the Cauchy–Schwarz inequality, (5.17) and (5.18) bound the
$Z_i^2$-weighted average of $\|\nabla f(\bar y_i)\|$, and the minimum is at most this average.

## Implementation notes

* The Hessian hypothesis enters only through `Convex.norm_smul_add_smul_image_sub_image_le` and
  `Convex.norm_image_sum_smul_sub_sum_smul_image_le'` with $g = \nabla f$,
  $g' = \nabla^2 f$ and $C = E$. The constant $M_f$ is not assumed nonnegative: the hypothesis
  forces $M_f \ge 0$ unless $E = \{0\}$, where all the bounds are trivial.
* A minimum over a finite range is stated existentially: `∃ i, 1 ≤ i ∧ i < k ∧ ‖…‖ ≤ B`.
-/

open Finset

open scoped RealInnerProductSpace

namespace AcceleratedGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {Mf : ℝ}

/-- The pairs $i < j$ in $\{0, \dots, k - 1\}$: $\{j < k \mid i < j\} = (i, k)$. -/
private theorem filter_range_lt (k i : ℕ) : {j ∈ range k | i < j} = Ioo i k := by
  ext j; simp; omega

/-! ### The extrapolation bound (5.11) -/

/-- The extrapolation bound (5.11) of [marumo2024parameter] for arbitrary points. Let $E$ be a
complete real inner product space and $f : E \to \mathbb{R}$ with differentiable gradient and
$\|\nabla^2 f(x) - \nabla^2 f(y)\| \le M_f \|x - y\|$ for all $x, y \in E$. Then for all
$x, x' \in E$ and $0 \le \theta \le 1$, with $y = x + \theta (x - x')$,
$$\|\nabla f(y) + \theta \nabla f(x') - (1 + \theta) \nabla f(x)\| \le \theta M_f \|x - x'\|^2.$$

The proof applies `Convex.norm_smul_add_smul_image_sub_image_le` to
$x = \frac1{1+\theta} y + \frac\theta{1+\theta} x'$ and uses $1 + \theta \le 2$. -/
theorem norm_gradient_extrapolate_le (hg : Differentiable ℝ (gradient f))
    (hM : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (x x' : E) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ‖gradient f (x + θ • (x - x')) + θ • gradient f x' - (1 + θ) • gradient f x‖ ≤
      θ * Mf * ‖x - x'‖ ^ 2 := by
  rcases eq_or_ne x x' with rfl | hxx'
  · simp [add_smul]
  have : Nontrivial E := ⟨⟨x, x', hxx'⟩⟩
  have hM0 : 0 ≤ Mf := nonneg_of_forall_norm_sub_le_mul_norm_sub hM
  have h1 : 0 < 1 + θ := by linarith
  set t := θ / (1 + θ)
  have ht₀ : 0 ≤ t := div_nonneg hθ₀ h1.le
  have ht₁ : t ≤ 1 := (div_le_one h1).2 (by linarith)
  have hJ := Convex.norm_smul_add_smul_image_sub_image_le (g := gradient f)
    (g' := Optimization.hessianOperator f) (C := Set.univ) convex_univ
    (fun z _ => (hg z).hasFDerivAt) (fun z _ w _ => hM z w) (Set.mem_univ (x + θ • (x - x')))
    (Set.mem_univ x') ht₀ ht₁
  have h1t : 1 - t = (1 + θ)⁻¹ := by simp only [t]; field_simp; ring
  have hpt : (1 - t) • (x + θ • (x - x')) + t • x' = x := by
    rw [h1t]; simp only [t, div_eq_inv_mul, mul_smul, ← smul_add]
    rw [inv_smul_eq_iff₀ h1.ne']; module
  rw [hpt] at hJ
  have hd : x + θ • (x - x') - x' = (1 + θ) • (x - x') := by module
  rw [hd, norm_smul, Real.norm_of_nonneg h1.le, mul_pow] at hJ
  have hlhs : gradient f (x + θ • (x - x')) + θ • gradient f x' - (1 + θ) • gradient f x =
      (1 + θ) • ((1 - t) • gradient f (x + θ • (x - x')) + t • gradient f x' -
        gradient f x) := by
    rw [h1t]; simp only [t, div_eq_inv_mul, mul_smul, smul_sub, smul_add, smul_inv_smul₀ h1.ne']
  rw [hlhs, norm_smul, Real.norm_of_nonneg h1.le]
  have hcoef : Mf / 2 * (t * (1 - t)) * ((1 + θ) ^ 2 * ‖x - x'‖ ^ 2) =
      Mf / 2 * θ * ‖x - x'‖ ^ 2 := by
    rw [h1t]; simp only [t]; field_simp
  rw [hcoef] at hJ
  calc (1 + θ) * ‖_‖ ≤ (1 + θ) * (Mf / 2 * θ * ‖x - x'‖ ^ 2) := by gcongr
    _ ≤ 2 * (Mf / 2 * θ * ‖x - x'‖ ^ 2) := by gcongr; linarith
    _ = θ * Mf * ‖x - x'‖ ^ 2 := by ring

/-- The extrapolation bound for the AGD iterates. Let $f$ be as in
`AcceleratedGradient.norm_gradient_extrapolate_le`, $L \in \mathbb{R}$, $x_0 \in E$, let
$\theta : \mathbb{N} \to \mathbb{R}$ and $k \in \mathbb{N}$ with $0 \le \theta_k \le 1$. Then the
AGD iterates satisfy
$$\|\nabla f(y_k) + \theta_k \nabla f(x_{k-1}) - (1+\theta_k)\nabla f(x_k)\|
  \le \theta_k M_f \|x_k - x_{k-1}\|^2.$$
This is (5.11) of Lemma 5.5 of [marumo2024parameter].

For $k = 0$ the index $k - 1$ is the truncated subtraction $0$, and both sides vanish. -/
theorem norm_gradient_yIter_add_sub_le (hg : Differentiable ℝ (gradient f))
    (hM : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (L : ℝ) (θ : ℕ → ℝ) (x₀ : E) {k : ℕ} (hθ₀ : 0 ≤ θ k) (hθ₁ : θ k ≤ 1) :
    ‖gradient f (yIter f L θ x₀ k) + θ k • gradient f (xIter f L θ x₀ (k - 1)) -
        (1 + θ k) • gradient f (xIter f L θ x₀ k)‖ ≤
      θ k * Mf * ‖xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)‖ ^ 2 := by
  rw [yIter_eq]
  exact norm_gradient_extrapolate_le hg hM _ _ hθ₀ hθ₁

/-! ### The gradient at the averaged iterate (5.12) -/

/-- The Jensen error of the gradient at the averaged iterate (first term of (5.14)). -/
private theorem norm_gradient_avgIter_sub_le [Nontrivial E] (hg : Differentiable ℝ (gradient f))
    (hM : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) (L : ℝ) (θ : ℕ → ℝ) (x₀ : E) {k : ℕ} (hk : 1 ≤ k)
    (hθ₀ : ∀ j < k, 0 ≤ θ j) (hθ₁ : ∀ j < k, θ j ≤ 1) :
    ‖gradient f (avgIter f L θ x₀ k) -
        ∑ i ∈ range k, avgWeight θ k i • gradient f (yIter f L θ x₀ i)‖ ≤
      ((k : ℝ) - 1) * ((k : ℝ) + 5) ^ 2 / (16 * avgNormalizer θ k ^ 2) * Mf *
        sqStepSum f L θ x₀ (k - 1) := by
  have hM0 : 0 ≤ Mf := nonneg_of_forall_norm_sub_le_mul_norm_sub hM
  have hZ : 0 < avgNormalizer θ k := one_pos.trans_le (one_le_avgNormalizer θ hk hθ₀)
  have hJ := Convex.norm_image_sum_smul_sub_sum_smul_image_le' (g := gradient f)
    (g' := Optimization.hessianOperator f) (C := Set.univ) convex_univ
    (fun z _ => (hg z).hasFDerivAt) (fun z _ w _ => hM z w) (range k)
    (w := avgWeight θ k) (z := yIter f L θ x₀) (fun i _ => avgWeight_nonneg θ hθ₀ i)
    (sum_avgWeight θ hk hθ₀) (fun i _ => Set.mem_univ _)
  refine hJ.trans ?_
  simp only [filter_range_lt]
  have hp := avgWeight_le_inv_avgNormalizer θ hθ₀ hθ₁
  calc Mf / 2 * ∑ i ∈ range k, ∑ j ∈ Ioo i k,
        avgWeight θ k i * avgWeight θ k j * ‖yIter f L θ x₀ i - yIter f L θ x₀ j‖ ^ 2
      ≤ Mf / 2 * ∑ i ∈ range k, ∑ j ∈ Ioo i k,
        (avgNormalizer θ k)⁻¹ * (avgNormalizer θ k)⁻¹ *
          ‖yIter f L θ x₀ i - yIter f L θ x₀ j‖ ^ 2 := by
        gcongr with i _ j _
        all_goals first | exact avgWeight_nonneg θ hθ₀ _ | exact hp _
    _ = Mf / (2 * avgNormalizer θ k ^ 2) * ∑ i ∈ range k, ∑ j ∈ Ioo i k,
          ‖yIter f L θ x₀ i - yIter f L θ x₀ j‖ ^ 2 := by
        simp only [← mul_sum]; field_simp
    _ ≤ Mf / (2 * avgNormalizer θ k ^ 2) *
          (((k : ℝ) - 1) * ((k : ℝ) + 5) ^ 2 / 8 * sqStepSum f L θ x₀ (k - 1)) := by
        gcongr; exact sum_sum_norm_yIter_sub_sq_le f L θ x₀ hθ₀ hθ₁
    _ = _ := by field_simp; ring

/-- The gradient at the averaged iterate. Let $f$ be as in
`AcceleratedGradient.norm_gradient_extrapolate_le`, $L > 0$, $x_0 \in E$, $k \ge 1$, and let
$0 \le \theta_j \le 1$ for all $j < k$. Then the averaged iterate $\bar y_k$ satisfies
$$\|\nabla f(\bar y_k)\| \le \frac{L}{Z_k} \|x_k - x_{k-1}\|
  + \frac{(k - 1)(k + 5)^2}{16 Z_k^2} M_f S_{k-1}.$$
This is (5.12) of Lemma 5.5 of [marumo2024parameter].

The source states the bound with $S_k$; the stronger form with $S_{k-1} \le S_k$ is what its
proof gives. The proof combines the pairwise Jensen bound
`Convex.norm_image_sum_smul_sub_sum_smul_image_le'`, the identity
`AcceleratedGradient.sum_avgWeight_smul_gradient` (5.13), the bound $p_{k,i} \le 1/Z_k$ and
`AcceleratedGradient.sum_sum_norm_yIter_sub_sq_le`. -/
theorem norm_gradient_avgIter_le (hg : Differentiable ℝ (gradient f))
    (hM : ∀ x y, ‖Optimization.hessianOperator f x - Optimization.hessianOperator f y‖ ≤
      Mf * ‖x - y‖) {L : ℝ} (hL : 0 < L) (θ : ℕ → ℝ) (x₀ : E) {k : ℕ} (hk : 1 ≤ k)
    (hθ₀ : ∀ j < k, 0 ≤ θ j) (hθ₁ : ∀ j < k, θ j ≤ 1) :
    ‖gradient f (avgIter f L θ x₀ k)‖ ≤
      L / avgNormalizer θ k * ‖xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)‖ +
        ((k : ℝ) - 1) * ((k : ℝ) + 5) ^ 2 / (16 * avgNormalizer θ k ^ 2) * Mf *
          sqStepSum f L θ x₀ (k - 1) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 : ∀ v : E, ‖v‖ = 0 := fun v => by rw [Subsingleton.elim v 0, norm_zero]
    simp [h0, sqStepSum]
  have hZ : 0 < avgNormalizer θ k := one_pos.trans_le (one_le_avgNormalizer θ hk hθ₀)
  set s := ∑ i ∈ range k, avgWeight θ k i • gradient f (yIter f L θ x₀ i) with hs
  have h1 := norm_gradient_avgIter_sub_le hg hM L θ x₀ hk hθ₀ hθ₁
  have h2 : ‖s‖ = L / avgNormalizer θ k * ‖xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)‖ := by
    rw [hs, sum_avgWeight_smul_gradient f θ x₀ hL.ne' k, norm_smul, norm_neg,
      Real.norm_of_nonneg (div_pos hL hZ).le]
  calc ‖gradient f (avgIter f L θ x₀ k)‖ = ‖(gradient f (avgIter f L θ x₀ k) - s) + s‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖gradient f (avgIter f L θ x₀ k) - s‖ + ‖s‖ := norm_add_le _ _
    _ ≤ _ := by rw [h2]; linarith

/-! ### The sums (5.17) and (5.18) -/

/-- For every natural $k \ge 1$,
$\sum_{i=1}^{k-1} \frac{(i-1)(i+5)^2}{16} = \frac{(k-2)(k-1)(k^2 + 13k + 50)}{64}$. -/
theorem sum_Ico_cubic_div_sixteen_eq {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Ico 1 k, ((i : ℝ) - 1) * ((i : ℝ) + 5) ^ 2 / 16 =
      ((k : ℝ) - 2) * ((k : ℝ) - 1) * ((k : ℝ) ^ 2 + 13 * k + 50) / 64 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ih]; push_cast; ring

/-- For every natural $k \ge 2$,
$$\sum_{i=1}^{k-1} \frac{(i-1)(i+5)^2}{16} \le \frac{k^3(k+1)}{24}.$$
This is (5.17) of [marumo2024parameter].

The sum is over `Finset.Ico 1 k`, with the summands as real numbers. -/
theorem sum_Ico_cubic_div_sixteen_le {k : ℕ} (hk : 2 ≤ k) :
    ∑ i ∈ Ico 1 k, ((i : ℝ) - 1) * ((i : ℝ) + 5) ^ 2 / 16 ≤ (k : ℝ) ^ 3 * ((k : ℝ) + 1) / 24 := by
  rw [sum_Ico_cubic_div_sixteen_eq (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  push_cast
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  nlinarith [sq_nonneg ((m : ℝ) - 1), mul_nonneg hm (sq_nonneg ((m : ℝ) - 1)),
    mul_nonneg (mul_nonneg hm hm) (sq_nonneg ((m : ℝ) - 1)), pow_nonneg hm 3, pow_nonneg hm 4]

/-- For the momentum $\theta_j = j/(j+1)$ (`AcceleratedGradient.restartMomentum`) and every
natural $k \ge 1$, the normalizers satisfy
$\sum_{i=1}^{k-1} Z_i^2 = \frac{(k-1)(2k^2+5k+6)}{24}$. -/
theorem sum_Ico_sq_avgNormalizer_eq {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Ico 1 k, avgNormalizer restartMomentum i ^ 2 =
      ((k : ℝ) - 1) * (2 * (k : ℝ) ^ 2 + 5 * k + 6) / 24 := by
  rw [sum_congr rfl fun i hi => by
    rw [avgNormalizer_restartMomentum (mem_Ico.1 hi).1]]
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ih]; push_cast; ring

/-- For the momentum $\theta_j = j/(j+1)$ (`AcceleratedGradient.restartMomentum`) and every
natural $k \ge 2$, the normalizers $Z_i = (i+1)/2$ satisfy
$$\sum_{i=1}^{k-1} Z_i^2 \ge \frac{k^2(k+1)}{12}.$$
This is (5.18) of [marumo2024parameter]. -/
theorem le_sum_Ico_sq_avgNormalizer {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 2 * ((k : ℝ) + 1) / 12 ≤ ∑ i ∈ Ico 1 k, avgNormalizer restartMomentum i ^ 2 := by
  rw [sum_Ico_sq_avgNormalizer_eq (by omega)]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-! ### The averaging step of Lemma 5.6 -/

/-- The step $\sqrt{W}\sqrt{S} \le W \sqrt{12 S / k^3}$ of the proof of Lemma 5.6, for
$k^3 \le 12 W$. -/
private theorem sqrt_mul_sqrt_le {W S k : ℝ} (hW : 0 ≤ W) (hS : 0 ≤ S) (hk : 0 < k)
    (hkW : k ^ 3 ≤ 12 * W) : √W * √S ≤ W * √(12 * S / k ^ 3) := by
  rw [← Real.sqrt_mul hW, show W * √(12 * S / k ^ 3) = √(W ^ 2 * (12 * S / k ^ 3)) by
    rw [Real.sqrt_mul (sq_nonneg W), Real.sqrt_sq hW]]
  apply Real.sqrt_le_sqrt
  have h1 : 1 ≤ 12 * W / k ^ 3 := (one_le_div (by positivity)).2 hkW
  calc W * S ≤ W * S * (12 * W / k ^ 3) := le_mul_of_one_le_right (mul_nonneg hW hS) h1
    _ = W ^ 2 * (12 * S / k ^ 3) := by ring

/-- The averaging step of the proof of Lemma 5.6 of [marumo2024parameter]. Let $E$ be a complete
real inner product space, $f : E \to \mathbb{R}$, $L > 0$, $x_0 \in E$, $c \ge 0$ and $k \ge 2$, and
consider the AGD iterates with the momentum $\theta_j = j/(j+1)$
(`AcceleratedGradient.restartMomentum`). Suppose that for every $1 \le i < k$,
$$\|\nabla f(\bar y_i)\| \le \frac{L}{Z_i}\|x_i - x_{i-1}\| + \frac{(i-1)(i+5)^2}{16 Z_i^2}\, c\,
  S_i.$$
Then there is $i$ with $1 \le i < k$ and
$$\|\nabla f(\bar y_i)\| \le L \sqrt{\frac{12 S_{k-1}}{k^3}} + \frac k2\, c\, S_{k-1}.$$

The conclusion is the bound on $\min_{1 \le i < k} \|\nabla f(\bar y_i)\|$ in the proof of
Lemma 5.6, stated existentially. The proof multiplies the $i$-th bound by $Z_i^2$, sums with the
Cauchy–Schwarz inequality, $S_i \le S_{k-1}$, (5.17) and (5.18), and uses that the minimum is at
most the $Z_i^2$-weighted average. -/
theorem exists_norm_gradient_avgIter_le_of_forall (f : E → ℝ) {L : ℝ} (hL : 0 < L) (x₀ : E)
    {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ i, 1 ≤ i → i < k →
      ‖gradient f (avgIter f L restartMomentum x₀ i)‖ ≤
        L / avgNormalizer restartMomentum i *
            ‖xIter f L restartMomentum x₀ i - xIter f L restartMomentum x₀ (i - 1)‖ +
          ((i : ℝ) - 1) * ((i : ℝ) + 5) ^ 2 / (16 * avgNormalizer restartMomentum i ^ 2) * c *
            sqStepSum f L restartMomentum x₀ i) :
    ∃ i, 1 ≤ i ∧ i < k ∧ ‖gradient f (avgIter f L restartMomentum x₀ i)‖ ≤
      L * √(12 * sqStepSum f L restartMomentum x₀ (k - 1) / (k : ℝ) ^ 3) +
        (k : ℝ) / 2 * c * sqStepSum f L restartMomentum x₀ (k - 1) := by
  set Z := avgNormalizer restartMomentum
  set d := fun i => ‖xIter f L restartMomentum x₀ i - xIter f L restartMomentum x₀ (i - 1)‖
  set a := fun i : ℕ => ((i : ℝ) - 1) * ((i : ℝ) + 5) ^ 2 / 16
  set S := sqStepSum f L restartMomentum x₀ (k - 1)
  set W := ∑ i ∈ Ico 1 k, Z i ^ 2
  set B := L * √(12 * S / (k : ℝ) ^ 3) + (k : ℝ) / 2 * c * S
  have hS : 0 ≤ S := sqStepSum_nonneg _ _ _ _ _
  have hk0 : (0 : ℝ) < k := by positivity
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hW : (k : ℝ) ^ 2 * ((k : ℝ) + 1) / 12 ≤ W := le_sum_Ico_sq_avgNormalizer hk
  have hZ : ∀ i ∈ Ico 1 k, 0 < Z i := fun i hi =>
    one_pos.trans_le (one_le_avgNormalizer _ (mem_Ico.1 hi).1 fun j _ => restartMomentum_nonneg j)
  -- the `i`-th bound, multiplied by `Z i ^ 2`
  have hterm : ∀ i ∈ Ico 1 k, Z i ^ 2 * ‖gradient f (avgIter f L restartMomentum x₀ i)‖ ≤
      L * (Z i * d i) + a i * (c * S) := by
    intro i hi
    obtain ⟨hi1, hik⟩ := mem_Ico.1 hi
    have hZi := hZ i hi
    have ha : 0 ≤ a i := by
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      simp only [a]; positivity
    have hSi : sqStepSum f L restartMomentum x₀ i ≤ S := sqStepSum_mono _ _ _ _ (by omega)
    calc Z i ^ 2 * ‖gradient f (avgIter f L restartMomentum x₀ i)‖
        ≤ Z i ^ 2 * (L / Z i * d i + a i / Z i ^ 2 * c *
            sqStepSum f L restartMomentum x₀ i) := by
          gcongr; convert h i hi1 hik using 3; simp only [a]; ring
      _ = L * (Z i * d i) + a i * (c * sqStepSum f L restartMomentum x₀ i) := by
          field_simp
      _ ≤ L * (Z i * d i) + a i * (c * S) := by gcongr
  have hsum : ∑ i ∈ Ico 1 k, Z i ^ 2 * ‖gradient f (avgIter f L restartMomentum x₀ i)‖ ≤
      ∑ i ∈ Ico 1 k, Z i ^ 2 * B := by
    have hd : ∑ i ∈ Ico 1 k, d i ^ 2 = S := sum_Ico_sq_norm_xIter_sub f L _ x₀ k
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Ico 1 k) Z d
    rw [hd] at hCS
    have hA := sum_Ico_cubic_div_sixteen_le hk
    rw [← sum_mul]
    calc _ ≤ ∑ i ∈ Ico 1 k, (L * (Z i * d i) + a i * (c * S)) := sum_le_sum hterm
      _ = L * ∑ i ∈ Ico 1 k, Z i * d i + (∑ i ∈ Ico 1 k, a i) * (c * S) := by
          rw [sum_add_distrib, mul_sum, sum_mul]
      _ ≤ L * (W * √(12 * S / (k : ℝ) ^ 3)) +
            (k : ℝ) ^ 3 * ((k : ℝ) + 1) / 24 * (c * S) := by
          gcongr
          refine hCS.trans (sqrt_mul_sqrt_le (sum_nonneg fun _ _ => sq_nonneg _) hS hk0 ?_)
          nlinarith
      _ ≤ L * (W * √(12 * S / (k : ℝ) ^ 3)) + (k : ℝ) / 2 * W * (c * S) := by
          gcongr
          calc (k : ℝ) ^ 3 * ((k : ℝ) + 1) / 24 = k / 2 * (k ^ 2 * (k + 1) / 12) := by ring
            _ ≤ k / 2 * W := by gcongr
      _ = W * B := by ring
  obtain ⟨i, hi, hle⟩ := exists_le_of_sum_le ⟨1, by simp; omega⟩ hsum
  exact ⟨i, (mem_Ico.1 hi).1, (mem_Ico.1 hi).2, le_of_mul_le_mul_left hle (pow_pos (hZ i hi) 2)⟩

end AcceleratedGradient
