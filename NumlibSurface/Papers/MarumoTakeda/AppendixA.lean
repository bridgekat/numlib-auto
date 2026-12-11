/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.WeightedVariance
import NumlibSurface.Papers.MarumoTakeda.Section03

/-!
# Marumo and Takeda, Appendix A: Proofs for Section 3

This module formalizes the intermediate statements of the proofs of Lemmas 3.1 and 3.2 in
Appendix A of [marumo2024parameter]. For points $z_1, \dots, z_n \in \mathbb{R}^d$ and weights
$\lambda_i \ge 0$ with $\sum_i \lambda_i = 1$, write $\bar z = \sum_i \lambda_i z_i$. The proof of
Lemma 3.1 bounds $\|\sum_i \lambda_i \nabla f(z_i) - \nabla f(\bar z)\|$ by
$\frac{M_f}{2}\sum_i \lambda_i \|z_i - \bar z\|^2$ with Taylor's theorem, and then rewrites the
weighted variance $\sum_i \lambda_i \|z_i - \bar z\|^2$ as a sum over pairs. The proof of
Lemma 3.2 integrates the case $n = 2$ of Lemma 3.1 along the segment from $y$ to $x$. The
statements are corollaries of `Numlib.Analysis.InnerProductSpace.WeightedVariance` and
`Numlib.Analysis.Calculus.FDeriv.LipschitzAveraging`; the lemmas themselves are in
`NumlibSurface.Papers.MarumoTakeda.Section03`.

## Main results

* Appendix A, proof of Lemma 3.1, `MarumoTakeda.appendixA_variance`: the identities between the
  pairwise sum and the weighted variance.
* Appendix A, proof of Lemma 3.1, `MarumoTakeda.appendixA_taylor_average`: the bound by the
  weighted variance.
* Appendix A, proof of Lemma 3.2, `MarumoTakeda.appendixA_trapezoid_integrand`: the bound on the
  integrand.

## Not formalized

* **Appendix B.** It describes the neural networks of the numerical experiments.
-/

open Finset

open scoped RealInnerProductSpace

namespace MarumoTakeda

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {Mf : ℝ}

/-- **Appendix A** of [marumo2024parameter], proof of Lemma 3.1, the identities of the last
display. Let $z_1, \dots, z_n \in \mathbb{R}^d$ and $\lambda_1, \dots, \lambda_n \in \mathbb{R}$
with $\sum_i \lambda_i = 1$, and let $\bar z = \sum_i \lambda_i z_i$. Then
$$\sum_{1 \le i < j \le n} \lambda_i \lambda_j \|z_i - z_j\|^2
  = \frac12 \sum_{i, j = 1}^n \lambda_i \lambda_j \|z_i - z_j\|^2
  = \sum_{i=1}^n \lambda_i \|z_i\|^2 - \|\bar z\|^2
  = \sum_{i=1}^n \lambda_i \|z_i - \bar z\|^2.$$

The indices run over `Fin n`, and $\lambda_i$ is `w i`. The weights need not be nonnegative. -/
theorem appendixA_variance {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin d)) {w : Fin n → ℝ}
    (hw : ∑ i, w i = 1) :
    ∑ i, ∑ j ∈ Ioi i, w i * w j * ‖z i - z j‖ ^ 2 =
        1 / 2 * ∑ i, ∑ j, w i * w j * ‖z i - z j‖ ^ 2 ∧
      1 / 2 * ∑ i, ∑ j, w i * w j * ‖z i - z j‖ ^ 2 =
        ∑ i, w i * ‖z i‖ ^ 2 - ‖∑ i, w i • z i‖ ^ 2 ∧
      ∑ i, w i * ‖z i‖ ^ 2 - ‖∑ i, w i • z i‖ ^ 2 = ∑ i, w i * ‖z i - ∑ j, w j • z j‖ ^ 2 := by
  have h₁ := sum_mul_norm_sub_sum_smul_sq_eq univ hw z
  have h₂ := sum_mul_norm_sub_sum_smul_sq_eq_sum_lt hw z
  have h₃ := sum_mul_norm_sub_sum_smul_sq_eq_sub univ hw z
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **Appendix A** of [marumo2024parameter], proof of Lemma 3.1, the bound by the weighted
variance. Let $f : \mathbb{R}^d \to \mathbb{R}$ satisfy Assumption 1.1(b) with the constant $M_f$.
Let $z_1, \dots, z_n \in \mathbb{R}^d$ and $\lambda_1, \dots, \lambda_n \ge 0$ with
$\sum_i \lambda_i = 1$, and let $\bar z = \sum_i \lambda_i z_i$. Then
$$\Bigl\|\sum_{i=1}^n \lambda_i \nabla f(z_i) - \nabla f(\bar z)\Bigr\|
  \le \frac{M_f}{2} \sum_{i=1}^n \lambda_i \|z_i - \bar z\|^2.$$

The indices run over `Fin n`, and $\lambda_i$ is `w i`. The proof is
`Convex.norm_sum_smul_image_sub_image_sum_smul_le`. -/
theorem appendixA_taylor_average (hf : Assumption_1_1_b f Mf) {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin d)) {w : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i, w i = 1) :
    ‖∑ i, w i • gradient f (z i) - gradient f (∑ i, w i • z i)‖ ≤
      Mf / 2 * ∑ i, w i * ‖z i - ∑ j, w j • z j‖ ^ 2 :=
  convex_univ.norm_sum_smul_image_sub_image_sum_smul_le (fun x _ => hf.hasFDerivAt_gradient x)
    (fun x _ y _ => hf.lipschitz x y) univ (fun i _ => hw₀ i) hw₁ fun _ _ => Set.mem_univ _

/-- **Appendix A** of [marumo2024parameter], proof of Lemma 3.2, the bound on the integrand. Let
$f : \mathbb{R}^d \to \mathbb{R}$ satisfy Assumption 1.1(b) with the constant $M_f$. Then for all
$x, y \in \mathbb{R}^d$ and $t \in [0, 1]$,
$$\|\nabla f(tx + (1 - t)y) - t\nabla f(x) - (1 - t)\nabla f(y)\|
  \le \frac{M_f}{2} t(1 - t)\|x - y\|^2.$$

This is Lemma 3.1 with $n = 2$. Its integral against $\|x - y\|$ over $[0, 1]$ is
$\frac{M_f}{12}\|x - y\|^3$, the bound of Lemma 3.2. The proof is
`Convex.norm_smul_add_smul_image_sub_image_le`. -/
theorem appendixA_trapezoid_integrand (hf : Assumption_1_1_b f Mf)
    (x y : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ‖gradient f (t • x + (1 - t) • y) - t • gradient f x - (1 - t) • gradient f y‖ ≤
      Mf / 2 * (t * (1 - t)) * ‖x - y‖ ^ 2 := by
  have h := convex_univ.norm_smul_add_smul_image_sub_image_le
    (fun x _ => hf.hasFDerivAt_gradient x) (fun x _ y _ => hf.lipschitz x y) (Set.mem_univ y)
    (Set.mem_univ x) ht₀ ht₁
  rw [← norm_neg, norm_sub_rev y x, add_comm ((1 - t) • y)] at h
  convert h using 2
  abel

end MarumoTakeda
