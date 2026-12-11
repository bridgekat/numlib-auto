/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LipschitzAveraging
import NumlibSurface.Papers.MarumoTakeda.Section02

/-!
# Marumo and Takeda, Section 3: Two Hessian-free inequalities

This module formalizes Section 3 of [marumo2024parameter]: two inequalities that hold under
Assumption 1.1(b) and contain the Lipschitz constant $M_f$ of the Hessian but not the Hessian
itself. Lemma 3.1 is a Jensen-type inequality for gradients,
$$\Bigl\|\nabla f\Bigl(\sum_i \lambda_i z_i\Bigr) - \sum_i \lambda_i \nabla f(z_i)\Bigr\|
  \le \frac{M_f}{2} \sum_{1 \le i < j \le n} \lambda_i \lambda_j \|z_i - z_j\|^2,$$
and Lemma 3.2 is the error bound
$$f(x) - f(y) \le \frac12 \langle \nabla f(x) + \nabla f(y), x - y \rangle
  + \frac{M_f}{12}\|x - y\|^3$$
for the trapezoidal rule. The proofs specialize
`Convex.norm_image_sum_smul_sub_sum_smul_image_le` and `abs_sub_sub_inner_gradient_add_le` of
`Numlib.Analysis.Calculus.FDeriv.LipschitzAveraging` to $g = \nabla f$ on $\mathbb{R}^d$. The
intermediate steps of the proofs of Appendix A are in `NumlibSurface.Papers.MarumoTakeda.AppendixA`.

## Main results

* Lemma 3.1, `MarumoTakeda.lemma_3_1`: the Jensen-type inequality for gradients.
* Lemma 3.2, `MarumoTakeda.lemma_3_2`: the error bound for the trapezoidal rule.
-/

open Finset

open scoped RealInnerProductSpace

namespace MarumoTakeda

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {Mf : ℝ}

/-- Under Assumption 1.1(b), the gradient $\nabla f$ has the derivative $\nabla^2 f(x)$ at every
point $x$. -/
theorem Assumption_1_1_b.hasFDerivAt_gradient (hf : Assumption_1_1_b f Mf)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gradient f) (Optimization.hessianOperator f x) x :=
  (hf.differentiable_gradient x).hasFDerivAt

/-- **Lemma 3.1** of [marumo2024parameter] (Jensen-type inequality for gradients). Let
$f : \mathbb{R}^d \to \mathbb{R}$ satisfy Assumption 1.1(b) with the constant $M_f$. Let
$z_1, \dots, z_n \in \mathbb{R}^d$ and $\lambda_1, \dots, \lambda_n \ge 0$ with
$\sum_{i=1}^n \lambda_i = 1$. Then
$$\Bigl\|\nabla f\Bigl(\sum_{i=1}^n \lambda_i z_i\Bigr)
  - \sum_{i=1}^n \lambda_i \nabla f(z_i)\Bigr\|
  \le \frac{M_f}{2} \sum_{1 \le i < j \le n} \lambda_i \lambda_j \|z_i - z_j\|^2.$$

The indices run over `Fin n`, from $0$ to $n - 1$, and $\lambda_i$ is `w i`. The proof is
`Convex.norm_image_sum_smul_sub_sum_smul_image_le` on the convex set $\mathbb{R}^d$. -/
theorem lemma_3_1 (hf : Assumption_1_1_b f Mf) {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin n → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) :
    ‖gradient f (∑ i, w i • z i) - ∑ i, w i • gradient f (z i)‖ ≤
      Mf / 2 * ∑ i, ∑ j ∈ Ioi i, w i * w j * ‖z i - z j‖ ^ 2 :=
  convex_univ.norm_image_sum_smul_sub_sum_smul_image_le (fun x _ => hf.hasFDerivAt_gradient x)
    (fun x _ y _ => hf.lipschitz x y) hw₀ hw₁ fun _ => Set.mem_univ _

/-- **Lemma 3.2** of [marumo2024parameter] (error bound for the trapezoidal rule). Let
$f : \mathbb{R}^d \to \mathbb{R}$ satisfy Assumption 1.1(b) with the constant $M_f$. Then for all
$x, y \in \mathbb{R}^d$,
$$f(x) - f(y) \le \frac12 \langle \nabla f(x) + \nabla f(y), x - y \rangle
  + \frac{M_f}{12}\|x - y\|^3.$$

The proof is the upper half of the two-sided bound `abs_sub_sub_inner_gradient_add_le`. -/
theorem lemma_3_2 (hf : Assumption_1_1_b f Mf) (x y : EuclideanSpace ℝ (Fin d)) :
    f x - f y ≤ 1 / 2 * ⟪gradient f x + gradient f y, x - y⟫ + Mf / 12 * ‖x - y‖ ^ 3 := by
  have h := abs_sub_sub_inner_gradient_add_le hf.differentiable hf.differentiable_gradient
    hf.lipschitz x y
  have := le_abs_self (f x - f y - 1 / 2 * ⟪gradient f x + gradient f y, x - y⟫)
  linarith

end MarumoTakeda
