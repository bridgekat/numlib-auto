/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.MultivariateTaylor.LinearComp
import Numlib.Analysis.Calculus.MultivariateTaylor.Remainder
import Numlib.Optimization.Optimality.Unconstrained
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section01

/-!
# Cartis, Hauser, Liu, Welzel and Zhu, Section 2: the initial regularization parameter

Section 2 of [cartis2026efficient] proposes the Taylor choice (3) of the initial weight
$$\sigma_0 = \max\Big\{(p+1)\frac{|f(x_0 + y) - t^p_{x_0}(y)|}{\|y\|^{p+1}}, \sigma_{\min}\Big\}$$
from one extra function value at an offset $y$, and relates it to the Lipschitz constant $L_p$ of
$\nabla^p f$ through the Taylor error bound of [cartis2020sharp]: either
$\sigma_0 = \sigma_{\min}$ or $\sigma_0 \le L_p/p!$. Its running example (§2.1.1) is the Powell
singular function MGH13, whose Hessian is singular at the minimizer and whose third derivative
vanishes there; footnote 8 explains the latter by the third-order necessary condition. The Taylor
bound is `abs_sub_taylorPolynomial_le_of_lipschitz`, footnote 8 specializes
`Optimization.IsLocalMin.iteratedFDeriv_three_apply_eq_zero_of_mem_ker`, and the derivatives of
the polynomial examples come from `iteratedFDeriv_sum_mul_pow_comp_apply`.

## Main definitions

* (3), `CartisHauserLiuWelzelZhu.eq_3`: the Taylor choice of $\sigma_0$.
* §2.1.1, `CartisHauserLiuWelzelZhu.powellSingular`: the Powell singular function MGH13.
* Footnote 8, `CartisHauserLiuWelzelZhu.footnote8Example`: the function
  $(x, y) \mapsto y^2 + x^2 y + x^4$.

## Main results

* §2, `CartisHauserLiuWelzelZhu.taylor_error_bound`: the bound
  $|f(x + y) - t^p_x(y)| \le \frac{L_p}{(p+1)!}\|y\|^{p+1}$ of [cartis2020sharp].
* §2, `CartisHauserLiuWelzelZhu.eq_3_le`: $\sigma_0 = \sigma_{\min}$ or $\sigma_0 \le L_p/p!$.
* §2.1.1 and footnote 7, `CartisHauserLiuWelzelZhu.powell_singular`: MGH13 has the minimum value
  $0$, attained only at $0$, a singular Hessian of rank $2$ there, and a vanishing third
  derivative there.
* Footnote 8, `CartisHauserLiuWelzelZhu.footnote_8`: at a local minimizer the third derivative
  vanishes on the null space of the Hessian.
* Footnote 8, `CartisHauserLiuWelzelZhu.footnote_8_counterexample`: it need not vanish when one
  argument leaves the null space.

## Conventions

* MGH13 and the example of footnote 8 live on `EuclideanSpace ℝ (Fin 4)` and
  `EuclideanSpace ℝ (Fin 2)`, with coordinates indexed from $0$.

## Deviations from the source

* (3) (reading): the offset $y$ is a parameter, not a standard normal sample.
* Footnote 8 (reading): the third derivative vanishes on $N \times N \times N$ for the null space
  $N$ of the Hessian; the stronger reading $\nabla^3 f(x_*)[d, d] = 0$ for $d \in N$ is false.

## Not formalized

* Footnote 8, second sentence (no acceleration of the local rate), and the performance-profile
  measure (4): statements about numerical behaviour.
* §2.1 apart from the properties of MGH13: convergence dot plots and performance profiles.
-/

open Finset
open scoped Nat

namespace CartisHauserLiuWelzelZhu

/-! ### The Taylor choice of $\sigma_0$ -/

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Equation (3)** of [cartis2026efficient], the Taylor choice of the initial regularization
parameter from the offset $y$:
$$\sigma_0 = \max\Big\{(p+1)\frac{|f(x_0 + y) - t^p_{x_0}(y)|}{\|y\|^{p+1}}, \sigma_{\min}\Big\}.$$

**Reading.** The paper draws the entries of $y$ from a standard normal distribution; here $y$ is a
parameter, since the claims about (3) hold for every $y \ne 0$. For $y = 0$ the quotient is $0$
in Lean, so $\sigma_0 = \max\{0, \sigma_{\min}\}$. -/
noncomputable def eq_3 (f : E → ℝ) (p : ℕ) (σmin : ℝ) (x₀ y : E) : ℝ :=
  max ((p + 1) * |f (x₀ + y) - eq_1 f p x₀ y| / ‖y‖ ^ (p + 1)) σmin

/-- **§2** of [cartis2026efficient], the Taylor error bound cited from Lemma 2.1 of
[cartis2020sharp]. Let $C \subseteq E$ be convex, let $f : E \to \mathbb{R}$ be $p$ times
continuously differentiable at every point of $C$ with $\nabla^p f$ Lipschitz continuous on $C$
with constant $L_p$, and let $x, x + y \in C$. Then
$$|f(x + y) - t^p_x(y)| \le \frac{L_p}{(p+1)!}\|y\|^{p+1}.$$

This is `abs_sub_taylorPolynomial_le_of_lipschitz`. -/
theorem taylor_error_bound {f : E → ℝ} {p : ℕ} {L : ℝ} {C : Set E} (hC : Convex ℝ C)
    (hf : ∀ y ∈ C, ContDiffAt ℝ p f y) (hL : IteratedFDerivLipschitzOn f p L C) {x y : E}
    (hx : x ∈ C) (hxy : x + y ∈ C) :
    |f (x + y) - eq_1 f p x y| ≤ L / ((p + 1)! : ℝ) * ‖y‖ ^ (p + 1) :=
  abs_sub_taylorPolynomial_le_of_lipschitz hC hf hL hx hxy

/-- **§2** of [cartis2026efficient], after (3): the Taylor choice of $\sigma_0$ is either
$\sigma_{\min}$ or at most $L_p/p!$. Let $C \subseteq E$ be convex, let $f$ be $p$ times
continuously differentiable at every point of $C$ with $\nabla^p f$ Lipschitz continuous on $C$
with constant $L_p$, and let $x_0, x_0 + y \in C$ with $y \ne 0$. Then the value $\sigma_0$ of
(3) satisfies
$$\sigma_0 = \sigma_{\min} \quad\text{or}\quad \sigma_0 \le \frac{L_p}{p!}.$$ -/
theorem eq_3_le {f : E → ℝ} {p : ℕ} {L σmin : ℝ} {C : Set E} (hC : Convex ℝ C)
    (hf : ∀ y ∈ C, ContDiffAt ℝ p f y) (hL : IteratedFDerivLipschitzOn f p L C) {x₀ y : E}
    (hx : x₀ ∈ C) (hxy : x₀ + y ∈ C) (hy : y ≠ 0) :
    eq_3 f p σmin x₀ y = σmin ∨ eq_3 f p σmin x₀ y ≤ L / (p ! : ℝ) := by
  rcases le_total ((p + 1) * |f (x₀ + y) - eq_1 f p x₀ y| / ‖y‖ ^ (p + 1)) σmin with h | h
  · exact Or.inl (max_eq_right h)
  · refine Or.inr ?_
    rw [eq_3, max_eq_left h]
    have hb := taylor_error_bound hC hf hL hx hxy
    have hy' : 0 < ‖y‖ ^ (p + 1) := pow_pos (norm_pos_iff.2 hy) _
    rw [div_le_iff₀ hy']
    have hfac : ((p + 1)! : ℝ) = (p + 1) * p ! := by push_cast [Nat.factorial_succ]; ring
    rw [hfac] at hb
    have hp : (0 : ℝ) < p ! := by positivity
    calc (p + 1 : ℝ) * |f (x₀ + y) - eq_1 f p x₀ y|
        ≤ (p + 1) * (L / ((p + 1) * p !) * ‖y‖ ^ (p + 1)) := by gcongr
      _ = L / p ! * ‖y‖ ^ (p + 1) := by field_simp

end Taylor

/-! ### The Powell singular function MGH13 -/

section Powell

/-- **§2.1.1** of [cartis2026efficient], the Powell singular function MGH13 on $\mathbb{R}^4$:
$$f(x) = (x_1 + 10x_2)^2 + 5(x_3 - x_4)^2 + (x_2 - 2x_3)^4 + 10(x_1 - x_4)^4.$$

The coordinates $x_1, \dots, x_4$ are `x 0`, …, `x 3`. -/
noncomputable def powellSingular (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (x 0 + 10 * x 1) ^ 2 + 5 * (x 2 - x 3) ^ 2 + (x 1 - 2 * x 2) ^ 4 + 10 * (x 0 - x 3) ^ 4

/-- The linear forms $x_1 + 10x_2$, $x_3 - x_4$, $x_2 - 2x_3$ and $x_1 - x_4$ of MGH13. -/
noncomputable def powellSingularForms : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  ![EuclideanSpace.proj 0 + (10 : ℝ) • EuclideanSpace.proj 1,
    EuclideanSpace.proj 2 - EuclideanSpace.proj 3,
    EuclideanSpace.proj 1 - (2 : ℝ) • EuclideanSpace.proj 2,
    EuclideanSpace.proj 0 - EuclideanSpace.proj 3]

/-- MGH13 is a combination of powers of linear forms: with the forms $\ell_i$ of
`CartisHauserLiuWelzelZhu.powellSingularForms`,
$f = \ell_1^2 + 5\ell_2^2 + \ell_3^4 + 10\ell_4^4$. -/
theorem powellSingular_eq :
    powellSingular = fun x => ∑ i : Fin 4, ![1, 5, 1, 10] i *
      powellSingularForms i x ^ ![2, 2, 4, 4] i := by
  funext x
  simp [powellSingular, powellSingularForms, Fin.sum_univ_four]

/-- MGH13 is nonnegative. -/
theorem powellSingular_nonneg (x : EuclideanSpace ℝ (Fin 4)) : 0 ≤ powellSingular x := by
  unfold powellSingular
  positivity

/-- MGH13 vanishes only at the origin: $f(x) = 0$ if and only if $x = 0$. -/
theorem powellSingular_eq_zero_iff {x : EuclideanSpace ℝ (Fin 4)} :
    powellSingular x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold powellSingular at h
    have hA := sq_nonneg (x 0 + 10 * x 1)
    have hB := sq_nonneg (x 2 - x 3)
    have hC : 0 ≤ (x 1 - 2 * x 2) ^ 4 := by positivity
    have hD : 0 ≤ (x 0 - x 3) ^ 4 := by positivity
    have h1 : x 0 + 10 * x 1 = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 (by linarith)
    have h2 : x 2 - x 3 = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 (by linarith)
    have h3 : x 1 - 2 * x 2 = 0 := (pow_eq_zero_iff (n := 4) (by norm_num)).1 (by linarith)
    have h4 : x 0 - x 3 = 0 := (pow_eq_zero_iff (n := 4) (by norm_num)).1 (by linarith)
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    simp [powellSingular]

/-- The Hessian of MGH13 at the origin: for $u, v \in \mathbb{R}^4$,
$$\nabla^2 f(0)[u, v] = 2(u_1 + 10u_2)(v_1 + 10v_2) + 10(u_3 - u_4)(v_3 - v_4).$$ -/
theorem iteratedFDeriv_two_powellSingular_zero (u v : EuclideanSpace ℝ (Fin 4)) :
    iteratedFDeriv ℝ 2 powellSingular 0 ![u, v] =
      2 * (u 0 + 10 * u 1) * (v 0 + 10 * v 1) + 10 * (u 2 - u 3) * (v 2 - v 3) := by
  rw [powellSingular_eq, iteratedFDeriv_sum_mul_pow_comp_apply]
  simp [powellSingularForms, Fin.sum_univ_four, Fin.prod_univ_two]
  ring

/-- The null space of the Hessian of MGH13 at the origin is spanned by $(10, -1, 0, 0)$ and
$(0, 0, 1, 1)$: $\nabla^2 f(0)[d, w] = 0$ for every $w$ if and only if
$d = a\,(10, -1, 0, 0) + b\,(0, 0, 1, 1)$ for some $a, b \in \mathbb{R}$. -/
theorem powellSingular_hessian_ker_iff (d : EuclideanSpace ℝ (Fin 4)) :
    (∀ w, iteratedFDeriv ℝ 2 powellSingular 0 ![d, w] = 0) ↔
      ∃ a b : ℝ, d = a • !₂[10, -1, 0, 0] + b • !₂[0, 0, 1, 1] := by
  simp only [iteratedFDeriv_two_powellSingular_zero]
  constructor
  · intro h
    have h0 := h (EuclideanSpace.single 0 1)
    have h2 := h (EuclideanSpace.single 2 1)
    simp at h0 h2
    refine ⟨-d 1, d 2, ?_⟩
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro ⟨a, b, rfl⟩ w
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp
    ring_nf
    simp

/-- The third derivative of MGH13 vanishes at the origin: $\nabla^3 f(0) = 0$. -/
theorem iteratedFDeriv_three_powellSingular_zero :
    iteratedFDeriv ℝ 3 powellSingular 0 = 0 := by
  ext m
  rw [powellSingular_eq, iteratedFDeriv_sum_mul_pow_comp_apply]
  simp [powellSingularForms, Fin.sum_univ_four]

/-- **§2.1.1** and **footnote 7** of [cartis2026efficient], the properties of the Powell singular
function MGH13 $f$ (`CartisHauserLiuWelzelZhu.powellSingular`):

* its minimum value is $f^* = 0$, attained at $x_* = 0$ (footnote 7), and only there;
* the Hessian $\nabla^2 f(x_*)$ is singular of rank $2$: its null space is the plane spanned by
  $(10, -1, 0, 0)$ and $(0, 0, 1, 1)$;
* the third derivative vanishes at the minimizer: $\nabla^3 f(x_*) = 0$.

The rank is stated through the null space, a two-dimensional subspace of $\mathbb{R}^4$; the
Hessian itself is `CartisHauserLiuWelzelZhu.iteratedFDeriv_two_powellSingular_zero`. -/
theorem powell_singular :
    IsMinOn powellSingular Set.univ 0 ∧ powellSingular 0 = 0 ∧
      (∀ x, powellSingular x = 0 → x = 0) ∧
      (∀ d, (∀ w, iteratedFDeriv ℝ 2 powellSingular 0 ![d, w] = 0) ↔
        ∃ a b : ℝ, d = a • !₂[10, -1, 0, 0] + b • !₂[0, 0, 1, 1]) ∧
      iteratedFDeriv ℝ 3 powellSingular 0 = 0 := by
  have h0 : powellSingular 0 = 0 := powellSingular_eq_zero_iff.2 rfl
  refine ⟨fun x _ => ?_, h0, fun x => powellSingular_eq_zero_iff.1,
    powellSingular_hessian_ker_iff, iteratedFDeriv_three_powellSingular_zero⟩
  rw [Set.mem_ofPred_eq, h0]
  exact powellSingular_nonneg x

end Powell

/-! ### Footnote 8 -/

section Footnote8

/-- **Footnote 8** of [cartis2026efficient]: at a local minimizer, the third derivative vanishes
in the directions of the null space of the Hessian. Let $x_*$ be a local minimizer of
$f : E \to \mathbb{R}$, let $f$ be three times continuously differentiable at $x_*$, and let
$d_1, d_2, d_3$ lie in the null space $N$ of $\nabla^2 f(x_*)$, that is,
$\nabla^2 f(x_*)[d_i, w] = 0$ for every $w \in E$. Then
$$\nabla^3 f(x_*)[d_1, d_2, d_3] = 0.$$

**Reading.** "In directions that lie in the null space of $\nabla^2 f(x_*)$, the third derivative
must also be zero" is read as: the trilinear form $\nabla^3 f(x_*)$ vanishes on $N \times N \times
N$. The stronger reading that the vector $\nabla^3 f(x_*)[d, d]$ vanishes for $d \in N$ is false;
see `CartisHauserLiuWelzelZhu.footnote_8_counterexample`.

The proof specializes `Optimization.IsLocalMin.iteratedFDeriv_three_apply_eq_zero_of_mem_ker`,
which combines the third-order necessary condition $\nabla^3 f(x_*)[d]^3 = 0$ for $d \in N$ with
polarization. -/
theorem footnote_8 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (hmin : IsLocalMin f x) (hf : ContDiffAt ℝ 3 f x) {d : Fin 3 → E}
    (hd : ∀ i w, iteratedFDeriv ℝ 2 f x ![d i, w] = 0) : iteratedFDeriv ℝ 3 f x d = 0 :=
  Optimization.IsLocalMin.iteratedFDeriv_three_apply_eq_zero_of_mem_ker hmin hf hd

/-- The function $f(x, y) = y^2 + x^2 y + x^4 = (y + x^2/2)^2 + \frac34 x^4$ on $\mathbb{R}^2$,
the counterexample to the strong reading of footnote 8 of [cartis2026efficient]. The coordinates
$x, y$ are `w 0`, `w 1`. -/
noncomputable def footnote8Example (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  w 1 ^ 2 + w 0 ^ 2 * w 1 + w 0 ^ 4

/-- The linear forms $y$, $x + y$, $x - y$, $y$, $x$ of the decomposition
`CartisHauserLiuWelzelZhu.footnote8Example_eq`. -/
noncomputable def footnote8Forms : Fin 5 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ![EuclideanSpace.proj 1, EuclideanSpace.proj 0 + EuclideanSpace.proj 1,
    EuclideanSpace.proj 0 - EuclideanSpace.proj 1, EuclideanSpace.proj 1, EuclideanSpace.proj 0]

/-- The function of footnote 8 as a combination of powers of linear forms, by
$x^2 y = \frac16\big((x + y)^3 - (x - y)^3 - 2y^3\big)$:
$$y^2 + x^2 y + x^4 = y^2 + \tfrac16 (x + y)^3 - \tfrac16 (x - y)^3 - \tfrac13 y^3 + x^4.$$ -/
theorem footnote8Example_eq :
    footnote8Example = fun w => ∑ i : Fin 5, ![1, 1 / 6, -1 / 6, -1 / 3, 1] i *
      footnote8Forms i w ^ ![2, 3, 3, 3, 4] i := by
  funext w
  simp [footnote8Example, footnote8Forms, Fin.sum_univ_five]
  ring

/-- **Footnote 8** of [cartis2026efficient], the strong reading is false. For
$f(x, y) = y^2 + x^2 y + x^4$ (`CartisHauserLiuWelzelZhu.footnote8Example`), the origin is a
local minimizer, $e_1 = (1, 0)$ lies in the null space of $\nabla^2 f(0) = \operatorname{diag}(0,
2)$, that is, $\nabla^2 f(0)[e_1, w] = 0$ for every $w$, and yet
$$\nabla^3 f(0)[e_1, e_1, e_2] = 2 \ne 0.$$
So the third derivative vanishes on the null space only when all three arguments lie in it
(`CartisHauserLiuWelzelZhu.footnote_8`). -/
theorem footnote_8_counterexample :
    IsLocalMin footnote8Example 0 ∧
      (∀ w, iteratedFDeriv ℝ 2 footnote8Example 0 ![EuclideanSpace.single 0 1, w] = 0) ∧
      iteratedFDeriv ℝ 3 footnote8Example 0
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] = 2 := by
  refine ⟨?_, fun w => ?_, ?_⟩
  · refine IsMinOn.isLocalMin (s := Set.univ) (fun w _ => ?_) Filter.univ_mem
    simp only [Set.mem_ofPred_eq, footnote8Example]
    simp
    nlinarith [sq_nonneg (w 1 + w 0 ^ 2 / 2), pow_two_nonneg (w 0 ^ 2)]
  · rw [footnote8Example_eq, iteratedFDeriv_sum_mul_pow_comp_apply]
    simp [footnote8Forms, Fin.sum_univ_five, Fin.prod_univ_two]
  · rw [footnote8Example_eq, iteratedFDeriv_sum_mul_pow_comp_apply]
    simp [footnote8Forms, Fin.sum_univ_five, Fin.prod_univ_three]
    norm_num

end Footnote8

end CartisHauserLiuWelzelZhu
