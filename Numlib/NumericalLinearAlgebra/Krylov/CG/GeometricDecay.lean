/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Field.GeomSum
import Numlib.NumericalLinearAlgebra.Krylov.CG.PositivePrefix

/-!
# Geometric decay of CG residuals under strong convexity along the iterates

Let $A$ be a symmetric operator on a real inner product space $E$, let $b \in E$, and run the
conjugate gradient method `CG.iterate A b 0` from $x_0 = 0$, with iterates $x_j$, residuals
$r_j = b - A x_j$ and directions $p_j$. Write
$\varphi(x) = \frac12 \langle A x, x \rangle - \langle b, x \rangle$ for the energy functional
`energyFunctional A b`, whose gradient at $x$ is $-r$ when $x$ has residual $r$. If $A$ is only
known to be *strongly convex along the directions that CG explores*, with curvature at least
$\varepsilon > 0$ along $p_0, \dots, p_J$ and along $x_{J+1} - x_i$ for $i < J$, and moreover
$\langle A r_i, r_i \rangle \le L \|r_i\|^2$ for $i < J$ and $\|A p_J\| \le L \|p_J\|$, then
the residual still decays at the accelerated rate:
for $0 \le \tau \le 1$ with $(1 - \tau)^2 \le \varepsilon / L$,
$$\frac{\varepsilon}{2 L^2} \|r_J\|^2 \le \tau^J \|r_0\| \frac{1}{\varepsilon} \sum_{i=0}^{J}
  \|r_i\|.$$
Contrapositively, a residual that decays more slowly than $\tau^{J/2}$ certifies a direction
$x_{J+1} - x_i$ of curvature less than $\varepsilon$. This is the engine of Theorem 2 of
[royer2020newton], proved in its Appendix C. The argument adapts to CG the "convex until proven
guilty" argument of [carmon2017convex], Appendix A.1, which is based on the estimate sequences of
[bubeck2015convex].

The proof uses the estimate sequence
$$\Phi_0(z) = \varphi(0) + \tfrac{\varepsilon}{2}\|z\|^2, \qquad \Phi_{j+1}(z) = \tau \Phi_j(z) +
  (1 - \tau)\big(\varphi(x_j) - \langle r_j, z - x_j \rangle + \tfrac{\varepsilon}{2}
  \|z - x_j\|^2\big),$$
whose minimizers are $v_0 = 0$ and $v_{j+1} = \tau v_j + \frac{1 - \tau}{\varepsilon} r_j +
(1 - \tau) x_j$.

## Main definitions

* `CG.estimateCenter`: the centres $v_j$ of the estimate sequence.
* `CG.estimateFun`: the estimate sequence $\Phi_j$.

## Main results

* `CG.estimateFun_eq`: $\Phi_j(z) = \Phi_j(v_j) + \frac{\varepsilon}{2} \|z - v_j\|^2$
  ((62) of [royer2020newton]).
* `CG.estimateFun_le_energyFunctional_add`: strong convexity along $w - x_i$ gives
  $\Phi_j(w) \le \varphi(w) + \tau^j (\varphi(0) - \varphi(w) + \frac{\varepsilon}{2}\|w\|^2)$
  ((64)).
* `CG.energyFunctional_le_estimateFun_center`: $\varphi(x_j) \le \Phi_j(v_j)$ ((65)).
* `CG.le_energyFunctional_iterate_of_curvature_ge`: strong convexity along $x_{J+1} - x_i$
  for all $i \le J$ ((59)–(60)).
* `CG.energyFunctional_sub_le_pow_mul`, `CG.norm_residual_sq_le_energyFunctional_sub` and
  `CG.energyFunctional_zero_sub_add_le_sum`: the three inequalities (72)–(73), (74) and (75).
* `CG.norm_residual_sq_le_of_curvature_ge`: the bound above ((72)–(75)).
* `CG.norm_residual_le_of_curvature_ge`: if the residuals decayed like $c \tau^{i/2} \|r_0\|$
  before step $J$ but not at step $J$, then $\|r_J\| \le \frac{2 L^2}{\varepsilon^2}
  \frac{\tau^{J/2}}{1 - \sqrt\tau} \|r_0\|$ ((76)–(77)).

## Implementation notes

* The residual of the library is $r_j = b - A x_j$; [royer2020newton] uses $g + \bar H y_j$, its
  negative for $b = -g$. So the linear terms of $\Phi_j$ and of $v_{j+1}$ have the opposite sign.
* The parameters are general: any $\varepsilon > 0$, $L > 0$ and $\tau \in [0, 1]$ (or
  $[0, 1)$ for the last theorem) with $(1 - \tau)^2 \le \varepsilon / L$. Capped CG uses
  $L = M + 2\varepsilon$ and $\tau = \sqrt\kappa / (\sqrt\kappa + 1)$ with
  $\kappa = L / \varepsilon$. The curvature bound along $r_i$ is the quadratic-form bound
  $\langle A r_i, r_i \rangle \le L \|r_i\|^2$, which is weaker than the bound
  $\|A r_i\| \le L \|r_i\|$ of the source.
* The statements use real inner products $\langle A p, p \rangle$ for the curvature, and
  $\tau^{i/2}$ is written $(\sqrt\tau)^i$.
-/

open Krylov

namespace CG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **centres of the CG estimate sequence**: for an operator $A$ on a real inner product space,
$b \in E$ and $\varepsilon, \tau \in \mathbb{R}$,
$$v_0 = 0, \qquad v_{j+1} = \tau v_j + \frac{1 - \tau}{\varepsilon} r_j + (1 - \tau) x_j,$$
where $x_j$ and $r_j$ are the iterate and the residual of `CG.iterate A b 0 j`. This is (67) of
[royer2020newton], with the library residual $r_j = b - A x_j$. For $\varepsilon \neq 0$, $v_j$
is the minimizer of `CG.estimateFun A b ε τ j` (`CG.estimateFun_eq`). -/
noncomputable def estimateCenter (A : E →ₗ[ℝ] E) (b : E) (ε τ : ℝ) : ℕ → E
  | 0 => 0
  | j + 1 => τ • estimateCenter A b ε τ j + ((1 - τ) / ε) • (iterate A b 0 j).r +
      (1 - τ) • (iterate A b 0 j).x

/-- The **CG estimate sequence** $\Phi_j : E \to \mathbb{R}$: with the energy functional
$\varphi(x) = \frac12 \langle A x, x \rangle - \langle b, x \rangle$ (`energyFunctional A b`),
$$\Phi_0(z) = \varphi(0) + \tfrac{\varepsilon}{2}\|z\|^2, \qquad \Phi_{j+1}(z) = \tau \Phi_j(z) +
  (1 - \tau)\big(\varphi(x_j) - \langle r_j, z - x_j \rangle + \tfrac{\varepsilon}{2}
  \|z - x_j\|^2\big),$$
where $x_j$ and $r_j$ are the iterate and the residual of `CG.iterate A b 0 j`. This is (61) of
[royer2020newton], with the library residual: for symmetric $A$, $-r_j$ is the gradient of
$\varphi$ at $x_j$. -/
noncomputable def estimateFun (A : E →ₗ[ℝ] E) (b : E) (ε τ : ℝ) : ℕ → E → ℝ
  | 0, z => energyFunctional A b 0 + ε / 2 * ‖z‖ ^ 2
  | j + 1, z => τ * estimateFun A b ε τ j z + (1 - τ) * (energyFunctional A b (iterate A b 0 j).x -
      inner ℝ (iterate A b 0 j).r (z - (iterate A b 0 j).x) +
        ε / 2 * ‖z - (iterate A b 0 j).x‖ ^ 2)

variable {A : E →ₗ[ℝ] E} (b : E) {ε τ : ℝ}

/-- The first centre of the estimate sequence is $v_0 = 0$. -/
@[simp] theorem estimateCenter_zero : estimateCenter A b ε τ 0 = 0 := rfl

/-- The recurrence of the centres: $v_{j+1} = \tau v_j + \frac{1 - \tau}{\varepsilon} r_j +
(1 - \tau) x_j$. -/
theorem estimateCenter_succ (j : ℕ) : estimateCenter A b ε τ (j + 1) =
    τ • estimateCenter A b ε τ j + ((1 - τ) / ε) • (iterate A b 0 j).r +
      (1 - τ) • (iterate A b 0 j).x := rfl

/-- The first function of the estimate sequence: $\Phi_0(z) = \varphi(0) + \frac{\varepsilon}{2}
\|z\|^2$. -/
@[simp] theorem estimateFun_zero (z : E) :
    estimateFun A b ε τ 0 z = energyFunctional A b 0 + ε / 2 * ‖z‖ ^ 2 := rfl

/-- The recurrence of the estimate sequence: $\Phi_{j+1}(z) = \tau \Phi_j(z) + (1 - \tau)
\big(\varphi(x_j) - \langle r_j, z - x_j \rangle + \frac{\varepsilon}{2} \|z - x_j\|^2\big)$. -/
theorem estimateFun_succ (j : ℕ) (z : E) : estimateFun A b ε τ (j + 1) z =
    τ * estimateFun A b ε τ j z + (1 - τ) * (energyFunctional A b (iterate A b 0 j).x -
      inner ℝ (iterate A b 0 j).r (z - (iterate A b 0 j).x) +
        ε / 2 * ‖z - (iterate A b 0 j).x‖ ^ 2) := rfl

/-- Each $\Phi_j$ is a quadratic with Hessian $\varepsilon I$ and gradient $-\varepsilon v_j$ at
$0$: $\Phi_j(z) = \Phi_j(0) - \varepsilon \langle v_j, z \rangle + \frac{\varepsilon}{2}
\|z\|^2$. -/
private theorem estimateFun_eq_zero_sub (hε : ε ≠ 0) (j : ℕ) (z : E) :
    estimateFun A b ε τ j z = estimateFun A b ε τ j 0 -
      ε * inner ℝ (estimateCenter A b ε τ j) z + ε / 2 * ‖z‖ ^ 2 := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    rw [estimateFun_succ, estimateFun_succ, ih, ih 0, estimateCenter_succ]
    simp only [inner_zero_right, norm_zero, zero_sub, inner_neg_right, norm_neg, mul_zero,
      sub_zero, inner_sub_right, norm_sub_sq_real, inner_add_left, inner_smul_left,
      conj_trivial]
    rw [real_inner_comm (iterate A b 0 j).x z]
    field_simp
    ring

/-- **The estimate functions are quadratics with Hessian $\varepsilon I$.** Let $A$ be an operator
on a real inner product space, $b \in E$, and $\varepsilon \neq 0$. Then for all $j \in \mathbb{N}$
and $z \in E$,
$$\Phi_j(z) = \Phi_j(v_j) + \tfrac{\varepsilon}{2} \|z - v_j\|^2,$$
where $\Phi_j$ is `CG.estimateFun A b ε τ j` and $v_j$ is `CG.estimateCenter A b ε τ j`. So for
$\varepsilon > 0$, $v_j$ is the minimizer of $\Phi_j$, and $\Phi_j(v_j)$ is its minimum value
$\Phi_j^*$. This is (62) and (67) of [royer2020newton]. -/
theorem estimateFun_eq (hε : ε ≠ 0) (j : ℕ) (z : E) :
    estimateFun A b ε τ j z = estimateFun A b ε τ j (estimateCenter A b ε τ j) +
      ε / 2 * ‖z - estimateCenter A b ε τ j‖ ^ 2 := by
  rw [estimateFun_eq_zero_sub b hε j z, estimateFun_eq_zero_sub b hε j (estimateCenter A b ε τ j),
    norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm]
  ring

/-- **Upper bound on the estimate sequence.** Let $A$ be an operator on a real inner product space,
$b, w \in E$, $\tau \in [0, 1]$ and $J \in \mathbb{N}$, and suppose the strong convexity
inequalities
$$\varphi(x_i) - \langle r_i, w - x_i \rangle + \tfrac{\varepsilon}{2} \|w - x_i\|^2 \le
  \varphi(w) \qquad (i < J)$$
((60) of [royer2020newton], library signs). Then for every $j \le J$,
$$\Phi_j(w) \le \varphi(w) + \tau^j \big(\varphi(0) - \varphi(w) + \tfrac{\varepsilon}{2}
  \|w\|^2\big).$$

The functions $\varphi$ and $\Phi_j$ are `energyFunctional A b` and
`CG.estimateFun A b ε τ j`. The source takes $w = x_{J+1}$; the statement holds for every $w$.
This is (64) of [royer2020newton]. -/
theorem estimateFun_le_energyFunctional_add (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {J : ℕ} {w : E}
    (h : ∀ i < J, energyFunctional A b (iterate A b 0 i).x - inner ℝ (iterate A b 0 i).r
      (w - (iterate A b 0 i).x) + ε / 2 * ‖w - (iterate A b 0 i).x‖ ^ 2 ≤ energyFunctional A b w)
    {j : ℕ} (hj : j ≤ J) :
    estimateFun A b ε τ j w ≤
      energyFunctional A b w +
        τ ^ j * (energyFunctional A b 0 - energyFunctional A b w + ε / 2 * ‖w‖ ^ 2) := by
  induction j with
  | zero =>
    rw [estimateFun_zero, pow_zero, one_mul]
    linarith
  | succ j ih =>
    rw [estimateFun_succ, pow_succ τ j]
    have h1 := ih (by omega)
    have h2 := h j (by omega)
    nlinarith [mul_le_mul_of_nonneg_left h1 hτ0, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hτ1)]

/-- The centres stay in the Krylov subspaces: $v_j \in \mathcal{K}_j(A, b)$. This holds for every
operator $A$. -/
theorem estimateCenter_mem_subspace (j : ℕ) :
    estimateCenter A b ε τ j ∈ subspace A b j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hmono := subspace_mono A b (Nat.le_succ j)
    rw [estimateCenter_succ]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hmono ih))
      (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ (hmono ?_))
    · simpa using residual_mem_subspace A b 0 j
    · simpa using iterate_sub_mem b (0 : E) j

/-- The real form of a positive prefix below $k$ gives the form used by the results over
`RCLike`. -/
private theorem re_pos_of_pos {k : ℕ}
    (hpos : ∀ j < k, 0 < inner ℝ (A (iterate A b 0 j).p) (iterate A b 0 j).p) :
    ∀ j < k, 0 < RCLike.re (inner ℝ (A (iterate A b 0 j).p) (iterate A b 0 j).p) :=
  fun j hj => by simpa using hpos j hj

/-- The residual $r_j$ is orthogonal to $x_j - v_j$ under a positive prefix below $j$, because
both $x_j$ and $v_j$ lie in $\mathcal{K}_j(A, b)$. -/
private theorem inner_residual_iterate_sub_estimateCenter (hAs : A.IsSymmetric) {j : ℕ}
    (hpos : ∀ i < j, 0 < inner ℝ (A (iterate A b 0 i).p) (iterate A b 0 i).p) :
    inner ℝ (iterate A b 0 j).r ((iterate A b 0 j).x - estimateCenter A b ε τ j) = 0 := by
  have horth := (isGalerkinIterate_of_pos_prefix b (0 : E) hAs (re_pos_of_pos b hpos)).orth
  rw [← residual_eq] at horth
  have hmem : (iterate A b 0 j).x - estimateCenter A b ε τ j ∈ subspace A (b - A 0) j := by
    refine Submodule.sub_mem _ ?_ (by simpa using estimateCenter_mem_subspace (ε := ε) (τ := τ) b j)
    simpa using iterate_sub_mem b (0 : E) j
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).1 horth _ hmem

/-- **The CG iterates stay below the estimate sequence.** Let $A$ be symmetric on a real inner
product space, $b \in E$, $\varepsilon > 0$, $L > 0$, $\tau \in [0, 1]$ with $(1 - \tau)^2 \le
\varepsilon / L$, and $J \in \mathbb{N}$. Suppose that
$\langle A p_i, p_i \rangle > 0$ and $\langle A r_i, r_i \rangle \le L \|r_i\|^2$ for all $i < J$.
Then for every $j \le J$,
$$\varphi(x_j) \le \Phi_j(v_j),$$
where $\varphi$, $\Phi_j$ and $v_j$ are `energyFunctional A b`,
`CG.estimateFun A b ε τ j` and `CG.estimateCenter A b ε τ j`.

The induction step combines Properties 7 and 8 of Lemma 7 of [royer2020newton] with the
orthogonality of $r_j$ to $x_j - v_j \in \mathcal{K}_j(A, b)$. This is (65) of
[royer2020newton]. -/
theorem energyFunctional_le_estimateFun_center (hAs : A.IsSymmetric) {L : ℝ} (hε : 0 < ε)
    (hL : 0 < L)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hτ : (1 - τ) ^ 2 ≤ ε / L) {J : ℕ}
    (hpos : ∀ i < J, 0 < inner ℝ (A (iterate A b 0 i).p) (iterate A b 0 i).p)
    (hLr : ∀ i < J,
      inner ℝ (A (iterate A b 0 i).r) (iterate A b 0 i).r ≤ L * ‖(iterate A b 0 i).r‖ ^ 2)
    {j : ℕ} (hj : j ≤ J) :
    energyFunctional A b (iterate A b 0 j).x ≤
      estimateFun A b ε τ j (estimateCenter A b ε τ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih := ih (by omega)
    -- Lemma 7, Properties 7 and 8: the decrease of `q` is at least `‖r‖² / (2L)`.
    have hq := energyFunctional_iterate_succ_of_pos_prefix b (0 : E) hAs (i := j)
      fun l hl => by simpa using hpos l (by omega)
    simp only [RCLike.re_to_real] at hq
    have h8 := inner_apply_residual_ge_of_pos_prefix b (0 : E) hAs (i := j)
      (re_pos_of_pos b fun l hl => hpos l (by omega))
    simp only [RCLike.re_to_real] at h8
    have hrL := hLr j (by omega)
    have hcpos := hpos j (by omega)
    set x := (iterate A b 0 j).x with hx
    set r := (iterate A b 0 j).r with hr
    set v := estimateCenter A b ε τ j with hv
    set c := inner ℝ (A (iterate A b 0 j).p) (iterate A b 0 j).p with hc
    have hs : 0 ≤ ‖r‖ ^ 2 := sq_nonneg _
    have hdec : ‖r‖ ^ 2 / (2 * L) ≤ ‖r‖ ^ 4 / (2 * c) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : ‖r‖ ^ 4 = ‖r‖ ^ 2 * ‖r‖ ^ 2 := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left (h8.trans hrL) hs]
    -- The minimum value of `Φ_{j+1}`, from (62) at `z = x_j`.
    have hΦx := estimateFun_eq (A := A) b (τ := τ) hε.ne' (j + 1) x
    rw [estimateFun_succ, estimateFun_eq b hε.ne' j x, sub_self, inner_zero_right, norm_zero]
      at hΦx
    -- (70): the cross term vanishes by orthogonality.
    have horth : inner ℝ r (x - v) = 0 :=
      inner_residual_iterate_sub_estimateCenter b hAs fun i hi => hpos i (by omega)
    have hdiff : x - estimateCenter A b ε τ (j + 1) = τ • (x - v) - ((1 - τ) / ε) • r := by
      rw [estimateCenter_succ, ← hv, ← hr, ← hx]
      module
    have hnorm : ‖x - estimateCenter A b ε τ (j + 1)‖ ^ 2 =
        τ ^ 2 * ‖x - v‖ ^ 2 + ((1 - τ) / ε) ^ 2 * ‖r‖ ^ 2 := by
      rw [hdiff, norm_sub_sq_real, inner_smul_left, inner_smul_right, real_inner_comm, horth,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
        sq_abs]
      simp
    have hΦ : estimateFun A b ε τ (j + 1) (estimateCenter A b ε τ (j + 1)) =
        τ * estimateFun A b ε τ j v + ε / 2 * τ * (1 - τ) * ‖x - v‖ ^ 2 +
          (1 - τ) * energyFunctional A b x - ε / 2 * ((1 - τ) / ε) ^ 2 * ‖r‖ ^ 2 := by
      rw [hnorm, ← hv, ← hx] at hΦx
      linear_combination (-1 : ℝ) * hΦx
    have hk : ε / 2 * ((1 - τ) / ε) ^ 2 * ‖r‖ ^ 2 ≤ ‖r‖ ^ 2 / (2 * L) := by
      have he : ε / 2 * ((1 - τ) / ε) ^ 2 = (1 - τ) ^ 2 / (2 * ε) := by
        field_simp
      rw [he, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h' : (1 - τ) ^ 2 * L ≤ ε := by rwa [le_div_iff₀ hL] at hτ
      nlinarith [mul_le_mul_of_nonneg_left h' hs]
    have hD : 0 ≤ ε / 2 * τ * (1 - τ) * ‖x - v‖ ^ 2 := by
      have := sub_nonneg.2 hτ1
      positivity
    rw [hq, hΦ]
    nlinarith [mul_le_mul_of_nonneg_left ih hτ0]

/-- **Positive curvature from curvature bounds.** Let $A$ be symmetric on a real inner product
space, $b \in E$, $\varepsilon > 0$, and run CG from $x_0 = 0$. If
$\varepsilon \|p_i\|^2 \le \langle A p_i, p_i \rangle$ for all $i \le J$ and $r_J \neq 0$, then
$$\langle A p_i, p_i \rangle > 0 \quad \text{for all } i \le J.$$ -/
theorem inner_apply_direction_pos_of_curvature_ge (hAs : A.IsSymmetric) (hε : 0 < ε) {J : ℕ}
    (hp : ∀ i ≤ J, ε * ‖(iterate A b 0 i).p‖ ^ 2 ≤
      inner ℝ (A (iterate A b 0 i).p) (iterate A b 0 i).p)
    (hrJ : (iterate A b 0 J).r ≠ 0) :
    ∀ i ≤ J, 0 < inner ℝ (A (iterate A b 0 i).p) (iterate A b 0 i).p := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hri : (iterate A b 0 i).r ≠ 0 := fun h =>
      hrJ (by rw [iterate_eq_of_residual_eq_zero' A b 0 h J hi, h])
    have hpi := direction_ne_zero_of_pos_prefix b (0 : E) hAs
      (fun l hl => by simpa using ih l hl (by omega)) hri
    exact lt_of_lt_of_le (by positivity) (hp i hi)

/-- **Strong convexity along the CG iterates.** Let $A$ be symmetric on a real inner product space,
$b \in E$, run CG from $x_0 = 0$, and let $J \in \mathbb{N}$. Suppose that
$\varepsilon \|p_J\|^2 \le \langle A p_J, p_J \rangle$ and
$\varepsilon \|x_{J+1} - x_i\|^2 \le \langle A (x_{J+1} - x_i), x_{J+1} - x_i \rangle$ for all
$i < J$. Then for every $i \le J$,
$$\varphi(x_i) - \langle r_i, x_{J+1} - x_i \rangle + \tfrac{\varepsilon}{2}
  \|x_{J+1} - x_i\|^2 \le \varphi(x_{J+1}),$$
where $\varphi$ is `energyFunctional A b`. This is (59)–(60) of [royer2020newton], with the library
residual $r_i = -\nabla \varphi(x_i)$. -/
theorem le_energyFunctional_iterate_of_curvature_ge (hAs : A.IsSymmetric) {J : ℕ}
    (hpJ : ε * ‖(iterate A b 0 J).p‖ ^ 2 ≤ inner ℝ (A (iterate A b 0 J).p) (iterate A b 0 J).p)
    (hx : ∀ i < J, ε * ‖(iterate A b 0 (J + 1)).x - (iterate A b 0 i).x‖ ^ 2 ≤
      inner ℝ (A ((iterate A b 0 (J + 1)).x - (iterate A b 0 i).x))
        ((iterate A b 0 (J + 1)).x - (iterate A b 0 i).x))
    {i : ℕ} (hi : i ≤ J) :
    energyFunctional A b (iterate A b 0 i).x - inner ℝ (iterate A b 0 i).r
      ((iterate A b 0 (J + 1)).x - (iterate A b 0 i).x) +
        ε / 2 * ‖(iterate A b 0 (J + 1)).x - (iterate A b 0 i).x‖ ^ 2 ≤
      energyFunctional A b (iterate A b 0 (J + 1)).x := by
  set w := (iterate A b 0 (J + 1)).x with hw
  have ht := hAs.energyFunctional_add_real b (iterate A b 0 i).x (w - (iterate A b 0 i).x)
  rw [add_sub_cancel, ← residual_eq] at ht
  have hcurv : ε * ‖w - (iterate A b 0 i).x‖ ^ 2 ≤
      inner ℝ (A (w - (iterate A b 0 i).x)) (w - (iterate A b 0 i).x) := by
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · exact hx i hi
    · have hd : w - (iterate A b 0 i).x = alpha A (iterate A b 0 i) • (iterate A b 0 i).p := by
        rw [hw, iterate_succ_x]; abel
      rw [hd, map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [mul_le_mul_of_nonneg_left hpJ (sq_nonneg (alpha A (iterate A b 0 i)))]
  rw [ht]
  linarith

/-- **The estimate-sequence bound on the last decrease.** Let $A$ be symmetric on a real inner
product space, $b \in E$, $\varepsilon > 0$, $L > 0$, $\tau \in [0, 1]$ with
$(1 - \tau)^2 \le \varepsilon / L$, and run CG from $x_0 = 0$. Suppose that, for all $i < J$,
$\langle A p_i, p_i \rangle > 0$, $\langle A r_i, r_i \rangle \le L \|r_i\|^2$, and
$\varphi(x_i) - \langle r_i, x_{J+1} - x_i \rangle + \frac{\varepsilon}{2} \|x_{J+1} - x_i\|^2
\le \varphi(x_{J+1})$. Then
$$\varphi(x_J) - \varphi(x_{J+1}) \le \tau^J \big(\varphi(0) - \varphi(x_{J+1}) +
  \tfrac{\varepsilon}{2} \|x_{J+1}\|^2\big),$$
where $\varphi$ is `energyFunctional A b`. This is (72)–(73) of [royer2020newton]. -/
theorem energyFunctional_sub_le_pow_mul (hAs : A.IsSymmetric) {L : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hτ : (1 - τ) ^ 2 ≤ ε / L) {J : ℕ}
    (hpos : ∀ i < J, 0 < inner ℝ (A (iterate A b 0 i).p) (iterate A b 0 i).p)
    (hr : ∀ i < J,
      inner ℝ (A (iterate A b 0 i).r) (iterate A b 0 i).r ≤ L * ‖(iterate A b 0 i).r‖ ^ 2)
    (h60 : ∀ i < J, energyFunctional A b (iterate A b 0 i).x - inner ℝ (iterate A b 0 i).r
      ((iterate A b 0 (J + 1)).x - (iterate A b 0 i).x) +
        ε / 2 * ‖(iterate A b 0 (J + 1)).x - (iterate A b 0 i).x‖ ^ 2 ≤
      energyFunctional A b (iterate A b 0 (J + 1)).x) :
    energyFunctional A b (iterate A b 0 J).x - energyFunctional A b (iterate A b 0 (J + 1)).x ≤
      τ ^ J * (energyFunctional A b 0 - energyFunctional A b (iterate A b 0 (J + 1)).x +
        ε / 2 * ‖(iterate A b 0 (J + 1)).x‖ ^ 2) := by
  set w := (iterate A b 0 (J + 1)).x
  have h64 := estimateFun_le_energyFunctional_add b (ε := ε) hτ0 hτ1 (J := J) (w := w) h60 le_rfl
  have h65 := energyFunctional_le_estimateFun_center b hAs hε hL hτ0 hτ1 hτ hpos hr le_rfl
  have h62 := estimateFun_eq (A := A) b (τ := τ) hε.ne' J w
  nlinarith [sq_nonneg ‖w - estimateCenter A b ε τ J‖]

/-- **The last decrease bounds the residual from below.** Let $A$ be symmetric on a real inner
product space, $b \in E$, $\varepsilon \in \mathbb{R}$, $L > 0$, and run CG from $x_0 = 0$.
Suppose that $\langle A p_i, p_i \rangle > 0$ for all $i \le J$, that
$\varepsilon \|p_J\|^2 \le \langle A p_J, p_J \rangle$, and that $\|A p_J\| \le L \|p_J\|$. Then
$$\frac{\varepsilon}{2 L^2} \|r_J\|^2 \le \varphi(x_J) - \varphi(x_{J+1}),$$
where $\varphi$ is `energyFunctional A b`. This is (74) of [royer2020newton]. -/
theorem norm_residual_sq_le_energyFunctional_sub (hAs : A.IsSymmetric) {L : ℝ} (hL : 0 < L)
    {J : ℕ} (hpos : ∀ i ≤ J, 0 < inner ℝ (A (iterate A b 0 i).p) (iterate A b 0 i).p)
    (hpJ : ε * ‖(iterate A b 0 J).p‖ ^ 2 ≤ inner ℝ (A (iterate A b 0 J).p) (iterate A b 0 J).p)
    (hAp : ‖A (iterate A b 0 J).p‖ ≤ L * ‖(iterate A b 0 J).p‖) :
    ε / (2 * L ^ 2) * ‖(iterate A b 0 J).r‖ ^ 2 ≤
      energyFunctional A b (iterate A b 0 J).x -
        energyFunctional A b (iterate A b 0 (J + 1)).x := by
  have hposre : ∀ l < J + 1,
      0 < RCLike.re (inner ℝ (A (iterate A b 0 l).p) (iterate A b 0 l).p) :=
    fun l hl => by simpa using hpos l (by omega)
  have hq := energyFunctional_iterate_succ_of_pos_prefix b (0 : E) hAs (i := J)
    fun l hl => hposre l (by omega)
  simp only [RCLike.re_to_real] at hq
  have hc : 0 < inner ℝ (A (iterate A b 0 J).p) (iterate A b 0 J).p := hpos J le_rfl
  have hac : alpha A (iterate A b 0 J) * inner ℝ (A (iterate A b 0 J).p) (iterate A b 0 J).p =
      ‖(iterate A b 0 J).r‖ ^ 2 := by
    rw [alpha, div_mul_cancel₀ _ hc.ne', real_inner_self_eq_norm_sq]
  have horth : inner ℝ (iterate A b 0 J).r (iterate A b 0 (J + 1)).r = 0 :=
    inner_residual_eq_zero_of_pos_prefix b (0 : E) hAs hposre (Nat.le_succ J) le_rfl
      (Nat.ne_of_lt (Nat.lt_succ_self J))
  have h1 : ‖(iterate A b 0 J).r‖ ^ 2 ≤
      ‖(iterate A b 0 J).r - (iterate A b 0 (J + 1)).r‖ ^ 2 := by
    rw [norm_sub_sq_real, horth]
    nlinarith [sq_nonneg ‖(iterate A b 0 (J + 1)).r‖]
  rw [← alpha_smul_apply_direction, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
  set a := alpha A (iterate A b 0 J)
  set c := inner ℝ (A (iterate A b 0 J).p) (iterate A b 0 J).p
  set R := ‖(iterate A b 0 J).r‖
  set P := ‖(iterate A b 0 J).p‖
  have hF1 : R ^ 2 ≤ a ^ 2 * (L ^ 2 * P ^ 2) := by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg a))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hAp 2
  rw [hq, sub_sub_cancel, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : ε * c * R ^ 2 ≤ L ^ 2 * (a * c) ^ 2 := by
    rcases le_or_gt 0 ε with he | he
    · calc ε * c * R ^ 2 ≤ ε * c * (a ^ 2 * (L ^ 2 * P ^ 2)) :=
            mul_le_mul_of_nonneg_left hF1 (by positivity)
        _ = c * (a ^ 2 * L ^ 2) * (ε * P ^ 2) := by ring
        _ ≤ c * (a ^ 2 * L ^ 2) * c := mul_le_mul_of_nonneg_left hpJ (by positivity)
        _ = L ^ 2 * (a * c) ^ 2 := by ring
    · nlinarith [mul_nonneg hc.le (sq_nonneg R), sq_nonneg (L * (a * c))]
  rw [hac] at key
  nlinarith [key]

/-- **The initial gap is bounded by the residuals.** Let $A$ be symmetric on a real inner product
space, $b \in E$, $\varepsilon > 0$, and run CG from $x_0 = 0$. Suppose that
$\langle A p_i, p_i \rangle > 0$ and $\varepsilon \|p_i\|^2 \le \langle A p_i, p_i \rangle$ for all
$i \le J$, and that $\varphi(0) - \langle r_0, x_{J+1} \rangle + \frac{\varepsilon}{2}
\|x_{J+1}\|^2 \le \varphi(x_{J+1})$. Then
$$\varphi(0) - \varphi(x_{J+1}) + \tfrac{\varepsilon}{2} \|x_{J+1}\|^2 \le \|r_0\| \Big(
  \frac{1}{\varepsilon} \sum_{i=0}^{J} \|r_i\| \Big),$$
where $\varphi$ is `energyFunctional A b`. This is (75) of [royer2020newton]. -/
theorem energyFunctional_zero_sub_add_le_sum (hAs : A.IsSymmetric) (hε : 0 < ε) {J : ℕ}
    (hpos : ∀ i ≤ J, 0 < inner ℝ (A (iterate A b 0 i).p) (iterate A b 0 i).p)
    (hp : ∀ i ≤ J, ε * ‖(iterate A b 0 i).p‖ ^ 2 ≤
      inner ℝ (A (iterate A b 0 i).p) (iterate A b 0 i).p)
    (h0 : energyFunctional A b 0 - inner ℝ (iterate A b 0 0).r (iterate A b 0 (J + 1)).x +
      ε / 2 * ‖(iterate A b 0 (J + 1)).x‖ ^ 2 ≤ energyFunctional A b (iterate A b 0 (J + 1)).x) :
    energyFunctional A b 0 - energyFunctional A b (iterate A b 0 (J + 1)).x +
        ε / 2 * ‖(iterate A b 0 (J + 1)).x‖ ^ 2 ≤
      ‖(iterate A b 0 0).r‖ * (1 / ε * ∑ i ∈ Finset.range (J + 1), ‖(iterate A b 0 i).r‖) := by
  set w := (iterate A b 0 (J + 1)).x with hw
  have hposre : ∀ l < J + 1,
      0 < RCLike.re (inner ℝ (A (iterate A b 0 l).p) (iterate A b 0 l).p) :=
    fun l hl => by simpa using hpos l (by omega)
  have hw' : ‖w‖ ≤ 1 / ε * ∑ i ∈ Finset.range (J + 1), ‖(iterate A b 0 i).r‖ := by
    have hsum := iterate_x_sub_iterate_x_eq_sum (A := A) b (0 : E) (Nat.zero_le (J + 1))
    simp only [iterate_zero, init_x, sub_zero, ← hw] at hsum
    rw [hsum, ← Finset.range_eq_Ico, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk : k ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h3 := norm_residual_le_norm_direction_of_pos_prefix b (0 : E) hAs (k := J)
      (fun l hl => hposre l (by omega)) hk
    have hc := hpos k hk
    have hF2 := hp k hk
    have hac : alpha A (iterate A b 0 k) * inner ℝ (A (iterate A b 0 k).p) (iterate A b 0 k).p =
        ‖(iterate A b 0 k).r‖ ^ 2 := by
      rw [alpha, div_mul_cancel₀ _ hc.ne', real_inner_self_eq_norm_sq]
    have hα0 : 0 ≤ alpha A (iterate A b 0 k) := by
      rw [alpha, real_inner_self_eq_norm_sq]
      exact div_nonneg (sq_nonneg _) hc.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0, one_div, ← div_eq_inv_mul,
      le_div_iff₀ hε]
    set a := alpha A (iterate A b 0 k)
    set c := inner ℝ (A (iterate A b 0 k).p) (iterate A b 0 k).p
    set R := ‖(iterate A b 0 k).r‖
    set P := ‖(iterate A b 0 k).p‖
    have hR : 0 ≤ R := norm_nonneg _
    -- `a P ε ≤ R` follows from `a c = R²`, `ε P² ≤ c` and `R ≤ P`.
    have : a * P * ε * c ≤ R * c := by
      calc a * P * ε * c = a * c * (ε * P) := by ring
        _ = R ^ 2 * (ε * P) := by rw [hac]
        _ ≤ R * P * (ε * P) := by
          have := mul_le_mul_of_nonneg_left h3 hR
          nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ ε * P)]
        _ = R * (ε * P ^ 2) := by ring
        _ ≤ R * c := mul_le_mul_of_nonneg_left hF2 hR
    exact le_of_mul_le_mul_right this hc
  have hb : inner ℝ (iterate A b 0 0).r w ≤ ‖(iterate A b 0 0).r‖ * ‖w‖ :=
    real_inner_le_norm _ _
  have := mul_le_mul_of_nonneg_left hw' (norm_nonneg (iterate A b 0 0).r)
  linarith

/-- **Residual bound under strong convexity along the CG iterates.** Let $A$ be symmetric on a
real inner product space, $b \in E$, and run CG from $x_0 = 0$. Let $\varepsilon > 0$, $L > 0$,
$\tau \in [0, 1]$ with $(1 - \tau)^2 \le \varepsilon / L$, and $J \in \mathbb{N}$. Assume

* $\varepsilon \|p_i\|^2 \le \langle A p_i, p_i \rangle$ for all $i \le J$;
* $\langle A r_i, r_i \rangle \le L \|r_i\|^2$ for all $i < J$, and $\|A p_J\| \le L \|p_J\|$;
* $\varepsilon \|x_{J+1} - x_i\|^2 \le \langle A (x_{J+1} - x_i), x_{J+1} - x_i \rangle$ for all
  $i < J$.

Then
$$\frac{\varepsilon}{2 L^2} \|r_J\|^2 \le \tau^J \|r_0\| \Big(\frac{1}{\varepsilon}
  \sum_{i=0}^{J} \|r_i\|\Big).$$

The source assumes $\|\bar H r_i\| \le L \|r_i\|$ for $i \le J$; the quadratic-form bound for
$i < J$ suffices. The proof chains `CG.norm_residual_sq_le_energyFunctional_sub`,
`CG.energyFunctional_sub_le_pow_mul` and `CG.energyFunctional_zero_sub_add_le_sum`. This is
(72)–(75) of [royer2020newton]. -/
theorem norm_residual_sq_le_of_curvature_ge (hAs : A.IsSymmetric) {L : ℝ} (hε : 0 < ε)
    (hL : 0 < L) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hτ : (1 - τ) ^ 2 ≤ ε / L) {J : ℕ}
    (hp : ∀ i ≤ J, ε * ‖(iterate A b 0 i).p‖ ^ 2 ≤
      inner ℝ (A (iterate A b 0 i).p) (iterate A b 0 i).p)
    (hr : ∀ i < J,
      inner ℝ (A (iterate A b 0 i).r) (iterate A b 0 i).r ≤ L * ‖(iterate A b 0 i).r‖ ^ 2)
    (hAp : ‖A (iterate A b 0 J).p‖ ≤ L * ‖(iterate A b 0 J).p‖)
    (hx : ∀ i < J, ε * ‖(iterate A b 0 (J + 1)).x - (iterate A b 0 i).x‖ ^ 2 ≤
      inner ℝ (A ((iterate A b 0 (J + 1)).x - (iterate A b 0 i).x))
        ((iterate A b 0 (J + 1)).x - (iterate A b 0 i).x)) :
    ε / (2 * L ^ 2) * ‖(iterate A b 0 J).r‖ ^ 2 ≤
      τ ^ J * ‖(iterate A b 0 0).r‖ *
        (1 / ε * ∑ i ∈ Finset.range (J + 1), ‖(iterate A b 0 i).r‖) := by
  by_cases hrJ : (iterate A b 0 J).r = 0
  · rw [hrJ, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hpos := inner_apply_direction_pos_of_curvature_ge b hAs hε hp hrJ
  have h60 := fun i (hi : i ≤ J) =>
    le_energyFunctional_iterate_of_curvature_ge b hAs (hp J le_rfl) hx hi
  have h73 := energyFunctional_sub_le_pow_mul b hAs hε hL hτ0 hτ1 hτ
    (fun i hi => hpos i hi.le) hr fun i hi => h60 i hi.le
  have h74 := norm_residual_sq_le_energyFunctional_sub b hAs hL hpos (hp J le_rfl) hAp
  have h0 := h60 0 (Nat.zero_le J)
  simp only [iterate_zero, init_x, sub_zero] at h0
  have h75 := energyFunctional_zero_sub_add_le_sum b hAs hε hpos hp (by simpa using h0)
  calc ε / (2 * L ^ 2) * ‖(iterate A b 0 J).r‖ ^ 2
      ≤ _ := h74
    _ ≤ _ := h73
    _ ≤ τ ^ J * (‖(iterate A b 0 0).r‖ *
        (1 / ε * ∑ i ∈ Finset.range (J + 1), ‖(iterate A b 0 i).r‖)) :=
      mul_le_mul_of_nonneg_left h75 (pow_nonneg hτ0 J)
    _ = _ := by ring

/-- **Slow residual decay certifies low curvature.** Assume the hypotheses of
`CG.norm_residual_sq_le_of_curvature_ge` with $\tau \in [0, 1)$, and let $c \in \mathbb{R}$ be such
that
$$\|r_i\| \le c\, \tau^{i/2} \|r_0\| \quad (i < J), \qquad c\, \tau^{J/2} \|r_0\| \le \|r_J\|.$$
Then
$$\|r_J\| \le \frac{2 L^2}{\varepsilon^2} \, \frac{\tau^{J/2}}{1 - \sqrt\tau} \, \|r_0\|.$$

Here $\tau^{i/2}$ is $(\sqrt\tau)^i$. Capped CG applies this with $c = \sqrt T$, where
$\sqrt T = \frac{2 L^2}{\varepsilon^2 (1 - \sqrt\tau)}$, to contradict a residual that violates
the expected decay $\|r_J\| \le \sqrt T \tau^{J/2} \|r_0\|$ while all the curvature hypotheses
hold. This is (76)–(77) of [royer2020newton]. -/
theorem norm_residual_le_of_curvature_ge (hAs : A.IsSymmetric) {L : ℝ} (hε : 0 < ε)
    (hL : 0 < L) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hτ : (1 - τ) ^ 2 ≤ ε / L) {J : ℕ}
    (hp : ∀ i ≤ J, ε * ‖(iterate A b 0 i).p‖ ^ 2 ≤
      inner ℝ (A (iterate A b 0 i).p) (iterate A b 0 i).p)
    (hr : ∀ i < J,
      inner ℝ (A (iterate A b 0 i).r) (iterate A b 0 i).r ≤ L * ‖(iterate A b 0 i).r‖ ^ 2)
    (hAp : ‖A (iterate A b 0 J).p‖ ≤ L * ‖(iterate A b 0 J).p‖)
    (hx : ∀ i < J, ε * ‖(iterate A b 0 (J + 1)).x - (iterate A b 0 i).x‖ ^ 2 ≤
      inner ℝ (A ((iterate A b 0 (J + 1)).x - (iterate A b 0 i).x))
        ((iterate A b 0 (J + 1)).x - (iterate A b 0 i).x))
    {c : ℝ} (hdec : ∀ i < J, ‖(iterate A b 0 i).r‖ ≤ c * √τ ^ i * ‖(iterate A b 0 0).r‖)
    (hslow : c * √τ ^ J * ‖(iterate A b 0 0).r‖ ≤ ‖(iterate A b 0 J).r‖) :
    ‖(iterate A b 0 J).r‖ ≤
      2 * L ^ 2 / ε ^ 2 * (√τ ^ J / (1 - √τ)) * ‖(iterate A b 0 0).r‖ := by
  have hmain := norm_residual_sq_le_of_curvature_ge b hAs hε hL hτ0 hτ1.le hτ hp hr hAp hx
  set s := √τ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg τ
  have hs1 : s < 1 := by rw [hs, Real.sqrt_lt' one_pos]; simpa using hτ1
  have hsτ : τ = s ^ 2 := (Real.sq_sqrt hτ0).symm
  set R := ‖(iterate A b 0 J).r‖ with hR
  set R0 := ‖(iterate A b 0 0).r‖
  -- (76): `‖r_i‖ ≤ τ^{(i - J)/2} ‖r_J‖`, summed.
  have hterm : ∀ i ∈ Finset.range (J + 1), s ^ J * ‖(iterate A b 0 i).r‖ ≤ s ^ i * R := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) with hi | rfl
    · calc s ^ J * ‖(iterate A b 0 i).r‖ ≤ s ^ J * (c * s ^ i * R0) :=
            mul_le_mul_of_nonneg_left (hdec i hi) (pow_nonneg hs0 J)
        _ = s ^ i * (c * s ^ J * R0) := by ring
        _ ≤ s ^ i * R := mul_le_mul_of_nonneg_left hslow (pow_nonneg hs0 i)
    · exact le_rfl
  have hgeom : ∑ i ∈ Finset.range (J + 1), s ^ i ≤ 1 / (1 - s) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := J + 1) hs0 hs1
    rwa [← Finset.range_eq_Ico, pow_zero] at this
  have hsum : s ^ J * ∑ i ∈ Finset.range (J + 1), ‖(iterate A b 0 i).r‖ ≤ R / (1 - s) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, div_eq_mul_one_div, mul_comm R]
    exact mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  -- Combine with (75) and divide by `‖r_J‖`.
  have hτJ : τ ^ J = s ^ J * s ^ J := by rw [hsτ, ← pow_mul, ← pow_add]; ring_nf
  have hK : ε / (2 * L ^ 2) * R ^ 2 ≤ s ^ J * R0 / ε * (R / (1 - s)) := by
    calc ε / (2 * L ^ 2) * R ^ 2 ≤ _ := hmain
      _ = s ^ J * R0 / ε * (s ^ J * ∑ i ∈ Finset.range (J + 1), ‖(iterate A b 0 i).r‖) := by
        rw [hτJ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  rcases (norm_nonneg (iterate A b 0 J).r).eq_or_lt with h0 | hpos
  · have : R = 0 := by rw [hR]; exact h0.symm
    rw [this]
    positivity
  · set K := s ^ J * R0 / (ε * (1 - s)) with hKdef
    have h3 : ε / (2 * L ^ 2) * R ≤ K := by
      refine le_of_mul_le_mul_right ?_ hpos
      calc ε / (2 * L ^ 2) * R * R = ε / (2 * L ^ 2) * R ^ 2 := by ring
        _ ≤ _ := hK
        _ = K * R := by rw [hKdef]; field_simp
    calc R = 2 * L ^ 2 / ε * (ε / (2 * L ^ 2) * R) := by field_simp
      _ ≤ 2 * L ^ 2 / ε * K := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [hKdef]; field_simp

end CG
