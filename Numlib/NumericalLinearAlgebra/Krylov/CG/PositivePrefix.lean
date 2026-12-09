/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.CG

/-!
# The conjugate gradient method with a positive curvature prefix

Let $A$ be a symmetric, possibly indefinite operator on an inner product space $E$ over
$\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, let $b, x_0 \in E$, and let $x_k$, $r_k = b - A x_k$
and $p_k$ be the iterates, residuals and directions of the conjugate gradient method `CG.iterate`.
This module studies CG as long as every direction met so far has positive curvature:
$$\operatorname{Re} \langle A p_l, p_l \rangle > 0 \quad \text{for all } l < k,$$
the *positive prefix* hypothesis. This is the regime of Newton-CG methods that run CG on a Hessian
that may be indefinite and stop at the first direction of nonpositive curvature
([steihaug1983conjugate]; [royer2020newton], Appendix A). Under this hypothesis CG keeps all the
properties that it has for a positive definite $A$, collected in Lemma 7 of [royer2020newton]: the
directions are $A$-conjugate, $\|r_i\| \le \|p_i\|$,
$p_i = \sum_{k \le i} (\|r_i\|^2 / \|r_k\|^2) r_k$, $\operatorname{Re} \langle A r_i, r_i
\rangle \ge \operatorname{Re} \langle A p_i, p_i \rangle$, and the energy functional
$\varphi(x) = \frac12 \operatorname{Re} \langle A x, x \rangle - \operatorname{Re} \langle b, x
\rangle$ (the quadratic $q$ of [royer2020newton]) decreases by
$\|r_i\|^4 / (2 \operatorname{Re} \langle A p_i, p_i \rangle)$ at each step. The module also
proves the closed forms
of Lemma 8 of [royer2020newton] for the curvature and the length of $x_{j+1} - x_i$, and
Theorem 5 of [royer2020newton]: started at $x_0 = 0$, CG meets its first direction of nonpositive
curvature exactly at the first Krylov subspace $\mathcal{K}_{J+1}(A, b)$ that contains a nonzero
vector of nonpositive curvature.

## Main results

* `CG.inner_apply_direction_eq_zero_of_pos_prefix`: the directions $p_0, \dots, p_k$ are
  $A$-conjugate (Lemma 7, Property 5).
* `CG.norm_residual_le_norm_direction_of_pos_prefix`: $\|r_i\| \le \|p_i\|$ (Property 3).
* `CG.direction_eq_sum_residual_of_pos_prefix`: $p_i = \sum_{k \le i} (\|r_i\|^2 / \|r_k\|^2) r_k$
  (Property 6).
* `CG.energyFunctional_iterate_succ_of_pos_prefix`: $\varphi(x_{i+1}) = \varphi(x_i) -
  \|r_i\|^4 / (2 \operatorname{Re} \langle A p_i, p_i \rangle)$ (Property 7).
* `CG.inner_apply_residual_ge_of_pos_prefix`: $\operatorname{Re} \langle A r_i, r_i \rangle \ge
  \operatorname{Re} \langle A p_i, p_i \rangle$ (Property 8).
* `CG.residual_eq_zero_of_finrank_le_of_pos_prefix`: $r_k = 0$ once $k \ge \dim E$ (Property 2).
* `LinearMap.inner_apply_sum_smul_of_conjugate`: the quadratic form of $A$ is diagonal on an
  $A$-conjugate family.
* `CG.inner_apply_iterate_sub_eq_sum`, `CG.norm_iterate_sub_sq_eq_sum`: the closed forms of
  $\langle A (x_{j+1} - x_i), x_{j+1} - x_i \rangle$ and $\|x_{j+1} - x_i\|^2$ (Lemma 8).
* `CG.inner_apply_pos_of_mem_subspace_of_pos_prefix`: a positive prefix up to step $t$ makes $A$
  positive definite on $\mathcal{K}_{t+1}(A, r_0)$.
* `CG.inner_apply_direction_nonpos_of_isLeast`: CG detects nonpositive curvature at the first
  Krylov subspace that contains it (Theorem 5).

## Implementation notes

* The residual of the library is $r_k = b - A x_k$, and $p_0 = r_0$. [royer2020newton] runs CG on
  $\bar H y = -g$ with the residual $g + \bar H y$, so its $r_k$ is the negative of the library
  residual for $b = -g$, while its $y_k$ and $p_k$ are the library $x_k$ (with $x_0 = 0$) and
  $p_k$. The signs in Properties 4 and 6 differ accordingly.
* All results hold over `RCLike` and use real parts, like the positive-prefix results of
  `Numlib.NumericalLinearAlgebra.Krylov.CG` (`CG.span_direction_eq_of_pos_prefix`,
  `CG.isGalerkinIterate_of_pos_prefix`, `CG.inner_residual_eq_zero_of_pos_prefix`,
  `CG.inner_residual_direction_self_of_pos_prefix`, which is Property 4, and
  `CG.inner_residual_direction_eq_of_pos_prefix`). For a symmetric $A$ the step length
  $\alpha_k$ is real (`CG.alpha_iterate_eq_ofReal`); Lemma 8 uses $\operatorname{Re} \alpha_k$,
  as `CG.energyNorm_error_sq_eq_sum` does.
* The quadratic $q$ of [royer2020newton] is the energy functional `energyFunctional A b` of
  `Numlib.Analysis.InnerProductSpace.Energy`.
-/

open Krylov

namespace CG

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {A : E →ₗ[𝕜] E} (b x₀ : E)

/-- A direction of positive curvature is nonzero: if $\operatorname{Re} \langle A p_k, p_k \rangle
> 0$, then $p_k \neq 0$. -/
theorem direction_ne_zero_of_re_inner_apply_pos {k : ℕ}
    (h : 0 < RCLike.re (inner 𝕜 (A (iterate A b x₀ k).p) (iterate A b x₀ k).p)) :
    (iterate A b x₀ k).p ≠ 0 := by
  intro hp
  rw [hp, map_zero, inner_zero_left, map_zero] at h
  exact lt_irrefl 0 h

/-- If $\operatorname{Re} \langle A p_k, p_k \rangle > 0$, then $r_k \neq 0$, because $r_k = 0$
forces $p_k = 0$. -/
theorem residual_ne_zero_of_re_inner_apply_pos {k : ℕ}
    (h : 0 < RCLike.re (inner 𝕜 (A (iterate A b x₀ k).p) (iterate A b x₀ k).p)) :
    (iterate A b x₀ k).r ≠ 0 := fun hr =>
  direction_ne_zero_of_re_inner_apply_pos b x₀ h (direction_eq_zero_of_residual_eq_zero A b x₀ hr)

/-- If $\operatorname{Re} \langle A p_k, p_k \rangle > 0$, then the step length $\alpha_k$ is
nonzero. -/
theorem alpha_ne_zero_of_re_inner_apply_pos {k : ℕ}
    (h : 0 < RCLike.re (inner 𝕜 (A (iterate A b x₀ k).p) (iterate A b x₀ k).p)) :
    alpha A (iterate A b x₀ k) ≠ 0 := by
  refine div_ne_zero (inner_self_ne_zero.2 (residual_ne_zero_of_re_inner_apply_pos b x₀ h)) ?_
  intro h0
  rw [h0, map_zero] at h
  exact lt_irrefl 0 h

/-- The direction coefficient is real: $\beta_k = \|r_{k+1}\|^2 / \|r_k\|^2$, with the value $0$
when $r_k = 0$. This holds for every operator $A$. -/
theorem beta_iterate_eq_ofReal (k : ℕ) : beta A (iterate A b x₀ k) =
    ((‖(iterate A b x₀ (k + 1)).r‖ ^ 2 / ‖(iterate A b x₀ k).r‖ ^ 2 : ℝ) : 𝕜) := by
  rw [beta_iterate, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  push_cast
  ring

/-- **Conjugacy of the directions under a positive prefix.** Let $A$ be symmetric, let
$b, x_0 \in E$, and suppose that $\operatorname{Re} \langle A p_l, p_l \rangle > 0$ for all
$l < k$. Then the directions up to step $k$ are $A$-conjugate: for $i, j \le k$ with $i \neq j$,
$$\langle A p_i, p_j \rangle = 0.$$
This is Lemma 7, Property 5 of [royer2020newton].

For a coercive $A$ this is `CG.inner_apply_direction_eq_zero`. -/
theorem inner_apply_direction_eq_zero_of_pos_prefix (hAs : A.IsSymmetric) {k : ℕ}
    (hpos : ∀ j < k, 0 < RCLike.re (inner 𝕜 (A (iterate A b x₀ j).p) (iterate A b x₀ j).p))
    {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (h : i ≠ j) :
    inner 𝕜 (A (iterate A b x₀ i).p) (iterate A b x₀ j).p = 0 := by
  have key : ∀ i j, j < i → i ≤ k →
      inner 𝕜 (iterate A b x₀ i).p (A (iterate A b x₀ j).p) = 0 := by
    intro i j hji hik
    have h1 := inner_residual_direction_eq_of_pos_prefix b x₀ hAs hpos (le_of_lt hji) hik
    have h2 := inner_residual_direction_eq_of_pos_prefix b x₀ hAs hpos
      (show j + 1 ≤ i by omega) hik
    have h3 : alpha A (iterate A b x₀ j) *
        inner 𝕜 (iterate A b x₀ i).p (A (iterate A b x₀ j).p) = 0 := by
      rw [← inner_smul_right, alpha_smul_apply_direction, inner_sub_right,
        ← inner_conj_symm _ (iterate A b x₀ j).r, h1,
        ← inner_conj_symm _ (iterate A b x₀ (j + 1)).r, h2, sub_self]
    exact (mul_eq_zero.1 h3).resolve_left
      (alpha_ne_zero_of_re_inner_apply_pos b x₀ (hpos j (by omega)))
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [← inner_conj_symm, key j i h' hj, map_zero]
  · rw [hAs]
    exact key i j h' hi

/-- Let $A$ be symmetric, and suppose that $\operatorname{Re} \langle A p_l, p_l \rangle > 0$
for all $l < k$. Then for every $i \le k$,
$$\|r_i\| \le \|p_i\|.$$
This is Lemma 7, Property 3 of [royer2020newton].

It follows from Property 4 (`CG.inner_residual_direction_self_of_pos_prefix`) by the
Cauchy–Schwarz inequality. -/
theorem norm_residual_le_norm_direction_of_pos_prefix (hAs : A.IsSymmetric) {k : ℕ}
    (hpos : ∀ j < k, 0 < RCLike.re (inner 𝕜 (A (iterate A b x₀ j).p) (iterate A b x₀ j).p))
    {i : ℕ} (hi : i ≤ k) : ‖(iterate A b x₀ i).r‖ ≤ ‖(iterate A b x₀ i).p‖ := by
  have hd := inner_residual_direction_self_of_pos_prefix b x₀ hAs (k := i)
    fun j hj => hpos j (by omega)
  have h1 : ‖(iterate A b x₀ i).r‖ ^ 2 =
      RCLike.re (inner 𝕜 (iterate A b x₀ i).r (iterate A b x₀ i).p) := by
    rw [hd, inner_self_eq_norm_sq]
  have h2 : RCLike.re (inner 𝕜 (iterate A b x₀ i).r (iterate A b x₀ i).p) ≤
      ‖(iterate A b x₀ i).r‖ * ‖(iterate A b x₀ i).p‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  nlinarith [norm_nonneg (iterate A b x₀ i).r, norm_nonneg (iterate A b x₀ i).p]

private theorem smul_self_div_self (v : E) : ((‖v‖ ^ 2 / ‖v‖ ^ 2 : ℝ) : 𝕜) • v = v := by
  by_cases hv : v = 0
  · rw [hv, smul_zero]
  · rw [div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hv)), RCLike.ofReal_one, one_smul]

/-- Let $A$ be an operator on $E$ and $b, x_0 \in E$, and suppose that the CG residuals satisfy
$r_k \neq 0$ for all $k < i$. Then
$$p_i = \sum_{k=0}^{i} \frac{\|r_i\|^2}{\|r_k\|^2} r_k.$$
This holds for every operator $A$; the term $k = i$ is $r_i$, also when $r_i = 0$. -/
theorem direction_eq_sum_residual_of_ne_zero {i : ℕ}
    (hr : ∀ k < i, (iterate A b x₀ k).r ≠ 0) :
    (iterate A b x₀ i).p = ∑ k ∈ Finset.range (i + 1),
      ((‖(iterate A b x₀ i).r‖ ^ 2 / ‖(iterate A b x₀ k).r‖ ^ 2 : ℝ) : 𝕜) •
        (iterate A b x₀ k).r := by
  induction i with
  | zero => simp only [zero_add, Finset.range_one, Finset.sum_singleton, smul_self_div_self,
      direction_zero]
  | succ i ih =>
    have hri : ‖(iterate A b x₀ i).r‖ ≠ 0 := norm_ne_zero_iff.2 (hr i (by omega))
    rw [Finset.sum_range_succ, smul_self_div_self, iterate_succ_p,
      ih fun k hk => hr k (by omega), Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [beta_iterate_eq_ofReal, smul_smul, ← RCLike.ofReal_mul]
    congr 2
    field_simp

/-- Let $A$ be an operator on $E$ and $b, x_0 \in E$, and suppose that $\operatorname{Re}
\langle A p_l, p_l \rangle > 0$ for all $l < i$. Then the direction $p_i$ is a combination of the
residuals:
$$p_i = \sum_{k=0}^{i} \frac{\|r_i\|^2}{\|r_k\|^2} r_k.$$
This is Lemma 7, Property 6 of [royer2020newton]. It holds for every operator $A$ that satisfies the
hypothesis.

The source has $p_i = -\sum_{k \le i} (\|r_i\|^2 / \|r_k\|^2) r_k$, because its residual is the
negative of the library residual. The hypothesis makes $r_k \neq 0$ for $k < i$, and the term
$k = i$ is $r_i$ also when $r_i = 0$, by the Lean convention $0 / 0 = 0$. The coefficients are real
numbers cast to $\mathbb{K}$. -/
theorem direction_eq_sum_residual_of_pos_prefix {i : ℕ}
    (hpos : ∀ j < i, 0 < RCLike.re (inner 𝕜 (A (iterate A b x₀ j).p) (iterate A b x₀ j).p)) :
    (iterate A b x₀ i).p = ∑ k ∈ Finset.range (i + 1),
      ((‖(iterate A b x₀ i).r‖ ^ 2 / ‖(iterate A b x₀ k).r‖ ^ 2 : ℝ) : 𝕜) •
        (iterate A b x₀ k).r :=
  direction_eq_sum_residual_of_ne_zero b x₀ fun k hk =>
    residual_ne_zero_of_re_inner_apply_pos b x₀ (hpos k hk)

/-- Let $A$ be symmetric, and suppose that $\operatorname{Re} \langle A p_l, p_l \rangle > 0$
for all $l < i$. Then
$$\operatorname{Re} \langle A p_i, p_i \rangle \le \operatorname{Re} \langle A r_i, r_i \rangle.$$
This is Lemma 7, Property 8 of [royer2020newton].

The idea: $r_i = p_i - \beta_{i-1} p_{i-1}$ with $\beta_{i-1}$ real, and the cross terms vanish
by conjugacy. -/
theorem inner_apply_residual_ge_of_pos_prefix (hAs : A.IsSymmetric) {i : ℕ}
    (hpos : ∀ j < i, 0 < RCLike.re (inner 𝕜 (A (iterate A b x₀ j).p) (iterate A b x₀ j).p)) :
    RCLike.re (inner 𝕜 (A (iterate A b x₀ i).p) (iterate A b x₀ i).p) ≤
      RCLike.re (inner 𝕜 (A (iterate A b x₀ i).r) (iterate A b x₀ i).r) := by
  cases i with
  | zero => rw [direction_zero]
  | succ m =>
    set c : ℝ := ‖(iterate A b x₀ (m + 1)).r‖ ^ 2 / ‖(iterate A b x₀ m).r‖ ^ 2
    have hr : (iterate A b x₀ (m + 1)).r =
        (iterate A b x₀ (m + 1)).p - (c : 𝕜) • (iterate A b x₀ m).p := by
      rw [iterate_succ_p, ← beta_iterate_eq_ofReal]; abel
    have h1 := inner_apply_direction_eq_zero_of_pos_prefix b x₀ hAs hpos le_rfl
      (Nat.le_succ m) (Nat.succ_ne_self m)
    have h2 := inner_apply_direction_eq_zero_of_pos_prefix b x₀ hAs hpos
      (Nat.le_succ m) le_rfl (Nat.succ_ne_self m).symm
    rw [hr, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, h1, h2, RCLike.conj_ofReal]
    simp only [mul_zero, sub_zero, zero_sub, sub_neg_eq_add, map_add, RCLike.re_ofReal_mul]
    nlinarith [hpos m (by omega), sq_nonneg c]

/-- The CG iterate moves along the directions: for $i \le m$,
$$x_m - x_i = \sum_{k=i}^{m-1} \alpha_k p_k.$$
This holds for every operator $A$. -/
theorem iterate_x_sub_iterate_x_eq_sum {i m : ℕ} (him : i ≤ m) :
    (iterate A b x₀ m).x - (iterate A b x₀ i).x =
      ∑ k ∈ Finset.Ico i m, alpha A (iterate A b x₀ k) • (iterate A b x₀ k).p := by
  induction m, him using Nat.le_induction with
  | base => simp
  | succ m him ih =>
    rw [Finset.sum_Ico_succ_top him, ← ih, iterate_succ_x]
    abel

/-- **The quadratic form on an $A$-conjugate family is diagonal.** Let $A$ be a linear operator on
$E$, let $s$ be a finite index set, and let $(v_i)_{i \in s}$ be $A$-conjugate:
$\langle A v_i, v_j \rangle = 0$ for $i \neq j$ in $s$. Then for all scalars $(c_i)_{i \in s}$,
$$\Big\langle A \sum_{i \in s} c_i v_i, \sum_{j \in s} c_j v_j \Big\rangle
  = \sum_{i \in s} \overline{c_i} c_i \langle A v_i, v_i \rangle.$$
With $A$ the identity, this is the Pythagorean theorem for an orthogonal family. -/
theorem _root_.LinearMap.inner_apply_sum_smul_of_conjugate {ι : Type*} (s : Finset ι) (v : ι → E)
    (c : ι → 𝕜)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner 𝕜 (A (v i)) (v j) = 0) :
    inner 𝕜 (A (∑ i ∈ s, c i • v i)) (∑ j ∈ s, c j • v j) =
      ∑ i ∈ s, (starRingEnd 𝕜) (c i) * c i * inner 𝕜 (A (v i)) (v i) := by
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [map_smul, inner_smul_left, inner_smul_right]
    ring
  · intro j hj hji
    rw [map_smul, inner_smul_left, inner_smul_right, h i hi j hj (Ne.symm hji), mul_zero,
      mul_zero]
  · intro hi'
    exact absurd hi hi'

/-- **A positive prefix certifies positivity on the Krylov subspace.** Let $A$ be symmetric, let
$b, x_0 \in E$ and $r_0 = b - A x_0$, and suppose that $\operatorname{Re} \langle A p_l, p_l
\rangle > 0$ for all $l \le t$. Then $A$ is positive definite on $\mathcal{K}_{t+1}(A, r_0)$:
for every nonzero $z \in \mathcal{K}_{t+1}(A, r_0)$,
$$\operatorname{Re} \langle A z, z \rangle > 0.$$
This is the argument in the proofs of Theorem 5 and of Corollary 3(b) of [royer2020newton].

The Krylov subspace is `Krylov.subspace A (b - A x₀) (t + 1)`. The idea: in the conjugate basis
$p_0, \dots, p_t$ the quadratic form of $A$ is diagonal with positive entries. -/
theorem inner_apply_pos_of_mem_subspace_of_pos_prefix (hAs : A.IsSymmetric) {t : ℕ}
    (hpos : ∀ j ≤ t, 0 < RCLike.re (inner 𝕜 (A (iterate A b x₀ j).p) (iterate A b x₀ j).p))
    {z : E} (hz : z ∈ subspace A (b - A x₀) (t + 1)) (hz0 : z ≠ 0) :
    0 < RCLike.re (inner 𝕜 (A z) z) := by
  have hpos' : ∀ j < t, 0 < RCLike.re (inner 𝕜 (A (iterate A b x₀ j).p) (iterate A b x₀ j).p) :=
    fun j hj => hpos j hj.le
  rw [← span_direction_eq_of_pos_prefix b x₀ hpos'] at hz
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 hz
  rw [LinearMap.inner_apply_sum_smul_of_conjugate Finset.univ
    (fun i : Fin (t + 1) => (iterate A b x₀ i).p) c
    fun i _ j _ hij => inner_apply_direction_eq_zero_of_pos_prefix b x₀ hAs hpos'
      (Nat.lt_succ_iff.1 i.2) (Nat.lt_succ_iff.1 j.2) (Fin.val_ne_of_ne hij)]
  simp only [RCLike.conj_mul, map_sum]
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz0 (by simp [hc])
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · rw [← RCLike.ofReal_pow, RCLike.re_ofReal_mul]
    exact mul_nonneg (by positivity) (hpos j (Nat.lt_succ_iff.1 j.2)).le
  · rw [← RCLike.ofReal_pow, RCLike.re_ofReal_mul]
    exact mul_pos (by positivity) (hpos i (Nat.lt_succ_iff.1 i.2))

/-- **Finite termination under a positive prefix.** Let $A$ be symmetric, suppose that the full
Krylov space of $r_0 = b - A x_0$ is finite-dimensional, and that $\operatorname{Re} \langle A
p_l, p_l \rangle > 0$ for all $l < k$. If $k \ge \operatorname{grade}(A, r_0)$, then $r_k = 0$.

This is `CG.residual_eq_zero_of_grade_le` for a symmetric, possibly indefinite $A$. -/
theorem residual_eq_zero_of_grade_le_of_pos_prefix
    [FiniteDimensional 𝕜 (fullSubspace A (b - A x₀))] (hAs : A.IsSymmetric) {k : ℕ}
    (hpos : ∀ j < k, 0 < RCLike.re (inner 𝕜 (A (iterate A b x₀ j).p) (iterate A b x₀ j).p))
    (hk : grade A (b - A x₀) ≤ k) : (iterate A b x₀ k).r = 0 := by
  have horth := (isGalerkinIterate_of_pos_prefix b x₀ hAs hpos).orth
  rw [← residual_eq] at horth
  have hmem := residual_mem_subspace A b x₀ k
  rw [subspace_eq_of_grade_le A _ (hk.trans (Nat.le_succ k)),
    ← subspace_eq_of_grade_le A _ hk] at hmem
  exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 horth _ hmem)

/-- Let $E$ be finite-dimensional and $A$ symmetric, and suppose that $\operatorname{Re}
\langle A p_l, p_l \rangle > 0$ for all $l < k$, where $k \ge \dim E$. Then
$$r_k = 0.$$
This is the last sentence of Lemma 7, Property 2 of [royer2020newton]: CG that has run $n = \dim E$
steps with positive curvature has solved the system.

This specializes `CG.residual_eq_zero_of_grade_le_of_pos_prefix`, since the grade of $r_0$ is at
most $\dim E$. -/
theorem residual_eq_zero_of_finrank_le_of_pos_prefix [FiniteDimensional 𝕜 E]
    (hAs : A.IsSymmetric) {k : ℕ}
    (hpos : ∀ j < k, 0 < RCLike.re (inner 𝕜 (A (iterate A b x₀ j).p) (iterate A b x₀ j).p))
    (hk : Module.finrank 𝕜 E ≤ k) : (iterate A b x₀ k).r = 0 :=
  residual_eq_zero_of_grade_le_of_pos_prefix b x₀ hAs hpos
    ((grade_le_finrank A (b - A x₀)).trans hk)

/-- Let $A$ be symmetric, and suppose that $\operatorname{Re} \langle A p_l, p_l \rangle > 0$ for
all $l < k$. If $r_k \neq 0$, then $p_k \neq 0$, because $\langle r_k, p_k \rangle =
\|r_k\|^2$. -/
theorem direction_ne_zero_of_pos_prefix (hAs : A.IsSymmetric) {k : ℕ}
    (hpos : ∀ j < k, 0 < RCLike.re (inner 𝕜 (A (iterate A b x₀ j).p) (iterate A b x₀ j).p))
    (hr : (iterate A b x₀ k).r ≠ 0) : (iterate A b x₀ k).p ≠ 0 := by
  intro hp
  have hd := inner_residual_direction_self_of_pos_prefix b x₀ hAs hpos
  rw [hp, inner_zero_right] at hd
  exact hr (inner_self_eq_zero.1 hd.symm)

/-- **CG detects nonpositive curvature at the first Krylov subspace that contains it.** Let $A$
be symmetric, let $b \in E$ have a finite-dimensional full Krylov space
$\mathcal{K}_\infty(A, b)$ (for example, let $E$ be finite-dimensional), and run CG from
$x_0 = 0$. Let $J$ be the least $t \in \mathbb{N}$ such that some nonzero
$z \in \mathcal{K}_{t+1}(A, b)$ has $\operatorname{Re} \langle A z, z \rangle \le 0$. Then
$\operatorname{Re} \langle A p_i, p_i \rangle > 0$ and $r_i \neq 0$ for all $i < J$, and
$$r_J \neq 0, \qquad p_J \neq 0, \qquad \operatorname{Re} \langle A p_J, p_J \rangle \le 0.$$
This is Theorem 5 of [royer2020newton]: Algorithm 4 there, which stops at the first $j$ with
$\langle A p_j, p_j \rangle \le 0$ or $r_j = 0$, stops at $j = J$ with a direction of
nonpositive curvature.

The source writes $\mathcal{K}_t(b, \bar H)$ for the span of $b, \dots, \bar H^t b$, which is
`Krylov.subspace A b (t + 1)`, and assumes $\|b\| = 1$, which is not needed. The existence of
$J$ forces $b \neq 0$. The idea: a positive prefix up to $J$ would make $A$ positive definite on
$\mathcal{K}_{J+1}(A, b)$ (`CG.inner_apply_pos_of_mem_subspace_of_pos_prefix`). -/
theorem inner_apply_direction_nonpos_of_isLeast [FiniteDimensional 𝕜 (fullSubspace A b)]
    (hAs : A.IsSymmetric) {J : ℕ}
    (hJ : IsLeast {t : ℕ | ∃ z ∈ subspace A b (t + 1), z ≠ 0 ∧ RCLike.re (inner 𝕜 (A z) z) ≤ 0}
      J) :
    (∀ i < J, 0 < RCLike.re (inner 𝕜 (A (iterate A b 0 i).p) (iterate A b 0 i).p) ∧
        (iterate A b 0 i).r ≠ 0) ∧
      (iterate A b 0 J).r ≠ 0 ∧ (iterate A b 0 J).p ≠ 0 ∧
      RCLike.re (inner 𝕜 (A (iterate A b 0 J).p) (iterate A b 0 J).p) ≤ 0 := by
  have hb : b - A 0 = b := by rw [map_zero, sub_zero]
  obtain ⟨⟨z, hzK, hz0, hzA⟩, hleast⟩ := hJ
  -- No residual vanishes up to step `J`: otherwise the Krylov subspaces stagnate too early.
  have hres : ∀ t ≤ J, (iterate A b 0 t).r ≠ 0 := by
    intro t ht hr
    have hAx : A (iterate A b 0 t).x = b := by
      rw [residual_eq, sub_eq_zero] at hr
      exact hr.symm
    have : FiniteDimensional 𝕜 (fullSubspace A (b - A 0)) := by rw [hb]; infer_instance
    have hg := grade_le_of_apply_eq (iterate_sub_mem b 0 t) hAx
    rw [hb] at hg
    have hzt : z ∈ subspace A b t := by
      rw [subspace_eq_of_grade_le A b (hg.trans (by omega : t ≤ J + 1))] at hzK
      exact subspace_mono A b hg hzK
    rcases t with _ | s
    · rw [subspace_zero, Submodule.mem_bot] at hzt
      exact hz0 hzt
    · have := hleast ⟨z, hzt, hz0, hzA⟩
      omega
  -- A positive prefix and a nonzero residual give a direction in the Krylov subspace.
  have hdir : ∀ i ≤ J,
      (∀ j < i, 0 < RCLike.re (inner 𝕜 (A (iterate A b 0 j).p) (iterate A b 0 j).p)) →
        (iterate A b 0 i).p ≠ 0 ∧ (iterate A b 0 i).p ∈ subspace A b (i + 1) := by
    intro i hi hpos
    refine ⟨direction_ne_zero_of_pos_prefix b 0 hAs hpos (hres i hi), ?_⟩
    have := direction_mem_subspace A b 0 i
    rwa [hb] at this
  have hpos : ∀ i < J, 0 < RCLike.re (inner 𝕜 (A (iterate A b 0 i).p) (iterate A b 0 i).p) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      obtain ⟨hp0, hpK⟩ := hdir i hi.le fun j hj => ih j hj (hj.trans hi)
      by_contra hneg
      have := hleast ⟨_, hpK, hp0, not_lt.1 hneg⟩
      omega
  obtain ⟨hp0, -⟩ := hdir J le_rfl hpos
  refine ⟨fun i hi => ⟨hpos i hi, hres i hi.le⟩, hres J le_rfl, hp0, ?_⟩
  by_contra hneg
  have hpos' : ∀ j ≤ J, 0 < RCLike.re (inner 𝕜 (A (iterate A b 0 j).p) (iterate A b 0 j).p) :=
    fun j hj => (Nat.lt_or_eq_of_le hj).elim (hpos j) fun h => h ▸ not_le.1 hneg
  rw [← hb] at hzK
  exact absurd hzA (not_le.2 (inner_apply_pos_of_mem_subspace_of_pos_prefix b 0 hAs hpos' hzK hz0))

/-- For a symmetric $A$, the step length is real:
$$\alpha_k = \frac{\|r_k\|^2}{\operatorname{Re} \langle A p_k, p_k \rangle},$$
with the value $0$ when $\operatorname{Re} \langle A p_k, p_k \rangle = 0$. -/
theorem alpha_iterate_eq_ofReal (hAs : A.IsSymmetric) (k : ℕ) : alpha A (iterate A b x₀ k) =
    ((‖(iterate A b x₀ k).r‖ ^ 2 /
      RCLike.re (inner 𝕜 (A (iterate A b x₀ k).p) (iterate A b x₀ k).p) : ℝ) : 𝕜) := by
  rw [RCLike.ofReal_div, hAs.coe_re_inner_apply_self, RCLike.ofReal_pow,
    ← inner_self_eq_norm_sq_to_K, alpha]

/-- For a symmetric $A$, the step length is the real number $\operatorname{Re} \alpha_k$ cast to
$\mathbb{K}$. -/
theorem ofReal_re_alpha_iterate (hAs : A.IsSymmetric) (k : ℕ) :
    ((RCLike.re (alpha A (iterate A b x₀ k)) : ℝ) : 𝕜) = alpha A (iterate A b x₀ k) := by
  rw [alpha_iterate_eq_ofReal b x₀ hAs, RCLike.ofReal_re]

/-- **Decrease of the energy functional along CG.** Let $A$ be symmetric, let $b, x_0 \in E$, and
suppose that $\operatorname{Re} \langle A p_l, p_l \rangle > 0$ for all $l \le i$. Then the energy
functional $\varphi(x) = \frac12 \operatorname{Re} \langle A x, x \rangle - \operatorname{Re}
\langle b, x \rangle$ (`energyFunctional A b`) satisfies
$$\varphi(x_{i+1}) = \varphi(x_i) - \frac{\|r_i\|^4}{2 \operatorname{Re} \langle A p_i, p_i
  \rangle}.$$
This is Lemma 7, Property 7 of [royer2020newton], where $\varphi$ is the quadratic $q$ of (38). -/
theorem energyFunctional_iterate_succ_of_pos_prefix (hAs : A.IsSymmetric) {i : ℕ}
    (hpos : ∀ j ≤ i, 0 < RCLike.re (inner 𝕜 (A (iterate A b x₀ j).p) (iterate A b x₀ j).p)) :
    energyFunctional A b (iterate A b x₀ (i + 1)).x = energyFunctional A b (iterate A b x₀ i).x -
      ‖(iterate A b x₀ i).r‖ ^ 4 /
        (2 * RCLike.re (inner 𝕜 (A (iterate A b x₀ i).p) (iterate A b x₀ i).p)) := by
  have hd := inner_residual_direction_self_of_pos_prefix b x₀ hAs (k := i)
    fun j hj => hpos j hj.le
  have hp := hpos i le_rfl
  rw [iterate_succ_x, energyFunctional_add_smul hAs, ← residual_eq, hd,
    inner_self_eq_norm_sq_to_K, alpha_iterate_eq_ofReal b x₀ hAs, ← RCLike.ofReal_pow,
    RCLike.re_ofReal_mul, RCLike.ofReal_re, RCLike.norm_ofReal, sq_abs]
  field_simp
  ring

/-- Under $\operatorname{Re} \langle A p_k, p_k \rangle \neq 0$ and symmetric $A$,
$\operatorname{Re} \alpha_k \cdot \operatorname{Re} \langle A p_k, p_k \rangle = \|r_k\|^2$. -/
private theorem re_alpha_mul_re_inner_apply_direction (hAs : A.IsSymmetric) {k : ℕ}
    (h : RCLike.re (inner 𝕜 (A (iterate A b x₀ k).p) (iterate A b x₀ k).p) ≠ 0) :
    RCLike.re (alpha A (iterate A b x₀ k)) *
        RCLike.re (inner 𝕜 (A (iterate A b x₀ k).p) (iterate A b x₀ k).p) =
      ‖(iterate A b x₀ k).r‖ ^ 2 := by
  rw [alpha_iterate_eq_ofReal b x₀ hAs, RCLike.ofReal_re, div_mul_cancel₀ _ h]

/-- **Curvature of the CG steps** (equation (40) of [royer2020newton]). Let $A$ be symmetric, let
$b, x_0 \in E$, and suppose that $\operatorname{Re} \langle A p_l, p_l \rangle > 0$ for all
$l \le j$. Then for every $i \le j + 1$,
$$\langle A (x_{j+1} - x_i), x_{j+1} - x_i \rangle = \sum_{k=i}^{j} \alpha_k \|r_k\|^2,$$
where $\alpha_k = \|r_k\|^2 / \operatorname{Re} \langle A p_k, p_k \rangle$ is real. This is the
numerator of Lemma 8 of [royer2020newton].

The step length $\alpha_k$ is `CG.alpha A (CG.iterate A b x₀ k)`, which enters through its real
part, and the right-hand side is a real number cast to $\mathbb{K}$. The sum over
$k = i, \dots, j$ is a sum over `Finset.Ico i (j + 1)`, empty for $i = j + 1$. -/
theorem inner_apply_iterate_sub_eq_sum (hAs : A.IsSymmetric) {i j : ℕ}
    (hpos : ∀ l ≤ j, 0 < RCLike.re (inner 𝕜 (A (iterate A b x₀ l).p) (iterate A b x₀ l).p))
    (hij : i ≤ j + 1) :
    inner 𝕜 (A ((iterate A b x₀ (j + 1)).x - (iterate A b x₀ i).x))
        ((iterate A b x₀ (j + 1)).x - (iterate A b x₀ i).x) =
      ((∑ k ∈ Finset.Ico i (j + 1),
        RCLike.re (alpha A (iterate A b x₀ k)) * ‖(iterate A b x₀ k).r‖ ^ 2 : ℝ) : 𝕜) := by
  rw [iterate_x_sub_iterate_x_eq_sum b x₀ hij,
    LinearMap.inner_apply_sum_smul_of_conjugate _ (fun k => (iterate A b x₀ k).p)
    (fun k => alpha A (iterate A b x₀ k)) fun k hk l hl hkl =>
      inner_apply_direction_eq_zero_of_pos_prefix b x₀ hAs (k := j) (fun l hl => hpos l hl.le)
        (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hk).2) (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hl).2) hkl,
    RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := hpos k (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hk).2)
  rw [← ofReal_re_alpha_iterate b x₀ hAs, RCLike.conj_ofReal,
    ← hAs.coe_re_inner_apply_self, ← re_alpha_mul_re_inner_apply_direction b x₀ hAs hk'.ne']
  push_cast
  ring

/-- The step $x_{j+1} - x_i$ in the residual basis. -/
private theorem iterate_sub_eq_sum_residual (hAs : A.IsSymmetric) {i j : ℕ}
    (hpos : ∀ l ≤ j, 0 < RCLike.re (inner 𝕜 (A (iterate A b x₀ l).p) (iterate A b x₀ l).p))
    (hij : i ≤ j + 1) :
    (iterate A b x₀ (j + 1)).x - (iterate A b x₀ i).x =
      ∑ l ∈ Finset.range (j + 1),
        (((∑ k ∈ Finset.Ico (max l i) (j + 1),
          RCLike.re (alpha A (iterate A b x₀ k)) * ‖(iterate A b x₀ k).r‖ ^ 2) /
            ‖(iterate A b x₀ l).r‖ ^ 2 : ℝ) : 𝕜) • (iterate A b x₀ l).r := by
  rw [iterate_x_sub_iterate_x_eq_sum b x₀ hij]
  have h1 : ∀ k ∈ Finset.Ico i (j + 1),
      alpha A (iterate A b x₀ k) • (iterate A b x₀ k).p =
        ∑ l ∈ Finset.range (k + 1), ((RCLike.re (alpha A (iterate A b x₀ k)) *
          ‖(iterate A b x₀ k).r‖ ^ 2 / ‖(iterate A b x₀ l).r‖ ^ 2 : ℝ) : 𝕜) •
            (iterate A b x₀ l).r := by
    intro k hk
    have hk' : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hk).2
    rw [direction_eq_sum_residual_of_pos_prefix b x₀ (i := k) fun l hl => hpos l (by omega),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, ← ofReal_re_alpha_iterate b x₀ hAs, ← RCLike.ofReal_mul, mul_div_assoc,
      RCLike.ofReal_re]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm' (t' := Finset.range (j + 1))
    (s' := fun l => Finset.Ico (max l i) (j + 1))]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul, Finset.sum_div, RCLike.ofReal_sum]
  · intro k l
    simp only [Finset.mem_Ico, Finset.mem_range, max_le_iff]
    omega

/-- **Length of the CG steps** (Lemma 8 of [royer2020newton], denominator). Let $A$ be symmetric,
let $b, x_0 \in E$, and suppose that $\operatorname{Re} \langle A p_l, p_l \rangle > 0$ for all
$l \le j$. Then for every $i \le j + 1$,
$$\|x_{j+1} - x_i\|^2 = \sum_{l=0}^{j} \frac{\big( \sum_{k = \max(l, i)}^{j} \alpha_k
  \|r_k\|^2 \big)^2}{\|r_l\|^2},$$
where $\alpha_k = \|r_k\|^2 / \operatorname{Re} \langle A p_k, p_k \rangle$ is real. With
`CG.inner_apply_iterate_sub_eq_sum`, this computes the curvature ratio (6) of
[royer2020newton] from the scalars $\alpha_k$ and $\|r_k\|^2$ alone.

The step length enters as `RCLike.re (CG.alpha A (CG.iterate A b x₀ k))`. The inner sums run over
`Finset.Ico (max l i) (j + 1)`, and the outer one over `Finset.range (j + 1)`. -/
theorem norm_iterate_sub_sq_eq_sum (hAs : A.IsSymmetric) {i j : ℕ}
    (hpos : ∀ l ≤ j, 0 < RCLike.re (inner 𝕜 (A (iterate A b x₀ l).p) (iterate A b x₀ l).p))
    (hij : i ≤ j + 1) :
    ‖(iterate A b x₀ (j + 1)).x - (iterate A b x₀ i).x‖ ^ 2 =
      ∑ l ∈ Finset.range (j + 1),
        (∑ k ∈ Finset.Ico (max l i) (j + 1),
          RCLike.re (alpha A (iterate A b x₀ k)) * ‖(iterate A b x₀ k).r‖ ^ 2) ^ 2 /
            ‖(iterate A b x₀ l).r‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), iterate_sub_eq_sum_residual b x₀ hAs hpos hij]
  have h := LinearMap.inner_apply_sum_smul_of_conjugate (A := (LinearMap.id : E →ₗ[𝕜] E))
    (Finset.range (j + 1)) (fun l => (iterate A b x₀ l).r)
    (fun l => (((∑ k ∈ Finset.Ico (max l i) (j + 1),
      RCLike.re (alpha A (iterate A b x₀ k)) * ‖(iterate A b x₀ k).r‖ ^ 2) /
        ‖(iterate A b x₀ l).r‖ ^ 2 : ℝ) : 𝕜))
    fun k hk l hl hkl => inner_residual_eq_zero_of_pos_prefix b x₀ hAs (k := j)
      (fun l hl => hpos l hl.le) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) hkl
  simp only [LinearMap.id_apply] at h
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hr : ‖(iterate A b x₀ l).r‖ ≠ 0 := norm_ne_zero_iff.2
    (residual_ne_zero_of_re_inner_apply_pos b x₀ (hpos l (Nat.lt_succ_iff.1
      (Finset.mem_range.1 hl))))
  rw [RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
    ← RCLike.ofReal_mul, RCLike.ofReal_re]
  field_simp

end RCLike

end CG
