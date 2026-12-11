/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Euclidean.Basic

/-!
# Weighted variance of a finite family of points

Let $E$ be a real inner product space, let $z_i \in E$ for $i$ in a finite index set $s$, and let
$w_i \in \mathbb{R}$ be weights with $\sum_i w_i = 1$. With the weighted mean
$\bar z = \sum_i w_i z_i$, the weighted variance has the pairwise forms
$$\sum_i w_i \|z_i - \bar z\|^2 = \frac12 \sum_i \sum_j w_i w_j \|z_i - z_j\|^2
  = \sum_{i < j} w_i w_j \|z_i - z_j\|^2,$$
and it is the weighted mean of the squared norms minus the squared norm of the mean,
$\sum_i w_i \|z_i - \bar z\|^2 = \sum_i w_i \|z_i\|^2 - \|\bar z\|^2$. No sign condition on the
weights is needed. These are the algebraic steps in the proof of Lemma 3.1 of
[marumo2024parameter] (Appendix A).

## Main results

* `sum_mul_norm_sub_sum_smul_sq_eq`: the double-sum form over a `Finset`.
* `sum_mul_norm_sub_sum_smul_sq_eq_sub`: the form $\sum_i w_i \|z_i\|^2 - \|\bar z\|^2$.
* `sum_mul_norm_sub_sum_smul_sq_eq_sum_filter_lt`: the form $\sum_{i < j}$ over a finite subset
  of a linear order.
* `sum_mul_norm_sub_sum_smul_sq_eq_sum_lt`: the form $\sum_{i < j}$ over a finite linearly ordered
  type, such as `Fin n`, with the inner sum over `Finset.Ioi i`.

## Implementation notes

* The first identity is Mathlib's `EuclideanGeometry.dist_affineCombination_const_sq` for $E$ as
  an affine space over itself, with the constant point $\bar z$. The weights multiply as
  `w i * …` and the mean is `∑ j ∈ s, w j • z j`.
-/

open Finset

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **weighted variance in pairwise form**. Let $E$ be a real inner product space, $s$ a finite
set of indices, $w : \iota \to \mathbb{R}$ weights with $\sum_{i \in s} w_i = 1$, and
$z : \iota \to E$. Then
$$\sum_{i \in s} w_i \Bigl\|z_i - \sum_{j \in s} w_j z_j\Bigr\|^2
  = \frac12 \sum_{i \in s} \sum_{j \in s} w_i w_j \|z_i - z_j\|^2.$$
No sign condition on the weights is needed.

This is Mathlib's `EuclideanGeometry.dist_affineCombination_const_sq` with the constant point
equal to the weighted mean. -/
theorem sum_mul_norm_sub_sum_smul_sq_eq (s : Finset ι) {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1)
    (z : ι → E) :
    ∑ i ∈ s, w i * ‖z i - ∑ j ∈ s, w j • z j‖ ^ 2 =
      (1 / 2) * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖z i - z j‖ ^ 2 := by
  have h := EuclideanGeometry.dist_affineCombination_const_sq z (s.affineCombination ℝ z w) hw
  rw [dist_self, s.affineCombination_eq_linear_combination z w hw] at h
  simp only [dist_eq_norm] at h
  linarith

/-- The weighted variance as the weighted mean of the squared norms minus the squared norm of the
mean. Let $E$ be a real inner product space, $s$ a finite set of indices,
$w : \iota \to \mathbb{R}$ weights with $\sum_{i \in s} w_i = 1$, and $z : \iota \to E$. Then
$$\sum_{i \in s} w_i \Bigl\|z_i - \sum_{j \in s} w_j z_j\Bigr\|^2
  = \sum_{i \in s} w_i \|z_i\|^2 - \Bigl\|\sum_{j \in s} w_j z_j\Bigr\|^2.$$
No sign condition on the weights is needed. -/
theorem sum_mul_norm_sub_sum_smul_sq_eq_sub (s : Finset ι) {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1)
    (z : ι → E) :
    ∑ i ∈ s, w i * ‖z i - ∑ j ∈ s, w j • z j‖ ^ 2 =
      ∑ i ∈ s, w i * ‖z i‖ ^ 2 - ‖∑ j ∈ s, w j • z j‖ ^ 2 := by
  set m := ∑ j ∈ s, w j • z j
  have hm : ∑ i ∈ s, w i * inner ℝ (z i) m = ‖m‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [real_inner_smul_left]
  simp_rw [norm_sub_sq_real, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [← sum_mul, hw]
  simp_rw [← mul_assoc, mul_comm (w _) 2, mul_assoc]
  rw [← mul_sum, hm]
  ring

/-- Let $s$ be a finite subset of a linear order and let $f(i, j)$ be symmetric and vanish on the
diagonal. Then $\sum_{i, j \in s} f(i, j) = 2 \sum_{i, j \in s, \, i < j} f(i, j)$. -/
private theorem sum_sum_eq_two_mul_sum_sum_lt [LinearOrder ι] (s : Finset ι) {f : ι → ι → ℝ}
    (hf : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    ∑ i ∈ s, ∑ j ∈ s, f i j = 2 * ∑ i ∈ s, ∑ j ∈ s with i < j, f i j := by
  have h1 : ∀ i ∈ s, ∑ j ∈ s, f i j =
      ∑ j ∈ s with i < j, f i j + ∑ j ∈ s with j < i, f i j := by
    intro i _
    rw [← sum_filter_add_sum_filter_not s (fun j => i < j)]
    congr 1
    rw [← sum_filter_add_sum_filter_not (s.filter fun j => ¬i < j) (fun j => j < i),
      filter_filter, filter_filter]
    have : ∑ j ∈ s with ¬i < j ∧ ¬j < i, f i j = 0 :=
      sum_eq_zero fun j hj => by
        obtain ⟨-, h1, h2⟩ := by simpa using hj
        rw [le_antisymm h2 h1, hd]
    rw [this, add_zero]
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [not_lt, mem_filter, and_congr_right_iff, and_iff_right_iff_imp]
    exact fun _ h => h.le
  rw [sum_congr rfl h1, sum_add_distrib, two_mul]
  congr 1
  rw [sum_comm' (s' := fun j => s.filter fun i => j < i) (t' := s) (by intros; simp; tauto)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hf j i

/-- The weighted variance as a sum over pairs $i < j$. Let $E$ be a real inner product space, $s$ a
finite subset of a linearly ordered index type, $w : \iota \to \mathbb{R}$ with
$\sum_{i \in s} w_i = 1$, and $z : \iota \to E$. Then
$$\sum_{i \in s} w_i \Bigl\|z_i - \sum_{j \in s} w_j z_j\Bigr\|^2
  = \sum_{i \in s} \sum_{j \in s, \, i < j} w_i w_j \|z_i - z_j\|^2.$$
-/
theorem sum_mul_norm_sub_sum_smul_sq_eq_sum_filter_lt [LinearOrder ι] (s : Finset ι)
    {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1) (z : ι → E) :
    ∑ i ∈ s, w i * ‖z i - ∑ j ∈ s, w j • z j‖ ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s with i < j, w i * w j * ‖z i - z j‖ ^ 2 := by
  rw [sum_mul_norm_sub_sum_smul_sq_eq s hw, sum_sum_eq_two_mul_sum_sum_lt s
    (fun i j => by rw [mul_comm (w i), norm_sub_rev]) (fun i => by simp)]
  ring

/-- The weighted variance as a sum over pairs $i < j$ of a finite linearly ordered type. Let $E$ be
a real inner product space, $\iota$ a finite linearly ordered type (for instance `Fin n`),
$w : \iota \to \mathbb{R}$ with $\sum_i w_i = 1$, and $z : \iota \to E$. Then
$$\sum_i w_i \Bigl\|z_i - \sum_j w_j z_j\Bigr\|^2 = \sum_i \sum_{j > i} w_i w_j \|z_i - z_j\|^2.$$

The inner sum is over `Finset.Ioi i`. This is the identity used in the proof of Lemma 3.1 of
[marumo2024parameter] (Appendix A). -/
theorem sum_mul_norm_sub_sum_smul_sq_eq_sum_lt [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] {w : ι → ℝ} (hw : ∑ i, w i = 1) (z : ι → E) :
    ∑ i, w i * ‖z i - ∑ j, w j • z j‖ ^ 2 =
      ∑ i, ∑ j ∈ Ioi i, w i * w j * ‖z i - z j‖ ^ 2 := by
  rw [sum_mul_norm_sub_sum_smul_sq_eq_sum_filter_lt _ hw]
  exact sum_congr rfl fun i _ => sum_congr (by ext j; simp) fun _ _ => rfl
