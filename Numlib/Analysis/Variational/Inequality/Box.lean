/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Box
import Numlib.Analysis.Variational.Inequality.Standard

/-!
# Variational inequalities on boxes

For a box with possibly infinite coordinate bounds, the variational inequality is equivalent
to feasibility and coordinatewise signs. At a lower bound the field component is nonnegative,
at an upper bound it is nonpositive, and in the interior it vanishes.

## Main results

* `isVariationalInequalitySolution_zero_zero_iff_box` gives the coordinatewise characterization.

## Proof outline

Testing with a vector that differs in one coordinate gives the sign of the corresponding
field component. Conversely the sign conditions make each coordinate's contribution to
the variational inequality nonnegative.
-/

variable {ι : Type*} [Fintype ι]

private theorem inner_update_sub (f x : EuclideanSpace ℝ ι) (i : ι) (t : ℝ) [DecidableEq ι] :
    inner ℝ f (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t) - x) =
      f i * (t - x i) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    PiLp.sub_apply]
  rw [Finset.sum_eq_single i]
  · rw [Function.update_self, mul_comm]
  · intro j _ hj
    rw [Function.update_of_ne hj]
    change (x j - x j) * f j = 0
    rw [sub_self, zero_mul]
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

/-- Let $F:\mathbb R^\iota\to\mathbb R^\iota$ for a finite index type $\iota$, and let
$a_i<b_i$ in the extended real line for every $i$. A vector $x$ solves the variational inequality
for $F$ on the box $\{y\mid a_i\le y_i\le b_i\text{ for every }i\}$ if and only if $x$ belongs
to the box and for every $i$,
$$x_i=a_i\Rightarrow F_i(x)\ge 0,\qquad
  a_i<x_i<b_i\Rightarrow F_i(x)=0,\qquad x_i=b_i\Rightarrow F_i(x)\le 0.$$ -/
theorem isVariationalInequalitySolution_zero_zero_iff_box
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    {a b : ι → EReal} (hab : ∀ i, a i < b i) :
    IsVariationalInequalitySolution F 0 0 (euclideanBox a b) x ↔
      (∀ i, a i ≤ (x i : EReal) ∧ (x i : EReal) ≤ b i) ∧
      ∀ i, ((x i : EReal) = a i → 0 ≤ F x i) ∧
        (a i < (x i : EReal) → (x i : EReal) < b i → F x i = 0) ∧
        ((x i : EReal) = b i → F x i ≤ 0) := by
  classical
  rw [isVariationalInequalitySolution_zero_zero_iff, euclideanBox, Set.mem_ofPred_eq]
  refine and_congr_right fun hx => ?_
  constructor
  · intro h
    have hcoord (i : ι) (t : ℝ) (ha : a i ≤ (t : EReal)) (hb : (t : EReal) ≤ b i) :
        0 ≤ F x i * (t - x i) := by
      rw [← inner_update_sub]
      apply h
      intro j
      rw [PiLp.toLp_apply]
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact ⟨ha, hb⟩
      · rw [Function.update_of_ne hj]
        exact hx j
    have hpos (i : ι) (hi : (x i : EReal) < b i) : 0 ≤ F x i := by
      obtain ⟨t, ht, htb⟩ := EReal.exists_between_coe_real hi
      exact (mul_nonneg_iff_of_pos_right (sub_pos.mpr (EReal.coe_lt_coe_iff.mp ht))).mp
        (hcoord i t ((hx i).1.trans ht.le) htb.le)
    have hneg (i : ι) (hi : a i < (x i : EReal)) : F x i ≤ 0 := by
      obtain ⟨t, hat, ht⟩ := EReal.exists_between_coe_real hi
      have hge := hcoord i t hat.le (ht.le.trans (hx i).2)
      by_contra! hlt
      have hsub := sub_neg.mpr (EReal.coe_lt_coe_iff.mp ht)
      exact (not_lt_of_ge hge) (mul_neg_of_pos_of_neg hlt hsub)
    refine fun i => ⟨fun ha => hpos i (ha.symm ▸ hab i), ?_, fun hb => hneg i (hb.symm ▸ hab i)⟩
    exact fun ha hb => le_antisymm (hneg i ha) (hpos i hb)
  · intro hs y hy
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      PiLp.sub_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases ha : (x i : EReal) = a i
    · have hxy : x i ≤ y i := EReal.coe_le_coe_iff.mp (ha.symm ▸ (hy i).1)
      exact mul_nonneg (sub_nonneg.mpr hxy) ((hs i).1 ha)
    · by_cases hb : (x i : EReal) = b i
      · have hyx : y i ≤ x i := EReal.coe_le_coe_iff.mp (hb.symm ▸ (hy i).2)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hyx) ((hs i).2.2 hb)
      · have hzero := (hs i).2.1 (lt_of_le_of_ne (hx i).1 (Ne.symm ha))
          (lt_of_le_of_ne (hx i).2 hb)
        rw [hzero, mul_zero]
