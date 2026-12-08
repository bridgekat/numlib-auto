import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Centering from a small potential gradient

A small scaled residual gives positive products, a relative bound on their deviation
from the mean, and a strict decrease in that mean.
-/

open scoped BigOperators

namespace InteriorPoint

/-- Let $v$ be a real vector with $N>0$ entries and mean $\mu$, with $\mu_0>0$.
Write $p=(N+\sqrt N)v/(N\mu_0)-e$. If $\|p\|_2$ is less than both
$\eta\sqrt{N/(N+\eta^2)}$ and $1-\eta$, then the entries of $v$ are positive,
$\|v-\mu e\|_2<\eta\mu$, and $\mu<(1-\eta/(2\sqrt N))\mu_0$. -/
theorem centered_of_small_scaledGradient {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) {μ₀ η : ℝ} (hμ₀ : 0 < μ₀)
    (hsmall :
      Real.sqrt (∑ i, (((Fintype.card ι : ℝ) + Real.sqrt (Fintype.card ι : ℝ)) /
          ((Fintype.card ι : ℝ) * μ₀) * v i - 1) ^ 2) <
        min (η * Real.sqrt ((Fintype.card ι : ℝ) / (Fintype.card ι + η ^ 2))) (1 - η)) :
    let μ := (∑ i, v i) / (Fintype.card ι : ℝ)
    (∀ i, 0 < v i) ∧
      Real.sqrt (∑ i, (v i - μ) ^ 2) < η * μ ∧
      μ < (1 - η / (2 * Real.sqrt (Fintype.card ι : ℝ))) * μ₀ := by
  let N : ℝ := Fintype.card ι
  let r := Real.sqrt N
  let c := (N + r) / (N * μ₀)
  let μ := (∑ i, v i) / N
  let q := c * μ - 1
  let p := Real.sqrt (∑ i, (c * v i - 1) ^ 2)
  let d := Real.sqrt (∑ i, (v i - μ) ^ 2)
  have hp₀ : 0 ≤ p := Real.sqrt_nonneg _
  have hp_sq : p ^ 2 = ∑ i, (c * v i - 1) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hd_sq : d ^ 2 = ∑ i, (v i - μ) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  change (∀ i, 0 < v i) ∧ d < η * μ ∧ μ < (1 - η / (2 * r)) * μ₀
  change p < min (η * Real.sqrt (N / (N + η ^ 2))) (1 - η) at hsmall
  have hN1 : 1 ≤ N := by
    change (1 : ℝ) ≤ Fintype.card ι
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ‹Nonempty ι›)
  have hN : 0 < N := zero_lt_one.trans_le hN1
  have hr1 : 1 ≤ r := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN1
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have hr2 : r ^ 2 = N := Real.sq_sqrt hN.le
  have hc : 0 < c := div_pos (add_pos hN hr) (mul_pos hN hμ₀)
  have hD : 0 < N + η ^ 2 := add_pos_of_pos_of_nonneg hN (sq_nonneg _)
  have hη : 0 < η := pos_of_mul_pos_left
    (hp₀.trans_lt (hsmall.trans_le (min_le_left _ _))) (Real.sqrt_nonneg _)
  have ht : p < 1 - η := hsmall.trans_le (min_le_right _ _)
  have hv (i : ι) : 0 < v i := by
    have hi : |c * v i - 1| ≤ p := by
      apply (sq_le_sq₀ (abs_nonneg _) hp₀).mp
      rw [sq_abs, hp_sq]
      exact Finset.single_le_sum (f := fun j : ι => (c * v j - 1) ^ 2)
        (fun j _ => sq_nonneg (c * v j - 1)) (Finset.mem_univ i)
    have hl : -p ≤ c * v i - 1 := (neg_le_neg hi).trans (neg_abs_le _)
    exact pos_of_mul_pos_right (by linarith only [hl, ht, hη]) hc.le
  have hμ : 0 < μ := div_pos (Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty) hN
  have hsum : (∑ i, (v i - μ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ i, v i) - N * μ = 0
    rw [show N * μ = ∑ i, v i from mul_div_cancel₀ _ hN.ne', sub_self]
  have hdecomp : p ^ 2 = c ^ 2 * d ^ 2 + N * q ^ 2 := by
    rw [hp_sq, hd_sq]
    calc
      _ = ∑ i, (c ^ 2 * (v i - μ) ^ 2 + (2 * c * q) * (v i - μ) + q ^ 2) := by
        exact Finset.sum_congr rfl fun i _ => by dsimp [q]; ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
  refine ⟨hv, ?_, ?_⟩
  · by_contra! hbad
    have hsq : (η * μ) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (mul_nonneg hη.le hμ.le) hbad 2
    have hquad : η ^ 2 * (c * μ) ^ 2 + N * (c * μ - 1) ^ 2 ≤ p ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left hsq (sq_nonneg c)
      dsimp [q] at hdecomp
      nlinarith only [hh, hdecomp]
    have hpoly :
        η ^ 2 * (N / (N + η ^ 2)) ≤ η ^ 2 * (c * μ) ^ 2 + N * (c * μ - 1) ^ 2 := by
      have he :
          (N + η ^ 2) * (η ^ 2 * (c * μ) ^ 2 + N * (c * μ - 1) ^ 2) -
            η ^ 2 * N = ((N + η ^ 2) * (c * μ) - N) ^ 2 := by ring
      have hh := sq_nonneg ((N + η ^ 2) * (c * μ) - N)
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hD).mpr (by linarith only [he, hh])
    have hupper : p ^ 2 < (η * Real.sqrt (N / (N + η ^ 2))) ^ 2 :=
      (sq_lt_sq₀ hp₀ (mul_nonneg hη.le (Real.sqrt_nonneg _))).mpr
        (hsmall.trans_le (min_le_left _ _))
    rw [mul_pow, Real.sq_sqrt (div_nonneg hN.le hD.le)] at hupper
    exact hupper.not_ge (hpoly.trans hquad)
  · have hqn : (r * q) ^ 2 ≤ p ^ 2 := by
      rw [mul_pow, hr2, hdecomp]
      exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hq : r * q ≤ p := (le_abs_self _).trans
      ((sq_le_sq₀ (abs_nonneg _) hp₀).mp (by simpa only [sq_abs] using hqn))
    have hgap : (r + 1) * μ < (r + 1 - η) * μ₀ := by
      have hqc : r * c = (r + 1) / μ₀ := by
        dsimp [c]
        rw [← hr2]
        field_simp [hr.ne', hμ₀.ne']
      have he : r * q = (r + 1) * μ / μ₀ - r := by
        dsimp [q]
        rw [mul_sub, mul_one, ← mul_assoc, hqc]
        ring
      have ha := hq.trans_lt ht
      rw [he] at ha
      have hb : (r + 1) * μ / μ₀ < r + 1 - η := by linarith only [ha]
      exact (div_lt_iff₀ hμ₀).mp hb
    have hgap' : (r + 1 - η) * μ₀ ≤ (r + 1) * ((1 - η / (2 * r)) * μ₀) := by
      have haux : η / (2 * r) * (r + 1) ≤ η := by
        have hb : r + 1 ≤ 2 * r := by linarith only [hr1]
        calc
          _ ≤ η / (2 * r) * (2 * r) := mul_le_mul_of_nonneg_left hb
            (div_nonneg hη.le (mul_nonneg (by norm_num) hr.le))
          _ = _ := div_mul_cancel₀ _ (mul_pos (by norm_num) hr).ne'
      have he : r + 1 - η ≤ (r + 1) * (1 - η / (2 * r)) := by
        nlinarith only [haux]
      calc
        _ ≤ ((r + 1) * (1 - η / (2 * r))) * μ₀ := mul_le_mul_of_nonneg_right he hμ₀.le
        _ = _ := by ring
    exact lt_of_mul_lt_mul_left (hgap.trans_le hgap') (add_nonneg hr.le zero_le_one)

end InteriorPoint
