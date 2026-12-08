/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.SpecialFunctions.Log.Bounds

/-!
# Logarithm estimates for potential changes

Centering logarithm estimates at the mean of the fractional coordinate reductions yields a
potential bound in terms of the variance of the reductions. The bound applies to signed
coordinate reductions.
-/

open Finset Set

namespace Real

/-- A one-sided quadratic lower bound for the logarithm. The argument may be arbitrarily
large and positive. Only the lower bound on the argument controls the denominator. -/
theorem sub_sq_div_le_log_one_add_of_neg_le {x r : ℝ} (hr0 : 0 ≤ r)
    (hx : -r ≤ x) (hr : r < 1) :
    x - x ^ 2 / (2 * (1 - r)) ≤ log (1 + x) := by
  let f : ℝ → ℝ := fun t ↦ t * x - log (1 + t * x) - (t * x) ^ 2 / (2 * (1 - r))
  have hr' : 0 < 1 - r := sub_pos.mpr hr
  have hbase (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 1 - r ≤ 1 + t * x := by
    have hproduct := mul_le_mul_of_nonneg_left hx ht.1
    have hrt := mul_le_mul_of_nonneg_right ht.2 hr0
    nlinarith only [hproduct, hrt]
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt f (t * x ^ 2 / (1 + t * x) - t * x ^ 2 / (1 - r)) t := by
    have hp : 0 < 1 + t * x := hr'.trans_le (hbase t ht)
    have hlin : HasDerivAt (fun u : ℝ ↦ u * x) x t := by
      simpa using (hasDerivAt_id t).mul_const x
    have hlog := (hlin.const_add 1).log hp.ne'
    have hsq := (hlin.pow 2).div_const (2 * (1 - r))
    convert (hlin.sub hlog).sub hsq using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have hmono : AntitoneOn f (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    have ht' := interior_subset ht
    rw [(hdiff t ht').deriv]
    exact sub_nonpos.mpr (div_le_div_of_nonneg_left
      (mul_nonneg ht'.1 (sq_nonneg x)) hr' (hbase t ht'))
  have h := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [f, one_mul, zero_mul, add_zero, log_one, sub_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div] at h
  linarith

/-- A quadratic lower bound for $\log(1-t)$ centered at $a$, using only an upper
bound on both $a$ and $t$. -/
theorem log_one_sub_lower_bound_centered {a t α : ℝ}
    (ha : a ≤ α) (ht : t ≤ α) (hα : α < 1) :
    log (1 - a) - (t - a) / (1 - a) - (t - a) ^ 2 / (2 * (1 - α) * (1 - a)) ≤
      log (1 - t) := by
  have ha₀ : 0 < 1 - a := sub_pos.mpr (ha.trans_lt hα)
  have ht₀ : 0 < 1 - t := sub_pos.mpr (ht.trans_lt hα)
  have hα₀ : 0 < 1 - α := sub_pos.mpr hα
  let r := (α - a) / (1 - a)
  let x := (a - t) / (1 - a)
  have hr₀ : 0 ≤ r := div_nonneg (sub_nonneg.mpr ha) ha₀.le
  have hr₁ : r < 1 := (div_lt_one ha₀).mpr (by linarith)
  have hx : -r ≤ x := by
    change -((α - a) / (1 - a)) ≤ (a - t) / (1 - a)
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) ha₀.le
  have h := sub_sq_div_le_log_one_add_of_neg_le hr₀ hx hr₁
  have hlog : log (1 + x) = log (1 - t) - log (1 - a) := by
    have he : 1 + x = (1 - t) / (1 - a) := by
      dsimp [x]
      field_simp [ha₀.ne']
      ring
    rw [he, log_div ht₀.ne' ha₀.ne']
  have hquad : x ^ 2 / (2 * (1 - r)) = (t - a) ^ 2 / (2 * (1 - α) * (1 - a)) := by
    dsimp [r, x]
    field_simp [ha₀.ne', hα₀.ne', (sub_pos.mpr hr₁).ne']
    ring
  have hlin : x = -((t - a) / (1 - a)) := by dsimp [x]; rw [← neg_div]; ring
  rw [hlog, hquad, hlin] at h
  linarith

/-- Centering the componentwise logarithm estimates at the mean step $a$ bounds
the log-potential change by a linear term in the objective reduction $b-a$ and
a quadratic term in the coordinate fluctuations. -/
theorem logPotential_step_le_centered {ι : Type*} [Fintype ι]
    (t : ι → ℝ) {a b α : ℝ} (ha : a ≤ α) (ht : ∀ i, t i ≤ α) (hα : α < 1)
    (hb : b < 1) (hmean : ∑ i, t i = (Fintype.card ι : ℝ) * a) :
    (Fintype.card ι : ℝ) * log (1 - b) - (∑ i, log (1 - t i)) ≤
      -(Fintype.card ι : ℝ) * ((b - a) / (1 - a)) +
        (∑ i, (t i - a) ^ 2) / (2 * (1 - α) * (1 - a)) := by
  have ha₀ : 0 < 1 - a := sub_pos.mpr (ha.trans_lt hα)
  have hb₀ : 0 < 1 - b := sub_pos.mpr hb
  have hlogB : log (1 - b) ≤ log (1 - a) - (b - a) / (1 - a) := by
    have h := log_le_sub_one_of_pos (div_pos hb₀ ha₀)
    rw [log_div hb₀.ne' ha₀.ne'] at h
    have he : (1 - b) / (1 - a) - 1 = -((b - a) / (1 - a)) := by
      field_simp [ha₀.ne']
      ring
    rw [he] at h
    linarith
  have hlogT : (Fintype.card ι : ℝ) * log (1 - a) -
      (∑ i, (t i - a) ^ 2) / (2 * (1 - α) * (1 - a)) ≤ ∑ i, log (1 - t i) := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      log_one_sub_lower_bound_centered ha (ht i) hα)
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, hmean, sub_self, zero_div, sub_zero] at hs
    exact hs
  have hBn := mul_le_mul_of_nonneg_left hlogB
    (show 0 ≤ (Fintype.card ι : ℝ) by positivity)
  rw [mul_sub] at hBn
  rw [neg_mul]
  linarith

/-- An affine-scaling step at a nonuniform normalized vector has strictly negative
centered potential change when the fraction to the boundary is at most $2/3$.
Coordinates of the normalized vector may be negative. -/
theorem logPotential_centered_affineScaling_bound_neg {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) {m α : ℝ} (hm : 0 < m) (hv : ∀ i, v i ≤ m)
    (hα : 0 < α) (hα₂ : α ≤ 2 / 3)
    (hsum : ∑ i, v i = 1) (hnu : ∃ j, v j ≠ 1 / (Fintype.card ι : ℝ)) :
    let N : ℝ := Fintype.card ι
    let scale := α / m
    let a := scale / N
    let b := scale * ∑ i, v i ^ 2
    ((-N) * ((b - a) / (1 - a)) +
      (∑ i, (scale * v i - a) ^ 2) / (2 * (1 - α) * (1 - a))) < 0 := by
  let N := (Fintype.card ι : ℝ)
  have hN : 0 < N := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos (α := ι)
  have hsumM : 1 ≤ N * m := by
    calc
      (1 : ℝ) = ∑ i, v i := hsum.symm
      _ ≤ ∑ _ : ι, m := Finset.sum_le_sum (fun i _ => hv i)
      _ = N * m := by simp [N]
  have hmmean : 1 / N < m := by
    by_contra! hnot
    have heq : m = 1 / N := le_antisymm hnot
      ((div_le_iff₀ hN).mpr (by simpa only [mul_comm] using hsumM))
    have hs : ∑ i, (m - v i) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hsum,
        show (Fintype.card ι : ℝ) = N from rfl, heq]
      field_simp [hN.ne']
      ring
    obtain ⟨j, hj⟩ := hnu
    have hj' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hv i))).mp
      hs j (Finset.mem_univ j)
    exact hj ((sub_eq_zero.mp hj').symm.trans heq)
  let scale := α / m
  let t : ι → ℝ := fun i => scale * v i
  let a := scale / N
  let b := scale * ∑ i, v i ^ 2
  let V := ∑ i, (v i - 1 / N) ^ 2
  have hscale : 0 < scale := div_pos hα hm
  have hα₁ : α < 1 := hα₂.trans_lt (by norm_num)
  have ht (i : ι) : t i ≤ α := by
    calc
      t i ≤ scale * m := mul_le_mul_of_nonneg_left (hv i) hscale.le
      _ = α := div_mul_cancel₀ _ hm.ne'
  have hmean : ∑ i, t i = N * a := by
    simp only [t, ← Finset.mul_sum, hsum, mul_one, a]
    exact (mul_div_cancel₀ _ hN.ne').symm
  have ha : a ≤ α := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
    rw [hmean, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hs
    exact le_of_mul_le_mul_left hs hN
  have ha₀ : 0 < 1 - a := sub_pos.mpr (ha.trans_lt hα₁)
  have hα₀ : 0 < 1 - α := sub_pos.mpr hα₁
  have hvar : V = (∑ i, v i ^ 2) - 1 / N := by
    have hexpand (i : ι) : (v i - 1 / N) ^ 2 =
        v i ^ 2 - (2 / N) * v i + (1 / N) ^ 2 := by ring
    simp only [V, hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum, mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      show (Fintype.card ι : ℝ) = N from rfl]
    field_simp [hN.ne']
    ring
  have hV : 0 < V := by
    obtain ⟨j, hj⟩ := hnu
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero (sub_ne_zero.mpr hj)⟩
  have hbsub : b - a = scale * V := by rw [hvar]; simp only [b, a, mul_sub, mul_one_div]
  have hvsum : ∑ i, (t i - a) ^ 2 = scale ^ 2 * V := by
    dsimp only [V]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [t, a]
    ring
  have hcoeff : scale / (2 * (1 - α)) < N := by
    have hLt : 1 / m < N :=
      (div_lt_iff₀ hm).mpr (by
        have h := (div_lt_iff₀ hN).mp hmmean
        simpa only [mul_comm] using h)
    have hA : α ≤ 2 * (1 - α) := by linarith
    apply (div_lt_iff₀ (mul_pos (by norm_num) hα₀)).mpr
    calc
      scale ≤ (2 * (1 - α)) * (1 / m) := by
        simpa only [scale, div_eq_mul_inv, one_mul] using
          mul_le_mul_of_nonneg_right hA (inv_nonneg.mpr hm.le)
      _ < (2 * (1 - α)) * N := mul_lt_mul_of_pos_left hLt (mul_pos (by norm_num) hα₀)
      _ = N * (2 * (1 - α)) := mul_comm _ _
  change -N * ((b - a) / (1 - a)) +
    (∑ i, (t i - a) ^ 2) / (2 * (1 - α) * (1 - a)) < 0
  rw [hbsub, hvsum]
  have hfactor : -N * ((scale * V) / (1 - a)) + scale ^ 2 * V / (2 * (1 - α) * (1 - a)) =
      (scale * V / (1 - a)) * (scale / (2 * (1 - α)) - N) := by
    field_simp [ha₀.ne', hα₀.ne']
    ring
  rw [hfactor]
  exact mul_neg_of_pos_of_neg (div_pos (mul_pos hscale hV) ha₀) (sub_neg.mpr hcoeff)


/-- The sum of the logarithms of positive entries is bounded by the cardinality
times the logarithm of their arithmetic mean. -/
theorem sum_log_le_card_mul_log_mean {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℝ) (hx : ∀ i ∈ s, 0 < x i) :
    let N : ℝ := s.card
    (∑ i ∈ s, log (x i)) ≤ N * log ((∑ i ∈ s, x i) / N) := by
  let N : ℝ := s.card
  let μ := (∑ i ∈ s, x i) / N
  have hN : 0 < N := by
    change 0 < (s.card : ℝ)
    exact_mod_cast hs.card_pos
  have hμ : 0 < μ := div_pos (Finset.sum_pos hx hs) hN
  have hlog (i : ι) (hi : i ∈ s) : log (x i) ≤ log μ + (x i / μ - 1) := by
    have h := log_le_sub_one_of_pos (div_pos (hx i hi) hμ)
    rw [log_div (hx i hi).ne' hμ.ne'] at h
    linarith
  have hwhole := Finset.sum_le_sum hlog
  have hsum : (∑ i ∈ s, x i) / μ = N := by
    change (∑ i ∈ s, x i) / ((∑ i ∈ s, x i) / N) = N
    field_simp [hN.ne', (Finset.sum_pos hx hs).ne']
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hsum,
    Finset.sum_const, nsmul_eq_mul, mul_one, show (s.card : ℝ) = N from rfl,
    sub_self, add_zero] using hwhole

end Real
