/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Numlib.Optimization.FischerBurmeister

/-!
# Scalar Fischer–Burmeister estimates

The residual is comparable to the minimum of its arguments. Its derivative
coefficients lie in a shifted unit disk. Multiplying the coefficient by
the residual removes the singularity of direction normalization.
-/

namespace Numlib.Optimization

/-- The Euclidean radius of a pair of real coordinates. -/
noncomputable def fischerBurmeisterRadius (p : ℝ × ℝ) : ℝ := √(p.1 ^ 2 + p.2 ^ 2)

/-- The ordinary derivative coefficients away from the origin, extended
at the origin by the center of the shifted disk. -/
noncomputable def fischerBurmeisterWeights (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / fischerBurmeisterRadius p - 1, p.2 / fischerBurmeisterRadius p - 1)

/-- The coefficients agree with the ordinary derivative away from zero.
At zero they can take any value in the shifted closed Euclidean unit disk. -/
def IsFischerBurmeisterWeights (p c : ℝ × ℝ) : Prop :=
  (c.1 + 1) ^ 2 + (c.2 + 1) ^ 2 ≤ 1 ∧
    (p ≠ 0 → c = fischerBurmeisterWeights p)

theorem fischerBurmeisterRadius_nonneg (p : ℝ × ℝ) : 0 ≤ fischerBurmeisterRadius p :=
  Real.sqrt_nonneg _

theorem fischerBurmeisterRadius_sq (p : ℝ × ℝ) :
    fischerBurmeisterRadius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem fischerBurmeisterRadius_pos {p : ℝ × ℝ} (hp : p ≠ 0) :
    0 < fischerBurmeisterRadius p := by
  have hs := fischerBurmeisterRadius_sq p
  by_contra! hn
  have he : fischerBurmeisterRadius p = 0 :=
    le_antisymm hn (fischerBurmeisterRadius_nonneg p)
  rw [he, zero_pow (by decide), eq_comm, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
    at hs
  exact hp (Prod.ext (sq_eq_zero_iff.mp hs.1) (sq_eq_zero_iff.mp hs.2))

theorem abs_fst_le_fischerBurmeisterRadius (p : ℝ × ℝ) :
    |p.1| ≤ fischerBurmeisterRadius p := by
  have hs := fischerBurmeisterRadius_sq p
  by_contra! hn
  have hlt := sq_lt_sq' (show -|p.1| < fischerBurmeisterRadius p by
    linarith [fischerBurmeisterRadius_nonneg p, abs_nonneg p.1, hn]) hn
  rw [sq_abs] at hlt
  linarith [sq_nonneg p.2]

theorem abs_snd_le_fischerBurmeisterRadius (p : ℝ × ℝ) :
    |p.2| ≤ fischerBurmeisterRadius p := by
  simpa only [fischerBurmeisterRadius, add_comm] using abs_fst_le_fischerBurmeisterRadius (p.2, p.1)

theorem isFischerBurmeisterWeights_weights (p : ℝ × ℝ) :
    IsFischerBurmeisterWeights p (fischerBurmeisterWeights p) := by
  refine ⟨?_, fun _ ↦ rfl⟩
  by_cases hp : p = 0
  · subst p
    norm_num [fischerBurmeisterWeights]
  · simp only [fischerBurmeisterWeights, sub_add_cancel]
    have hr := (fischerBurmeisterRadius_pos hp).ne'
    rw [div_pow, div_pow, ← add_div, ← fischerBurmeisterRadius_sq, div_self (pow_ne_zero _ hr)]

theorem IsFischerBurmeisterWeights.unit_fst {p c : ℝ × ℝ} (h : IsFischerBurmeisterWeights p c) :
    |c.1 + 1| ≤ 1 := by
  obtain ⟨h, _⟩ := h
  rw [abs_le]
  exact ⟨by nlinarith [sq_nonneg (c.2 + 1)], by nlinarith [sq_nonneg (c.2 + 1)]⟩

theorem IsFischerBurmeisterWeights.unit_snd {p c : ℝ × ℝ} (h : IsFischerBurmeisterWeights p c) :
    |c.2 + 1| ≤ 1 := by
  obtain ⟨h, _⟩ := h
  rw [abs_le]
  exact ⟨by nlinarith [sq_nonneg (c.1 + 1)], by nlinarith [sq_nonneg (c.1 + 1)]⟩

/-- Shifted disk coefficients are nonpositive, bounded in absolute value
by two and uniformly separated from the origin. -/
theorem IsFischerBurmeisterWeights.bounds {p c : ℝ × ℝ} (h : IsFischerBurmeisterWeights p c) :
    c.1 ≤ 0 ∧ c.2 ≤ 0 ∧ max |c.1| |c.2| ≤ 2 ∧
      3 - 2 * √(2 : ℝ) ≤ c.1 ^ 2 + c.2 ^ 2 := by
  have h₁ := abs_le.mp h.unit_fst
  have h₂ := abs_le.mp h.unit_snd
  have hSumSq : (c.1 + 1 + (c.2 + 1)) ^ 2 ≤ 2 := by
    nlinarith only [h.1, sq_nonneg (c.1 - c.2)]
  have hs : c.1 + 1 + (c.2 + 1) ≤ √(2 : ℝ) := by
    by_contra! hn
    have hh := sq_lt_sq' (show -(c.1 + 1 + (c.2 + 1)) < √(2 : ℝ) by
      linarith [Real.sqrt_nonneg (2 : ℝ)]) hn
    rw [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))] at hh
    exact hSumSq.not_gt hh
  have hs2 : √(2 : ℝ) ≤ 2 := by
    have h := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hc : (2 - √(2 : ℝ)) ^ 2 ≤ (-(c.1 + c.2)) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hs2) (by linarith) _
  refine ⟨by linarith, by linarith, max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩), ?_⟩
  nlinarith only [hc, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), sq_nonneg (c.1 - c.2)]

theorem IsFischerBurmeisterWeights.radius_smul {p c : ℝ × ℝ}
    (h : IsFischerBurmeisterWeights p c) :
    fischerBurmeisterRadius p • (c + ((1, 1) : ℝ × ℝ)) = p := by
  by_cases hp : p = 0
  · subst p
    simp [fischerBurmeisterRadius]
  · rw [h.2 hp]
    have hr := (fischerBurmeisterRadius_pos hp).ne'
    refine Prod.ext ?_ ?_ <;>
      simp only [fischerBurmeisterWeights, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
        Prod.snd_add, sub_add_cancel, smul_eq_mul] <;> field_simp

private theorem abs_fischerBurmeister_le_three_mul_radius (p : ℝ × ℝ) :
    |fischerBurmeister p.1 p.2| ≤ 3 * fischerBurmeisterRadius p := by
  have hr := fischerBurmeisterRadius_nonneg p
  change |fischerBurmeisterRadius p - p.1 - p.2| ≤ _
  have h := (abs_sub (fischerBurmeisterRadius p - p.1) p.2).trans
    (add_le_add (abs_sub (fischerBurmeisterRadius p) p.1) le_rfl)
  rw [abs_of_nonneg hr] at h
  linarith [abs_fst_le_fischerBurmeisterRadius p, abs_snd_le_fischerBurmeisterRadius p]

private theorem abs_sub_fischerBurmeisterRadius_le (p q : ℝ × ℝ) :
    |fischerBurmeisterRadius p - fischerBurmeisterRadius q| ≤ 2 * ‖p - q‖ := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap
  have hn (v : ℝ × ℝ) : ‖L v‖ = fischerBurmeisterRadius v := by
    change ‖WithLp.toLp 2 v‖ = _
    rw [WithLp.prod_norm_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs,
      fischerBurmeisterRadius]
  rw [← hn p, ← hn q]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← map_sub, hn]
  have h₁ : |(p - q).1| ≤ ‖p - q‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
  have h₂ : |(p - q).2| ≤ ‖p - q‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
  have hsq := fischerBurmeisterRadius_sq (p - q)
  have hb₁ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have hb₂ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at hb₁ hb₂
  by_contra! hne
  have hp : 0 ≤ fischerBurmeisterRadius (p - q) := fischerBurmeisterRadius_nonneg _
  nlinarith only [sq_lt_sq' (show -fischerBurmeisterRadius (p - q) < 2 * ‖p - q‖ by
    linarith [norm_nonneg (p - q)]) hne, hsq, hb₁, hb₂, sq_nonneg ‖p - q‖]

/-- After weighting by the residual at the first point, changing arbitrary
admissible coefficients has a globally Lipschitz bound. -/
theorem IsFischerBurmeisterWeights.abs_weightDifference_mul_le {p q c e : ℝ × ℝ}
    (hp : IsFischerBurmeisterWeights p c) (hq : IsFischerBurmeisterWeights q e) :
    ‖c - e‖ * |fischerBurmeister p.1 p.2| ≤ 9 * ‖p - q‖ := by
  let r := fischerBurmeisterRadius
  let onePair : ℝ × ℝ := (1, 1)
  have hScale : r p • (c - e) = (p - q) - (r p - r q) • (e + onePair) := by
    have h₁ : r p • (c + onePair) = p := hp.radius_smul
    have h₂ : r q • (e + onePair) = q := hq.radius_smul
    calc
      _ = (r p • (c + onePair) - r q • (e + onePair)) -
          (r p - r q) • (e + onePair) := by
        simp only [sub_smul, smul_add, smul_sub]
        abel
      _ = _ := congrArg₂ (fun u v ↦ (u - v) - (r p - r q) • (e + onePair)) h₁ h₂
  have hEq : ‖r p • (c - e)‖ = r p * ‖c - e‖ := by
    rw [norm_smul, Real.norm_of_nonneg (fischerBurmeisterRadius_nonneg p)]
  have hUnit : ‖e + onePair‖ ≤ 1 := by
    change max ‖e.1 + 1‖ ‖e.2 + 1‖ ≤ 1
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le hq.unit_fst hq.unit_snd
  have hBound : r p * ‖c - e‖ ≤ 3 * ‖p - q‖ := by
    rw [← hEq, hScale]
    calc
      _ ≤ ‖p - q‖ + ‖(r p - r q) • (e + onePair)‖ := norm_sub_le _ _
      _ ≤ ‖p - q‖ + (2 * ‖p - q‖) * 1 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add le_rfl (mul_le_mul (abs_sub_fischerBurmeisterRadius_le p q)
          hUnit (norm_nonneg _) (by positivity))
      _ = _ := by ring
  calc
    _ ≤ ‖c - e‖ * (3 * r p) :=
      mul_le_mul_of_nonneg_left (abs_fischerBurmeister_le_three_mul_radius p) (norm_nonneg _)
    _ = 3 * (r p * ‖c - e‖) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hBound (by norm_num)).trans_eq (by ring)

/-- The residual is comparable to the minimum of its arguments. -/
theorem abs_fischerBurmeister_bounds_min (a b : ℝ) :
    (2 / (2 + √(2 : ℝ))) * |min a b| ≤ |fischerBurmeister a b| ∧
      |fischerBurmeister a b| ≤ (2 + √(2 : ℝ)) * |min a b| := by
  wlog hab : a ≤ b generalizing a b
  · have hs : fischerBurmeister a b = fischerBurmeister b a := by
      unfold fischerBurmeister
      rw [add_comm (a ^ 2)]
      ring
    rw [hs, min_comm]
    exact this b a (le_of_not_ge hab)
  rw [min_eq_left hab]
  let r := fischerBurmeisterRadius (a, b)
  have hr : 0 ≤ r := fischerBurmeisterRadius_nonneg _
  have hra : |a| ≤ r := abs_fst_le_fischerBurmeisterRadius (a, b)
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := fischerBurmeisterRadius_sq _
  have hs2 := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hs0 := Real.sqrt_nonneg (2 : ℝ)
  have hm : 0 < 2 + √(2 : ℝ) := by positivity
  have hF : fischerBurmeister a b = r - a - b := rfl
  by_cases hsum : 0 < a + b
  · have hb : 0 < b := by linarith
    have hAb : |a| ≤ b := abs_le.mpr ⟨by linarith, hab⟩
    have hR : r ≤ √(2 : ℝ) * b := by
      have hAs := pow_le_pow_left₀ (abs_nonneg _) hAb 2
      rw [sq_abs] at hAs
      by_contra! hn
      have hh := sq_lt_sq' (show -r < √(2 : ℝ) * b by
        linarith [mul_nonneg hs0 hb.le]) hn
      rw [mul_pow, hs2, hr2] at hh
      linarith
    let s := r + a + b
    have hsb : b ≤ s := by dsimp [s]; linarith [neg_abs_le a]
    have hs : 0 < s := hb.trans_le hsb
    have hsR : s ≤ (2 + √(2 : ℝ)) * b := by dsimp [s]; linarith
    have he : |fischerBurmeister a b| * s = 2 * |a| * b := by
      rw [← abs_of_pos hs, ← abs_mul, hF, show (r - a - b) * s = -(2 * a * b) by
        dsimp [s]
        nlinarith only [hr2], abs_neg, abs_mul, abs_mul, abs_of_pos hb, abs_of_pos
          (by norm_num : (0 : ℝ) < 2)]
    constructor
    · rw [div_mul_eq_mul_div, div_le_iff₀ hm]
      apply (mul_le_mul_iff_left₀ hb).mp
      calc
        _ = |fischerBurmeister a b| * s := by rw [← he]
        _ ≤ |fischerBurmeister a b| * ((2 + √(2 : ℝ)) * b) :=
          mul_le_mul_of_nonneg_left hsR (abs_nonneg _)
        _ = _ := by ring
    · have hh : |fischerBurmeister a b| * b ≤ 2 * |a| * b :=
        (mul_le_mul_of_nonneg_left hsb (abs_nonneg _)).trans_eq he
      exact ((mul_le_mul_iff_left₀ hb).mp hh).trans
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · have ha : a ≤ 0 := by linarith
    have hAb : |b| ≤ -a := abs_le.mpr ⟨by simpa only [neg_neg] using hab, by linarith⟩
    have hR : r ≤ √(2 : ℝ) * (-a) := by
      have hBs := pow_le_pow_left₀ (abs_nonneg _) hAb 2
      rw [sq_abs, neg_sq] at hBs
      by_contra! hn
      have hh := sq_lt_sq' (show -r < √(2 : ℝ) * (-a) by
        linarith [mul_nonneg hs0 (neg_nonneg.mpr ha)]) hn
      rw [mul_pow, hs2, hr2, neg_sq] at hh
      linarith
    rw [hF, abs_of_nonneg (show 0 ≤ r - a - b by linarith), abs_of_nonpos ha]
    constructor
    · refine (mul_le_of_le_one_left (by linarith : 0 ≤ -a) ?_).trans ?_
      · exact (div_le_one hm).mpr (by linarith)
      · linarith [show -a ≤ r by simpa only [abs_of_nonpos ha] using hra]
    · linarith

/-- The normalized Fischer–Burmeister coefficients are continuous away from zero. -/
theorem continuousAt_fischerBurmeisterWeights {p : ℝ × ℝ} (hp : p ≠ 0) :
    ContinuousAt fischerBurmeisterWeights p := by
  have hr : Continuous fischerBurmeisterRadius := by
    unfold fischerBurmeisterRadius
    fun_prop
  have h0 := (fischerBurmeisterRadius_pos hp).ne'
  unfold fischerBurmeisterWeights
  exact ((continuous_fst.continuousAt.div hr.continuousAt h0).sub continuousAt_const).prodMk
    ((continuous_snd.continuousAt.div hr.continuousAt h0).sub continuousAt_const)

/-- A negative input coordinate is equivalent to a positive FB residual. -/
theorem fischerBurmeister_pos_iff {a b : ℝ} :
    0 < fischerBurmeister a b ↔ a < 0 ∨ b < 0 := by
  let r := fischerBurmeisterRadius (a, b)
  have h₀ : 0 ≤ r := fischerBurmeisterRadius_nonneg _
  have hs : r ^ 2 = a ^ 2 + b ^ 2 := fischerBurmeisterRadius_sq _
  have h₁ : a ≤ r := (le_abs_self a).trans (abs_fst_le_fischerBurmeisterRadius (a, b))
  have h₂ : b ≤ r := (le_abs_self b).trans (abs_snd_le_fischerBurmeisterRadius (a, b))
  change 0 < r - a - b ↔ _
  constructor
  · intro hf
    by_contra! hn
    have hlt : (a + b) ^ 2 < r ^ 2 := sq_lt_sq'
      (by linarith only [hn.1, hn.2, hf]) (by linarith only [hf])
    nlinarith only [hs, hlt, mul_nonneg hn.1 hn.2]
  · intro h
    rcases h with h | h <;> linarith only [h, h₁, h₂]

/-- Both coordinates are strictly positive exactly when the FB residual is negative. -/
theorem fischerBurmeister_neg_iff {a b : ℝ} :
    fischerBurmeister a b < 0 ↔ 0 < a ∧ 0 < b := by
  let r := fischerBurmeisterRadius (a, b)
  have h₀ : 0 ≤ r := fischerBurmeisterRadius_nonneg _
  have hs : r ^ 2 = a ^ 2 + b ^ 2 := fischerBurmeisterRadius_sq _
  have h₁ : a ≤ r := (le_abs_self a).trans (abs_fst_le_fischerBurmeisterRadius (a, b))
  have h₂ : b ≤ r := (le_abs_self b).trans (abs_snd_le_fischerBurmeisterRadius (a, b))
  change r - a - b < 0 ↔ _
  constructor
  · intro hf
    exact ⟨by linarith only [hf, h₂], by linarith only [hf, h₁]⟩
  · rintro ⟨ha, hb⟩
    by_contra! hn
    have hn' : (a + b) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (add_nonneg ha.le hb.le) (by linarith only [hn]) _
    nlinarith only [hs, hn', mul_pos ha hb]

end Numlib.Optimization
