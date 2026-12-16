/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Ye, Section 2.1: Scalar volume estimates for central cuts

Two successive estimates for inscribed ellipsoid volumes imply that a closed
central half retains at most $843/1000$ of the original John volume.
This is §2.1 of [ye1997interior].
-/

open Set

namespace Ye

private noncomputable def cutProfile (q t : ℝ) : ℝ :=
  t * Real.exp (2 - 2 * Real.sqrt (t * (1 + q * t / 4)))

private theorem cutProfile_mono {q b : ℝ} (hq : 0 ≤ q)
    (hb : b * (1 + q * b / 2) ^ 2 ≤ 1) :
    MonotoneOn (cutProfile q) (Ioc 0 b) := by
  have hderiv (x : ℝ) (hx : 0 < x) :
      HasDerivAt (cutProfile q)
        (Real.exp (2 - 2 * Real.sqrt (x * (1 + q * x / 4))) *
          (1 - x * (1 + q * x / 2) / Real.sqrt (x * (1 + q * x / 4)))) x := by
    have hp : 0 < x * (1 + q * x / 4) := by positivity
    have hf : HasDerivAt (fun t : ℝ ↦ t * (1 + q * t / 4)) (1 + q * x / 2) x := by
      convert (hasDerivAt_id x).mul ((((hasDerivAt_id x).const_mul q).div_const 4).const_add 1)
        using 1
      · funext t
        simp only [Pi.mul_apply, id_eq]
      · simp only [id_eq]
        ring
    have h := (hasDerivAt_id x).mul ((hf.sqrt hp.ne').const_mul 2 |>.const_sub 2 |>.exp)
    convert h using 1
    · rfl
    · simp only [id_eq]
      field_simp [(Real.sqrt_pos.mpr hp).ne']
      ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 b)
  · exact fun x hx ↦ (hderiv x hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hderiv x hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hderiv x hx.1).deriv]
    have hx₀ : 0 < x := hx.1
    have hx₁ : x ≤ b := hx.2.le
    have hb₀ := hx₀.le.trans hx₁
    have hcut : Real.sqrt x * (1 + q * x / 2) ≤ 1 := by
      apply (sq_le_sq₀ (by positivity) zero_le_one).mp
      rw [mul_pow, Real.sq_sqrt hx₀.le, one_pow]
      exact (show x * (1 + q * x / 2) ^ 2 ≤ b * (1 + q * b / 2) ^ 2 by gcongr).trans hb
    have hs : x * (1 + q * x / 2) ≤ Real.sqrt (x * (1 + q * x / 4)) := calc
      _ = Real.sqrt x * (Real.sqrt x * (1 + q * x / 2)) := by
        rw [← mul_assoc, Real.mul_self_sqrt hx.1.le]
      _ ≤ Real.sqrt x := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hcut (Real.sqrt_nonneg _)
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hq (sq_nonneg x)])
    have hpos : 0 < Real.sqrt (x * (1 + q * x / 4)) := by positivity
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ((div_le_one₀ hpos).mpr hs))

private theorem exp_point384_le : Real.exp (384 / 1000) ≤ 147 / 100 := by
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 5) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem exp_point268_le : Real.exp (268 / 1000) ≤ 327 / 250 := by
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 5) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem cutProfile_one_le_of_le_four_sevenths {x : ℝ}
    (hx : 0 < x) (hx' : x ≤ 4 / 7) : cutProfile 1 x ≤ 843 / 1000 := by
  have h := cutProfile_mono (q := 1) (b := 4 / 7) (by norm_num) (by norm_num)
    (show x ∈ Ioc 0 (4 / 7 : ℝ) from ⟨hx, hx'⟩)
    (show (4 / 7 : ℝ) ∈ Ioc 0 (4 / 7 : ℝ) from ⟨by norm_num, le_rfl⟩) hx'
  apply h.trans
  unfold cutProfile
  have hs : (808 / 1000 : ℝ) ≤ Real.sqrt (4 / 7 * (1 + 1 * (4 / 7) / 4)) := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  calc
    _ ≤ (4 / 7) * Real.exp (384 / 1000) := by gcongr; linarith
    _ ≤ (4 / 7) * (147 / 100) := by gcongr; exact exp_point384_le
    _ ≤ _ := by norm_num

private theorem cutProfile_eighth_le {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    cutProfile (1 / 8) x ≤ 981 / 1000 := by
  by_cases h : x ≤ 3 / 4
  · have hq : cutProfile (1 / 8) x ≤ cutProfile 0 x := by
      unfold cutProfile
      gcongr; nlinarith [sq_nonneg x]
    have hmono := cutProfile_mono (q := 0) (b := 3 / 4) (by norm_num) (by norm_num)
      (show x ∈ Ioc 0 (3 / 4 : ℝ) from ⟨hx, h⟩)
      (show (3 / 4 : ℝ) ∈ Ioc 0 (3 / 4 : ℝ) from ⟨by norm_num, le_rfl⟩) h
    refine hq.trans (hmono.trans ?_)
    have hs : (866 / 1000 : ℝ) ≤ Real.sqrt (3 / 4) := by
      apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
      norm_num
    have h' : cutProfile 0 (3 / 4) ≤ (3 / 4) * Real.exp (268 / 1000) := by
      simp only [cutProfile, zero_mul, zero_div, add_zero, mul_one]
      gcongr; linarith
    calc
      _ ≤ _ := h'
      _ ≤ (3 / 4) * (327 / 250) := by gcongr; exact exp_point268_le
      _ ≤ _ := by norm_num
  · have h3 : (3 / 4 : ℝ) ≤ x := (lt_of_not_ge h).le
    let u := Real.sqrt (1 + x / 32)
    let v := Real.sqrt x
    have hv : (6 / 7 : ℝ) ≤ v := (Real.le_sqrt (by norm_num) hx.le).mpr (by linarith)
    have hu : 1 ≤ u := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hu' : u ≤ 33 / 32 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    have hdiff : 9 / 910 ≤ v * (u - 1) := by
      have heq : (u - 1) * (u + 1) = x / 32 := by
        have hs := Real.sq_sqrt (show 0 ≤ 1 + x / 32 by positivity)
        change u ^ 2 = 1 + x / 32 at hs
        nlinarith only [hs]
      have hs : u - 1 = x / (32 * (u + 1)) := by
        apply (eq_div_iff (by positivity)).mpr
        linarith only [mul_left_comm (u - 1) 32 (u + 1), congrArg (32 * ·) heq]
      rw [hs]
      calc
        (9 / 910 : ℝ) = (6 / 7) * ((3 / 4) / (32 * (65 / 32))) := by norm_num
        _ ≤ _ := by gcongr; linarith
    have hsqrt : Real.sqrt (x * (1 + (1 / 8) * x / 4)) = v * u := by
      rw [Real.sqrt_mul hx.le]
      congr 2
      ring
    have hxv : x = v ^ 2 := (Real.sq_sqrt hx.le).symm
    have hone : x * Real.exp (2 - 2 * v) ≤ 1 := by
      have hbase : v * Real.exp (1 - v) ≤ 1 := by
        have hreal := Real.mul_exp_neg_le_exp_neg_one v
        rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc, mul_comm v (Real.exp 1), mul_assoc]
        calc
          _ ≤ Real.exp 1 * (Real.exp (-1)) := mul_le_mul_of_nonneg_left hreal (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; norm_num
      rw [show 2 - 2 * v = (1 - v) + (1 - v) by ring, Real.exp_add]
      calc
        _ = (v * Real.exp (1 - v)) ^ 2 := by
          conv_lhs => rw [hxv]
          ring
        _ ≤ 1 := by nlinarith [mul_nonneg (Real.sqrt_nonneg x) (Real.exp_pos (1 - v)).le]
    have he : Real.exp (-(9 / 455)) ≤ 455 / 464 := by
      rw [Real.exp_neg]
      have hl : (464 / 455 : ℝ) ≤ Real.exp (9 / 455) := by
        convert Real.add_one_le_exp (9 / 455 : ℝ) using 1; norm_num
      have hpos : (0 : ℝ) < 464 / 455 := by norm_num
      exact ((inv_le_inv₀ (Real.exp_pos _) hpos).mpr hl).trans_eq (by norm_num)
    calc
      cutProfile (1 / 8) x = (x * Real.exp (2 - 2 * v)) * Real.exp (-2 * (v * (u - 1))) := by
        rw [cutProfile, hsqrt, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ 1 * Real.exp (-(9 / 455)) := by gcongr; linarith
      _ ≤ _ := by linarith only [he]

/-- Two successive one-step estimates imply the constant in Ye's central cut bound. -/
theorem johnCut_scalar_bound {α s β t D E : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hs : α ≤ s) (ht : β * (s / (4 + s)) ≤ t)
    (hD : D ≤ α * Real.exp (2 - 2 * Real.sqrt (α * (1 + s / 4))))
    (hE : E ≤ β * Real.exp (2 - 2 * Real.sqrt (β * (1 + t / 4))))
    (hE₀ : 0 ≤ E) (hDE : E ^ 2 = D * (1 + s / 4)) :
    D ≤ 843 / 1000 := by
  by_cases h : α ≤ 4 / 7
  · apply hD.trans
    refine le_trans ?_ (cutProfile_one_le_of_le_four_sevenths hα h)
    unfold cutProfile
    gcongr
    simpa only [one_mul] using hs
  · have hs' : 4 / 7 < s := (lt_of_not_ge h).trans_le hs
    have hts : (1 / 8 : ℝ) ≤ s / (4 + s) :=
      (le_div_iff₀ (by linarith)).mpr (by linarith)
    have ht' : β / 8 ≤ t := by
      simpa only [mul_one_div] using (mul_le_mul_of_nonneg_left hts hβ.le).trans ht
    have hE' : E ≤ 981 / 1000 := hE.trans (le_trans (by unfold cutProfile; gcongr; linarith)
      (cutProfile_eighth_le hβ hβ₁))
    have hD₀ : 0 ≤ D := by
      rw [← mul_nonneg_iff_of_pos_right (show 0 < 1 + s / 4 by linarith), ← hDE]
      exact sq_nonneg _
    have hD' : D * (8 / 7) ≤ (981 / 1000) ^ 2 := calc
      _ ≤ D * (1 + s / 4) := by gcongr; linarith
      _ = E ^ 2 := hDE.symm
      _ ≤ _ := (sq_le_sq₀ hE₀ (by norm_num)).mpr hE'
    linarith only [hD']

end Ye
