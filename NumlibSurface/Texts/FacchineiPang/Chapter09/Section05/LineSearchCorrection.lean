/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.FischerBurmeister.Differential
import Numlib.Nonlinear.FixedPoint
import Mathlib.Analysis.Convex.Strong.InnerProductSpace

/-!
# Source counterexamples for two printed complementarity updates

Source: [facchinei2003finite], Volume II, Exercises 9.5.7 and 9.5.9,
printed page 879 (PDF page 290).
-/

open Numlib.Optimization Set Topology

namespace FacchineiPang.Chapter09

private theorem rawFB_direction_one_pos :
    0 < -(deriv (fun b ↦ fischerBurmeister 1 b) 1) := by
  have hp : ((1, 1) : ℝ × ℝ) ≠ 0 := by norm_num [Prod.ext_iff]
  have hP : HasDerivAt (fun b : ℝ ↦ ((1 : ℝ), b)) (0, 1) 1 :=
    (hasDerivAt_const (1 : ℝ) (1 : ℝ)).prodMk (hasDerivAt_id (1 : ℝ))
  have hd := ((hasFDerivAt_fischerBurmeister hp).comp_hasDerivAt 1 hP).deriv
  change 0 < -(deriv ((fun q : ℝ × ℝ ↦ fischerBurmeister q.1 q.2) ∘ fun b : ℝ ↦ (1, b)) 1)
  rw [hd]
  have hs : (1 : ℝ) < √(2 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  norm_num [fischerBurmeisterWeights, fischerBurmeisterRadius]
  simpa only [one_div] using ((div_lt_one (zero_lt_one.trans hs)).mpr hs)

private theorem fb_merit_identity_eq {x : ℝ} (hx : 0 ≤ x) :
    fischerBurmeister x x ^ 2 / 2 = (√(2 : ℝ) - 2) ^ 2 * x ^ 2 / 2 := by
  unfold fischerBurmeister
  rw [← two_mul, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_sq_eq_abs,
    abs_of_nonneg hx]
  ring

private theorem deriv_fb_merit_identity_one :
    deriv (fun x : ℝ ↦ fischerBurmeister x x ^ 2 / 2) 1 = (√(2 : ℝ) - 2) ^ 2 := by
  let c := (√(2 : ℝ) - 2) ^ 2
  have hP : HasDerivAt (fun x : ℝ ↦ c * x ^ 2 / 2) c 1 := by
    convert (((hasDerivAt_pow 2 (1 : ℝ)).const_mul c).div_const 2) using 1
    norm_num
  exact (hP.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact fb_merit_identity_eq hx.le)).deriv

/-- Exercise 9.5.7. The scalar identity field is strongly monotone. From
the initial point one, the printed test rejects every step in `(0, 1]`.
This includes every trial in the printed backtracking rule. -/
theorem exercise_9_5_7_no_accepted_step :
    let θ := fun x : ℝ ↦ fischerBurmeister x x ^ 2 / 2
    let d := -(deriv (fun b ↦ fischerBurmeister 1 b) 1)
    IsStronglyMonotoneWith ℝ (fun x : ℝ ↦ x) 1 ∧
      ∀ γ t : ℝ, 0 < γ → γ < 1 → 0 < t → t ≤ 1 →
        θ 1 + γ * t ^ 2 * (deriv θ 1 * d) < θ (1 + t * d) := by
  let θ := fun x : ℝ ↦ fischerBurmeister x x ^ 2 / 2
  let d := -(deriv (fun b ↦ fischerBurmeister 1 b) 1)
  let c := (√(2 : ℝ) - 2) ^ 2
  change IsStronglyMonotoneWith ℝ (fun x : ℝ ↦ x) 1 ∧
    ∀ γ t : ℝ, 0 < γ → γ < 1 → 0 < t → t ≤ 1 →
      θ 1 + γ * t ^ 2 * (deriv θ 1 * d) < θ (1 + t * d)
  refine ⟨isStronglyMonotoneWith_id, ?_⟩
  have hd : 0 < d := rawFB_direction_one_pos
  have hc : 0 < c := sq_pos_of_ne_zero (sub_ne_zero.mpr
    ((Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)).ne)
  intro γ t _ hγ ht ht'
  have hsmall : γ * t ^ 2 < t :=
    (mul_lt_mul_of_pos_right hγ (sq_pos_of_pos ht)).trans_le
      (by simpa [pow_two] using mul_le_mul_of_nonneg_right ht' ht.le)
  have hdiff : θ 1 + t * (c * d) ≤ θ (1 + t * d) := by
    change fischerBurmeister 1 1 ^ 2 / 2 + t * (c * d) ≤
      fischerBurmeister (1 + t * d) (1 + t * d) ^ 2 / 2
    rw [fb_merit_identity_eq zero_le_one, fb_merit_identity_eq (by positivity)]
    change c * 1 ^ 2 / 2 + t * (c * d) ≤ c * (1 + t * d) ^ 2 / 2
    nlinarith [mul_nonneg hc.le (sq_nonneg (t * d))]
  change θ 1 + γ * t ^ 2 *
    (deriv (fun x : ℝ ↦ fischerBurmeister x x ^ 2 / 2) 1 * d) < θ (1 + t * d)
  rw [deriv_fb_merit_identity_one]
  exact (add_lt_add_right (mul_lt_mul_of_pos_right hsmall (mul_pos hc hd)) _).trans_le hdiff

/-- Exercise 9.5.9(a). For the smooth strongly convex quadratic objective
the printed direction makes a strictly positive pairing with its derivative
at the feasible point one. -/
theorem exercise_9_5_9_a_counterexample :
    let f := fun x : ℝ ↦ x ^ 2 / 2
    let d := -(deriv (fun b ↦ fischerBurmeister 1 b) (deriv f 1))
    StrongConvexOn univ 1 f ∧ ContDiff ℝ 1 f ∧
      (1 : ℝ) ∈ Ici 0 ∧ 0 < deriv f 1 * d := by
  let f := fun x : ℝ ↦ x ^ 2 / 2
  let d := -(deriv (fun b ↦ fischerBurmeister 1 b) (deriv f 1))
  change StrongConvexOn univ 1 f ∧ ContDiff ℝ 1 f ∧
    (1 : ℝ) ∈ Ici 0 ∧ 0 < deriv f 1 * d
  refine ⟨?_, (contDiff_id.pow 2).div_const _, mem_Ici.mpr zero_le_one, ?_⟩
  · rw [strongConvexOn_iff_convex]
    convert convexOn_const (c := (0 : ℝ)) (convex_univ (𝕜 := ℝ)) using 1
    funext x
    simp [f, Real.norm_eq_abs, sq_abs]
    ring
  · have hf : deriv f 1 = 1 := by
      simp [f]
    unfold d
    rw [hf, one_mul]
    exact rawFB_direction_one_pos

/-- Exercise 9.5.9(b). The printed rule cannot generate its first iterate
from the feasible point one for the strongly convex quadratic. Here the
right-hand slope is that of the Fischer–Burmeister merit of its gradient,
as in the printed test. -/
theorem exercise_9_5_9_b_no_accepted_step :
    let f := fun x : ℝ ↦ x ^ 2 / 2
    let θ := fun x ↦ fischerBurmeister x (deriv f x) ^ 2 / 2
    let d := -(deriv (fun b ↦ fischerBurmeister 1 b) (deriv f 1))
    ∀ γ t : ℝ, 0 < γ → γ < 1 → 0 < t → t ≤ 1 →
      f 1 + γ * t ^ 2 * (deriv θ 1 * d) < f (1 + t * d) := by
  intro f θ d γ t hγ hγ' ht ht'
  have hf (x : ℝ) : deriv f x = x := by
    simp [f]
  have hθ : θ = fun x : ℝ ↦ fischerBurmeister x x ^ 2 / 2 := by
    funext x
    change fischerBurmeister x (deriv f x) ^ 2 / 2 = _
    rw [hf]
  have hd : 0 < d := by
    change 0 < -(deriv (fun b ↦ fischerBurmeister 1 b) (deriv f 1))
    rw [hf]
    exact rawFB_direction_one_pos
  rw [hθ, deriv_fb_merit_identity_one]
  let c := (√(2 : ℝ) - 2) ^ 2
  change f 1 + γ * t ^ 2 * (c * d) < f (1 + t * d)
  have hc : c < 1 := by
    have h₁ : 1 < √(2 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h₂ : √(2 : ℝ) < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    simpa [c] using (sq_lt_sq' (show -1 < √(2 : ℝ) - 2 by linarith)
      (show √(2 : ℝ) - 2 < 1 by linarith))
  have hsmall : γ * t ^ 2 < t :=
    (mul_lt_mul_of_pos_right hγ' (sq_pos_of_pos ht)).trans_le
      (by simpa [pow_two] using mul_le_mul_of_nonneg_right ht' ht.le)
  have hlt : γ * t ^ 2 * (c * d) < t * d := calc
    _ ≤ γ * t ^ 2 * d := mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc.le hd.le) (by positivity)
    _ < _ := mul_lt_mul_of_pos_right hsmall hd
  have hdiff : f 1 + t * d ≤ f (1 + t * d) := by
    change (1 : ℝ) ^ 2 / 2 + t * d ≤ (1 + t * d) ^ 2 / 2
    nlinarith only [sq_nonneg (t * d)]
  exact (add_lt_add_right hlt _).trans_le hdiff

end FacchineiPang.Chapter09
