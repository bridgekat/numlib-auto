/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Differential
import Numlib.Analysis.Variational.Inequality.Complementarity
import Numlib.Nonlinear.FixedPoint
import Mathlib.Data.Fin.VecNotation

/-!
# Cancellation in the printed Fischer–Burmeister direction

Source: [facchinei2003finite], Volume II, Exercise 9.5.6(b), printed page 878.
-/

open Complementarity Numlib.Optimization

namespace FacchineiPang.Chapter09

private theorem fb_diagonal {x : ℝ} (hx : x ≠ 0) :
    let s := if 0 < x then 1 / √(2 : ℝ) else -1 / √(2 : ℝ)
    fischerBurmeisterWeights (x, x) = (s - 1, s - 1) ∧
      fischerBurmeister x x = 2 * (s - 1) * x := by
  let r := √(2 : ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr₂ : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrad : fischerBurmeisterRadius (x, x) = r * |x| := by
    unfold fischerBurmeisterRadius
    change √(x ^ 2 + x ^ 2) = r * |x|
    rw [← two_mul, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_sq_eq_abs]
  dsimp only
  constructor
  · rw [fischerBurmeisterWeights, hrad]
    rcases hx.lt_or_gt with h | h
    · simp only [ite_eq_right h.not_gt, abs_of_neg h]
      congr 1 <;> field_simp <;> simp only [r] <;> exact mul_comm _ _
    · simp only [ite_eq_left h, abs_of_pos h]
      congr 1 <;> field_simp <;> simp only [r] <;> exact mul_comm _ _
  · unfold fischerBurmeister
    rw [show √(x ^ 2 + x ^ 2) = r * |x| from hrad]
    rcases hx.lt_or_gt with h | h
    · rw [ite_eq_right h.not_gt, abs_of_neg h]
      change r * (-x) - x - x = 2 * (-1 / r - 1) * x
      field_simp
      nlinarith only [hr₂, congrArg (fun a : ℝ ↦ a * x) hr₂]
    · rw [ite_eq_left h, abs_of_pos h]
      change r * x - x - x = 2 * (1 / r - 1) * x
      field_simp
      nlinarith only [hr₂, congrArg (fun a : ℝ ↦ a * x) hr₂]

private theorem deriv_fb_snd_diagonal {x : ℝ} (hx : x ≠ 0) :
    deriv (fun b ↦ fischerBurmeister x b) x = (fischerBurmeisterWeights (x, x)).2 := by
  have hp : (x, x) ≠ 0 := fun h ↦ hx (congrArg Prod.fst h)
  have hP : HasDerivAt (fun b : ℝ ↦ (x, b)) (0, 1) x :=
    (hasDerivAt_const x x).prodMk (hasDerivAt_id x)
  have hd := ((hasFDerivAt_fischerBurmeister hp).comp_hasDerivAt x hP).deriv
  change deriv ((fun q : ℝ × ℝ ↦ fischerBurmeister q.1 q.2) ∘ fun b : ℝ ↦ (x, b)) x = _
  rw [hd, fischerBurmeisterLinear_apply, mul_zero, mul_one, zero_add]

/-- Exercise 9.5.6(b) fails for the printed unweighted direction. The
two-dimensional identity field is strongly monotone and admits a
nonsolution at which the merit derivative in that direction vanishes. -/
theorem exercise_9_5_6_b_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let F : E → E := id
    IsStronglyMonotoneWith ℝ F 1 ∧ ∃ x : E,
      (∀ i, x i ≠ 0) ∧ ¬ IsNonlinearSolution F x ∧
        fderiv ℝ (fischerBurmeisterMerit F) x
          (WithLp.toLp 2 fun i ↦ -(deriv (fun b ↦ fischerBurmeister (x i) b) (F x i))) = 0 := by
  intro E F
  refine ⟨isStronglyMonotoneWith_id, ?_⟩
  let a : ℝ := 1 / √(2 : ℝ) - 1
  let b : ℝ := -1 / √(2 : ℝ) - 1
  have hr : (1 : ℝ) < √(2 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have ha : a < 0 := sub_neg.mpr ((div_lt_one (zero_lt_one.trans hr)).mpr hr)
  have hb : b < 0 := sub_neg.mpr ((div_neg_of_neg_of_pos (by norm_num) (zero_lt_one.trans hr)).trans
    zero_lt_one)
  let w : ℝ := -(a ^ 3 / b ^ 3)
  have hw : w < 0 := by
    have ha' : a ^ 3 < 0 := Odd.pow_neg (by decide) ha
    have hb' : b ^ 3 < 0 := Odd.pow_neg (by decide) hb
    exact neg_neg_of_pos (div_pos_of_neg_of_neg ha' hb')
  let x : E := WithLp.toLp 2 ![1, w]
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = w := rfl
  have hx (i : Fin 2) : x i ≠ 0 := by
    fin_cases i <;> simp [hx0, hx1, hw.ne]
  refine ⟨x, hx, fun h ↦ hw.not_ge (isNonlinearSolution_iff.mp h 1).1, ?_⟩
  let c := fun i : Fin 2 ↦ fischerBurmeisterWeights (x i, x i)
  let d : E := WithLp.toLp 2 fun i ↦ -(deriv (fun t ↦ fischerBurmeister (x i) t) (x i))
  have hd (i : Fin 2) : d i = -(c i).2 := by
    change -(deriv (fun t ↦ fischerBurmeister (x i) t) (x i)) = _
    rw [deriv_fb_snd_diagonal (hx i)]
  change fderiv ℝ (fischerBurmeisterMerit (id : E → E)) x d = 0
  rw [fischerBurmeisterMerit_fderiv_apply differentiableAt_id
    (c := c) (fun _ ↦ isFischerBurmeisterWeights_weights _)]
  simp only [id_eq, fderiv_id, ContinuousLinearMap.id_apply, Fin.sum_univ_two]
  have h0 := fb_diagonal (hx 0)
  have h1 := fb_diagonal (hx 1)
  rw [hx0] at h0
  rw [hx1] at h1
  simp only [ite_eq_left zero_lt_one, ite_eq_right hw.not_gt] at h0 h1
  have hc0 : c 0 = (a, a) := by
    change fischerBurmeisterWeights (x 0, x 0) = _
    rw [hx0]
    exact h0.1
  have hc1 : c 1 = (b, b) := by simpa [c, hx1] using h1.1
  rw [hd 0, hd 1, hc0, hc1, hx0, hx1, h0.2, h1.2]
  change 2 * a * 1 * (a * -a + a * -a) + 2 * b * w * (b * -b + b * -b) = 0
  have hw' : b ^ 3 * w = -(a ^ 3) := by
    dsimp [w]
    rw [mul_neg, mul_comm (b ^ 3), div_mul_cancel₀ _ (pow_ne_zero _ hb.ne)]
  linear_combination -4 * hw'

end FacchineiPang.Chapter09
