/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A constrained merit on the nonnegative orthant
-/

open Filter InnerProductSpace Set Topology

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- A weighted sum of the squared positive and negative parts of the field,
used as a merit on the nonnegative orthant. -/
noncomputable def orthantMerit (F : E → E) (x : E) : ℝ :=
  ∑ i, (x i * (max 0 (F x i)) ^ 2 + (max 0 (-(F x i))) ^ 2)

/-- The constrained merit is nonnegative at each feasible point. -/
theorem orthantMerit_nonneg {F : E → E} {x : E} (hx : x ∈ nonnegOrthant ι) :
    0 ≤ orthantMerit F x := by
  exact Finset.sum_nonneg fun i _ ↦ add_nonneg (mul_nonneg (hx i) (sq_nonneg _)) (sq_nonneg _)

/-- The zero set of the constrained merit on the orthant is the set of
complementarity solutions. -/
theorem orthantMerit_eq_zero_iff {F : E → E} {x : E} (hx : x ∈ nonnegOrthant ι) :
    orthantMerit F x = 0 ↔ IsNonlinearSolution F x := by
  unfold orthantMerit
  rw [Fintype.sum_eq_zero_iff_of_nonneg
    (fun i ↦ add_nonneg (mul_nonneg (hx i) (sq_nonneg _)) (sq_nonneg _)), isNonlinearSolution_iff]
  simp only [funext_iff, Pi.zero_apply]
  apply forall_congr'
  intro i
  constructor
  · intro h
    have hn : max 0 (-(F x i)) = 0 := by
      have he : max 0 (-(F x i)) ^ 2 = 0 := by
        linarith [mul_nonneg (hx i) (sq_nonneg (max 0 (F x i))), sq_nonneg (max 0 (-(F x i)))]
      exact by simpa using he
    have hb : 0 ≤ F x i := neg_nonpos.mp ((le_max_right 0 (-(F x i))).trans_eq hn)
    rw [hn, max_eq_right hb, zero_pow two_ne_zero, add_zero] at h
    refine ⟨hx i, hb, ?_⟩
    rcases mul_eq_zero.mp h with ha | hb'
    · simp [ha]
    · exact mul_eq_zero.mpr (Or.inr (by simpa using hb'))
  · rintro ⟨_, hb, h⟩
    rw [max_eq_right hb, max_eq_left (neg_nonpos.mpr hb), zero_pow two_ne_zero, add_zero,
      pow_two, ← mul_assoc, h, zero_mul]

/-- A continuous field gives a continuous constrained merit. -/
theorem continuous_orthantMerit {F : E → E} (hF : Continuous F) :
    Continuous (orthantMerit F) := by
  refine continuous_finsetSum _ fun i _ ↦ ?_
  let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
  have h := P.continuous.comp hF
  exact (P.continuous.mul ((continuous_const.max h).pow 2)).add
    ((continuous_const.max h.neg).pow 2)

private theorem hasDerivAt_nonnegativePart_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ 2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_left ht.le, mul_zero]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds ht] with s hs
    simp [max_eq_left hs.le]
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
    have hn : ‖s‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using hs
    simp only [zero_add, max_self, zero_pow two_ne_zero, smul_zero, sub_zero]
    have hm : ‖max 0 s‖ ≤ ‖s‖ := by
      rcases le_total 0 s with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, norm_zero]
        exact norm_nonneg _
    rw [norm_pow]
    exact ((pow_le_pow_left₀ (norm_nonneg _) hm 2).trans (by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)))
  · rw [max_eq_right ht.le]
    apply ((hasDerivAt_pow 2 t).congr_deriv (by simp)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with s hs
    simp [max_eq_right hs.le]

/-- At a complementarity solution the merit gradient is the square of
each field coordinate. -/
theorem hasGradientAt_orthantMerit_of_solution {F : E → E} {x : E}
    (hx : IsNonlinearSolution F x) (hF : DifferentiableAt ℝ F x) :
    HasGradientAt (orthantMerit F) (WithLp.toLp 2 fun i ↦ (F x i) ^ 2) x := by
  have hcoord := isNonlinearSolution_iff.mp hx
  let P (i : ι) : E →L[ℝ] ℝ := EuclideanSpace.proj i
  let D (i : ι) : E →L[ℝ] ℝ := (F x i) ^ 2 • P i
  have hd (i : ι) : HasFDerivAt
      (fun y ↦ y i * max 0 (F y i) ^ 2 + max 0 (-(F y i)) ^ 2) (D i) x := by
    have h := (P i).hasFDerivAt.comp x hF.hasFDerivAt
    have hP := (hasDerivAt_nonnegativePart_sq (F x i)).comp_hasFDerivAt x h
    have hN := (hasDerivAt_nonnegativePart_sq (-(F x i))).comp_hasFDerivAt x h.neg
    have hSum := ((P i).hasFDerivAt.mul hP).add hN
    convert hSum using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro w
      obtain ⟨_, hb, hab⟩ := hcoord i
      simp only [Function.comp_apply]
      rw [max_eq_right hb, max_eq_left (neg_nonpos.mpr hb)]
      simp only [D, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, neg_apply, smul_eq_mul,
        mul_zero, zero_mul, add_zero]
      change (F x i) ^ 2 * w i =
        x i * (2 * F x i * (fderiv ℝ F x w) i) + max 0 (F x i) ^ 2 * w i
      rw [max_eq_right hb, show x i * (2 * F x i * (fderiv ℝ F x w) i) =
        (x i * F x i) * (2 * (fderiv ℝ F x w) i) by ring, hab, zero_mul, zero_add]
  have hs := HasFDerivAt.sum (u := Finset.univ) (fun i _ ↦ hd i)
  change HasFDerivAt (orthantMerit F) ((toDual ℝ E) (WithLp.toLp 2 fun i ↦ (F x i) ^ 2)) x
  convert hs using 1
  · funext y
    simp only [orthantMerit, Finset.sum_apply]
  · apply ContinuousLinearMap.ext
    intro w
    simp only [toDual_apply_apply, PiLp.inner_apply, Real.inner_apply]
    rw [sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ rfl

end Complementarity
