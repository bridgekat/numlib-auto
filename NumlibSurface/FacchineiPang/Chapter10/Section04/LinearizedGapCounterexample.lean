/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.LinearizedLineSearch
import Numlib.Nonlinear.Order

/-!
# A remote subproblem solution in the semilinearized D-gap line search
-/

open Filter LineSearch Metric Set Topology

namespace FacchineiPang.Chapter10

private def interval : Set ℝ := Icc 0 1
private def affineField (t : ℝ) : ℝ := 1 - 2 * t

private theorem hasDerivAt_affineField (t : ℝ) : HasDerivAt affineField (-2) t := by
  have hd := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)
  change HasDerivAt (fun z : ℝ => 1 - 2 * z) (0 - 2 * (1 : ℝ)) t at hd
  unfold affineField
  simpa only [mul_one, zero_sub] using hd

private theorem linearizedField_eq_affineField (t : ℝ) : DGap.linearizedField affineField t =
    affineField := by
  funext z
  rw [DGap.linearizedField, fderiv_eq_smul_deriv, (hasDerivAt_affineField t).deriv, smul_eq_mul]
  unfold affineField
  ring

private theorem affineField_sol_zero :
    IsVariationalInequalitySolution affineField 0 0 interval 0 := by
  refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨by simp [interval], ?_⟩
  intro z hz
  simpa [affineField, Real.inner_apply] using hz.1

private theorem affineField_sol_one :
    IsVariationalInequalitySolution affineField 0 0 interval 1 := by
  refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨by simp [interval], ?_⟩
  intro z hz
  have hb : z - 1 ≤ 0 := sub_nonpos.mpr hz.2
  simp only [affineField, Real.inner_apply]
  norm_num
  linarith only [hb]

private theorem stable_zero : IsVIStableSolution interval affineField 0 := by
  have hF : Continuous affineField := by unfold affineField; fun_prop
  apply IsVIStronglyStableSolution.isVIStableSolution hF
  let R : ℝ := 1 / 4
  have hR : 0 < R := by norm_num [R]
  have hpos {G : ℝ → ℝ} (hG : VIFieldPerturbationWithin interval affineField 0 R R G)
      {z : ℝ} (hz : z ∈ interval) (hzR : z ∈ closedBall 0 R) : 0 < G z := by
    have he := hG.2 z ⟨hz, hzR⟩
    rw [Real.norm_eq_abs] at he
    have hz' := mem_closedBall.mp hzR
    rw [dist_zero_right, Real.norm_eq_abs] at hz'
    have hb := (abs_le.mp hz').2
    obtain ⟨hl, _⟩ := abs_lt.mp he
    unfold affineField at hl
    dsimp only [R] at hl hb
    linarith only [hl, hb]
  have huniq {G : ℝ → ℝ} (hG : VIFieldPerturbationWithin interval affineField 0 R R G)
      {z : ℝ} (hzR : z ∈ ball 0 R) (hz : IsVariationalInequalitySolution G 0 0 interval z) :
      z = 0 := by
    obtain ⟨hz, h⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hz
    have he := h 0 (by simp [interval])
    simp only [zero_sub, Real.inner_apply] at he
    have hp := hpos hG hz (ball_subset_closedBall hzR)
    change 0 ≤ z ∧ z ≤ 1 at hz
    by_contra hne
    have hzp := lt_of_le_of_ne hz.1 (fun he => hne he.symm)
    nlinarith only [he, mul_pos hp hzp]
  refine ⟨affineField_sol_zero, 1, one_pos, R, hR, R, hR, ?_, ?_⟩
  · intro G hG
    have hz : (0 : ℝ) ∈ interval := by simp [interval]
    have hp := hpos hG hz (mem_closedBall_self hR.le)
    refine ⟨0, mem_ball_self hR, isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hz, ?_⟩⟩
    intro z hzt
    simpa [Real.inner_apply] using mul_nonneg hzt.1 hp.le
  · intro G hG H hH x hx y hy hxs hys
    rw [huniq hG hx hxs, huniq hH hy hys, sub_self, norm_zero, one_mul]
    exact norm_nonneg _

private noncomputable def merit : ℝ → ℝ := DGap.value interval LinearMap.id affineField 1 (3 / 2)

private theorem regularizedValue_eq (t c : ℝ) (ht : t < 1 / 4) (hc : 0 < c)
    (hc' : c ≤ 3 / 2) :
    RegularizedGap.value interval (c • LinearMap.id) affineField t =
      affineField t * t - c / 2 * t ^ 2 := by
  have hne : interval.Nonempty := ⟨0, by simp [interval]⟩
  have hcl : IsClosed interval := isClosed_Icc
  have hconv : Convex ℝ interval := convex_Icc _ _
  have hI := DGap.isSymmetricCoercive_id (E := ℝ)
  have hp : bestApprox interval (DGap.projectedInput affineField c t) = 0 := by
    apply (bestApprox_eq_iff hne hcl hconv).mpr
    refine ⟨by simp [interval], ?_⟩
    intro z hz
    have hs : DGap.projectedInput affineField c t ≤ 0 := by
      simp only [DGap.projectedInput, affineField, smul_eq_mul, sub_nonpos, inv_mul_eq_div]
      apply (le_div_iff₀ hc).mpr
      have he := mul_le_mul_of_nonneg_left ht.le (show 0 ≤ c + 2 by positivity)
      nlinarith only [he, hc']
    simp only [sub_zero, Real.inner_apply]
    exact mul_nonpos_of_nonpos_of_nonneg hs hz.1
  rw [RegularizedGap.value_eq_objective_maximizer hne hcl hconv
    (RegularizedGap.isCoercive_smul hI.isCoercive hc)
    (RegularizedGap.isSymmetric_smul hI.isSymmetric c)]
  change RegularizedGap.objective (c • LinearMap.id) affineField t
    (DGap.point hne hcl hconv hI.isCoercive hc affineField t) = _
  rw [DGap.point_eq_bestApprox hne hcl hconv hc]
  change RegularizedGap.objective (c • LinearMap.id) affineField t
    (bestApprox interval (DGap.projectedInput affineField c t)) = _
  rw [hp]
  simp only [RegularizedGap.objective, sub_zero, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul, Real.inner_apply]
  ring

private theorem merit_eq (t : ℝ) (ht : t < 1 / 4) : merit t = t ^ 2 / 4 := by
  unfold merit DGap.value
  rw [regularizedValue_eq t 1 ht one_pos (by norm_num),
    regularizedValue_eq t (3 / 2) ht (by norm_num) le_rfl]
  ring

private theorem hasDerivAt_merit (t : ℝ) (ht : t < 1 / 4) : HasDerivAt merit (t / 2) t := by
  have h : HasDerivAt (fun z : ℝ => z ^ 2 / 4) (t / 2) t := by
    convert (hasDerivAt_pow 2 t).div_const (4 : ℝ) using 1
    ring
  apply h.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds ht] with z hz
  exact merit_eq z hz

private noncomputable def iterate (k : ℕ) : ℝ := (1 / 8) * (1 / 2 : ℝ) ^ k

private theorem iterate_pos (k : ℕ) : 0 < iterate k := by unfold iterate; positivity

private theorem iterate_small (k : ℕ) : iterate k < 1 / 4 := by
  have h : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  change (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k < 1 / 4
  linarith only [h]

private theorem iterate_next (k : ℕ) : iterate (k + 1) = iterate k / 2 := by
  unfold iterate
  rw [pow_succ]
  ring

private theorem iterate_run :
    DGap.LinearizedLineSearchRun interval affineField 1 (3 / 2) (1 / 4) 3 (1 / 4)
      iterate (fun k => -iterate k / 2) (fun _ => 0) := by
  have hG (k : ℕ) : gradient merit (iterate k) = iterate k / 2 := by
    rw [gradient_eq_deriv', (hasDerivAt_merit _ (iterate_small k)).deriv]
  have hD (k : ℕ) (v : ℝ) : fderiv ℝ merit (iterate k) v = (iterate k / 2) * v := by
    rw [fderiv_eq_smul_deriv, (hasDerivAt_merit _ (iterate_small k)).deriv, smul_eq_mul, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    change gradient merit (iterate k) ≠ 0
    rw [hG]
    exact (half_pos (iterate_pos k)).ne'
  · intro k
    refine Or.inr ⟨1, ?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [linearizedField_eq_affineField]
      exact affineField_sol_one
    · intro h
      change (1 / 4 : ℝ) * ‖1 - iterate k‖ ^ (3 : ℝ) ≤
        -fderiv ℝ merit (iterate k) (1 - iterate k) at h
      rw [hD] at h
      have hn := mul_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        (Real.rpow_nonneg (norm_nonneg (1 - iterate k)) (3 : ℝ))
      have hlt : iterate k < 1 := (iterate_small k).trans (by norm_num)
      have hp := mul_pos (half_pos (iterate_pos k)) (sub_pos.mpr hlt)
      linarith only [h, hn, hp]
    · change -iterate k / 2 = -gradient merit (iterate k)
      rw [hG, neg_div]
  · intro k
    change IsDiniArmijoIndex merit _ (-fderiv ℝ merit (iterate k) (-iterate k / 2)) _ _ _
    refine ⟨?_, fun j _ => Nat.zero_le j⟩
    change merit (iterate k + dyadicStep 0 • (-iterate k / 2)) ≤
      merit (iterate k) - (1 / 4 : ℝ) * dyadicStep 0 *
        (-fderiv ℝ merit (iterate k) (-iterate k / 2))
    rw [hD]
    simp only [dyadicStep, pow_zero, one_smul, mul_one]
    have htrial : iterate k + -iterate k / 2 < 1 / 4 := by
      linarith only [iterate_small k, iterate_pos k]
    rw [merit_eq _ htrial, merit_eq _ (iterate_small k)]
    nlinarith only [sq_nonneg (iterate k)]
  · intro k
    rw [iterate_next]
    simp only [dyadicStep, pow_zero, one_smul]
    ring

/-- The local-rate conclusion in **Theorem 10.4.15(d)** of [facchinei2003finite]
fails when the affine subproblem can return a remote solution. On the unit interval
the affine field $1-2x$ has a stable solution at zero and another solution at one.
Always selecting one makes the line search fall back to the gradient step, which
halves the iterates even with a full step and Armijo parameter $1/4$. -/
theorem theorem_10_4_15_d_rate_counterexample :
    ∃ (F : ℝ → ℝ) (x d : ℕ → ℝ) (i : ℕ → ℕ),
      ContDiff ℝ 1 F ∧ IsVIStableSolution (Icc 0 1) F 0 ∧
      DGap.LinearizedLineSearchRun (Icc 0 1) F 1 (3 / 2) (1 / 4) 3 (1 / 4) x d i ∧
      Tendsto x atTop (𝓝 0) ∧ (∀ k, i k = 0 ∧ x (k + 1) = x k / 2) ∧
      ¬ ConvergesSuperlinearly x 0 := by
  refine ⟨affineField, iterate, fun k => -iterate k / 2, fun _ => 0, ?_, stable_zero, iterate_run,
    ?_, fun k => ⟨rfl, iterate_next k⟩, ?_⟩
  · unfold affineField
    fun_prop
  · change Tendsto (fun k => (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0)
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).const_mul (1 / 8 : ℝ)
  · rintro ⟨c, hc, hle⟩
    obtain ⟨k, hk⟩ := (hc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    have he := hle k
    simp only [sub_zero, Real.norm_eq_abs, abs_of_pos (iterate_pos _)] at he
    rw [iterate_next] at he
    have hn := mul_lt_mul_of_pos_right hk (iterate_pos k)
    linarith only [he, hn]

end FacchineiPang.Chapter10
