/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.ConstrainedLineSearch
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

private noncomputable def constrainedMerit : ℝ → ℝ :=
  RegularizedGap.value interval LinearMap.id affineField

private theorem constrainedMerit_eq (t : ℝ) (ht : t < 1 / 4) :
    constrainedMerit t = t - (5 / 2 : ℝ) * t ^ 2 := by
  unfold constrainedMerit
  have he := regularizedValue_eq t 1 ht one_pos (by norm_num)
  rw [one_smul] at he
  rw [he]
  unfold affineField
  ring

private theorem hasDerivAt_constrainedMerit (t : ℝ) (ht : t < 1 / 4) :
    HasDerivAt constrainedMerit (1 - 5 * t) t := by
  have h : HasDerivAt (fun z : ℝ => z - (5 / 2 : ℝ) * z ^ 2) (1 - 5 * t) t := by
    convert (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).const_mul (5 / 2 : ℝ)) using 1
    · rfl
    · ring
  apply h.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds ht] with z hz
  exact constrainedMerit_eq z hz

private noncomputable def constrainedFallback (t : ℝ) : ℝ :=
  min (t / 2) (max 0 (3 / 16 - t))

private theorem constrainedFallback_bounds {t : ℝ} (ht : t ∈ interval) :
    0 ≤ constrainedFallback t ∧ constrainedFallback t ≤ t / 2 :=
  ⟨le_min (by linarith only [ht.1]) (le_max_left _ _), min_le_left _ _⟩

private theorem constrainedFallback_feasible {t : ℝ} (ht : t ∈ interval) :
    constrainedFallback t ∈ interval :=
  ⟨(constrainedFallback_bounds ht).1,
    (constrainedFallback_bounds ht).2.trans (by linarith only [ht.2])⟩

private theorem constrainedFallback_descent {t : ℝ} (ht : t ∈ interval) :
    constrainedMerit (constrainedFallback t) ≤ constrainedMerit t := by
  have hb := constrainedFallback_bounds ht
  by_cases ht' : t ≤ 3 / 16
  · have hsmall : t < 1 / 4 := ht'.trans_lt (by norm_num)
    have hsmallM : constrainedFallback t < 1 / 4 := by linarith only [hb.2, hsmall]
    rw [constrainedMerit_eq _ hsmallM, constrainedMerit_eq _ hsmall]
    have h1 : 0 ≤ t - constrainedFallback t := by linarith only [ht.1, hb.2]
    have h2 : 0 ≤ 1 - (5 / 2 : ℝ) * (t + constrainedFallback t) := by
      linarith only [ht', hb.2]
    nlinarith only [mul_nonneg h1 h2]
  · have hzero : constrainedFallback t = 0 := by
      rw [constrainedFallback, max_eq_left (by linarith only [lt_of_not_ge ht']),
        min_eq_right (by linarith only [ht.1])]
    rw [hzero, constrainedMerit_eq 0 (by norm_num)]
    have hne : interval.Nonempty := ⟨0, by simp [interval]⟩
    have hn := RegularizedGap.value_nonneg hne isClosed_Icc (convex_Icc _ _)
      DGap.isSymmetricCoercive_id.isCoercive DGap.isSymmetricCoercive_id.isSymmetric affineField ht
    simpa [constrainedMerit] using hn

private theorem constrainedFallback_tendsto {t : ℝ} (ht : t ∈ interval) :
    Tendsto (fun k => (constrainedFallback^[k]) t) atTop (𝓝 0) := by
  let s (k : ℕ) := (constrainedFallback^[k]) t
  have hfeas (k : ℕ) : s k ∈ interval := by
    induction k with
    | zero => exact ht
    | succ k ih =>
      simpa only [s, Function.iterate_succ_apply'] using constrainedFallback_feasible ih
  have hbound (k : ℕ) : s k ≤ t * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp [s]
    | succ k ih =>
      have hle := (constrainedFallback_bounds (hfeas k)).2
      rw [pow_succ, ← mul_assoc]
      rw [show s (k + 1) = constrainedFallback (s k) by
        simp [s, Function.iterate_succ_apply']]
      linarith only [hle, ih]
  have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  exact squeeze_zero (fun k => (hfeas k).1) hbound (by simpa only [mul_zero] using hp.const_mul t)

private theorem constrainedFallback_iterate (k : ℕ) : constrainedFallback (iterate k) =
    iterate k / 2 := by
  have he : iterate k ≤ 1 / 8 := by
    have h : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold iterate
    linarith only [h]
  unfold constrainedFallback
  apply min_eq_left
  exact le_max_of_le_right (by linarith only [he])

private theorem constrained_iterate_run :
    RegularizedGap.ConstrainedNewtonLineSearchRun interval affineField constrainedFallback
      1 (1 / 4) 3 (1 / 4) iterate (fun k => 1 - iterate k) (fun _ => 0) (fun _ => false) := by
  have hfeas (k : ℕ) : iterate k ∈ interval :=
    ⟨(iterate_pos k).le, (iterate_small k).le.trans (by norm_num)⟩
  have hgrad (k : ℕ) : gradient constrainedMerit (iterate k) = 1 - 5 * iterate k := by
    rw [gradient_eq_deriv', (hasDerivAt_constrainedMerit _ (iterate_small k)).deriv]
  have hpos (k : ℕ) : 0 < 1 - 5 * iterate k := by
    have h : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    change 0 < 1 - 5 * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k)
    linarith only [h]
  refine ⟨hfeas, ?_, ?_, fun _ h => Bool.noConfusion h⟩
  · intro k hst
    have he := (isVariationalInequalitySolution_zero_zero_iff.mp hst).2 0 (by simp [interval])
    change 0 ≤ inner ℝ (gradient (RegularizedGap.value interval ((1 : ℝ) • LinearMap.id)
      affineField) (iterate k)) (0 - iterate k) at he
    rw [one_smul] at he
    change 0 ≤ inner ℝ (gradient constrainedMerit (iterate k)) (0 - iterate k) at he
    rw [hgrad, Real.inner_apply, zero_sub] at he
    nlinarith only [he, mul_pos (hpos k) (iterate_pos k)]
  · intro k _
    refine ⟨by rw [iterate_next, constrainedFallback_iterate], Or.inr ⟨1, ?_, ?_⟩⟩
    · rw [linearizedField_eq_affineField]
      exact affineField_sol_one
    · intro h
      change (1 / 4 : ℝ) * ‖1 - iterate k‖ ^ (3 : ℝ) ≤
        -fderiv ℝ (RegularizedGap.value interval ((1 : ℝ) • LinearMap.id) affineField)
          (iterate k) (1 - iterate k) at h
      rw [one_smul] at h
      change _ ≤ -fderiv ℝ constrainedMerit (iterate k) (1 - iterate k) at h
      rw [← inner_gradient_left, hgrad, Real.inner_apply] at h
      have hn := mul_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        (Real.rpow_nonneg (norm_nonneg (1 - iterate k)) (3 : ℝ))
      have hx : iterate k < 1 := (iterate_small k).trans (by norm_num)
      have hp := mul_pos (sub_pos.mpr hx) (hpos k)
      linarith only [h, hn, hp]

/-- The fast-rate claim of **Theorem 10.4.24(d)** of [facchinei2003finite] fails
when the subproblem solver always selects the remote endpoint. The fallback is
continuous, feasible, and decreases the merit. All its pure orbits converge
to the stationary endpoint zero. The hybrid run always uses that fallback and
converges only linearly despite (p=3) and (\gamma=1/4). -/
theorem theorem_10_4_24_d_rate_counterexample :
    ∃ (F M : ℝ → ℝ) (x d : ℕ → ℝ) (i : ℕ → ℕ) (u : ℕ → Bool),
      ContDiff ℝ 1 F ∧ Continuous M ∧
      (∀ z ∈ Icc (0 : ℝ) 1, M z ∈ Icc 0 1 ∧
        RegularizedGap.value (Icc 0 1) LinearMap.id F (M z) ≤
          RegularizedGap.value (Icc 0 1) LinearMap.id F z) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, Tendsto (fun k => (M^[k]) z) atTop (𝓝 0)) ∧
      IsVIStableSolution (Icc 0 1) F 0 ∧
      RegularizedGap.IsStationary (Icc 0 1) LinearMap.id F 0 ∧
      RegularizedGap.ConstrainedNewtonLineSearchRun (Icc 0 1) F M 1 (1 / 4) 3 (1 / 4) x d i u ∧
      Tendsto x atTop (𝓝 0) ∧ (∀ k, u k = false ∧ x (k + 1) = x k / 2) ∧
      ¬ ConvergesSuperlinearly x 0 := by
  have hF : ContDiff ℝ 1 affineField := by unfold affineField; fun_prop
  have hM : Continuous constrainedFallback := by unfold constrainedFallback; fun_prop
  have hne : interval.Nonempty := ⟨0, by simp [interval]⟩
  have hI := DGap.isSymmetricCoercive_id (E := ℝ)
  have hstat := RegularizedGap.isStationary_of_isSolution hne isClosed_Icc (convex_Icc _ _)
    hI.isCoercive hI.isSymmetric (hasDerivAt_affineField 0).hasFDerivAt affineField_sol_zero
  refine ⟨affineField, constrainedFallback, iterate, fun k => 1 - iterate k, fun _ => 0,
    fun _ => false, hF, hM,
    fun z hz => ⟨constrainedFallback_feasible hz, constrainedFallback_descent hz⟩,
    fun z hz => constrainedFallback_tendsto hz, stable_zero, hstat, constrained_iterate_run,
    ?_, fun k => ⟨rfl, iterate_next k⟩, ?_⟩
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
