/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section03.Merit

/-!
# The printed regularity hypothesis in Proposition 9.3.2
-/

open Complementarity Filter Metric Numlib.Optimization Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter09

private noncomputable def oscillation (t : ℝ) : ℝ := t ^ 2 * Real.sin t⁻¹

private theorem hasDerivAt_oscillation_zero : HasDerivAt oscillation 0 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have hlim : Tendsto (fun t : ℝ ↦ ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [norm_zero] using
      (continuous_norm.continuousAt.tendsto (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm (fun t ↦ ?_) hlim
  have heq : t⁻¹ • (oscillation (0 + t) - oscillation 0) = t * Real.sin t⁻¹ := by
    by_cases ht : t = 0
    · simp [ht, oscillation]
    · simp only [zero_add, oscillation, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul,
        sub_zero, smul_eq_mul]
      field_simp
  rw [heq, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one _)

private theorem hasDerivAt_oscillation {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt oscillation (2 * t * Real.sin t⁻¹ - Real.cos t⁻¹) t := by
  have h := ((hasDerivAt_id t).pow 2).mul (((hasDerivAt_id t).inv ht).sin)
  convert h using 1
  · rfl
  · dsimp
    field_simp
    ring

private theorem differentiable_oscillation : Differentiable ℝ oscillation := by
  intro t
  obtain rfl | ht := eq_or_ne t 0
  · exact hasDerivAt_oscillation_zero.differentiableAt
  · exact (hasDerivAt_oscillation ht).differentiableAt

private theorem locallyLipschitz_oscillation : LocallyLipschitz oscillation := by
  intro t
  let K : ℝ≥0 := ⟨2 * (‖t‖ + 1) + 1, by positivity⟩
  refine ⟨K, closedBall t 1, closedBall_mem_nhds _ zero_lt_one, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  simp only [dist_eq_norm]
  apply (convex_closedBall t 1).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ differentiable_oscillation x) ?_ hy hx
  intro s hs
  obtain rfl | hs₀ := eq_or_ne s 0
  · rw [hasDerivAt_oscillation_zero.deriv, norm_zero]
    exact K.2
  have hnorm : ‖s‖ ≤ ‖t‖ + 1 := by
    have h := (norm_add_le (s - t) t)
    rw [sub_add_cancel] at h
    exact h.trans (by rw [mem_closedBall, dist_eq_norm] at hs; linarith)
  rw [(hasDerivAt_oscillation hs₀).deriv]
  calc
    _ ≤ ‖2 * s * Real.sin s⁻¹‖ + ‖Real.cos s⁻¹‖ := norm_sub_le _ _
    _ ≤ 2 * (‖t‖ + 1) * 1 + 1 := by
      rw [norm_mul, norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num]
      exact add_le_add (mul_le_mul
        (mul_le_mul_of_nonneg_left hnorm (by norm_num))
        (by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one _)
        (norm_nonneg _) (by positivity))
        (by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one _)
    _ = K := by rw [mul_one]; rfl

private theorem not_contDiffAt_oscillation_zero : ¬ ContDiffAt ℝ 1 oscillation 0 := by
  intro h
  have hc : ContinuousAt (deriv oscillation) 0 :=
    (h.derivWithin (m := 0) (by norm_num)).continuousAt
  let u (k : ℕ) := (((k + 1 : ℕ) : ℝ) * (2 * Real.pi))⁻¹
  have huPos (k : ℕ) : 0 < u k := by
    have hp := Real.pi_pos
    dsimp [u]
    positivity
  have hu : Tendsto u atTop (𝓝 0) := by
    have ht := tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2 * Real.pi)
    rw [zero_div] at ht
    refine ht.congr fun k ↦ ?_
    dsimp [u]
    push_cast
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  have hder (k : ℕ) : deriv oscillation (u k) = -1 := by
    rw [(hasDerivAt_oscillation (huPos k).ne').deriv]
    have hphase : (u k)⁻¹ = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by simp [u]
    have hs : Real.sin (((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using Real.sin_nat_mul_pi ((k + 1) * 2)
    simp only [hphase, hs, Real.cos_nat_mul_two_pi, mul_zero, zero_sub]
  have hlim := hc.tendsto.comp hu
  rw [hasDerivAt_oscillation_zero.deriv] at hlim
  have hzero : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 0) := hlim.congr hder
  exact (by norm_num : (-1 : ℝ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds hzero)

local notation "E" => EuclideanSpace ℝ (Fin 1)

private noncomputable def oscillatoryCFunction (p : ℝ × ℝ) : ℝ :=
  Real.exp (oscillation (p.1 + 1)) * fischerBurmeister p.1 p.2

/-- The differentiability hypothesis printed in Proposition 9.3.2 does
not imply a continuously differentiable merit, even for a constant
one-dimensional field. -/
theorem proposition_9_3_2_printed_counterexample :
    ∃ (F : E → E) (ψ : ℝ × ℝ → ℝ),
      ContDiff ℝ 1 F ∧ IsComplementarityFunction ψ ∧ LocallyLipschitz ψ ∧
      (∀ p, ¬ DifferentiableAt ℝ ψ p → ψ p = 0) ∧
      ¬ ContDiff ℝ 1 (euclideanResidualMerit ψ F) := by
  let F (_ : E) : E := PiLp.single 2 0 (1 : ℝ)
  have hF : ContDiff ℝ 1 F := contDiff_const
  have hψ : IsComplementarityFunction oscillatoryCFunction := by
    intro a b
    simp only [oscillatoryCFunction, mul_eq_zero, (Real.exp_pos _).ne', false_or]
    simpa only [mul_eq_zero] using (fischerBurmeister_eq_zero_iff (a := a) (b := b))
  have hshift : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 + 1) := by fun_prop
  have hexp : ContDiff ℝ 1 Real.exp := Real.contDiff_exp
  obtain ⟨_, hFB⟩ := exists_lipschitzWith_fischerBurmeister
  have hFactor : LocallyLipschitz (fun p : ℝ × ℝ ↦ Real.exp (oscillation (p.1 + 1))) := by
    simpa only [Function.comp_def] using
      hexp.locallyLipschitz.comp (locallyLipschitz_oscillation.comp hshift.locallyLipschitz)
  have hLip : LocallyLipschitz oscillatoryCFunction := by
    have hMul : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 * p.2) := by fun_prop
    change LocallyLipschitz fun p : ℝ × ℝ ↦
      Real.exp (oscillation (p.1 + 1)) * fischerBurmeister p.1 p.2
    simpa only [Function.comp_def] using
      hMul.locallyLipschitz.comp (hFactor.prodMk hFB.locallyLipschitz)
  have hdiff (p : ℝ × ℝ) (hp : ¬ DifferentiableAt ℝ oscillatoryCFunction p) :
      oscillatoryCFunction p = 0 := by
    obtain rfl | hp₀ := eq_or_ne p 0
    · simp [oscillatoryCFunction, fischerBurmeister]
    · exfalso
      apply hp
      have hg := (differentiable_oscillation (p.1 + 1)).comp p
        (hshift.differentiable one_ne_zero p)
      exact ((hexp.differentiable one_ne_zero _).comp p hg).mul
        ((contDiffAt_fischerBurmeister hp₀).differentiableAt (n := 1) one_ne_zero)
  refine ⟨F, oscillatoryCFunction, hF, hψ, hLip, hdiff, ?_⟩
  intro hMerit
  let X (t : ℝ) : E := WithLp.toLp 2 (fun _ ↦ t - 1)
  let B (t : ℝ) := fischerBurmeister (t - 1) 1
  have hX : ContDiff ℝ 1 X := (contDiff_piLp 2).mpr fun _ ↦ contDiff_id.sub contDiff_const
  have hB : ContDiffAt ℝ 1 B 0 := by
    have hp₀ : ((0 : ℝ) - 1, (1 : ℝ)) ≠ 0 := fun h ↦ by
      have he := congrArg Prod.snd h
      norm_num at he
    have hpair : ContDiffAt ℝ 1 (fun t : ℝ ↦ (t - 1, (1 : ℝ))) 0 := by fun_prop
    exact (contDiffAt_fischerBurmeister hp₀).comp (f := fun t : ℝ ↦ (t - 1, (1 : ℝ))) 0 hpair
  have hB₀ : B 0 ≠ 0 := fun hz ↦ by
    have h := (fischerBurmeister_eq_zero_iff.mp hz).1
    norm_num at h
  have hval (t : ℝ) : euclideanResidualMerit oscillatoryCFunction F (X t) =
      Real.exp (2 * oscillation t) * B t ^ 2 / 2 := by
    rw [euclideanResidualMerit_eq_sum, Fin.sum_univ_one]
    simp only [oscillatoryCFunction, X, F, PiLp.single_eq_same, sub_add_cancel, mul_pow, B]
    rw [pow_two, ← Real.exp_add, ← two_mul]
  let Q (t : ℝ) := (2 * euclideanResidualMerit oscillatoryCFunction F (X t)) / B t ^ 2
  have hQ : ContDiffAt ℝ 1 Q 0 :=
    (contDiffAt_const.mul (hMerit.comp hX).contDiffAt).div (hB.pow 2) (pow_ne_zero _ hB₀)
  have hQeq : Q =ᶠ[𝓝 (0 : ℝ)] fun t ↦ Real.exp (2 * oscillation t) := by
    filter_upwards [hB.continuousAt.eventually (isOpen_ne.mem_nhds hB₀)] with t ht
    dsimp [Q]
    rw [hval, ← mul_div_assoc]
    field_simp
  have hQ₀ : Q 0 ≠ 0 := by
    rw [hQeq.self_of_nhds]
    exact (Real.exp_pos _).ne'
  apply not_contDiffAt_oscillation_zero
  have hlog := ((Real.contDiffAt_log (n := 1)).mpr hQ₀).comp 0 hQ
  refine (hlog.div_const 2).congr_of_eventuallyEq ?_
  filter_upwards [hQeq] with t ht
  change oscillation t = Real.log (Q t) / 2
  rw [ht, Real.log_exp]
  ring

end FacchineiPang.Chapter09
