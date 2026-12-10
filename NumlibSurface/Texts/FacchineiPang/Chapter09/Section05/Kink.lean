/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Clarke
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongStability
import Numlib.Optimization.FischerBurmeister
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# A scalar kink in the Fischer–Burmeister residual

Source: [facchinei2003finite], Volume II, Exercise 9.5.12.
-/

open Filter InnerProductSpace Numlib.Optimization Set Topology

namespace FacchineiPang.Chapter09

private noncomputable abbrev scalarAntitoneResidual (x : ℝ) := fischerBurmeister x (-x)

private theorem scalarAntitoneResidual_eq (x : ℝ) :
    scalarAntitoneResidual x = √(2 : ℝ) * |x| := by
  unfold scalarAntitoneResidual fischerBurmeister
  rw [neg_sq, ← two_mul, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)),
    Real.sqrt_sq_eq_abs]
  ring

private theorem scalarAntitone_not_stronglyRegular :
    ¬ IsVIStronglyRegularSolution (Ici (0 : ℝ)) (fun t : ℝ ↦ -t) 0 := by
  rintro ⟨_, c, hc, R, hR, ε, hε, hex, _⟩
  let q := -(ε / 2)
  have hq : ‖q‖ < ε := by
    rw [Real.norm_eq_abs, abs_of_neg (neg_neg_of_pos (half_pos hε)), neg_neg]
    exact half_lt_self hε
  obtain ⟨x, -, hx⟩ := hex q hq
  obtain ⟨hx₀, htest⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  have h := htest (x + 1) (show x + 1 ∈ Ici (0 : ℝ) from by
    have h' : 0 ≤ x := hx₀
    change 0 ≤ x + 1
    linarith)
  rw [add_sub_cancel_left, Real.inner_apply, mul_one] at h
  have h₀ : 0 ≤ x := hx₀
  change 0 ≤ -(ε / 2) + -x at h
  linarith

private noncomputable def scalarSlope (c : ℝ) : ℝ →L[ℝ] ℝ :=
  c • ContinuousLinearMap.id ℝ ℝ

private theorem scalarSlope_apply (c x : ℝ) : scalarSlope c x = c * x := rfl

private theorem scalarSlope_isUnit {c : ℝ} (hc : c ≠ 0) : IsUnit (scalarSlope c) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  exact ⟨fun x y h ↦ mul_left_cancel₀ hc h, fun y ↦ ⟨y / c, by
    rw [scalarSlope_apply, mul_comm, div_mul_cancel₀ _ hc]⟩⟩

private theorem scalarAntitoneResidual_hasFDerivAt_pos {x : ℝ} (hx : 0 < x) :
    HasFDerivAt scalarAntitoneResidual (scalarSlope √(2 : ℝ)) x := by
  refine (scalarSlope _).hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [scalarAntitoneResidual_eq, abs_of_pos hy, scalarSlope_apply]

private theorem scalarAntitoneResidual_hasFDerivAt_neg {x : ℝ} (hx : x < 0) :
    HasFDerivAt scalarAntitoneResidual (scalarSlope (-√(2 : ℝ))) x := by
  refine (scalarSlope _).hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hx] with y hy
  rw [scalarAntitoneResidual_eq, abs_of_neg hy, scalarSlope_apply, mul_neg, neg_mul]

private theorem scalarAntitoneResidual_not_differentiableAt_zero :
    ¬ DifferentiableAt ℝ scalarAntitoneResidual 0 := by
  intro h
  apply not_differentiableAt_abs_zero
  have hc : (√(2 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  convert h.const_mul (√(2 : ℝ))⁻¹ using 1
  funext x
  rw [scalarAntitoneResidual_eq, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

private theorem scalarAntitoneResidual_limiting_pos :
    scalarSlope √(2 : ℝ) ∈ limitingJacobianWithin scalarAntitoneResidual univ 0 := by
  let s (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hs (k : ℕ) : 0 < s k := by dsimp [s]; positivity
  refine ⟨s, fun k ↦ ⟨mem_univ _, (scalarAntitoneResidual_hasFDerivAt_pos (hs k)).differentiableAt⟩,
    tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  simp_rw [(scalarAntitoneResidual_hasFDerivAt_pos (hs _)).fderiv]
  exact tendsto_const_nhds

private theorem scalarAntitoneResidual_limiting_neg :
    scalarSlope (-√(2 : ℝ)) ∈ limitingJacobianWithin scalarAntitoneResidual univ 0 := by
  let s (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hs (k : ℕ) : -(s k) < 0 := neg_neg_of_pos (by dsimp [s]; positivity)
  refine ⟨fun k ↦ -s k, fun k ↦
    ⟨mem_univ _, (scalarAntitoneResidual_hasFDerivAt_neg (hs k)).differentiableAt⟩,
    ?_, ?_⟩
  · have ht : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [neg_zero] using ht.neg
  · have h (k : ℕ) := (scalarAntitoneResidual_hasFDerivAt_neg (hs k)).fderiv
    simp_rw [h]
    exact tendsto_const_nhds

/-- Exercise 9.5.12. The solution is unique and is not strongly regular.
The Clarke Jacobian contains the zero row, while the limiting Jacobian
consists entirely of nonsingular rows. -/
theorem exercise_9_5_12 :
    (∀ x : ℝ, (0 ≤ x ∧ 0 ≤ -x ∧ x * (-x) = 0) ↔ x = 0) ∧
    (¬ IsVIStronglyRegularSolution (Ici (0 : ℝ)) (fun t : ℝ ↦ -t) 0) ∧
    0 ∈ clarkeJacobianWithin (fun x : ℝ ↦ fischerBurmeister x (-x)) univ 0 ∧
    ∀ B ∈ limitingJacobianWithin (fun x : ℝ ↦ fischerBurmeister x (-x)) univ 0,
      IsUnit B := by
  refine ⟨?_, scalarAntitone_not_stronglyRegular, ?_, ?_⟩
  · intro x
    exact ⟨fun h ↦ le_antisymm (neg_nonneg.mp h.2.1) h.1, fun h ↦ by simp [h]⟩
  · have h₁ := limitingJacobianWithin_subset_clarkeJacobianWithin
      scalarAntitoneResidual_limiting_pos
    have h₂ := limitingJacobianWithin_subset_clarkeJacobianWithin
      scalarAntitoneResidual_limiting_neg
    have h := convex_clarkeJacobianWithin h₁ h₂
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have he : (1 / 2 : ℝ) • scalarSlope √(2 : ℝ) + (1 / 2 : ℝ) • scalarSlope (-√(2 : ℝ)) = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      simp [scalarSlope_apply, smul_eq_mul]
    rwa [he] at h
  · rintro B ⟨y, hy, _, hB⟩
    let S : Set (ℝ →L[ℝ] ℝ) := {scalarSlope √(2 : ℝ)} ∪ {scalarSlope (-√(2 : ℝ))}
    have hClosed : IsClosed S := isClosed_singleton.union isClosed_singleton
    have hBS : B ∈ S := hClosed.mem_of_tendsto hB <| Eventually.of_forall fun k ↦ by
      rcases lt_trichotomy (y k) 0 with hk | hk | hk
      · exact Or.inr ((scalarAntitoneResidual_hasFDerivAt_neg hk).fderiv)
      · exact (scalarAntitoneResidual_not_differentiableAt_zero (hk ▸ (hy k).2)).elim
      · exact Or.inl ((scalarAntitoneResidual_hasFDerivAt_pos hk).fderiv)
    have hpos : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    rcases hBS with he | he
    · have he' : B = scalarSlope √(2 : ℝ) := he
      rw [he']
      exact scalarSlope_isUnit hpos.ne'
    · have he' : B = scalarSlope (-√(2 : ℝ)) := he
      rw [he']
      exact scalarSlope_isUnit (neg_ne_zero.mpr hpos.ne')

end FacchineiPang.Chapter09
