/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Regularity
import Numlib.Analysis.Variational.Inequality.Product.Derivative
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Data.Fin.VecNotation

/-!
# A signed S₀ field that is not P₀

Source: [facchinei2003finite], Volume II, Example 9.1.18, printed pages 815–816.
-/

open Complementarity Filter Numlib.Optimization Set Topology

namespace FacchineiPang.Chapter09

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "vec" => WithLp.toLp 2

/-- The two-dimensional exponential field in the signed S₀ example. -/
noncomputable def signedSZeroExampleField (x : E) : E :=
  vec ![-(x 1) ^ 2 * Real.exp (-(x 0)), -(min 0 (x 0)) ^ 2 * Real.exp (-(x 1))]

private theorem hasDerivAt_min_zero_square (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ min 0 y ^ 2) (2 * min 0 x) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [min_eq_right h.le]
    apply ((hasDerivAt_pow 2 x).congr_deriv (by simp)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with y hy
    simp [min_eq_right hy.le]
  · rw [min_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with y hy
    have hn : ‖y‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    simp only [zero_add, min_self, zero_pow two_ne_zero, smul_zero, sub_zero]
    have hm : ‖min 0 y‖ ≤ ‖y‖ := by
      rcases le_total y 0 with h | h
      · rw [min_eq_right h]
      · rw [min_eq_left h, norm_zero]
        exact norm_nonneg _
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
  · rw [min_eq_left h.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h] with y hy
    simp [min_eq_left hy.le]

private theorem contDiff_min_zero_square : ContDiff ℝ 1 (fun y : ℝ ↦ min 0 y ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_min_zero_square x).differentiableAt, ?_⟩
  simp only [funext fun x ↦ (hasDerivAt_min_zero_square x).deriv]
  exact continuous_const.mul ((continuous_const (y := (0 : ℝ))).min continuous_id)

private theorem contDiff_signedSZeroExampleField : ContDiff ℝ 1 signedSZeroExampleField := by
  let P (i : Fin 2) : E →L[ℝ] ℝ := EuclideanSpace.proj i
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  apply L.contDiff.comp (f := fun y : E ↦
    ![-(y 1) ^ 2 * Real.exp (-(y 0)), -(min 0 (y 0)) ^ 2 * Real.exp (-(y 1))])
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ((P 1).contDiff.pow 2).neg.mul (Real.contDiff_exp.comp (P 0).contDiff.neg)
  · exact (contDiff_min_zero_square.comp (P 0).contDiff).neg.mul
      (Real.contDiff_exp.comp (P 1).contDiff.neg)

private theorem example_derivative_apply (x v : E) :
    fderiv ℝ signedSZeroExampleField x v =
      vec ![(x 1) ^ 2 * Real.exp (-(x 0)) * v 0 - (2 * x 1) * Real.exp (-(x 0)) * v 1,
        -(2 * min 0 (x 0)) * Real.exp (-(x 1)) * v 0 +
          (min 0 (x 0)) ^ 2 * Real.exp (-(x 1)) * v 1] := by
  let P (i : Fin 2) : E →L[ℝ] ℝ := EuclideanSpace.proj i
  have hF := (contDiff_signedSZeroExampleField.differentiable one_ne_zero x).hasFDerivAt
  have hp (i : Fin 2) := (P i).hasFDerivAt (x := x)
  have hExp (i : Fin 2) := ((Real.hasDerivAt_exp (-(x i))).comp_hasFDerivAt x (hp i).neg)
  have hMin := (hasDerivAt_min_zero_square (x 0)).comp_hasFDerivAt x (hp 0)
  have h0 := (((hp 1).pow 2).neg.mul (hExp 0))
  have h1 := (hMin.neg.mul (hExp 1))
  have he0 := (P 0).hasFDerivAt.comp x hF
  have he1 := (P 1).hasFDerivAt.comp x hF
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · have hEq := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (he0.unique h0)
    change (fderiv ℝ signedSZeroExampleField x v) 0 =
      (x 1) ^ 2 * Real.exp (-(x 0)) * v 0 - (2 * x 1) * Real.exp (-(x 0)) * v 1
    have hEq' : (fderiv ℝ signedSZeroExampleField x v) 0 =
        (x 1) ^ 2 * (Real.exp (-(x 0)) * v 0) +
          -(Real.exp (-(x 0)) * (2 * x 1 * v 1)) := by
      simpa [P, smul_eq_mul] using hEq
    rw [hEq']
    ring
  · have hEq := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (he1.unique h1)
    change (fderiv ℝ signedSZeroExampleField x v) 1 =
      -(2 * min 0 (x 0)) * Real.exp (-(x 1)) * v 0 +
        (min 0 (x 0)) ^ 2 * Real.exp (-(x 1)) * v 1
    have hEq' : (fderiv ℝ signedSZeroExampleField x v) 1 =
        min 0 (x 0) ^ 2 * (Real.exp (-(x 1)) * v 1) +
          -(Real.exp (-(x 1)) * (2 * min 0 (x 0) * v 0)) := by
      simpa [P, Function.comp_apply, smul_eq_mul] using hEq
    rw [hEq']
    ring

private theorem example_isSignedSZero {x : E}
    (hx : ¬ IsNonlinearSolution signedSZeroExampleField x) :
    IsFischerBurmeisterSignedSZero signedSZeroExampleField x := by
  let F := signedSZeroExampleField
  let R := fischerBurmeisterResidual F x
  let a := (x 1) ^ 2 * Real.exp (-(x 0))
  let b := (-2 * x 1) * Real.exp (-(x 0))
  let c := -(2 * min 0 (x 0)) * Real.exp (-(x 1))
  let d := (min 0 (x 0)) ^ 2 * Real.exp (-(x 1))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hc : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (min_le_left _ _))) (Real.exp_nonneg _)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hR (i : Fin 2) : 0 ≤ R i := by
    apply le_of_not_gt
    rw [fischerBurmeisterResidual_apply, fischerBurmeister_neg_iff]
    have hF : F x i ≤ 0 := by
      fin_cases i
      · change -(x 1) ^ 2 * Real.exp (-(x 0)) ≤ 0
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (Real.exp_nonneg _)
      · change -(min 0 (x 0)) ^ 2 * Real.exp (-(x 1)) ≤ 0
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (Real.exp_nonneg _)
    exact fun hh ↦ hF.not_gt hh.2
  have hwitness {u v : ℝ} (hw : u ≠ 0 ∨ v ≠ 0) (hu : u ≤ 0) (hv : v ≤ 0)
      (h0 : R 0 = 0 → u = 0) (h1 : R 1 = 0 → v = 0)
      (h2 : 0 < R 0 → a * u + b * v ≤ 0) (h3 : 0 < R 1 → c * u + d * v ≤ 0) :
      IsFischerBurmeisterSignedSZero F x := by
    refine ⟨vec ![u, v], ?_, ?_, ?_, ?_⟩
    · intro h
      rcases hw with h' | h'
      · exact h' (congrArg (fun w : E ↦ w 0) h)
      · exact h' (congrArg (fun w : E ↦ w 1) h)
    · intro i
      fin_cases i
      · exact h0
      · exact h1
    · exact fun i h ↦ ((hR i).not_gt h).elim
    · intro i hi
      change _ ∧ fderiv ℝ signedSZeroExampleField x (vec ![u, v]) i ≤ 0
      rw [example_derivative_apply]
      fin_cases i
      · refine ⟨hu, ?_⟩
        change a * u - (2 * x 1) * Real.exp (-(x 0)) * v ≤ 0
        have h := h2 hi
        dsimp [b] at h
        linarith only [h, show (-2 : ℝ) * x 1 * Real.exp (-(x 0)) * v =
          -((2 * x 1) * Real.exp (-(x 0)) * v) by ring]
      · exact ⟨hv, h3 hi⟩
  by_cases h0 : R 0 = 0
  · have h1 : R 1 ≠ 0 := by
      intro h1
      apply hx
      apply (isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero F x).mpr
      ext i
      fin_cases i
      · exact h0
      · exact h1
    exact hwitness (u := 0) (v := -1) (Or.inr (by norm_num)) le_rfl (by norm_num) (fun _ ↦ rfl)
      (fun h ↦ (h1 h).elim) (fun h ↦ (h.ne' h0).elim) (fun _ ↦ by simpa using hd)
  · by_cases h1 : R 1 = 0
    · exact hwitness (u := -1) (v := 0) (Or.inl (by norm_num)) (by norm_num) le_rfl
        (fun h ↦ (h0 h).elim) (fun _ ↦ rfl) (fun _ ↦ by simpa using ha)
        (fun h ↦ (h.ne' h1).elim)
    · by_cases ht : x 1 ≤ 0
      · have hb : 0 ≤ b := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num) ht)
          (Real.exp_nonneg _)
        exact hwitness (u := -1) (v := -1) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
          (fun h ↦ (h0 h).elim) (fun h ↦ (h1 h).elim)
          (fun _ ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (by norm_num))
            (mul_nonpos_of_nonneg_of_nonpos hb (by norm_num)))
          (fun _ ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (by norm_num))
            (mul_nonpos_of_nonneg_of_nonpos hd (by norm_num)))
      · have ht' : 0 < x 1 := lt_of_not_ge ht
        have hu : -(2 / x 1) ≤ 0 := neg_nonpos.mpr (div_nonneg zero_le_two ht'.le)
        apply hwitness (u := -(2 / x 1)) (v := -1) (Or.inr (by norm_num)) hu (by norm_num)
          (fun h ↦ (h0 h).elim) (fun h ↦ (h1 h).elim)
        · intro _
          dsimp [a, b]
          apply le_of_eq
          field_simp [ht'.ne']
          ring
        · exact fun _ ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hu)
            (mul_nonpos_of_nonneg_of_nonpos hd (by norm_num))

/-- Example 9.1.18. The displayed field is continuously differentiable
and has the signed S₀ property wherever the residual block is nonempty.
It is not a P₀ field. -/
theorem example_9_1_18 :
    ContDiff ℝ 1 signedSZeroExampleField ∧
      (∀ x : E, IsNonlinearSolution signedSZeroExampleField x ∨
        IsFischerBurmeisterSignedSZero signedSZeroExampleField x) ∧
      ¬ ProductVI.IsPZeroOn signedSZeroExampleField univ := by
  refine ⟨contDiff_signedSZeroExampleField, fun x ↦ ?_, ?_⟩
  · by_cases hx : IsNonlinearSolution signedSZeroExampleField x
    · exact Or.inl hx
    · exact Or.inr (example_isSignedSZero hx)
  · intro h
    let x : E := vec ![-1, -1]
    let v : E := vec ![1, -1]
    have hv : v ≠ 0 := by
      intro hh
      have h0 := congrArg (fun w : E ↦ w 0) hh
      norm_num [v] at h0
    have hD := h.hasFDerivAt isOpen_univ (mem_univ x)
      (contDiff_signedSZeroExampleField.differentiable one_ne_zero x).hasFDerivAt
    obtain ⟨i, _, hi⟩ := hD (mem_univ v) (mem_univ 0) hv
    rw [ProductVI.blockPairing, map_zero, PiLp.zero_apply, sub_zero, sub_zero,
      example_derivative_apply] at hi
    have hp := Real.exp_pos (1 : ℝ)
    fin_cases i <;> norm_num [x, v, Real.inner_apply] at hi <;> linarith

end FacchineiPang.Chapter09
