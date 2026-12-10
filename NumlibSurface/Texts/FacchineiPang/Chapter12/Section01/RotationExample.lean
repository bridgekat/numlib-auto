/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Numlib.Analysis.InnerProductSpace.Monotonicity
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Projection
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# A monotone example where the basic projection iteration diverges
-/

open FacchineiPang.Chapter01 Filter Set
open scoped Topology

namespace FacchineiPang.Chapter12

local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- **Example 12.1.3** of [facchinei2003finite]. The skew-symmetric
field is monotone with a unique zero. Every positive projected step
expands the norm by the displayed factor on the whole space. -/
theorem example_12_1_3 (τ : ℝ) (hτ : 0 < τ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let F := M.toEuclideanLin
    IsMonotoneOperatorOn F univ ∧ solutionSet univ F = {0} ∧
      (∀ x : V, ‖bestApprox univ (x - τ⁻¹ • F x)‖ = Real.sqrt (1 + (τ⁻¹) ^ 2) * ‖x‖) ∧
      ∀ x : ℕ → V, x 0 ≠ 0 →
        (∀ k, x (k + 1) = bestApprox univ (x k - τ⁻¹ • F (x k))) →
        ¬Tendsto x atTop (𝓝 0) := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  let F := M.toEuclideanLin
  have hF₀ (x : V) : F x 0 = x 1 := by
    simp [F, M, Matrix.toEuclideanLin_apply, dotProduct, Fin.sum_univ_two]
  have hF₁ (x : V) : F x 1 = -x 0 := by
    simp [F, M, Matrix.toEuclideanLin_apply, dotProduct, Fin.sum_univ_two]
  have hform (x : V) : inner ℝ (F x) x = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      starRingEnd_apply, star_trivial]
    rw [hF₀, hF₁]
    ring
  have hnorm (x : V) : ‖F x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    rw [hF₀, hF₁, norm_neg, add_comm]
  have hmono : IsMonotoneOperatorOn F univ := by
    apply isMonotoneOperatorOn_iff.mpr
    intro x _ y _
    rw [← map_sub, hform]
  have hS : solutionSet univ F = {0} := by
    ext x
    rw [solutionSet, mem_ofPred_eq, definition_1_1_1,
      isVariationalInequalitySolution_zero_zero_univ_iff, mem_singleton_iff]
    constructor
    · intro hx
      have h₀ := congrArg (fun z : V => z 0) hx
      have h₁ := congrArg (fun z : V => z 1) hx
      simp only [hF₀, hF₁, PiLp.zero_apply, neg_eq_zero] at h₀ h₁
      exact PiLp.ext fun i => by fin_cases i <;> simp [h₀, h₁]
    · rintro rfl
      exact map_zero _
  have hstep (x : V) :
      ‖bestApprox univ (x - τ⁻¹ • F x)‖ = Real.sqrt (1 + (τ⁻¹) ^ 2) * ‖x‖ := by
    rw [bestApprox_eq_self_of_mem (convex_univ : Convex ℝ (univ : Set V)) (mem_univ _)]
    have he : ‖x - τ⁻¹ • F x‖ ^ 2 = (1 + (τ⁻¹) ^ 2) * ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (F x) x, hform,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hτ.le), mul_pow, hnorm]
      ring
    have hs := congrArg Real.sqrt he
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_mul (by positivity : 0 ≤ 1 + (τ⁻¹) ^ 2)]
      using hs
  refine ⟨hmono, hS, hstep, fun x hx₀ hiter ht => ?_⟩
  have hg : 1 ≤ Real.sqrt (1 + (τ⁻¹) ^ 2) := by
    have hle : (1 : ℝ) ≤ 1 + (τ⁻¹) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have hs := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_one] at hs
    exact hs
  have hbound (k : ℕ) : ‖x 0‖ ≤ ‖x k‖ := by
    induction k with
    | zero => rfl
    | succ k hk =>
      have hi : x (k + 1) = bestApprox univ (x k - τ⁻¹ • F (x k)) := hiter k
      rw [hi, hstep]
      exact hk.trans (le_mul_of_one_le_left (norm_nonneg _) hg)
  have hlim : Tendsto (fun k => ‖x k‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using ht.norm
  exact (norm_pos_iff.mpr hx₀).not_ge
    (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hbound))

end FacchineiPang.Chapter12
