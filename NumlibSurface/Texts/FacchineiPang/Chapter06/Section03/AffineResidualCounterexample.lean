/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.GlobalMinResidual
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Failure of global affine natural residual bounds
-/

open Complementarity FacchineiPang.Chapter01 Filter Metric Set

namespace FacchineiPang.Chapter06

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "vec" => WithLp.toLp 2

/-- **Example 6.3.11** of [facchinei2003finite]. The indicated two-dimensional
LCP has two solutions. Along the source ray, the natural residual stays
equal to the second coordinate vector while the distance to the solution
set tends to infinity. Hence every positive power of the residual norm
fails to give a global error bound. -/
theorem example_6_3_11 :
    let q : E := vec ![-1, -2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 1]
    let F := equation_1_1_6 q M
    let S := {x | IsNonlinearSolution F x}
    let r := variationalInequalityNaturalMap (nonnegOrthant (Fin 2)) F
    let x (t : ℝ) : E := vec ![t, 1]
    S = {vec ![1, 1], vec ![0, 2]} ∧
      (∀ t ≥ (2 : ℝ), r (x t) = vec ![0, 1]) ∧
      Tendsto (fun t => infDist (x t) S) atTop atTop ∧
      ∀ c > (0 : ℝ), ∀ η > (0 : ℝ), ∀ T : ℝ, ∃ t ≥ T,
        c * ‖r (x t)‖ ^ η < infDist (x t) S := by
  intro q M F S r x
  have hF₀ (u : E) : F u 0 = u 1 - 1 := by
    change (q + M.toEuclideanLin u) 0 = _
    rw [PiLp.add_apply, Matrix.toEuclideanLin_apply]
    change (-1 : ℝ) + (M.mulVec (WithLp.ofLp u)) 0 = _
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hF₁ (u : E) : F u 1 = u 0 + u 1 - 2 := by
    change (q + M.toEuclideanLin u) 1 = _
    rw [PiLp.add_apply, Matrix.toEuclideanLin_apply]
    change (-2 : ℝ) + (M.mulVec (WithLp.ofLp u)) 1 = _
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hS : S = {vec ![1, 1], vec ![0, 2]} := by
    ext u
    change IsNonlinearSolution F u ↔ _
    rw [isNonlinearSolution_iff]
    simp only [mem_insert_iff, mem_singleton_iff, Fin.forall_fin_two, hF₀, hF₁]
    constructor
    · rintro ⟨⟨_, ha, ha0⟩, ⟨_, _, hb0⟩⟩
      have hs : u 0 + u 1 = 2 := by
        have ht := (mul_eq_zero.mp hb0).resolve_left (by linarith only [ha])
        linarith only [ht]
      rcases mul_eq_zero.mp ha0 with h₀ | h₁
      · right
        ext i
        fin_cases i
        · exact h₀
        · change u 1 = 2
          linarith only [hs, h₀]
      · left
        ext i
        fin_cases i
        · change u 0 = 1
          linarith only [hs, h₁]
        · change u 1 = 1
          linarith only [h₁]
    · rintro (rfl | rfl) <;> norm_num
  have hr : ∀ t ≥ (2 : ℝ), r (x t) = vec ![0, 1] := by
    intro t ht
    change variationalInequalityNaturalMap (nonnegOrthant (Fin 2)) F (x t) = _
    rw [naturalMap_orthant_eq_minResidual]
    ext i
    fin_cases i
    · change min (x t 0) (F (x t) 0) = 0
      rw [hF₀]
      change min t (1 - 1) = 0
      rw [sub_self, min_eq_right (by linarith only [ht])]
    · change min (x t 1) (F (x t) 1) = 1
      rw [hF₁]
      change min 1 (t + 1 - 2) = 1
      exact min_eq_left (by linarith only [ht])
  have hne : S.Nonempty := ⟨vec ![1, 1], by rw [hS]; exact mem_insert _ _⟩
  have hdist (t : ℝ) : t - 1 ≤ infDist (x t) S := by
    apply (isGLB_infDist hne).2
    rintro _ ⟨u, hu, rfl⟩
    have hu₀ : u 0 ≤ 1 := by
      rw [hS, mem_insert_iff, mem_singleton_iff] at hu
      rcases hu with rfl | rfl <;> norm_num
    change t - 1 ≤ dist (x t) u
    rw [dist_eq_norm]
    have he := PiLp.norm_apply_le (x t - u) (0 : Fin 2)
    change ‖t - u 0‖ ≤ ‖x t - u‖ at he
    exact (sub_le_sub_left hu₀ t).trans ((le_abs_self _).trans he)
  refine ⟨hS, hr, tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b + 1, fun t ht => ?_⟩, ?_⟩
  · exact (by linarith only [ht] : b ≤ t - 1).trans (hdist t)
  · intro c _ η _ T
    let t := max T (max 2 (c + 2))
    have ht₂ : 2 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    have htc : c + 2 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
    have hnorm : ‖(vec ![0, 1] : E)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num
    refine ⟨t, le_max_left _ _, ?_⟩
    rw [hr t ht₂, hnorm, Real.one_rpow, mul_one]
    exact (by linarith only [htc] : c < t - 1).trans_le (hdist t)

end FacchineiPang.Chapter06
