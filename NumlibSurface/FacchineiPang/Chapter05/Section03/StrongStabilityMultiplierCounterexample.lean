/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.MultiplierStability
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongStability
import Numlib.Optimization.Constrained.ParametricMultiplierStability

/-!
# Strong stability with an empty multiplier set
-/

open Constrained Filter Metric Set
open scoped Topology

namespace FacchineiPang.Chapter05

local notation "E" => EuclideanSpace ℝ (Fin 1)

/-- The printed Theorem 5.3.24 permits a strongly stable solution with
no multipliers. The squared-norm inequality makes the feasible set a
singleton, so CRCQ holds, but its zero gradient cannot represent the
negative of a nonzero constant field. -/
theorem counterexample_5_3_24_empty_multipliers :
    ∃ (g : Unit → E → ℝ) (F : E → E),
      (∀ i, ContDiff ℝ 2 (g i)) ∧ (∀ i, ConvexOn ℝ univ (g i)) ∧ ContDiff ℝ 1 F ∧
      IsInequalityCRCQPoint g 0 ∧ IsVIStronglyStableSolution (inequalityFeasible g) F 0 ∧
      inequalityMultiplierSet (activeSet g 0) (fun i ↦ gradient (g i) 0) (F 0) = ∅ := by
  let g (_ : Unit) (y : E) := ‖y‖ ^ 2
  let e : E := EuclideanSpace.single 0 1
  let F (_ : E) := e
  have he : e ≠ 0 := by
    intro hz
    have h := congrArg (fun y : E ↦ y 0) hz
    norm_num [e] at h
  have hK : inequalityFeasible g = {(0 : E)} := by
    ext y
    constructor
    · intro hy
      have h : ‖y‖ ^ 2 ≤ 0 := hy ()
      exact mem_singleton_iff.mpr (norm_eq_zero.mp ((sq_eq_zero_iff).mp
        (le_antisymm h (sq_nonneg _))))
    · rintro (rfl : y = 0)
      exact fun _ ↦ by simp [g]
  have hg0 (i : Unit) : gradient (g i) 0 = 0 := by
    change gradient (fun y : E ↦ ‖y‖ ^ 2) 0 = 0
    rw [gradient, fderiv_norm_sq_apply]
    simp
  have hCRC : IsInequalityCRCQPoint g 0 := by
    refine ⟨hK.symm ▸ mem_singleton 0, ?_⟩
    rw [hK, nhdsWithin_singleton]
    exact Filter.eventually_pure.mpr fun _ _ ↦ rfl
  have hsol (G : E → E) : IsVariationalInequalitySolution G 0 0 (inequalityFeasible g) 0 := by
    rw [hK, isVariationalInequalitySolution_zero_zero_iff]
    refine ⟨mem_singleton _, ?_⟩
    rintro y (rfl : y = 0)
    simp
  have hs : IsVIStronglyStableSolution (inequalityFeasible g) F 0 := by
    refine ⟨hsol F, 1, one_pos, 1, one_pos, 1, one_pos,
      fun G _ ↦ ⟨0, mem_ball_self one_pos, hsol G⟩, ?_⟩
    intro G _ H _ x _ y _ hx hy
    have hx₀ := hx.1
    have hy₀ := hy.1
    rw [hK, mem_singleton_iff] at hx₀ hy₀
    simp [hx₀, hy₀]
  refine ⟨g, F, fun _ ↦ contDiff_norm_sq ℝ,
    fun _ ↦ (convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2,
    contDiff_const, hCRC, hs, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro ell hell
  have hz := hell.2.2
  exact he (by simpa only [F, hg0, smul_zero, Finset.sum_const_zero, add_zero] using hz)

end FacchineiPang.Chapter05
