/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.Calculus
import Numlib.Analysis.Variational.Inequality.Polyhedral

/-!
# Linear minimization on finite intersections of halfspaces
-/

open Set

namespace ConvexAnalysis

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  {a : ι → E} {b : ι → ℝ} {c v : E} {l : ι → ℝ}

/-- Nonnegative multipliers that cancel the objective vector provide a lower
bound throughout the feasible region of a linear program. -/
theorem linear_le_inner_of_halfspace_multipliers (hv : ∀ i, inner ℝ v (a i) ≤ b i)
    (hl : ∀ i, 0 ≤ l i) (hstat : c + ∑ i, l i • a i = 0) :
    -(∑ i, l i * b i) ≤ inner ℝ c v := by
  have he := congrArg (fun z : E => inner ℝ z v) hstat
  simp only [inner_add_left, sum_inner, real_inner_smul_left, inner_zero_left] at he
  have hb : (∑ i, l i * inner ℝ (a i) v) ≤ ∑ i, l i * b i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by simpa only [real_inner_comm (a i) v] using hv i) (hl i)
  linarith only [he, hb]

/-- A feasible finite halfspace system with nonnegative stationary multipliers
has an attained linear minimum. At a minimizer there are nonnegative
multipliers satisfying complementary slackness, and their dual objective
equals the primal objective. -/
theorem exists_isMinOn_halfspaces_eq_multiplier [FiniteDimensional ℝ E]
    (hne : {v : E | ∀ i, inner ℝ v (a i) ≤ b i}.Nonempty)
    (hl₀ : ∀ i, 0 ≤ l i) (hstat₀ : c + ∑ i, l i • a i = 0) :
    ∃ v ∈ {v : E | ∀ i, inner ℝ v (a i) ≤ b i},
      IsMinOn (inner ℝ c) {v : E | ∀ i, inner ℝ v (a i) ≤ b i} v ∧
        ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ c + (∑ i, μ i • a i) = 0 ∧
          (∀ i, μ i * (b i - inner ℝ v (a i)) = 0) ∧
          inner ℝ c v = -(∑ i, μ i * b i) := by
  let K := {v : E | ∀ i, inner ℝ v (a i) ≤ b i}
  have hpoly : Polyhedral K := by
    rw [show K = ⋂ i, {v : E | inner ℝ v (a i) ≤ b i} by ext; simp [K]]
    exact polyhedral_iInter fun i => polyhedral_halfSpace ((innerₗ E).flip (a i)) (b i)
  let f := innerₗ E c
  have hne' : (f '' K).Nonempty := hne.image f
  have hb : BddBelow (f '' K) := by
    refine ⟨-(∑ i, l i * b i), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact linear_le_inner_of_halfspace_multipliers hv hl₀ hstat₀
  obtain ⟨v, hv, hfv⟩ := (hpoly.image f).isClosed.csInf_mem hne' hb
  have hmin : IsMinOn (inner ℝ c) K v := by
    apply isMinOn_iff.mpr
    intro w hw
    change f v ≤ f w
    rw [hfv]
    exact csInf_le hb ⟨w, hw, rfl⟩
  have hVI : IsVariationalInequalitySolution (fun _ => c) 0 0 K v := by
    rw [isVariationalInequalitySolution_zero_zero_iff]
    refine ⟨hv, fun w hw => ?_⟩
    rw [inner_sub_right]
    exact sub_nonneg.mpr (isMinOn_iff.mp hmin w hw)
  have hnormal := (isVariationalInequalitySolution_zero_zero_iff_neg_mem_normalCone.mp hVI).2
  let _ := FiniteDimensional.completeSpace ℝ E
  have : IsCompatiblePairing (innerₗ E).flip := by rw [flip_innerₗ]; infer_instance
  obtain ⟨μ, hμ, hstat, hcomp⟩ := (mem_normalCone_halfspaces_iff (B := innerₗ E) hv).mp hnormal
  have he := congrArg (fun z : E => inner ℝ z v) hstat
  simp only [sum_inner, real_inner_smul_left, inner_neg_left] at he
  have hsum : (∑ i, μ i * b i) = ∑ i, μ i * inner ℝ (a i) v := by
    apply Finset.sum_congr rfl
    intro i _
    have hi := hcomp i
    change μ i * (b i - inner ℝ v (a i)) = 0 at hi
    rw [show inner ℝ v (a i) = inner ℝ (a i) v from real_inner_comm _ _] at hi
    linarith only [hi]
  refine ⟨v, hv, hmin, μ, hμ, ?_, hcomp, ?_⟩
  · rw [hstat, add_neg_cancel]
  · linarith only [he, hsum]

end ConvexAnalysis
