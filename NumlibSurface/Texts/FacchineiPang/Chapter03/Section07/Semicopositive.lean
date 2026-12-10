/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Coercivity
import Numlib.Analysis.Variational.Inequality.Product.Coercivity

/-!
# Semicopositive nonlinear complementarity problems

Exercise 3.7.31 of [facchinei2003finite] distinguishes existence and
compactness under strong semicopositivity from the weaker condition.
-/

open Bornology Complementarity Metric Set

namespace FacchineiPang.Chapter03

variable {n : ℕ}

local notation "Profile" => EuclideanSpace ℝ (Fin n)

/-- Semicopositivity of a nonlinear field in Exercise 3.7.31 of [facchinei2003finite]. -/
def exercise_3_7_31_semicopositive (F : Profile → Profile) : Prop :=
  ∀ x ∈ nonnegOrthant (Fin n), x ≠ 0 → ∃ i, 0 < x i ∧ F 0 i ≤ F x i

/-- Strong semicopositivity in Exercise 3.7.31 of [facchinei2003finite]. -/
def exercise_3_7_31_stronglySemicopositive (F : Profile → Profile) : Prop :=
  ∃ c > (0 : ℝ), ∀ x ∈ nonnegOrthant (Fin n),
    ∃ i, c * ‖x‖ ^ 2 ≤ x i * (F x i - F 0 i)

/-- A continuous strongly semicopositive field has a nonempty compact
solution set, as in Exercise 3.7.31 of [facchinei2003finite]. -/
theorem exercise_3_7_31_exists_compact {F : Profile → Profile}
    (hF : ContinuousOn F (nonnegOrthant (Fin n))) (hS : exercise_3_7_31_stronglySemicopositive F) :
    {x | IsNonlinearSolution F x}.Nonempty ∧ IsCompact {x | IsNonlinearSolution F x} := by
  let K (_ : Fin n) : Set ℝ := Ici 0
  have hK : ProductVI.feasible K = nonnegOrthant (Fin n) := by
    ext x
    simp [ProductVI.feasible, K]
  have h0 : (0 : Profile) ∈ ProductVI.feasible K := fun i => by simp [K]
  obtain ⟨c, hc, hp⟩ := hS
  have hB : IsBounded (ProductVI.weakRadialSublevel K F 0) := by
    refine isBounded_closedBall.subset (t := closedBall 0 (‖F 0‖ / c)) fun x hx => ?_
    rw [mem_closedBall, dist_zero_right]
    by_cases hx0 : x = 0
    · simpa [hx0] using div_nonneg (norm_nonneg (F 0)) hc.le
    obtain ⟨i, hi⟩ := hp x (hK ▸ hx.1)
    have hRad := hx.2 i
    simp only [PiLp.zero_apply, sub_zero, Real.inner_apply] at hRad
    have hInner : -(x i * F 0 i) ≤ ‖F 0‖ * ‖x‖ := calc
      _ ≤ |x i * F 0 i| := neg_le_abs _
      _ = ‖F 0 i‖ * ‖x i‖ := by rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      _ ≤ _ := mul_le_mul (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _)
        (norm_nonneg _) (norm_nonneg _)
    have hineq : c * ‖x‖ ^ 2 ≤ ‖F 0‖ * ‖x‖ := by
      linarith only [hi, hRad, hInner]
    apply (le_div_iff₀ hc).mpr
    apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx0)).mp
    nlinarith only [hineq]
  have ht := ProductVI.compact_nonempty_solutions_of_isBounded_weakRadialSublevel
    (fun i : Fin n => isClosed_Ici (a := (0 : ℝ))) (fun i : Fin n => convex_Ici (0 : ℝ))
    (hK.symm ▸ hF) h0 hB
  have hSet : {x | IsVariationalInequalitySolution F 0 0 (ProductVI.feasible K) x} =
      {x | IsNonlinearSolution F x} := by
    rw [hK]
    exact Set.ext fun _ => isVariationalInequalitySolution_iff_isNonlinearSolution
  rwa [hSet] at ht

/-- Strong semicopositivity does not imply uniqueness, even in dimension one.
The example has positive roots at one half and one. -/
theorem exercise_3_7_31_nonunique :
    ∃ F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1), Continuous F ∧
      exercise_3_7_31_stronglySemicopositive F ∧
      ¬ {x | IsNonlinearSolution F x}.Subsingleton := by
  let f (t : ℝ) := t - 1 + max 0 (2 * t * (1 - t))
  let F (x : EuclideanSpace ℝ (Fin 1)) := WithLp.toLp 2 fun _ : Fin 1 => f (x 0)
  have hf : Continuous f := by unfold f; fun_prop
  have hF : Continuous F :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
      hf.comp (PiLp.continuous_apply 2 _ 0))
  refine ⟨F, hF, ?_, ?_⟩
  · refine ⟨1, one_pos, fun x hx => ⟨0, ?_⟩⟩
    have hn : 0 ≤ x 0 := hx 0
    have hp : ‖x‖ ^ 2 = (x 0) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have hf0 : f 0 = 0 - 1 := by norm_num [f]
    rw [one_mul, hp]
    change (x 0) ^ 2 ≤ x 0 * (f (x 0) - f 0)
    rw [hf0]
    unfold f
    nlinarith only [mul_nonneg hn (le_max_left 0 (2 * x 0 * (1 - x 0)))]
  · let a := (PiLp.single 2 (0 : Fin 1) (1 / 2) : EuclideanSpace ℝ (Fin 1))
    let b := (PiLp.single 2 (0 : Fin 1) 1 : EuclideanSpace ℝ (Fin 1))
    have ha : IsNonlinearSolution F a := by
      apply isNonlinearSolution_iff.mpr
      intro i
      fin_cases i
      norm_num [F, f, a]
    have hb : IsNonlinearSolution F b := by
      apply isNonlinearSolution_iff.mpr
      intro i
      fin_cases i
      norm_num [F, f, b]
    intro h
    have he := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) (h ha hb)
    norm_num [a, b] at he

/-- Mere semicopositivity does not guarantee existence after positive identity
regularization. The first complementarity equation forces the first coordinate
to one, where the second field coordinate stays negative. -/
theorem exercise_3_7_31_regularization_counterexample :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), Continuous F ∧
      exercise_3_7_31_semicopositive F ∧
      ¬ ∃ x, IsNonlinearSolution (fun y => F y + y) x := by
  let F (x : EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 ![(-1 : ℝ), -1 - x 0 * x 1]
  have hF : Continuous F := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_const.sub ((PiLp.continuous_apply 2 _ 0).mul
        (PiLp.continuous_apply 2 _ 1))
  refine ⟨F, hF, ?_, ?_⟩
  · intro x hx hx0
    by_cases h0 : 0 < x 0
    · exact ⟨0, h0, le_rfl⟩
    · have hz : x 0 = 0 := le_antisymm (le_of_not_gt h0) (hx 0)
      have h1 : 0 < x 1 := by
        by_contra! hn
        apply hx0
        ext i
        fin_cases i
        · exact hz
        · exact le_antisymm hn (hx 1)
      refine ⟨1, h1, ?_⟩
      change -1 - 0 * 0 ≤ -1 - x 0 * x 1
      simp [hz]
  · rintro ⟨x, hx⟩
    have h0 := isNonlinearSolution_iff.mp hx (0 : Fin 2)
    have h1 := isNonlinearSolution_iff.mp hx (1 : Fin 2)
    change 0 ≤ x 0 ∧ 0 ≤ -1 + x 0 ∧ x 0 * (-1 + x 0) = 0 at h0
    change 0 ≤ x 1 ∧ 0 ≤ -1 - x 0 * x 1 + x 1 ∧
      x 1 * (-1 - x 0 * x 1 + x 1) = 0 at h1
    have hx0 : x 0 ≠ 0 := by intro hz; linarith only [h0.2.1, hz]
    have hx1 : x 0 = 1 := by linarith only [(mul_eq_zero.mp h0.2.2).resolve_left hx0]
    rw [hx1, one_mul] at h1
    linarith only [h1.2.1]

end FacchineiPang.Chapter03
