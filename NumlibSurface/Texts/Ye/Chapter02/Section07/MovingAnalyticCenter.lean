/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import NumlibSurface.Texts.Ye.Chapter02.Section02

/-!
# Ye, Section 2.7: The analytic center of the moving polygon in Exercise 2.13

The lower bounds on both coordinates, the upper bound on the second
coordinate, and the moving upper bound on their sum give four slacks.
Both coordinates of the analytic center increase strictly with the
right-hand side of the moving constraint for $z\geq1$.
This is §2.7 of [ye1997interior].
-/

open Matrix Set
open scoped Matrix

namespace Ye

/-- The four constraint normals in Exercise 2.13 of [ye1997interior]. -/
def exercise_2_13_matrix : Matrix (Fin 2) (Fin 4) ℝ :=
  !![-1, 0, 0, 1; 0, -1, 1, 1]

/-- The right-hand side in Exercise 2.13 of [ye1997interior]. -/
def exercise_2_13_rhs (z : ℝ) : Fin 4 → ℝ := ![0, 0, 1, z]

private noncomputable def exercise213Second (z : ℝ) :=
  (2 * z + 3 - Real.sqrt ((2 * z - 1) ^ 2 + 8)) / 8

/-- The explicit analytic center of the polygon in Exercise 2.13. -/
noncomputable def exercise_2_13_center (z : ℝ) : Fin 2 → ℝ :=
  ![(z - exercise213Second z) / 2, exercise213Second z]

private theorem exercise213_second_properties {z : ℝ} (hz : 1 ≤ z) :
    exercise213Second z ∈ Ioo (0 : ℝ) (1 / 2) ∧
      (1 - 2 * exercise213Second z) * (z - exercise213Second z) =
        2 * exercise213Second z * (1 - exercise213Second z) := by
  let d := Real.sqrt ((2 * z - 1) ^ 2 + 8)
  have hd : d ^ 2 = (2 * z - 1) ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have hd₀ : 0 ≤ d := Real.sqrt_nonneg _
  have hupper : d < 2 * z + 3 := by
    apply (sq_lt_sq₀ hd₀ (by linarith : 0 ≤ 2 * z + 3)).mp
    rw [hd]
    nlinarith only [hz]
  have hlower : 2 * z - 1 < d := by
    apply (sq_lt_sq₀ (by linarith : 0 ≤ 2 * z - 1) hd₀).mp
    rw [hd]
    linarith
  change (2 * z + 3 - d) / 8 ∈ Ioo 0 (1 / 2) ∧ _
  refine ⟨⟨by linarith only [hupper], by linarith only [hlower]⟩, ?_⟩
  change (1 - 2 * ((2 * z + 3 - d) / 8)) * (z - (2 * z + 3 - d) / 8) =
    2 * ((2 * z + 3 - d) / 8) * (1 - (2 * z + 3 - d) / 8)
  nlinarith only [hd]

private theorem exercise213_slack (z : ℝ) (y : Fin 2 → ℝ) :
    polytopeSlack exercise_2_13_matrix (exercise_2_13_rhs z) y =
      ![y 0, y 1, 1 - y 1, z - y 0 - y 1] := by
  funext j
  fin_cases j <;> norm_num [polytopeSlack, exercise_2_13_matrix, exercise_2_13_rhs,
    mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- **Exercise 2.13** of [ye1997interior]. The analytic center is given by
the smaller quadratic root for the second coordinate and half the remaining
right-hand side for the first coordinate. -/
theorem exercise_2_13_center_spec {z : ℝ} (hz : 1 ≤ z) :
    IsDualAnalyticCenter exercise_2_13_matrix (exercise_2_13_rhs z)
      (exercise_2_13_center z) := by
  let u := exercise213Second z
  let v := (z - u) / 2
  obtain ⟨hu, heq⟩ := exercise213_second_properties hz
  have hv : 0 < v := by dsimp [v]; linarith only [hu.2, hz]
  have hv' : z - v - u = v := by dsimp [v]; ring
  have hs : ∀ j, 0 < polytopeSlack exercise_2_13_matrix (exercise_2_13_rhs z)
      (exercise_2_13_center z) j := by
    intro j
    rw [exercise213_slack]
    fin_cases j
    · exact hv
    · exact hu.1
    · change 0 < 1 - u
      linarith only [hu.2]
    · exact hv' ▸ hv
  apply (isDualAnalyticCenter_iff_mulVec_inv_eq_zero hs).mpr
  rw [exercise213_slack]
  funext i
  have hy₀ : exercise_2_13_center z 0 = v := rfl
  have hy₁ : exercise_2_13_center z 1 = u := rfl
  fin_cases i <;>
    norm_num [exercise_2_13_matrix, mulVec, dotProduct, Fin.sum_univ_succ, hy₀, hy₁, hv']
  · have hu' : 0 < 1 - u := by linarith only [hu.2]
    have hupos : 0 < u := hu.1
    simp only [inv_eq_one_div]
    field_simp [hv.ne', hupos.ne', hu'.ne']
    change (1 - 2 * u) * (z - u) = 2 * u * (1 - u) at heq
    dsimp [v]
    nlinarith only [heq]

/-- The feasible set in Exercise 2.13, expressed through the four slacks. -/
theorem exercise_2_13_polytope (z : ℝ) :
    analyticPolytope exercise_2_13_matrix (exercise_2_13_rhs z) =
      {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1 ∧ y 0 + y 1 ≤ z} := by
  ext y
  change (∀ j, 0 ≤ polytopeSlack exercise_2_13_matrix (exercise_2_13_rhs z) y j) ↔ _
  rw [exercise213_slack]
  simp [Fin.forall_fin_succ, sub_nonneg, ← sub_add_eq_sub_sub]

/-- The explicit point is the unique analytic center for $z\geq1$. -/
theorem exercise_2_13_analyticCenter_iff {z : ℝ} (hz : 1 ≤ z) {y : Fin 2 → ℝ} :
    IsDualAnalyticCenter exercise_2_13_matrix (exercise_2_13_rhs z) y ↔
      y = exercise_2_13_center z := by
  have hclosed : IsClosed (analyticPolytope exercise_2_13_matrix (exercise_2_13_rhs z)) :=
    isClosed_le continuous_const (continuous_polytopeSlack _ _)
  have hcompact : IsCompact (analyticPolytope exercise_2_13_matrix (exercise_2_13_rhs z)) := by
    apply (isCompact_Icc (a := (0 : Fin 2 → ℝ)) (b := fun _ ↦ z)).of_isClosed_subset hclosed
    rw [exercise_2_13_polytope]
    rintro y ⟨h₀, h₁, h₂, h₃⟩
    constructor <;> intro i <;> fin_cases i
    · exact h₀
    · exact h₁
    · change y 0 ≤ z
      linarith only [h₁, h₃]
    · exact h₂.trans hz
  have hinj : Function.Injective (exercise_2_13_matrixᵀ.mulVec) := by
    intro a b hab
    have hslack : polytopeSlack exercise_2_13_matrix (exercise_2_13_rhs z) a =
        polytopeSlack exercise_2_13_matrix (exercise_2_13_rhs z) b := by
      unfold polytopeSlack
      rw [hab]
    rw [exercise213_slack, exercise213_slack] at hslack
    funext i
    fin_cases i
    · exact congrFun hslack 0
    · exact congrFun hslack 1
  have hc := exercise_2_13_center_spec hz
  obtain ⟨w, _, hu⟩ := existsUnique_dualAnalyticCenter hcompact ⟨_, hc.1⟩ hinj
  refine ⟨fun h ↦ (hu y h).trans (hu _ hc).symm, fun h ↦ h.symm ▸ hc⟩

private theorem exercise213_ratio_strictMono :
    StrictMonoOn (fun u : ℝ ↦ u * (1 - u) / (1 - 2 * u)) (Ioo 0 (1 / 2)) := by
  intro a ha b hb hab
  have ha' : 0 < 1 - 2 * a := by linarith only [ha.2]
  have hb' : 0 < 1 - 2 * b := by linarith only [hb.2]
  have hpos : 0 < b * (1 - b) := mul_pos hb.1 (by linarith only [hb.2])
  have hdiff : a * (1 - a) < b * (1 - b) := by
    nlinarith only [mul_pos (sub_pos.mpr hab) (by linarith only [ha.2, hb.2] : 0 < 1 - a - b)]
  exact (div_lt_div_of_pos_right hdiff ha').trans_le
    (div_le_div_of_nonneg_left hpos.le hb' (by linarith only [hab]))

private theorem exercise213_first_eq_ratio {z : ℝ} (hz : 1 ≤ z) :
    (z - exercise213Second z) / 2 =
      exercise213Second z * (1 - exercise213Second z) / (1 - 2 * exercise213Second z) := by
  obtain ⟨hu, heq⟩ := exercise213_second_properties hz
  have hpos : 0 < 1 - 2 * exercise213Second z := by linarith only [hu.2]
  apply (eq_div_iff hpos.ne').mpr
  linarith only [heq]

/-- **Exercise 2.13** of [ye1997interior]. Both coordinates strictly
decrease as the right-hand side decreases from $10$ to $1$.
At $z=1$ the center is $(3/8,1/4)$. -/
theorem exercise_2_13_center_movement :
    (∀ i, StrictMonoOn (fun z ↦ exercise_2_13_center z i) (Ici (1 : ℝ))) ∧
      exercise_2_13_center 1 = ![3 / 8, 1 / 4] := by
  let f (u : ℝ) := u + 2 * (u * (1 - u) / (1 - 2 * u))
  have hf : StrictMonoOn f (Ioo 0 (1 / 2)) := fun _ ha _ hb hab ↦
    add_lt_add hab (mul_lt_mul_of_pos_left (exercise213_ratio_strictMono ha hb hab) zero_lt_two)
  have hparam {z : ℝ} (hz : 1 ≤ z) : f (exercise213Second z) = z := by
    dsimp [f]
    rw [← exercise213_first_eq_ratio hz]
    ring
  have hsecond : StrictMonoOn exercise213Second (Ici 1) := by
    intro a ha b hb hab
    refine (hf.lt_iff_lt (exercise213_second_properties ha).1
      (exercise213_second_properties hb).1).mp ?_
    rwa [hparam ha, hparam hb]
  refine ⟨fun i a ha b hb hab ↦ ?_, ?_⟩
  · fin_cases i
    · change (a - exercise213Second a) / 2 < (b - exercise213Second b) / 2
      rw [exercise213_first_eq_ratio ha, exercise213_first_eq_ratio hb]
      exact exercise213_ratio_strictMono (exercise213_second_properties ha).1
        (exercise213_second_properties hb).1 (hsecond ha hb hab)
    · exact hsecond ha hb hab
  · have h : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    funext i
    fin_cases i <;> norm_num [exercise_2_13_center, exercise213Second, h]

end Ye
