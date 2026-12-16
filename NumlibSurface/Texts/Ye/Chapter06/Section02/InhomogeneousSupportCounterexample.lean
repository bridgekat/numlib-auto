import NumlibSurface.Texts.Ye.Chapter06.Section02.InhomogeneousFeasibility

/-!
# Ye, §6.2.2. The optimal-support test at positive Phase I value
-/

open Matrix

namespace Ye

/-- For `2x = -1`, the homogeneous columns are `2` and `1`. Phase I puts
all the original-coordinate mass on the homogenizing column and has value `1/3`. -/
theorem inhomogeneousPhaseOne_positive_optimalSupport_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ),
      (¬ ∃ x, A *ᵥ x = b ∧ 0 ≤ x) ∧
      let P := homogeneousFeasibilityLP (inhomogeneousAugmentedMatrix A b)
      ∃ w ∈ P.primalOptimal, 0 < P.primalObjective w ∧ 0 < w (some (Fin.last 1)) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  let b : Fin 1 → ℝ := fun _ ↦ -1
  let H := inhomogeneousAugmentedMatrix A b
  let P := homogeneousFeasibilityLP H
  let w : Option (Fin 2) → ℝ := fun j ↦ j.elim (1 / 3) ![0, 1]
  have hH (v : Fin 2 → ℝ) : (H *ᵥ v) 0 = 2 * v 0 + v 1 := by
    have h₀ : H 0 0 = 2 := rfl
    have h₁ : H 0 1 = 1 := by
      change -(-(1 : ℝ)) = 1
      rw [neg_neg]
    change (∑ i : Fin 2, H 0 i * v i) = _
    rw [Fin.sum_univ_two, h₀, h₁, one_mul]
  refine ⟨A, b, ?_, w, ?_, ?_, ?_⟩
  · rintro ⟨x, hx, hx₀⟩
    have hi := congrFun hx 0
    simp [A, mulVec, dotProduct] at hi
    have hxi : 0 ≤ x 0 := hx₀ 0
    dsimp [b] at hi
    linarith only [hi, hxi]
  · have hw : w ∈ P.primalFeasible := by
      apply (homogeneousFeasibilityLP_primalFeasible_iff H).2
      refine ⟨funext fun i ↦ ?_, ?_, ?_⟩
      · have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rw [Pi.smul_apply, hH, hH]
        norm_num [w]
      · change (∑ j : Fin 2, w (some j)) = 1
        rw [Fin.sum_univ_two]
        norm_num [w]
      · intro j
        cases j with
        | none => norm_num [w]
        | some i => fin_cases i <;> norm_num [w]
    refine ⟨hw, fun y hy ↦ ?_⟩
    obtain ⟨hyH, hys, hy₀⟩ := (homogeneousFeasibilityLP_primalFeasible_iff H).1 hy
    have he := congrFun hyH 0
    rw [Pi.smul_apply, hH, hH] at he
    change (∑ j : Fin 2, y (some j)) = 1 at hys
    rw [Fin.sum_univ_two] at hys
    norm_num at he
    have hp : 0 ≤ y (some (0 : Fin 2)) := hy₀ _
    change (homogeneousFeasibilityLP H).primalObjective w ≤
      (homogeneousFeasibilityLP H).primalObjective y
    rw [homogeneousFeasibilityLP_primalObjective, homogeneousFeasibilityLP_primalObjective]
    dsimp [w]
    linarith only [he, hys, hp]
  · change 0 < (homogeneousFeasibilityLP H).primalObjective w
    rw [homogeneousFeasibilityLP_primalObjective]
    norm_num [w]
  · change (0 : ℝ) < w (some (1 : Fin 2))
    norm_num [w]

end Ye
