import NumlibSurface.Texts.Ye.Chapter06.Section02.PhaseOneDecision

/-!
# Ye, §6.2.2. Homogenization of inhomogeneous feasibility

The optimal-support test uses a zero Phase I objective. Positivity of the
homogenizing coordinate at a positive Phase I objective is insufficient.
-/

open Matrix

namespace Ye

variable {m : Type*} {n : ℕ}

/-- Equation (6.14) is homogenized by appending the negative right-hand side. -/
def inhomogeneousAugmentedMatrix (A : Matrix m (Fin n) ℝ) (b : m → ℝ) :
    Matrix m (Fin (n + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.snoc (A i) (-b i)

/-- The last augmented coordinate multiplies the negative right-hand side. -/
theorem inhomogeneousAugmentedMatrix_mulVec (A : Matrix m (Fin n) ℝ) (b : m → ℝ)
    (u : Fin (n + 1) → ℝ) :
    inhomogeneousAugmentedMatrix A b *ᵥ u =
      A *ᵥ (fun j ↦ u j.castSucc) - u (Fin.last n) • b := by
  funext i
  simp [inhomogeneousAugmentedMatrix, mulVec, dotProduct, Fin.sum_univ_castSucc,
    Pi.smul_apply, smul_eq_mul, mul_comm (b i), sub_eq_add_neg]

/-- The first part of the transposed product is `Aᵀ y` and its last coordinate is
the negative pairing of `b` with `y`. -/
theorem inhomogeneousAugmentedMatrix_transpose_mulVec [Fintype m]
    (A : Matrix m (Fin n) ℝ) (b y : m → ℝ) :
    (inhomogeneousAugmentedMatrix A b)ᵀ *ᵥ y = Fin.snoc (Aᵀ *ᵥ y) (-(b ⬝ᵥ y)) := by
  funext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp [inhomogeneousAugmentedMatrix, mulVec, dotProduct, ← Finset.sum_neg_distrib]
  · simp [inhomogeneousAugmentedMatrix, mulVec, dotProduct]

/-- Dividing by the positive last coordinate recovers the original equality. -/
theorem inhomogeneousAugmentedMatrix_divide_last {A : Matrix m (Fin n) ℝ} {b : m → ℝ}
    {u : Fin (n + 1) → ℝ} (hu : inhomogeneousAugmentedMatrix A b *ᵥ u = 0)
    (hl : 0 < u (Fin.last n)) : A *ᵥ (fun j ↦ u j.castSucc / u (Fin.last n)) = b := by
  rw [inhomogeneousAugmentedMatrix_mulVec, sub_eq_zero] at hu
  have he : (fun j : Fin n ↦ u j.castSucc / u (Fin.last n)) =
      (u (Fin.last n))⁻¹ • (fun j : Fin n ↦ u j.castSucc) := by
    funext j
    simp [div_eq_inv_mul]
  rw [he, mulVec_smul, hu, ← mul_smul, inv_mul_cancel₀ hl.ne', one_smul]

/-- The original nonnegative system is feasible exactly when there is a nonnegative
augmented kernel vector with positive homogenizing coordinate. -/
theorem inhomogeneousFeasibility_iff_positiveHomogeneousScale
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) :
    (∃ x, A *ᵥ x = b ∧ 0 ≤ x) ↔
      ∃ u, inhomogeneousAugmentedMatrix A b *ᵥ u = 0 ∧ 0 ≤ u ∧ 0 < u (Fin.last n) := by
  constructor
  · rintro ⟨x, hx, hx₀⟩
    refine ⟨Fin.snoc x 1, ?_, ?_, by simp⟩
    · rw [inhomogeneousAugmentedMatrix_mulVec]
      simp [hx]
    · intro j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp
      · simpa using hx₀ k
  · rintro ⟨u, hu, hu₀, hl⟩
    exact ⟨fun j ↦ u j.castSucc / u (Fin.last n), inhomogeneousAugmentedMatrix_divide_last hu hl,
      fun j ↦ div_nonneg (hu₀ j.castSucc) hl.le⟩

/-- The optimal primal support in the Phase I program contains the last original column
at objective zero exactly when the inhomogeneous system is feasible. -/
theorem inhomogeneousFeasibility_iff_phaseOne_zero_optimalSupport
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) :
    let P := homogeneousFeasibilityLP (inhomogeneousAugmentedMatrix A b)
    (∃ x, A *ᵥ x = b ∧ 0 ≤ x) ↔
      ∃ w ∈ P.primalOptimal, P.primalObjective w = 0 ∧ 0 < w (some (Fin.last n)) := by
  intro P
  rw [inhomogeneousFeasibility_iff_positiveHomogeneousScale]
  constructor
  · rintro ⟨u, hu, hu₀, hl⟩
    let r := ∑ j, u j
    have hr : 0 < r := hl.trans_le (Finset.single_le_sum (fun j _ ↦ hu₀ j)
      (Finset.mem_univ _))
    let w : Option (Fin (n + 1)) → ℝ := fun j ↦ j.elim 0 (fun k ↦ r⁻¹ * u k)
    have hw : w ∈ P.primalFeasible := by
      apply (homogeneousFeasibilityLP_primalFeasible_iff _).2
      refine ⟨?_, ?_, ?_⟩
      · change inhomogeneousAugmentedMatrix A b *ᵥ (r⁻¹ • u) = 0 • _
        rw [mulVec_smul, hu, smul_zero, zero_smul]
      · change ∑ j, r⁻¹ * u j = 1
        rw [← Finset.mul_sum, inv_mul_cancel₀ hr.ne']
      · intro j
        cases j with
        | none => exact le_rfl
        | some k => exact mul_nonneg (inv_nonneg.mpr hr.le) (hu₀ k)
    have hz : P.primalObjective w = 0 := homogeneousFeasibilityLP_primalObjective _ _
    refine ⟨w, ⟨hw, fun y hy ↦ ?_⟩, hz, mul_pos (inv_pos.mpr hr) hl⟩
    change P.primalObjective w ≤
      (homogeneousFeasibilityLP (inhomogeneousAugmentedMatrix A b)).primalObjective y
    rw [hz, homogeneousFeasibilityLP_primalObjective]
    exact ((homogeneousFeasibilityLP_primalFeasible_iff _).1 hy).2.2 none
  · rintro ⟨w, hw, hw₀, hl⟩
    have hz : w none = 0 := (homogeneousFeasibilityLP_primalObjective _ _).symm.trans hw₀
    obtain ⟨he, _, hp⟩ := (homogeneousFeasibilityLP_primalFeasible_iff _).1 hw.1
    rw [hz, zero_smul] at he
    exact ⟨fun j ↦ w (some j), he, fun j ↦ hp (some j), hl⟩

end Ye
