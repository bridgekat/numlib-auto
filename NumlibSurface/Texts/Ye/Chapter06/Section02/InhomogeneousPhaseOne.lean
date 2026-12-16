/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianGeneralPosition
import NumlibSurface.Texts.Ye.Chapter06.Section02.InhomogeneousFeasibility

/-!
# Ye, Section 6.2.2: Inhomogeneous certificates from the homogeneous Phase I run

This module turns the homogeneous Phase I test of [ye1997interior] for the augmented matrix
$(A, -b)$ into a test for (6.14). A dual output certifies that (6.14) is infeasible, and a primal
output with positive last coordinate gives a feasible point after division by that coordinate.
Homogenization preserves the success event at every iteration budget, which is used in
Corollary 6.17.
-/

open Matrix MeasureTheory
open scoped ENNReal

namespace Ye

variable {m : Type*} {n : ℕ}

/-- Recover `(A,b)` from the augmented matrix `(A,-b)`. -/
def inhomogeneousData (H : Matrix m (Fin (n + 1)) ℝ) : Matrix m (Fin n) ℝ × (m → ℝ) :=
  (H.submatrix id Fin.castSucc, fun i ↦ -H i (Fin.last n))

/-- The recovered data reconstruct the original augmented matrix. -/
theorem inhomogeneousAugmentedMatrix_inhomogeneousData (H : Matrix m (Fin (n + 1)) ℝ) :
    inhomogeneousAugmentedMatrix (inhomogeneousData H).1 (inhomogeneousData H).2 = H := by
  ext i j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j <;>
    simp [inhomogeneousAugmentedMatrix, inhomogeneousData]

variable [Fintype m]

/-- The two exact outputs for the inhomogeneous feasibility problem (6.14). -/
def IsInhomogeneousPhaseOneDecision (A : Matrix m (Fin n) ℝ) (b : m → ℝ) :
    ((Fin n → ℝ) ⊕ (m → ℝ)) → Prop
  | Sum.inl x => A *ᵥ x = b ∧ 0 ≤ x
  | Sum.inr y => 0 ≤ Aᵀ *ᵥ y ∧ b ⬝ᵥ y < 0

/-- The Phase I test uses the same dual output and divides a primal output by its last
coordinate to recover the original nonnegative unknowns. -/
noncomputable def inhomogeneousPhaseOneDecision {H : Matrix m (Fin (n + 1)) ℝ}
    (q : PrimalDualPotentialState (homogeneousFeasibilityLP H)) :
    Option ((Fin n → ℝ) ⊕ (m → ℝ)) :=
  (phaseOneDecision q).map (Sum.map (fun u i ↦ u i.castSucc / u (Fin.last n)) id)

/-- Every exact output from the inhomogeneous Phase I test satisfies its certificate. -/
theorem inhomogeneousPhaseOneDecision_sound {H : Matrix m (Fin (n + 1)) ℝ}
    {q : PrimalDualPotentialState (homogeneousFeasibilityLP H)}
    {out : (Fin n → ℝ) ⊕ (m → ℝ)} (h : inhomogeneousPhaseOneDecision q = some out) :
    IsInhomogeneousPhaseOneDecision (inhomogeneousData H).1 (inhomogeneousData H).2 out := by
  unfold inhomogeneousPhaseOneDecision at h
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
  have hp := phaseOneDecision_sound hu
  have he := inhomogeneousAugmentedMatrix_inhomogeneousData H
  cases u with
  | inl x =>
    obtain ⟨hx, hx₀⟩ := hp
    have hh := inhomogeneousAugmentedMatrix_divide_last (he ▸ hx) (hx₀ (Fin.last n))
    exact ⟨hh, fun i ↦ (div_pos (hx₀ i.castSucc) (hx₀ (Fin.last n))).le⟩
  | inr y =>
    change ∀ i, 0 < (Hᵀ *ᵥ y) i at hp
    rw [← he, inhomogeneousAugmentedMatrix_transpose_mulVec] at hp
    refine ⟨fun i ↦ ?_, ?_⟩
    · exact (by simpa using hp i.castSucc : 0 < (((inhomogeneousData H).1)ᵀ *ᵥ y) i).le
    · have hl := hp (Fin.last n)
      simpa using hl

/-- A dual output proves that the original nonnegative system has no feasible point. -/
theorem IsInhomogeneousPhaseOneDecision.not_feasible {A : Matrix m (Fin n) ℝ}
    {b y : m → ℝ} (hy : IsInhomogeneousPhaseOneDecision A b (Sum.inr y)) :
    ¬ ∃ x : Fin n → ℝ, A *ᵥ x = b ∧ 0 ≤ x := by
  rintro ⟨x, hx, hx₀⟩
  have he : b ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
    rw [← hx, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h : 0 ≤ x ⬝ᵥ (Aᵀ *ᵥ y) :=
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hx₀ i) (hy.1 i))
  exact hy.2.not_ge (he ▸ h)

variable [DecidableEq m]

/-- Within the prescribed iteration budget, the inhomogeneous Phase I test returns a
certificate for the original data recovered from the augmented matrix. -/
def InhomogeneousPhaseOneSuccess (H : Matrix m (Fin (n + 1)) ℝ) (d K : ℕ) : Prop :=
  ∃ hH : LinearIndependent ℝ H, ∃ k ≤ K, ∃ out,
    inhomogeneousPhaseOneDecision (phaseOnePredictorRun H hH d k) = some out ∧
      IsInhomogeneousPhaseOneDecision (inhomogeneousData H).1 (inhomogeneousData H).2 out

/-- A homogeneous Phase I success gives an inhomogeneous success at the same iterate. -/
theorem inhomogeneousPhaseOneSuccess_of_homogeneous {H : Matrix m (Fin (n + 1)) ℝ}
    {d K : ℕ} (h : ∃ hH : LinearIndependent ℝ H, ∃ k ≤ K, ∃ out,
      phaseOneDecision (phaseOnePredictorRun H hH d k) = some out) :
    InhomogeneousPhaseOneSuccess H d K := by
  obtain ⟨hH, k, hk, u, hu⟩ := h
  let out : (Fin n → ℝ) ⊕ (m → ℝ) :=
    Sum.map (fun x i ↦ x i.castSucc / x (Fin.last n)) id u
  have he : inhomogeneousPhaseOneDecision (phaseOnePredictorRun H hH d k) = some out := by
    simp [inhomogeneousPhaseOneDecision, hu, out]
  exact ⟨hH, k, hk, out, he, inhomogeneousPhaseOneDecision_sound he⟩

/-- Homogenization preserves the success event at every prescribed iteration budget. -/
theorem inhomogeneousPhaseOneSuccess_iff_homogeneous {H : Matrix m (Fin (n + 1)) ℝ}
    {d K : ℕ} : InhomogeneousPhaseOneSuccess H d K ↔
    ∃ hH : LinearIndependent ℝ H, ∃ k ≤ K, ∃ out,
      phaseOneDecision (phaseOnePredictorRun H hH d k) = some out ∧
        IsPhaseOneDecision H out := by
  constructor
  · rintro ⟨hH, k, hk, out, hout, _⟩
    obtain ⟨u, hu, _⟩ := Option.map_eq_some_iff.1 hout
    exact ⟨hH, k, hk, u, hu, phaseOneDecision_sound hu⟩
  · rintro ⟨hH, k, hk, u, hu, _⟩
    exact inhomogeneousPhaseOneSuccess_of_homogeneous ⟨hH, k, hk, u, hu⟩

/-- A bound on the probability that the homogeneous Phase I test fails within a fixed budget
also bounds the probability of failure to recover an exact inhomogeneous certificate. -/
theorem gaussianInhomogeneousPhaseOne_failure_le
    (d K : ℕ) (δ : ℝ≥0∞)
    (h : gaussianColumnMatrixLaw m (Fin (n + 1))
      {H | ¬ ∃ hH : LinearIndependent ℝ H, ∃ k ≤ K, ∃ out,
        phaseOneDecision (phaseOnePredictorRun H hH d k) = some out ∧
          IsPhaseOneDecision H out} ≤ δ) :
    gaussianColumnMatrixLaw m (Fin (n + 1))
      {H | ¬ InhomogeneousPhaseOneSuccess H d K} ≤ δ := by
  simpa only [inhomogeneousPhaseOneSuccess_iff_homogeneous] using h

/-- The success probability of the homogeneous Phase I test is a lower bound for that
of the inhomogeneous test at the same budget. -/
theorem gaussianInhomogeneousPhaseOne_success_ge (d K : ℕ) :
    (gaussianColumnMatrixLaw m (Fin (n + 1))).real
      {H | ∃ hH : LinearIndependent ℝ H, ∃ k ≤ K, ∃ out,
        phaseOneDecision (phaseOnePredictorRun H hH d k) = some out ∧
          IsPhaseOneDecision H out} ≤
    (gaussianColumnMatrixLaw m (Fin (n + 1))).real {H | InhomogeneousPhaseOneSuccess H d K} := by
  simp only [inhomogeneousPhaseOneSuccess_iff_homogeneous, le_refl]

end Ye
