/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.PoissonModifiedIC
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquarePoissonIC0

/-!
# Elman, Silvester and Wathen, Chapter 2: Standard and modified incomplete Cholesky for square Poisson

Both successful factorizations use the same row-major ordering of the five-point Dirichlet matrix.
The comparison uses the spectral condition number of each symmetric representative. This material
accompanies Chapter 2 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Matrix
open scoped Matrix

noncomputable section

variable {n : ℕ}
local notation "Idx" => Fin (n * n)
local notation "Mat" => Matrix Idx Idx ℝ
local notation "A" => poissonSquareIC0Matrix n
local notation "e" => (Equiv.symm (finProdFinEquiv : Fin n × Fin n ≃ Idx))

private theorem mic_quadratic_rowMajor {H : Mat} (hn : 0 < n)
    (hH : H = (poissonMICLowerFactor n).submatrix e e) (x : Idx → ℝ) :
    x ⬝ᵥ ((H * Hᵀ) *ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x) ≤ (2 * (n : ℝ)) * (x ⬝ᵥ ((H * Hᵀ) *ᵥ x)) := by
  have hgram : H * Hᵀ = (poissonMIC n).submatrix e e := by
    rw [hH, transpose_submatrix, submatrix_mul_equiv _ _ _ e, poissonMICLowerFactor_gram]
  rw [hgram, poissonSquareIC0Matrix, submatrix_mulVec_equiv _ _ _ e,
    submatrix_mulVec_equiv _ _ _ e]
  have hx : x = (x ∘ (Equiv.symm e)) ∘ e := by
    funext i
    exact congrArg x (Equiv.symm_apply_apply e i).symm
  have changeCoords (z : Fin n × Fin n → ℝ) : x ⬝ᵥ (z ∘ e) = (x ∘ (Equiv.symm e)) ⬝ᵥ z := by
    conv_lhs => rw [hx]
    exact comp_equiv_dotProduct_comp_equiv _ _ e
  simp only [changeCoords]
  obtain ⟨h₁, h₂⟩ := poissonMIC_quadratic_bounds hn (x ∘ (Equiv.symm e))
  exact ⟨h₂, (inv_mul_le_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mp h₁⟩

/-- **Section 2.2.1 and Computational Exercise 2.4** of [elman2014finite].
On the same naturally ordered Dirichlet five-point square, exact IC(0)
has condition number between $h^{-2}/(8\pi^2)$ and $64h^{-2}$, while
row-sum-preserving MIC(0) has condition number at most $2n\le 2/h$,
where $n$ is the number of interior nodes along each axis and $h=1/(n+1)$. -/
theorem ic0_mic0_poisson_conditionScaling (hn : 0 < n) :
    ∃ G H : Mat, algorithm_2_3 A = .ok G ∧ modifiedIC0Factor A = .ok H ∧
      let B := G⁻¹ * A * (Gᵀ)⁻¹
      let C := H⁻¹ * A * (Hᵀ)⁻¹
      B.PosDef ∧ C.PosDef ∧
        spectrum ℝ ((ic0PreconditionerMatrix G)⁻¹ * A) = spectrum ℝ B ∧
        spectrum ℝ ((ic0PreconditionerMatrix H)⁻¹ * A) = spectrum ℝ C ∧
        ((n : ℝ) + 1) ^ 2 / (8 * Real.pi ^ 2) ≤ poissonMatrixConditionNumber B ∧
        poissonMatrixConditionNumber B ≤ 64 * ((n : ℝ) + 1) ^ 2 ∧
        poissonMatrixConditionNumber C ≤ 2 * (n : ℝ) := by
  let _ : Nonempty Idx := ⟨⟨0, Nat.mul_pos hn hn⟩⟩
  obtain ⟨G, hG, _⟩ := poissonSquareIC0_exists n
  let H := (poissonMICLowerFactor n).submatrix e e
  have hRun : modifiedIC0Factor A = .ok H := modifiedIC0Factor_square_poisson n
  refine ⟨G, H, hG, hRun, ?_⟩
  dsimp only
  obtain ⟨hB, hspecB, hlo, hhi⟩ := poissonSquareIC0_conditionScaling hn hG
  have hA := (poissonSquareIC0Matrix_isStieltjes n).posDef
  obtain ⟨hSpec, hdiag⟩ := modifiedIncompleteCholesky_recurrence hA.isSymm hRun
  have hunit : IsUnit H := hSpec.1.isUnit_iff.mpr fun i => (hdiag i).ne'
  obtain ⟨hC, hspecC, _⟩ := poissonCongruence_energy_spectrum hA hunit
    (show ic0PreconditionerMatrix H = H * Hᵀ from rfl)
  refine ⟨hB, hC, hspecB, hspecC, hlo, hhi, ?_⟩
  have hz := poissonMatrixConditionNumber_le_of_rayleigh hC zero_lt_one
    (show 0 ≤ 2 * (n : ℝ) by positivity) (fun x => ?_)
  · simpa only [div_one] using hz
  let y := (Hᵀ)⁻¹ *ᵥ x
  have hdet := (isUnit_iff_isUnit_det Hᵀ).mp ((Matrix.isUnit_transpose H).mpr hunit)
  have hy : Hᵀ *ᵥ y = x := by
    rw [show y = (Hᵀ)⁻¹ *ᵥ x from rfl, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hnorm : x ⬝ᵥ x = y ⬝ᵥ ((H * Hᵀ) *ᵥ y) := by
    symm
    rw [← mulVec_mulVec, hy]
    calc
      _ = x ⬝ᵥ (Hᵀ *ᵥ y) := by
        simpa only [transpose_transpose] using dotProduct_transpose_mulVec Hᵀ y x
      _ = _ := by rw [hy]
  have henergy : x ⬝ᵥ ((H⁻¹ * A * (Hᵀ)⁻¹) *ᵥ x) = y ⬝ᵥ (A *ᵥ y) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    change x ⬝ᵥ (H⁻¹ *ᵥ (A *ᵥ y)) = _
    rw [← transpose_transpose H⁻¹, dotProduct_transpose_mulVec, transpose_nonsing_inv,
      dotProduct_comm]
  rw [hnorm, henergy, one_mul]
  exact mic_quadratic_rowMajor hn rfl y

end

end ElmanSilvesterWathen.Chapter02
