/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Instances.Matrix
import Numlib.LinearAlgebra.Matrix.Decomposition.Cholesky

/-!
# A nonclosed semidefinite complementarity range

Example 2.5.14 of [facchinei2003finite] concerns the cone of positive
semidefinite real symmetric matrices of order two, with the trace pairing.
-/

open Matrix Set

namespace FacchineiPang.Chapter02

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Sym₂" => Subtype (Matrix.IsSymm : Mat₂ → Prop)

private def semidefiniteTruncation (A : Mat₂) : Mat₂ :=
  !![A 0 0, A 0 1; A 1 0, 0]

private def semidefiniteShift (t : ℝ) : Sym₂ :=
  ⟨!![-t, 1; 1, 0], by
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩

private noncomputable def semidefiniteWitness (t : ℝ) : Mat₂ :=
  !![t, -1; -1, t⁻¹]

private theorem semidefiniteWitness_posSemidef {t : ℝ} (ht : 0 < t) :
    (semidefiniteWitness t).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [semidefiniteWitness]
  · simp only [semidefiniteWitness, star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, neg_one_mul]
    have hprod : t * (x 0 * (t * x 0 + -x 1) + x 1 * (-x 0 + t⁻¹ * x 1)) =
        (t * x 0 - x 1) ^ 2 := by
      field_simp
      ring
    exact (mul_nonneg_iff_of_pos_left ht).mp (by rw [hprod]; positivity)

/-- **Example 2.5.14** of [facchinei2003finite]. Keeping the first row and column of a
symmetric matrix and setting its second diagonal entry to zero gives a map with
nonnegative quadratic trace pairing. Its semidefinite complementarity range is nonclosed.
The trace quadratic form is $a^2+2b^2$ for the symmetric matrix with first row $(a,b)$.
The source prints $a^2+b^2$, which gives the same nonnegativity conclusion. -/
theorem example_2_5_14 :
    let L : Mat₂ → Mat₂ := fun A => !![A 0 0, A 0 1; A 1 0, 0]
    let R : Set Sym₂ := {Q | ∃ A : Mat₂, A.PosSemidef ∧
      ((Q : Mat₂) + L A).PosSemidef ∧ Matrix.trace (A * ((Q : Mat₂) + L A)) = 0}
    (∀ A : Sym₂, 0 ≤ Matrix.trace ((A : Mat₂) * L A)) ∧ ¬ IsClosed R := by
  let R : Set Sym₂ := {Q | ∃ A : Mat₂, A.PosSemidef ∧
    ((Q : Mat₂) + semidefiniteTruncation A).PosSemidef ∧
      Matrix.trace (A * ((Q : Mat₂) + semidefiniteTruncation A)) = 0}
  change (∀ A : Sym₂, 0 ≤ Matrix.trace ((A : Mat₂) * semidefiniteTruncation A)) ∧ ¬ IsClosed R
  constructor
  · intro ⟨A, hA⟩
    have hab := hA.apply 1 0
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, semidefiniteTruncation, hab]
    nlinarith only [sq_nonneg (A 0 0), sq_nonneg (A 0 1)]
  · have hpos (t : ℝ) (ht : 0 < t) : semidefiniteShift t ∈ R := by
      have hzero : (semidefiniteShift t : Mat₂) +
          semidefiniteTruncation (semidefiniteWitness t) = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [semidefiniteShift, semidefiniteTruncation, semidefiniteWitness]
      exact ⟨semidefiniteWitness t, semidefiniteWitness_posSemidef ht,
        hzero.symm ▸ Matrix.PosSemidef.zero, by rw [hzero, mul_zero, Matrix.trace_zero]⟩
    have hno : semidefiniteShift 0 ∉ R := by
      rintro ⟨A, hA, hB, horth⟩
      let B : Mat₂ := (semidefiniteShift 0 : Mat₂) + semidefiniteTruncation A
      have hb₁₁ : B 1 1 = 0 := by simp [B, semidefiniteShift, semidefiniteTruncation]
      obtain ⟨hb₁₀, hb₀₁⟩ := hB.apply_eq_zero_of_diag_eq_zero hb₁₁ 0
      change B 1 0 = 0 at hb₁₀
      change B 0 1 = 0 at hb₀₁
      have hb₀₀ : B 0 0 = A 0 0 := by simp [B, semidefiniteShift, semidefiniteTruncation]
      change Matrix.trace (A * B) = 0 at horth
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
        hb₁₀, hb₀₁, hb₁₁, hb₀₀, mul_zero, add_zero] at horth
      have ha₀₀ : A 0 0 = 0 := by nlinarith only [horth, sq_nonneg (A 0 0)]
      have ha₀₁ := (hA.apply_eq_zero_of_diag_eq_zero ha₀₀ 1).1
      simp [B, semidefiniteShift, semidefiniteTruncation, ha₀₁] at hb₀₁
    intro hR
    apply hno
    have hc : Continuous semidefiniteShift := by
      apply Continuous.subtype_mk
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j
      · exact continuous_id.neg
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
    have hcl : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
      rw [closure_Ioi]
      exact self_mem_Ici
    have hclosed := hR.preimage hc
    exact hclosed.closure_subset_iff.mpr (fun t ht => hpos t ht) hcl

end FacchineiPang.Chapter02
