/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPlate

/-! # Assembled Cartesian Taylor–Hood rows on the four-brick plate -/

namespace ElmanSilvesterWathen.Chapter03

open Matrix
open scoped Matrix

noncomputable section

private def unitCoordMoment (a i : Fin 3) : Matrix (Fin 3) (Fin 2) ℝ :=
  if i = a then stokesUnitP2P1Derivative else stokesUnitP2P1Mass

/-- The interior velocity row obtained by summing the cell moment products on
all four bricks of the one-by-two-by-two plate. The two exterior thin-direction
nodes are omitted and the common thin-direction midpoint is used in every test. -/
def stokesBrickTaylorHoodPlateAssembledRow
    (p : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (a i j : Fin 3) : ℝ :=
  ∑ b : Fin 2, unitCoordMoment a 0 1 b *
    ∑ c₁ : Fin 2, ∑ b₁ : Fin 2, stokesTwoCellP2P1LocalMoment (unitCoordMoment a 1) i c₁ b₁ *
      ∑ c₂ : Fin 2, ∑ b₂ : Fin 2, stokesTwoCellP2P1LocalMoment (unitCoordMoment a 2) j c₂ b₂ *
        p b (stokesTwoCellQ1Vertex c₁ b₁) (stokesTwoCellQ1Vertex c₂ b₂)

private theorem matrix_tensor_apply (A B p : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (A * p * Bᵀ) i j = ∑ k, A i k * ∑ l, B j l * p k l := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem groupPlateAxes (A B : Matrix (Fin 3) (Fin 2) ℝ)
    (p : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (∑ c₁ : Fin 2, ∑ b₁ : Fin 2, stokesTwoCellP2P1LocalMoment A i c₁ b₁ *
      ∑ c₂ : Fin 2, ∑ b₂ : Fin 2, stokesTwoCellP2P1LocalMoment B j c₂ b₂ *
        p (stokesTwoCellQ1Vertex c₁ b₁) (stokesTwoCellQ1Vertex c₂ b₂)) =
      (stokesTwoCellP2P1Assemble A * p * (stokesTwoCellP2P1Assemble B)ᵀ) i j := by
  have hh (k : Fin 3) := (stokesTwoCellP2P1Assemble_apply B j (p k)).symm
  simp only [hh]
  rw [matrix_tensor_apply]
  exact (stokesTwoCellP2P1Assemble_apply A i
    (fun k => ∑ l, stokesTwoCellP2P1Assemble B j l * p k l)).symm

/-- The physical cell assembly is the separable three-block plate operator. -/
theorem stokesBrickTaylorHoodPlateAssembledRow_eq
    (p : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (a i j : Fin 3) :
    stokesBrickTaylorHoodPlateAssembledRow p a i j =
      stokesBrickTaylorHoodPlatePressureRows p a i j := by
  simp only [stokesBrickTaylorHoodPlateAssembledRow, groupPlateAxes]
  obtain ⟨hm, hd⟩ := stokesTwoCellP2P1Assemble_eq
  have hm₀ : stokesUnitP2P1Mass 1 0 = 2 := rfl
  have hm₁ : stokesUnitP2P1Mass 1 1 = 2 := rfl
  have hd₀ : stokesUnitP2P1Derivative 1 0 = 4 := rfl
  have hd₁ : stokesUnitP2P1Derivative 1 1 = -4 := rfl
  fin_cases a
  · norm_num [unitCoordMoment, hm, hd₀, hd₁, stokesBrickTaylorHoodPlatePressureRows,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_sub, Matrix.sub_mul]
    ring
  · norm_num [unitCoordMoment, hm, hd, hm₀, hm₁, stokesBrickTaylorHoodPlatePressureRows,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul]
  · norm_num [unitCoordMoment, hm, hd, hm₀, hm₁, stokesBrickTaylorHoodPlatePressureRows,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul]

/-- Every assembled interior Taylor–Hood test on the four-brick plate
annihilates exactly the constant pressures. -/
theorem stokesBrickTaylorHoodPlateAssembled_kernel
    (p : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ a i j, stokesBrickTaylorHoodPlateAssembledRow p a i j = 0) ↔
      ∃ c : ℝ, ∀ a i j, p a i j = c := by
  simp only [stokesBrickTaylorHoodPlateAssembledRow_eq]
  rw [← stokesBrickTaylorHoodPlatePressureRows_kernel]
  constructor
  · intro h
    funext a i j
    exact h a i j
  · intro h a i j
    exact congrFun (congrFun (congrFun h a) i) j

end
end ElmanSilvesterWathen.Chapter03
