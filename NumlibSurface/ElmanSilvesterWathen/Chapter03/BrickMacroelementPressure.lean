/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickMacroelementRows
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section03

/-! # Pressure modes of a Cartesian eight-brick macroelement -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Matrix MeasureTheory Set
open scoped Matrix

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The constant, three single-axis signs, three two-axis signs, and the
three-axis sign of the bricks ordered with the first axis varying fastest. -/
def stokesBrickPressureModes : Fin 8 → Fin 8 → ℝ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1],
    ![-1, 1, -1, 1, -1, 1, -1, 1],
    ![-1, -1, 1, 1, -1, -1, 1, 1],
    ![-1, -1, -1, -1, 1, 1, 1, 1],
    ![1, -1, -1, 1, 1, -1, -1, 1],
    ![1, -1, 1, -1, -1, 1, -1, 1],
    ![1, 1, -1, -1, -1, -1, 1, 1],
    ![-1, 1, 1, -1, 1, -1, -1, 1]]

/-- Sign of a cell relative to the three coordinate planes through the shared node. -/
def stokesBrickMacroelementCellSign (i : Fin 8) (a : Fin 3) : ℝ :=
  stokesBrickPressureModes (Fin.castLE (by decide : 4 ≤ 8) a.succ) i

/-- The three divergence rows at the common Q₁ velocity node, with each
congruent physical brick written in its own translated coordinates. -/
def stokesBrickMacroelementPressureRows (h : Fin 3 → ℝ) (p : Fin 8 → ℝ) (a : Fin 3) : ℝ :=
  ∑ i, p i * -(∫ x in (axisBox (fun _ => 0) h : Set V),
    fderiv ℝ (stokesBrickMacroelementCenterShape (stokesBrickMacroelementCellSign i) h) x
      (EuclideanSpace.single a 1))

/-- The physical rows measure the pressure coefficients of the three single-axis
signs, weighted by the corresponding quarter face areas. -/
theorem stokesBrickMacroelementPressureRows_eq (h : Fin 3 → ℝ) (hh : ∀ a, 0 < h a)
    (p : Fin 8 → ℝ) (a : Fin 3) :
    stokesBrickMacroelementPressureRows h p a =
      ((∏ j ∈ Finset.univ.erase a, h j) / 4) *
        (stokesBrickPressureModes (Fin.castLE (by decide : 4 ≤ 8) a.succ) ⬝ᵥ p) := by
  rw [stokesBrickMacroelementPressureRows, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stokesBrickMacroelementCenterShape_pressureRow _ h hh]
  unfold stokesBrickMacroelementCellSign
  ring

private theorem stokesBrickPressureModes_orthogonal (i j : Fin 8) :
    stokesBrickPressureModes i ⬝ᵥ stokesBrickPressureModes j = if i = j then 8 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [stokesBrickPressureModes, dotProduct, Fin.sum_univ_succ]

private theorem stokesBrickPressureModes_complete (i j : Fin 8) :
    (∑ k, stokesBrickPressureModes k i * stokesBrickPressureModes k j) =
      if i = j then 8 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [stokesBrickPressureModes, Fin.sum_univ_succ]

/-- Every cell pressure expands in the eight orthogonal sign modes. -/
theorem stokesBrickPressureModes_expansion (p : Fin 8 → ℝ) (i : Fin 8) :
    p i = (1 / 8 : ℝ) * ∑ k,
      stokesBrickPressureModes k i * (stokesBrickPressureModes k ⬝ᵥ p) := by
  rw [show (∑ k, stokesBrickPressureModes k i * (stokesBrickPressureModes k ⬝ᵥ p)) =
      ∑ j, (∑ k, stokesBrickPressureModes k i * stokesBrickPressureModes k j) * p j by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm]
  simp only [stokesBrickPressureModes_complete, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- The unstabilized local pressure kernel consists of the constant and
all signs that alternate in at least two directions. -/
theorem stokesBrickMacroelementPressureRows_kernel (h : Fin 3 → ℝ) (hh : ∀ a, 0 < h a)
    (p : Fin 8 → ℝ) :
    stokesBrickMacroelementPressureRows h p = 0 ↔
      ∀ i, p i = (1 / 8 : ℝ) * ∑ k ∈ ({0, 4, 5, 6, 7} : Finset (Fin 8)),
        stokesBrickPressureModes k i * (stokesBrickPressureModes k ⬝ᵥ p) := by
  have harea (a : Fin 3) : 0 < (∏ j ∈ Finset.univ.erase a, h j) / 4 :=
    div_pos (Finset.prod_pos fun j _ => hh j) (by norm_num)
  have hz : stokesBrickMacroelementPressureRows h p = 0 ↔
      ∀ a : Fin 3, stokesBrickPressureModes (Fin.castLE (by decide : 4 ≤ 8) a.succ) ⬝ᵥ p = 0 := by
    rw [funext_iff]
    simp only [Pi.zero_apply, stokesBrickMacroelementPressureRows_eq h hh, mul_eq_zero,
      (harea _).ne', false_or]
  rw [hz]
  constructor
  · intro hz i
    have h₁ := hz 0
    have h₂ := hz 1
    have h₃ := hz 2
    change stokesBrickPressureModes 1 ⬝ᵥ p = 0 at h₁
    change stokesBrickPressureModes 2 ⬝ᵥ p = 0 at h₂
    change stokesBrickPressureModes 3 ⬝ᵥ p = 0 at h₃
    conv_lhs => rw [stokesBrickPressureModes_expansion p i]
    congr 1
    rw [Fin.sum_univ_succ]
    simp [Fin.sum_univ_succ, h₁, h₂, h₃, Finset.sum_insert]
  · intro hp a
    let l : Fin 8 := Fin.castLE (by decide : 4 ≤ 8) a.succ
    change stokesBrickPressureModes l ⬝ᵥ p = 0
    have hl : l ∉ ({0, 4, 5, 6, 7} : Finset (Fin 8)) := by
      fin_cases a <;> decide
    let K : Finset (Fin 8) := {0, 4, 5, 6, 7}
    let c (k : Fin 8) := stokesBrickPressureModes k ⬝ᵥ p
    calc
      _ = ∑ i, stokesBrickPressureModes l i * ((1 / 8 : ℝ) *
          ∑ k ∈ K, stokesBrickPressureModes k i * c k) :=
        Finset.sum_congr rfl fun i _ => congrArg (stokesBrickPressureModes l i * ·) (hp i)
      _ = (1 / 8 : ℝ) * ∑ i, ∑ k ∈ K,
          (stokesBrickPressureModes l i * stokesBrickPressureModes k i) * c k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, mul_comm (stokesBrickPressureModes l i) (1 / 8 : ℝ), mul_assoc,
          Finset.mul_sum]
        simp only [Finset.mul_sum, mul_assoc]
      _ = (1 / 8 : ℝ) * ∑ k ∈ K,
          (stokesBrickPressureModes l ⬝ᵥ stokesBrickPressureModes k) * c k := by
        rw [Finset.sum_comm]
        simp only [dotProduct, Finset.sum_mul]
      _ = 0 := by
        have hh' (k : Fin 8) (hk : k ∈ ({0, 4, 5, 6, 7} : Finset (Fin 8))) :
            stokesBrickPressureModes l ⬝ᵥ stokesBrickPressureModes k = 0 := by
          rw [stokesBrickPressureModes_orthogonal, ite_eq_right (ne_of_mem_of_not_mem hk hl).symm]
        rw [Finset.sum_eq_zero fun k hk => by rw [hh' k hk, zero_mul], mul_zero]

end
end ElmanSilvesterWathen.Chapter03
