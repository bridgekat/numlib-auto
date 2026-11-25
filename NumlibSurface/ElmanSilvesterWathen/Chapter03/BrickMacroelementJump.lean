/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickMacroelementRows
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section03

/-! # Internal-face pressure stabilization for eight Cartesian bricks -/

namespace ElmanSilvesterWathen.Chapter03

open MeasureTheory Set

noncomputable section

/-- The twelve interior faces of the two-by-two-by-two bundle, grouped by their
normal coordinate. Each pair lists the cell with lower coordinate first. -/
def stokesBrickMacroelementFaceCells (e : Fin 3 × Fin 4) : Fin 8 × Fin 8 :=
  (![![(0, 1), (2, 3), (4, 5), (6, 7)],
      ![(0, 2), (1, 3), (4, 6), (5, 7)],
      ![(0, 4), (1, 5), (2, 6), (3, 7)]] : Fin 3 → Fin 4 → Fin 8 × Fin 8) e.1 e.2

/-- The oriented piecewise-constant pressure jump across an internal face. -/
def stokesBrickMacroelementFaceJump (p : Fin 8 → ℝ) (e : Fin 3 × Fin 4) : ℝ :=
  p (stokesBrickMacroelementFaceCells e).1 - p (stokesBrickMacroelementFaceCells e).2

/-- **Equation (3.100)** on a two-by-two-by-two Cartesian bundle. The mean cell
volume multiplies the normalized physical face pairings. -/
def stokesBrickMacroelementJump (β : ℝ) (h : Fin 3 → ℝ) (p q : Fin 8 → ℝ) : ℝ :=
  stokesJumpStabilization β (∏ a, h a) (fun e : Fin 3 × Fin 4 =>
    stokesBrickMacroelementFaceMeasure h e.1)
    (fun e _ => stokesBrickMacroelementFaceJump p e)
    (fun e _ => stokesBrickMacroelementFaceJump q e)

/-- Dividing each face integral by its physical area leaves the product of
the jumps of the two adjacent cell constants. -/
theorem stokesBrickMacroelementJump_eq (β : ℝ) (h : Fin 3 → ℝ) (hh : ∀ a, 0 < h a)
    (p q : Fin 8 → ℝ) :
    stokesBrickMacroelementJump β h p q = β * (∏ a, h a) *
      ∑ e : Fin 3 × Fin 4, stokesBrickMacroelementFaceJump p e *
        stokesBrickMacroelementFaceJump q e := by
  unfold stokesBrickMacroelementJump stokesJumpStabilization
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_const, smul_eq_mul, ← Measure.real,
    stokesBrickMacroelementFaceMeasure_real_univ h hh]
  exact mul_div_cancel_left₀ _ (Finset.prod_pos fun j _ => hh (e.1.succAbove j)).ne'

/-- The internal-face penalties are zero exactly on the constant pressure
mode when all three brick lengths and the stabilization parameter are positive. -/
theorem stokesBrickMacroelementJump_self_eq_zero_iff {β : ℝ} (hβ : 0 < β)
    (h : Fin 3 → ℝ) (hh : ∀ a, 0 < h a) (p : Fin 8 → ℝ) :
    stokesBrickMacroelementJump β h p p = 0 ↔ ∀ i, p i = p 0 := by
  rw [stokesBrickMacroelementJump_eq β h hh]
  have hc : 0 < β * ∏ a, h a := mul_pos hβ (Finset.prod_pos fun a _ => hh a)
  rw [mul_eq_zero, or_iff_right hc.ne', Finset.sum_eq_zero_iff_of_nonneg
    (fun e _ => mul_self_nonneg (stokesBrickMacroelementFaceJump p e))]
  constructor
  · intro hz
    have he (e : Fin 3 × Fin 4) : stokesBrickMacroelementFaceJump p e = 0 :=
      mul_self_eq_zero.mp (hz e (Finset.mem_univ _))
    have h01 := he (0, 0)
    have h23 := he (0, 1)
    have h45 := he (0, 2)
    have h67 := he (0, 3)
    have h02 := he (1, 0)
    have h46 := he (1, 2)
    have h04 := he (2, 0)
    change p 0 - p 1 = 0 at h01
    change p 2 - p 3 = 0 at h23
    change p 4 - p 5 = 0 at h45
    change p 6 - p 7 = 0 at h67
    change p 0 - p 2 = 0 at h02
    change p 4 - p 6 = 0 at h46
    change p 0 - p 4 = 0 at h04
    intro i
    fin_cases i
    · rfl
    · exact (sub_eq_zero.mp h01).symm
    · exact (sub_eq_zero.mp h02).symm
    · exact ((sub_eq_zero.mp h02).trans (sub_eq_zero.mp h23)).symm
    · exact (sub_eq_zero.mp h04).symm
    · exact ((sub_eq_zero.mp h04).trans (sub_eq_zero.mp h45)).symm
    · exact ((sub_eq_zero.mp h04).trans (sub_eq_zero.mp h46)).symm
    · exact (((sub_eq_zero.mp h04).trans (sub_eq_zero.mp h46)).trans (sub_eq_zero.mp h67)).symm
  · intro hp e _
    unfold stokesBrickMacroelementFaceJump
    rw [hp (stokesBrickMacroelementFaceCells e).1, hp (stokesBrickMacroelementFaceCells e).2,
      sub_self, zero_mul]

end
end ElmanSilvesterWathen.Chapter03
