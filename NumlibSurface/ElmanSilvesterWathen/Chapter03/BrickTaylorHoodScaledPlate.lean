/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPlateAssembly

/-! # The one-by-two-by-two plate with independently spaced cell interfaces -/

namespace ElmanSilvesterWathen.Chapter03

open Matrix
open scoped Matrix

noncomputable section

/-- The sixfold interval pairing on a cell of width `h`. A derivative
cancels the width from the integral. A tangential pairing retains it. -/
def stokesBrickScaledAxisMoment (deriv : Bool) (h : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  if deriv then stokesUnitP2P1Derivative else h • stokesUnitP2P1Mass

private def axisScale (h : Fin 2 → ℝ) (i : Fin 3) : ℝ :=
  (![h 0, (h 0 + h 1) / 2, h 1] : Fin 3 → ℝ) i

private theorem axisScale_pos (h : Fin 2 → ℝ) (hh : ∀ c, 0 < h c) (i : Fin 3) :
    0 < axisScale h i := by
  fin_cases i <;> simp [axisScale, hh, add_pos (hh 0) (hh 1)]

private theorem weightedAxis_sum (d : Bool) (h : Fin 2 → ℝ) (i : Fin 3) (q : Fin 3 → ℝ) :
    (∑ c : Fin 2, ∑ b : Fin 2,
      stokesTwoCellP2P1LocalMoment (stokesBrickScaledAxisMoment d (h c)) i c b *
        q (stokesTwoCellQ1Vertex c b)) =
    (if d then 1 else axisScale h i) *
      ∑ c : Fin 2, ∑ b : Fin 2,
        stokesTwoCellP2P1LocalMoment (stokesBrickScaledAxisMoment d 1) i c b *
          q (stokesTwoCellQ1Vertex c b) := by
  cases d
  · fin_cases i <;>
      norm_num [axisScale, stokesBrickScaledAxisMoment, stokesTwoCellP2P1LocalMoment,
        stokesTwoCellQ2LocalNode, stokesTwoCellQ1Vertex, stokesUnitP2P1Mass, Fin.sum_univ_two] <;>
      ring
  · simp [stokesBrickScaledAxisMoment]

/-- Widths on the thin interval and the two consecutive intervals of each
long axis. The physical tensor product uses each width on its own axis. -/
structure StokesBrickPlateWidths where
  thin : ℝ
  first : Fin 2 → ℝ
  second : Fin 2 → ℝ
  thin_pos : 0 < thin
  first_pos : ∀ c, 0 < first c
  second_pos : ∀ c, 0 < second c

/-- Sixfold moments on each axis, assembled on the four physical plate cells. -/
def stokesBrickTaylorHoodScaledPlateRow (w : StokesBrickPlateWidths)
    (p : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (a i j : Fin 3) : ℝ :=
  ∑ b : Fin 2, stokesBrickScaledAxisMoment (decide (a = 0)) w.thin 1 b *
    ∑ c₁ : Fin 2, ∑ b₁ : Fin 2,
      stokesTwoCellP2P1LocalMoment (stokesBrickScaledAxisMoment (decide (a = 1)) (w.first c₁))
        i c₁ b₁ *
      ∑ c₂ : Fin 2, ∑ b₂ : Fin 2,
        stokesTwoCellP2P1LocalMoment (stokesBrickScaledAxisMoment (decide (a = 2)) (w.second c₂))
          j c₂ b₂ * p b (stokesTwoCellQ1Vertex c₁ b₁) (stokesTwoCellQ1Vertex c₂ b₂)

private def rowScale (w : StokesBrickPlateWidths) (a i j : Fin 3) : ℝ :=
  (if a = 0 then 1 else w.thin) *
  (if a = 1 then 1 else axisScale w.first i) *
  (if a = 2 then 1 else axisScale w.second j)

private theorem rowScale_pos (w : StokesBrickPlateWidths) (a i j : Fin 3) :
    0 < rowScale w a i j := by
  unfold rowScale
  exact mul_pos (mul_pos (by split <;> simp [w.thin_pos])
    (by split <;> simp [axisScale_pos _ w.first_pos i]))
    (by split <;> simp [axisScale_pos _ w.second_pos j])

private theorem scaledAxisMoment_eq (d : Bool) (h : ℝ) (i : Fin 3) (b : Fin 2) :
    stokesBrickScaledAxisMoment d h i b =
      (if d then 1 else h) * stokesBrickScaledAxisMoment d 1 i b := by
  cases d <;> simp [stokesBrickScaledAxisMoment]

private theorem scaledPlateRow_eq_unit (w : StokesBrickPlateWidths)
    (p : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (a i j : Fin 3) :
    stokesBrickTaylorHoodScaledPlateRow w p a i j =
      rowScale w a i j * stokesBrickTaylorHoodPlateAssembledRow p a i j := by
  unfold stokesBrickTaylorHoodScaledPlateRow
  simp_rw [weightedAxis_sum (decide (a = 2)) w.second j]
  simp_rw [← mul_left_comm (if decide (a = 2) then (1 : ℝ) else axisScale w.second j),
    ← Finset.mul_sum]
  let hsecond (b : Fin 2) (k : Fin 3) :=
    ∑ c : Fin 2, ∑ l : Fin 2,
      stokesTwoCellP2P1LocalMoment (stokesBrickScaledAxisMoment (decide (a = 2)) 1) j c l *
        p b k (stokesTwoCellQ1Vertex c l)
  have h (b : Fin 2) :=
    weightedAxis_sum (decide (a = 1)) w.first i (hsecond b)
  dsimp only [hsecond] at h
  have hm (k : Fin 3) : stokesBrickScaledAxisMoment (decide (a = k)) 1 =
      (if k = a then stokesUnitP2P1Derivative else stokesUnitP2P1Mass) := by
    simp [stokesBrickScaledAxisMoment, eq_comm]
  let m (k : Fin 3) : Matrix (Fin 3) (Fin 2) ℝ :=
    if k = a then stokesUnitP2P1Derivative else stokesUnitP2P1Mass
  change _ = rowScale w a i j *
    ∑ b : Fin 2, m 0 1 b *
      ∑ c₁ : Fin 2, ∑ b₁ : Fin 2, stokesTwoCellP2P1LocalMoment (m 1) i c₁ b₁ *
        ∑ c₂ : Fin 2, ∑ b₂ : Fin 2, stokesTwoCellP2P1LocalMoment (m 2) j c₂ b₂ *
          p b (stokesTwoCellQ1Vertex c₁ b₁) (stokesTwoCellQ1Vertex c₂ b₂)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [h b, scaledAxisMoment_eq (decide (a = 0)) w.thin 1 b]
  simp only [hm, m, rowScale, decide_eq_true_eq]
  ring

/-- Unequal positive widths on the long axes preserve exactly the physical
plate's constant pressure kernel. -/
theorem stokesBrickTaylorHoodScaledPlateRows_kernel (w : StokesBrickPlateWidths)
    (p : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ a i j, stokesBrickTaylorHoodScaledPlateRow w p a i j = 0) ↔
      ∃ c : ℝ, ∀ a i j, p a i j = c := by
  rw [← stokesBrickTaylorHoodPlateAssembled_kernel]
  constructor
  · intro h a i j
    exact (mul_eq_zero.mp ((scaledPlateRow_eq_unit w p a i j).symm.trans (h a i j))).resolve_left
      (rowScale_pos w a i j).ne'
  · intro h a i j
    rw [scaledPlateRow_eq_unit, h a i j, mul_zero]

end
end ElmanSilvesterWathen.Chapter03
