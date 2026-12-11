/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.SquareTransportStencil
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.Section02

/-!
# Elman, Silvester and Wathen, Chapter 7: Horizontal line Jacobi on the uniform square grid

This module accompanies Chapter 7 of [elman2014finite]. Split the square-grid operator into
horizontal line blocks and the negative of the couplings between different lines.
-/

open Matrix
open scoped ENNReal Matrix Kronecker

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter06

noncomputable section

local notation "V" => FlowSpace 2

/-- Split the square-grid operator into horizontal line blocks and the
negative of the couplings between different lines. -/
def squareQ1LineJacobiRemainder (n : ℕ) (h ε : ℝ) (w : V) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  let A := ε • poissonSquareQ1Stencil n + squareQ1TransportStencil n h w 0
  blockDiagPart Prod.snd A - A

/-- The six off-line coefficients in increasing coordinate order. The
lower-right coefficient uses the negative of the convection coefficient
in Figure 6.16. -/
def squareQ1LineJacobiMolecule (h ε : ℝ) (w : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ε / 3 + h / 12 * (w 0 + w 1), ε / 3 + h / 3 * w 1,
    ε / 3 + h / 12 * (-w 0 + w 1);
    0, 0, 0;
    ε / 3 - h / 12 * (-w 0 + w 1), ε / 3 - h / 3 * w 1,
    ε / 3 - h / 12 * (w 0 + w 1)]

/-- **Equation (7.31), corrected** of [elman2014finite]. The horizontal line split leaves
the six off-line stencil entries at their negative assembled values. -/
theorem squareQ1LineJacobiRemainder_offset {n : ℕ} {h : ℝ} (hh : h ≠ 0) (ε : ℝ) (w : V)
    {i j : Fin n × Fin n} {x y : Fin 3}
    (hx : (i.1 : ℕ) + (x : ℕ) = (j.1 : ℕ) + 1)
    (hy : (i.2 : ℕ) + (y : ℕ) = (j.2 : ℕ) + 1) :
    squareQ1LineJacobiRemainder n h ε w i j = squareQ1LineJacobiMolecule h ε w y x := by
  have he : i.2 = j.2 ↔ y = 1 := by
    simp only [Fin.ext_iff, Fin.val_one]
    omega
  simp only [squareQ1LineJacobiRemainder, Matrix.sub_apply, blockDiagPart_apply, he,
    squareQ1TransportStencil_offset hh ε 0 w hx hy,
    diffusionConvectionTensorStencil hh, zero_mul, add_zero, squareQ1LineJacobiMolecule]
  fin_cases y <;> fin_cases x <;> norm_num <;> ring

private theorem tridiagonal_zero_of_far {n : ℕ} {i j : Fin n}
    (h : ¬ ((i : ℕ) ≤ (j : ℕ) + 1 ∧ (j : ℕ) ≤ (i : ℕ) + 1)) (a b c : ℝ) :
    tridiagonalToeplitz n a b c i j = 0 := by
  rw [tridiagonalToeplitz_apply]
  split_ifs <;> first | rfl | omega

/-- The printed line stencil covers every nonzero matrix entry. At the
boundary, entries with no free trial index are absent. -/
theorem squareQ1LineJacobiRemainder_zero_of_far {n : ℕ} (h ε : ℝ) (w : V)
    {i j : Fin n × Fin n}
    (hfar : ¬ (((i.1 : ℕ) ≤ (j.1 : ℕ) + 1 ∧ (j.1 : ℕ) ≤ (i.1 : ℕ) + 1) ∧
      ((i.2 : ℕ) ≤ (j.2 : ℕ) + 1 ∧ (j.2 : ℕ) ≤ (i.2 : ℕ) + 1))) :
    squareQ1LineJacobiRemainder n h ε w i j = 0 := by
  have hij : i ≠ j := by
    rintro rfl
    apply hfar
    omega
  have hstiff : poissonSquareQ1Stencil n i j = 0 := by
    simp only [poissonSquareQ1Stencil_apply, hij, ite_false, hfar]
  have htrans : squareQ1TransportStencil n h w 0 i j = 0 := by
    simp only [squareQ1TransportStencil, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply, zero_mul, add_zero]
    rcases not_and_or.mp hfar with hx | hy
    · simp only [tridiagonal_zero_of_far hx, zero_mul, mul_zero, add_zero]
    · simp only [tridiagonal_zero_of_far hy, mul_zero, add_zero]
  simp only [squareQ1LineJacobiRemainder, Matrix.sub_apply, blockDiagPart_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, hstiff, htrans, mul_zero, add_zero, ite_self, sub_self]

/-- The six coefficients add to the weak multiplication coefficient $2epsilon$. -/
theorem squareQ1LineJacobiMolecule_sum (h ε : ℝ) (w : V) :
    (∑ x : Fin 3, ∑ y : Fin 3, squareQ1LineJacobiMolecule h ε w y x) = 2 * ε := by
  simp only [Fin.sum_univ_three, squareQ1LineJacobiMolecule]
  norm_num
  ring

/-- The lower-right coefficient differs from the printed coefficient in
(7.31) by exactly $h(w_y-w_x)/6$. -/
theorem squareQ1LineJacobiRemainder_lowerRight_correction {n : ℕ} {h : ℝ}
    (hh : h ≠ 0) (ε : ℝ) (w : V) {i j : Fin n × Fin n}
    (hx : (i.1 : ℕ) + 1 = (j.1 : ℕ)) (hy : (j.2 : ℕ) + 1 = (i.2 : ℕ)) :
    squareQ1LineJacobiRemainder n h ε w i j -
      (ε / 3 + h / 12 * (w 0 - w 1)) = h / 6 * (w 1 - w 0) := by
  rw [squareQ1LineJacobiRemainder_offset hh ε w (x := 2) (y := 0)
    (by change (i.1 : ℕ) + 2 = (j.1 : ℕ) + 1; omega)
    (by change (i.2 : ℕ) + 0 = (j.2 : ℕ) + 1; omega)]
  simp [squareQ1LineJacobiMolecule]
  ring

/-- The sample at a displacement in $\{-1,0,1\}^2$, with value zero when
the displaced index lies outside the free grid. -/
def squareQ1GridOffsetSample {n : ℕ} (u : Fin n × Fin n → ℝ)
    (i : Fin n × Fin n) (x y : Fin 3) : ℝ :=
  ∑ j, if (i.1 : ℕ) + (x : ℕ) = (j.1 : ℕ) + 1 ∧
      (i.2 : ℕ) + (y : ℕ) = (j.2 : ℕ) + 1 then u j else 0

set_option maxHeartbeats 1200000 in
-- Relabel the complete free-node row by its two offset coordinates.
/-- Equation (7.31) acts on the free-node coefficients by the six-neighbor
molecule with zero samples outside the free grid. -/
theorem squareQ1LineJacobiRemainder_mulVec {n : ℕ} {h : ℝ}
    (hh : h ≠ 0) (ε : ℝ) (w : V) (u : Fin n × Fin n → ℝ)
    (i : Fin n × Fin n) :
    (squareQ1LineJacobiRemainder n h ε w *ᵥ u) i =
      ∑ x : Fin 3, ∑ y : Fin 3,
        squareQ1LineJacobiMolecule h ε w y x * squareQ1GridOffsetSample u i x y := by
  classical
  simp only [squareQ1GridOffsetSample, Matrix.mulVec, dotProduct, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
    (t := (Finset.univ : Finset (Fin n × Fin n)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  let P (x : Fin 3) := (i.1 : ℕ) + (x : ℕ) = (j.1 : ℕ) + 1
  let Q (y : Fin 3) := (i.2 : ℕ) + (y : ℕ) = (j.2 : ℕ) + 1
  let a (x y : Fin 3) := squareQ1LineJacobiMolecule h ε w y x *
    (if P x ∧ Q y then u j else 0)
  change squareQ1LineJacobiRemainder n h ε w i j * u j = ∑ x, ∑ y, a x y
  by_cases he : ∃ x y, P x ∧ Q y
  · obtain ⟨x, y, hx, hy⟩ := he
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · rw [squareQ1LineJacobiRemainder_offset hh ε w hx hy]
        simp [a, hx, hy]
      · intro b _ hb
        have hnot : ¬ Q b := by
          intro hB
          apply hb
          apply Fin.ext
          dsimp only [Q] at hB hy
          omega
        simp [a, hnot]
      · simp
    · intro b _ hb
      have hnot : ¬ P b := by
        intro hB
        apply hb
        apply Fin.ext
        dsimp only [P] at hB hx
        omega
      simp [a, hnot]
    · simp
  · have hfar : ¬ (((i.1 : ℕ) ≤ (j.1 : ℕ) + 1 ∧ (j.1 : ℕ) ≤ (i.1 : ℕ) + 1) ∧
        ((i.2 : ℕ) ≤ (j.2 : ℕ) + 1 ∧ (j.2 : ℕ) ≤ (i.2 : ℕ) + 1)) := by
      intro ⟨hx, hy⟩
      refine he ⟨⟨(j.1 : ℕ) + 1 - (i.1 : ℕ), by omega⟩,
        ⟨(j.2 : ℕ) + 1 - (i.2 : ℕ), by omega⟩, ?_, ?_⟩
      · dsimp only [P]
        omega
      · dsimp only [Q]
        omega
    rw [squareQ1LineJacobiRemainder_zero_of_far h ε w hfar, zero_mul]
    exact (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
      simp [a, show ¬ (P x ∧ Q y) from fun hxy => he ⟨x, y, hxy⟩]).symm

/-- The pointwise consistency estimate (7.32) follows from the local
variation bound on the six samples. -/
theorem squareQ1LineJacobiMolecule_consistency (h ε : ℝ) (w : V)
    (v : Fin 3 → Fin 3 → ℝ) (B : ℝ) (hB : ∀ x y, |v x y - v 1 1| ≤ B) :
    |(∑ x : Fin 3, ∑ y : Fin 3, squareQ1LineJacobiMolecule h ε w y x * v x y) -
      2 * ε * v 1 1| ≤
      (∑ x : Fin 3, ∑ y : Fin 3, |squareQ1LineJacobiMolecule h ε w y x|) * B := by
  rw [← squareQ1LineJacobiMolecule_sum h ε w, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ x : Fin 3, |∑ y : Fin 3,
        squareQ1LineJacobiMolecule h ε w y x * (v x y - v 1 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Fin 3, ∑ y : Fin 3,
        |squareQ1LineJacobiMolecule h ε w y x| * B := by
      refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun y _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hB x y) (abs_nonneg _)
    _ = _ := rfl

end
end ElmanSilvesterWathen.Chapter07
