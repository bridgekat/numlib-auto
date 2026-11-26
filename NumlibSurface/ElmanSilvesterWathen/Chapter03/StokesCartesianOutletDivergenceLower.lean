/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCartesianOutletMatrices
import NumlibSurface.ElmanSilvesterWathen.Chapter03.OutletAnchoredPressureChains

/-! # The physical rectangular outlet divergence controls all pressure coefficients -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Finset Matrix TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

private def outletPressureAt {n ny : ℕ} (p : CartesianOutletCellIndex n ny → ℝ) (i j : ℕ) : ℝ :=
  if h : i < n + 1 ∧ j < ny + 1 then p (⟨i, h.1⟩, ⟨j, h.2⟩) else 0

private theorem outletPressureAt_coord {n ny : ℕ} (p : CartesianOutletCellIndex n ny → ℝ)
    (i : Fin (n + 1)) (j : Fin (ny + 1)) :
    outletPressureAt p i.val j.val = p (i, j) :=
  dite_eq_left ⟨i.isLt, j.isLt⟩

private theorem outletPressureAt_right {n ny : ℕ} (p : CartesianOutletCellIndex n ny → ℝ)
    (j : ℕ) : outletPressureAt p (n + 1) j = 0 := by
  unfold outletPressureAt
  rw [dite_eq_right (by omega)]

private def outletDiagonalSq {n ny : ℕ} (p : CartesianOutletCellIndex n ny → ℝ) (i j : ℕ) : ℝ :=
  (outletPressureAt p i j - outletPressureAt p (i + 1) (j + 1)) ^ 2 +
    (outletPressureAt p i (j + 1) - outletPressureAt p (i + 1) j) ^ 2

private theorem sum_fin_rect_eq (nx ny : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ j : Fin ny, ∑ i : Fin nx, f i.val j.val) =
      ∑ j ∈ range ny, ∑ i ∈ range nx, f i j := by
  calc
    _ = ∑ j : Fin ny, ∑ i ∈ range nx, f i j.val :=
      sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range (fun i => f i j.val) nx
    _ = _ := Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range nx, f i j) ny

private theorem outletPressure_coeffSq_le {n ny : ℕ} (hny : 0 < ny)
    (p : CartesianOutletCellIndex n ny → ℝ) :
    p ⬝ᵥ p ≤ ((n : ℝ) + 1) ^ 2 * ∑ j : Fin ny, ∑ i : Fin (n + 1),
      outletDiagonalSq p i.val j.val := by
  have h := outletAnchoredPressureGrid_sq_le (outletPressureAt p) (J := 0) (L := 0)
    (H := ny + 1) (N := n + 1) (by omega) (outletPressureAt_right p)
  simp only [Nat.Ico_zero_eq_range, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
  have hP : p ⬝ᵥ p = ∑ j ∈ range (ny + 1), ∑ i ∈ range (n + 1), outletPressureAt p i j ^ 2 := by
    rw [← sum_fin_rect_eq]
    simp only [outletPressureAt_coord, dotProduct, Fintype.sum_prod_type, ← pow_two]
    exact sum_comm
  rw [hP, sum_fin_rect_eq]
  exact h

private theorem diagonalPair_le {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy)
    (a b c d : ℝ) :
    min hx hy ^ 2 / 2 * ((a - d) ^ 2 + (c - b) ^ 2) ≤
      (hy / 2 * (a + c - b - d)) ^ 2 + (hx / 2 * (a + b - c - d)) ^ 2 := by
  let α := min hx hy
  have hα : 0 ≤ α := le_min hxpos.le hypos.le
  have hαx : α ^ 2 ≤ hx ^ 2 := pow_le_pow_left₀ hα (min_le_left _ _) 2
  have hαy : α ^ 2 ≤ hy ^ 2 := pow_le_pow_left₀ hα (min_le_right _ _) 2
  calc
    _ = α ^ 2 * ((a + c - b - d) ^ 2 / 4) + α ^ 2 * ((a + b - c - d) ^ 2 / 4) := by
      change α ^ 2 / 2 * ((a - d) ^ 2 + (c - b) ^ 2) = _
      ring
    _ ≤ hy ^ 2 * ((a + c - b - d) ^ 2 / 4) + hx ^ 2 * ((a + b - c - d) ^ 2 / 4) :=
      add_le_add (mul_le_mul_of_nonneg_right hαy (by positivity))
        (mul_le_mul_of_nonneg_right hαx (by positivity))
    _ = _ := by ring

section Fitted

variable {D : Opens V} {n ny : ℕ}
  (M : PoissonRectangleQ1Mesh D (CartesianOutletCellIndex n ny))
  (R : PoissonRectangleSideRefinement M)
  (P : Fin (n + 2) → Fin (ny + 2) → V)
  (hP : Function.Injective (fun z : Fin (n + 2) × Fin (ny + 2) => P z.1 z.2))
  {hx hy : ℝ} (hw : ∀ i, (M.cells i).width = hx) (hh : ∀ i, (M.cells i).height = hy)
  (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
    ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)

local notation "B" => stokesQ1P0CartesianOutletDivergence M P

include R hP hw hh hcorner

private theorem outletDiagonalSq_le_row (hxpos : 0 < hx) (hypos : 0 < hy)
    (p : CartesianOutletCellIndex n ny → ℝ) (i : Fin (n + 1)) (j : Fin ny) :
    min hx hy ^ 2 / 2 * outletDiagonalSq p i.val j.val ≤
      ((Bᵀ *ᵥ p) (0, (i, j))) ^ 2 + ((Bᵀ *ᵥ p) (1, (i, j))) ^ 2 := by
  obtain ⟨k, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
  · have h0 := stokesQ1P0CartesianOutletDivergence_interiorRows M R P hP hw hh hcorner p 0 k j
    have h1 := stokesQ1P0CartesianOutletDivergence_interiorRows M R P hP hw hh hcorner p 1 k j
    have hP₀ : outletPressureAt p k.val j.val = p (k.castSucc, j.castSucc) :=
      outletPressureAt_coord p k.castSucc j.castSucc
    have hP₁ : outletPressureAt p (k.val + 1) j.val = p (k.succ, j.castSucc) :=
      outletPressureAt_coord p k.succ j.castSucc
    have hP₂ : outletPressureAt p k.val (j.val + 1) = p (k.castSucc, j.succ) :=
      outletPressureAt_coord p k.castSucc j.succ
    have hP₃ : outletPressureAt p (k.val + 1) (j.val + 1) = p (k.succ, j.succ) :=
      outletPressureAt_coord p k.succ j.succ
    rw [h0, h1]
    simp only [outletDiagonalSq, Fin.val_castSucc, hP₀, hP₁, hP₂, hP₃,
      q1p0CartesianPressureTranspose, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact diagonalPair_le hxpos hypos _ _ _ _
  · have h0 := stokesQ1P0CartesianOutletDivergence_rightRows M R P hP hw hh hcorner p 0 j
    have h1 := stokesQ1P0CartesianOutletDivergence_rightRows M R P hP hw hh hcorner p 1 j
    have hP₀ : outletPressureAt p n j.val = p (Fin.last n, j.castSucc) :=
      outletPressureAt_coord p (Fin.last n) j.castSucc
    have hP₂ : outletPressureAt p n (j.val + 1) = p (Fin.last n, j.succ) :=
      outletPressureAt_coord p (Fin.last n) j.succ
    rw [h0, h1]
    simp only [outletDiagonalSq, Fin.val_last, hP₀, hP₂,
      outletPressureAt_right, ite_true, one_ne_zero, ite_false, sub_zero]
    simpa only [sub_zero, add_zero] using diagonalPair_le hxpos hypos
      (p (Fin.last n, j.castSucc)) 0 (p (Fin.last n, j.succ)) 0

set_option maxHeartbeats 1400000 in
-- Sum the two physical rows at every interior or right-outlet node.
/-- The actual right-outlet divergence transpose controls all pressure
coefficients with the squared inverse count of columns. -/
theorem stokesQ1P0CartesianOutletDivergence_transpose_sq_lower
    (hny : 0 < ny) (hxpos : 0 < hx) (hypos : 0 < hy) (p : CartesianOutletCellIndex n ny → ℝ) :
    (min hx hy ^ 2 / (2 * ((n : ℝ) + 1) ^ 2)) * (p ⬝ᵥ p) ≤
      (Bᵀ *ᵥ p) ⬝ᵥ (Bᵀ *ᵥ p) := by
  let g := Bᵀ *ᵥ p
  let α := min hx hy
  let w := (n : ℝ) + 1
  let E := ∑ j : Fin ny, ∑ i : Fin (n + 1), outletDiagonalSq p i.val j.val
  have hw' : 0 < w := by dsimp only [w]; positivity
  have hP' : p ⬝ᵥ p ≤ w ^ 2 * E := outletPressure_coeffSq_le hny p
  have hg : α ^ 2 / 2 * E ≤ g ⬝ᵥ g := by
    unfold E
    rw [mul_sum]
    calc
      _ ≤ ∑ j : Fin ny, ∑ i : Fin (n + 1), (g (0, (i, j)) ^ 2 + g (1, (i, j)) ^ 2) := by
        refine sum_le_sum fun j _ => ?_
        rw [mul_sum]
        exact sum_le_sum fun i _ => outletDiagonalSq_le_row M R P hP hw hh hcorner hxpos hypos p i j
      _ = _ := by
        simp only [sum_add_distrib, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, ← pow_two]
        congr 1 <;> exact sum_comm
  change (α ^ 2 / (2 * w ^ 2)) * (p ⬝ᵥ p) ≤ g ⬝ᵥ g
  calc
    _ ≤ (α ^ 2 / (2 * w ^ 2)) * (w ^ 2 * E) :=
      mul_le_mul_of_nonneg_left hP' (by positivity)
    _ = α ^ 2 / 2 * E := by field_simp [hw'.ne']
    _ ≤ _ := hg

end Fitted

end

end ElmanSilvesterWathen.Chapter03
