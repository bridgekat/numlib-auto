/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.KuhnTetrahedralCells

/-! # Integral refinement of physical Kuhn tetrahedra -/

namespace ElmanSilvesterWathen.Chapter02.KuhnTetrahedra

open Function Set

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

private def coarseCube {m N : ℕ} (hm : 0 < m) (b : CellIndex (m * N)) (k : Fin 3) : Fin N :=
  ⟨(b.1 k : ℕ) / m, (Nat.div_lt_iff_lt_mul hm).2 (by
    simpa only [Nat.mul_comm] using (b.1 k).isLt)⟩

private def fineRemainder {m N : ℕ} (b : CellIndex (m * N)) (k : Fin 3) : ℕ :=
  (b.1 k : ℕ) % m

private def refinementKey {m N : ℕ} (b : CellIndex (m * N)) (k : Fin 3) : ℕ :=
  3 * fineRemainder b k + (b.2.symm k : ℕ)

private theorem coarseFrac_eq {m N : ℕ} (hm : 0 < m) (b : CellIndex (m * N))
    (x : V) (k : Fin 3) :
    (m : ℝ) * relativeCoord (coarseCube hm b) x k =
      (fineRemainder b k : ℝ) + relativeCoord b.1 x k := by
  have h : (fineRemainder b k : ℝ) + (m : ℝ) * ((coarseCube hm b k : ℕ) : ℝ) =
      (b.1 k : ℕ) := by
    exact_mod_cast Nat.mod_add_div (b.1 k : ℕ) m
  rw [relativeCoord, relativeCoord, Nat.cast_mul]
  nlinarith only [h]

private theorem coarse_relativeCoord_le_of_key_le {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (b : CellIndex (m * N)) {x : V} (hx : x ∈ closure (cell (Nat.mul_pos hm hN) b : Set V))
    {k l : Fin 3} (hkl : refinementKey b k ≤ refinementKey b l) :
    relativeCoord (coarseCube hm b) x k ≤ relativeCoord (coarseCube hm b) x l := by
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm
  apply (mul_le_mul_iff_of_pos_left hpos).1
  rw [coarseFrac_eq, coarseFrac_eq]
  have hk := relativeCoord_mem_Icc (Nat.mul_pos hm hN) b hx k
  have hl := relativeCoord_mem_Icc (Nat.mul_pos hm hN) b hx l
  have hrk := (b.2.symm k).isLt
  have hrl := (b.2.symm l).isLt
  dsimp only [refinementKey] at hkl
  have hr : fineRemainder b k ≤ fineRemainder b l := by omega
  rcases lt_or_eq_of_le hr with hlt | he
  · have hr' : (fineRemainder b k : ℝ) + 1 ≤ (fineRemainder b l : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hk.2, hl.1]
  · have hindex : b.2.symm k ≤ b.2.symm l := by
      change (b.2.symm k : ℕ) ≤ (b.2.symm l : ℕ)
      omega
    have hsorted := relativeCoord_monotone (Nat.mul_pos hm hN) b hx hindex
    simpa only [comp_apply, Equiv.apply_symm_apply, he] using
      add_le_add_right hsorted (fineRemainder b l : ℝ)

/-- The coarse tetrahedron is chosen by integer quotient and by sorting
the fine cube offsets, with the fine coordinate order breaking ties. -/
def coarseIndex {m N : ℕ} (hm : 0 < m) (b : CellIndex (m * N)) : CellIndex N :=
  (coarseCube hm b, Tuple.sort (refinementKey b))

/-- Every closed physical fine tetrahedron lies in the explicit closed
coarse tetrahedron for an arbitrary positive integral refinement stride. -/
theorem closure_cell_subset_coarse {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (b : CellIndex (m * N)) :
    closure (cell (Nat.mul_pos hm hN) b : Set V) ⊆
      closure (cell hN (coarseIndex hm b) : Set V) := by
  intro x hx
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm
  let a := coarseCube hm b
  let q := Tuple.sort (refinementKey b)
  have hcoord (k : Fin 3) : relativeCoord a x k ∈ Icc 0 1 := by
    have hf := relativeCoord_mem_Icc (Nat.mul_pos hm hN) b hx k
    have hb : fineRemainder b k < m := Nat.mod_lt _ hm
    have hb' : (fineRemainder b k : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hb
    constructor
    · apply (mul_nonneg_iff_of_pos_left hpos).1
      rw [coarseFrac_eq]
      exact add_nonneg (Nat.cast_nonneg _) hf.1
    · apply (mul_le_mul_iff_of_pos_left hpos).1
      rw [mul_one, coarseFrac_eq]
      exact (add_le_add_right hf.2 _).trans (by simpa only [add_comm] using hb')
  have hs : Monotone (refinementKey b ∘ q) := Tuple.monotone_sort _
  have hmono : Monotone (relativeCoord a x ∘ q) := by
    intro k l hkl
    exact coarse_relativeCoord_le_of_key_le hm hN b hx (hs hkl)
  exact (mem_closure_cell hN (coarseIndex hm b) x).2
    ⟨(hcoord (q 0)).1, hmono (show (0 : Fin 3) ≤ 1 by decide),
      hmono (show (1 : Fin 3) ≤ 2 by decide), (hcoord (q 2)).2⟩

/-- The closed-cell inclusion used by the physical tetrahedral nodal
transfer is available on every pair of integral-stride Kuhn grids. -/
theorem exists_coarse_cell_containing {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (b : CellIndex (m * N)) :
    ∃ a : CellIndex N, closure (cell (Nat.mul_pos hm hN) b : Set V) ⊆
      closure (cell hN a : Set V) :=
  ⟨coarseIndex hm b, closure_cell_subset_coarse hm hN b⟩

end
end ElmanSilvesterWathen.Chapter02.KuhnTetrahedra
