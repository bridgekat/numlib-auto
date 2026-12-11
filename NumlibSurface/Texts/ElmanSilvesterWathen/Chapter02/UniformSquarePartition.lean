/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.SquarePhysicalStencil

/-!
# Elman, Silvester and Wathen, Chapter 2: The volume partition of a uniform square grid

This module accompanies Chapter 2 of [elman2014finite]. The physical open square cell has the two
consecutive grid intervals as its Cartesian coordinate ranges.
-/

open Filter Function MeasureTheory Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter02

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2

/-- The physical open square cell has the two consecutive grid intervals
as its Cartesian coordinate ranges. -/
theorem mem_poissonUniformSquareCell {n : ℕ} {h : ℝ} (hh : 0 < h)
    (i : Fin (n + 1) × Fin (n + 1)) (x : V) :
    x ∈ ((poissonUniformSquareCell hh i).cell : Set V) ↔
      x 0 ∈ Ioo (((i.1 : ℕ) : ℝ) * h) ((((i.1 : ℕ) : ℝ) + 1) * h) ∧
      x 1 ∈ Ioo (((i.2 : ℕ) : ℝ) * h) ((((i.2 : ℕ) : ℝ) + 1) * h) := by
  rw [PoissonRectangle.cell, EuclideanSpace.mem_rect]
  have h₀ (s : ℝ) : (s + 1 / 2) * h - h / 2 = s * h := by ring
  have h₁ (s : ℝ) : (s + 1 / 2) * h + h / 2 = (s + 1) * h := by ring
  have f₀ : (poissonUniformSquareCell hh i).center 0 =
      (((i.1 : ℕ) : ℝ) + 1 / 2) * h := rfl
  have f₁ : (poissonUniformSquareCell hh i).center 1 =
      (((i.2 : ℕ) : ℝ) + 1 / 2) * h := rfl
  simp only [f₀, f₁, show (poissonUniformSquareCell hh i).width = h from rfl,
    show (poissonUniformSquareCell hh i).height = h from rfl, h₀, h₁, mem_Ioo, and_assoc]

private theorem mem_poissonUniformSquareDomain_iff (n : ℕ) (h : ℝ) (x : V) :
    x ∈ (poissonUniformSquareDomain n h : Set V) ↔
      x 0 ∈ Ioo 0 (((n : ℝ) + 1) * h) ∧ x 1 ∈ Ioo 0 (((n : ℝ) + 1) * h) := by
  rw [poissonUniformSquareDomain, EuclideanSpace.mem_rect]
  simp only [mem_Ioo, and_assoc]

private theorem squareAxisCell_mem {n : ℕ} {h x : ℝ} (hh : 0 < h)
    (hx : x ∈ Ioo 0 (((n : ℝ) + 1) * h)) :
    ∃ i : Fin (n + 1), x ∈ Ico (((i : ℕ) : ℝ) * h) ((((i : ℕ) : ℝ) + 1) * h) := by
  let z := x / h
  have hz : 0 ≤ z := div_nonneg hx.1.le hh.le
  have hzn : z < ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, div_lt_iff₀ hh]
    exact hx.2
  let i : Fin (n + 1) := ⟨⌊z⌋₊, (Nat.floor_lt hz).mpr hzn⟩
  exact ⟨i, (le_div_iff₀ hh).mp (Nat.floor_le hz), (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one z)⟩

private theorem squareAxisCell_disjoint {n : ℕ} {h : ℝ} (hh : 0 < h)
    {i j : Fin (n + 1)} (hne : i ≠ j) :
    Disjoint (Ioo (((i : ℕ) : ℝ) * h) ((((i : ℕ) : ℝ) + 1) * h))
      (Ioo (((j : ℕ) : ℝ) * h) ((((j : ℕ) : ℝ) + 1) * h)) := by
  rw [Set.disjoint_left]
  intro x hi hj
  obtain h | h := lt_or_gt_of_ne hne
  · have he : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by
      exact_mod_cast (show (i : ℕ) + 1 ≤ (j : ℕ) from h)
    exact hj.1.not_ge (hi.2.le.trans (mul_le_mul_of_nonneg_right he hh.le))
  · have he : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by
      exact_mod_cast (show (j : ℕ) + 1 ≤ (i : ℕ) from h)
    exact hi.1.not_ge (hj.2.le.trans (mul_le_mul_of_nonneg_right he hh.le))

private theorem squareCoordinateLine_null (k : Fin 2) (c : ℝ) :
    volume {x : V | x k = c} = 0 := by
  let S := {x : Fin 2 → ℝ | x k = c}
  have hSm : MeasurableSet S := measurableSet_eq_fun (measurable_pi_apply k) measurable_const
  have hS : volume S = 0 := by
    rw [volume_pi]
    exact Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) k c
  exact ((PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hSm.nullMeasurableSet).trans hS

set_option maxHeartbeats 1100000 in
-- Cover the square by the half-open grid intervals and discard the finite union of grid lines.
/-- The uniform fitted square cells give the actual almost-everywhere volume
partition from the grid spacing and the number of interior vertices. -/
def poissonUniformSquarePartition (n : ℕ) {h : ℝ} (hh : 0 < h) :
    PoissonRectanglePartition (poissonUniformSquareDomain n h) (Fin (n + 1) × Fin (n + 1)) := by
  let D := poissonUniformSquareDomain n h
  let C := poissonUniformSquareCell (n := n) hh
  have hC (i : Fin (n + 1) × Fin (n + 1)) : (C i).cell ≤ D := by
    intro x hx
    obtain ⟨hx₀, hx₁⟩ := (mem_poissonUniformSquareCell hh i x).1 hx
    apply (mem_poissonUniformSquareDomain_iff n h x).2
    have hb (j : Fin (n + 1)) : (((j : ℕ) : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    exact ⟨⟨(mul_nonneg (Nat.cast_nonneg _) hh.le).trans_lt hx₀.1,
      hx₀.2.trans_le (mul_le_mul_of_nonneg_right (hb i.1) hh.le)⟩,
      ⟨(mul_nonneg (Nat.cast_nonneg _) hh.le).trans_lt hx₁.1,
      hx₁.2.trans_le (mul_le_mul_of_nonneg_right (hb i.2) hh.le)⟩⟩
  refine ⟨C, hC, ?_, ?_⟩
  · intro i j hij
    change Disjoint ((C i).cell : Set V) ((C j).cell : Set V)
    rw [Set.disjoint_left]
    intro x hi hj
    have h₀ := (mem_poissonUniformSquareCell hh i x).1 hi
    have h₁ := (mem_poissonUniformSquareCell hh j x).1 hj
    by_cases he : i.1 = j.1
    · exact Set.disjoint_left.mp (squareAxisCell_disjoint hh
        (show i.2 ≠ j.2 from fun h₂ => hij (Prod.ext he h₂))) h₀.2 h₁.2
    · exact Set.disjoint_left.mp (squareAxisCell_disjoint hh he) h₀.1 h₁.1
  · let S := ⋃ k : Fin 2, ⋃ i : Fin (n + 1), {x : V | x k = ((i : ℕ) : ℝ) * h}
    have hS : volume S = 0 :=
      measure_iUnion_null fun k => measure_iUnion_null fun i => squareCoordinateLine_null k _
    apply ae_eq_set.2
    constructor
    · rw [sdiff_eq_empty.mpr (iUnion_subset fun i => hC i), measure_empty]
    · refine measure_mono_null ?_ hS
      rintro x ⟨hx, hxNot⟩
      obtain ⟨h₀, h₁⟩ := (mem_poissonUniformSquareDomain_iff n h x).1 hx
      obtain ⟨i, hi⟩ := squareAxisCell_mem hh h₀
      obtain ⟨j, hj⟩ := squareAxisCell_mem hh h₁
      by_contra hxS
      have h₀ : x 0 ≠ ((i : ℕ) : ℝ) * h := by
        intro he
        apply hxS
        change x ∈ ⋃ k : Fin 2, ⋃ i : Fin (n + 1), {x : V | x k = ((i : ℕ) : ℝ) * h}
        apply mem_iUnion.2
        refine ⟨0, mem_iUnion.2 ⟨i, ?_⟩⟩
        exact he
      have h₁ : x 1 ≠ ((j : ℕ) : ℝ) * h := by
        intro he
        apply hxS
        change x ∈ ⋃ k : Fin 2, ⋃ i : Fin (n + 1), {x : V | x k = ((i : ℕ) : ℝ) * h}
        apply mem_iUnion.2
        refine ⟨1, mem_iUnion.2 ⟨j, ?_⟩⟩
        exact he
      exact hxNot (mem_iUnion.2 ⟨(i, j), (mem_poissonUniformSquareCell hh (i, j) x).2
        ⟨⟨lt_of_le_of_ne hi.1 h₀.symm, hi.2⟩, ⟨lt_of_le_of_ne hj.1 h₁.symm, hj.2⟩⟩⟩)

end
end ElmanSilvesterWathen.Chapter02
