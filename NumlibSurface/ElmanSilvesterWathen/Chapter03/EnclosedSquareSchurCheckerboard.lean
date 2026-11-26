/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedSquareSchurVariance

/-! # Physical checkerboard differences on an enclosed square grid -/

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

open Finset

/-- An oriented pressure jump across a diagonal of one four-cell block. -/
def squareGridDiagonalDifference (p : ℕ × ℕ → ℝ) (rising : Bool) (z : ℕ × ℕ) : ℝ :=
  if rising then p z - p (z.1 + 1, z.2 + 1)
  else p (z.1, z.2 + 1) - p (z.1 + 1, z.2)

/-- The sum of both squared pressure differences across every fine grid vertex. -/
def squareGridDiagonalEnergy (n : ℕ) (p : ℕ × ℕ → ℝ) : ℝ :=
  ∑ z ∈ range (n - 1) ×ˢ range (n - 1),
    ((squareGridDiagonalDifference p true z) ^ 2 + (squareGridDiagonalDifference p false z) ^ 2)

private theorem diagonalEnergy_nonneg (n : ℕ) (p : ℕ × ℕ → ℝ) :
    0 ≤ squareGridDiagonalEnergy n p :=
  sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem shiftedDiagonal_le (p : ℕ × ℕ → ℝ) (rising : Bool) {n k l : ℕ}
    (a b : ℕ) (ha : ∀ i < k, 2 * i + a < n - 1) (hb : ∀ j < l, 2 * j + b < n - 1) :
    (∑ z ∈ range k ×ˢ range l,
        (squareGridDiagonalDifference p rising (2 * z.1 + a, 2 * z.2 + b)) ^ 2) ≤
      squareGridDiagonalEnergy n p := by
  unfold squareGridDiagonalEnergy
  let f (z : ℕ × ℕ) := (2 * z.1 + a, 2 * z.2 + b)
  refine sum_le_sum_of_injOn (g := fun z : ℕ × ℕ =>
    (squareGridDiagonalDifference p true z) ^ 2 + (squareGridDiagonalDifference p false z) ^ 2)
    f ?_ ?_ ?_ ?_
  · intro x _ y _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change 2 * x.1 + a = 2 * y.1 + a at h₁
    change 2 * x.2 + b = 2 * y.2 + b at h₂
    exact Prod.ext (by omega) (by omega)
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨hi, hj⟩ := mem_product.mp hx
    exact mem_product.mpr ⟨mem_range.mpr (ha _ (mem_range.mp hi)),
      mem_range.mpr (hb _ (mem_range.mp hj))⟩
  · intro z _
    cases rising
    · exact le_add_of_nonneg_left (sq_nonneg _)
    · exact le_add_of_nonneg_right (sq_nonneg _)
  · intro _ _ _
    positivity

private theorem horizontalCheckerboard_le (p : ℕ × ℕ → ℝ) (m : ℕ) (a : Fin 2) :
    (∑ j ∈ range m, ∑ i ∈ range (m - 1),
      (p (2 * i + a.val, 2 * j) - p (2 * (i + 1) + a.val, 2 * j)) ^ 2) ≤
      4 * squareGridDiagonalEnergy (2 * m) p := by
  let E := squareGridDiagonalEnergy (2 * m) p
  let x (z : ℕ × ℕ) := squareGridDiagonalDifference p true (2 * z.1 + a.val, 2 * z.2)
  let y (z : ℕ × ℕ) := squareGridDiagonalDifference p false (2 * z.1 + (a.val + 1), 2 * z.2)
  have h₁ : (∑ z ∈ range (m - 1) ×ˢ range m, (x z) ^ 2) ≤ E :=
    shiftedDiagonal_le p true a.val 0 (fun i hi => by have := a.isLt; omega)
      (fun j hj => by omega)
  have h₂ : (∑ z ∈ range (m - 1) ×ˢ range m, (y z) ^ 2) ≤ E :=
    shiftedDiagonal_le p false (a.val + 1) 0 (fun i hi => by have := a.isLt; omega)
      (fun j hj => by omega)
  rw [sum_comm, ← sum_product (f := fun z : ℕ × ℕ =>
    (p (2 * z.1 + a.val, 2 * z.2) - p (2 * (z.1 + 1) + a.val, 2 * z.2)) ^ 2)]
  calc
    _ ≤ ∑ z ∈ range (m - 1) ×ˢ range m, (2 * (x z) ^ 2 + 2 * (y z) ^ 2) := by
      refine sum_le_sum fun z _ => ?_
      have he : p (2 * z.1 + a.val, 2 * z.2) -
          p (2 * (z.1 + 1) + a.val, 2 * z.2) = x z + y z := by
        dsimp [x, y, squareGridDiagonalDifference]
        rw [show 2 * (z.1 + 1) + a.val = 2 * z.1 + (a.val + 1) + 1 by omega,
          show 2 * z.1 + a.val + 1 = 2 * z.1 + (a.val + 1) by omega]
        ring
      rw [he]
      nlinarith only [sq_nonneg (x z - y z)]
    _ = 2 * (∑ z ∈ range (m - 1) ×ˢ range m, (x z) ^ 2) +
        2 * (∑ z ∈ range (m - 1) ×ˢ range m, (y z) ^ 2) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := by change _ ≤ 4 * E; linarith only [h₁, h₂]

private theorem verticalCheckerboard_le (p : ℕ × ℕ → ℝ) (m : ℕ) (a : Fin 2) :
    (∑ i ∈ range m, ∑ j ∈ range (m - 1),
      (p (2 * i + a.val, 2 * j) - p (2 * i + a.val, 2 * (j + 1))) ^ 2) ≤
      4 * squareGridDiagonalEnergy (2 * m) p := by
  let E := squareGridDiagonalEnergy (2 * m) p
  let x (z : ℕ × ℕ) := squareGridDiagonalDifference p (a = 0) (2 * z.1, 2 * z.2)
  let y (z : ℕ × ℕ) := squareGridDiagonalDifference p (a = 1) (2 * z.1, 2 * z.2 + 1)
  have h₁ : (∑ z ∈ range m ×ˢ range (m - 1), (x z) ^ 2) ≤ E :=
    shiftedDiagonal_le p (a = 0) 0 0 (fun i hi => by omega) (fun j hj => by omega)
  have h₂ : (∑ z ∈ range m ×ˢ range (m - 1), (y z) ^ 2) ≤ E :=
    shiftedDiagonal_le p (a = 1) 0 1 (fun i hi => by omega) (fun j hj => by omega)
  rw [← sum_product (f := fun z : ℕ × ℕ =>
    (p (2 * z.1 + a.val, 2 * z.2) - p (2 * z.1 + a.val, 2 * (z.2 + 1))) ^ 2)]
  calc
    _ ≤ ∑ z ∈ range m ×ˢ range (m - 1), (2 * (x z) ^ 2 + 2 * (y z) ^ 2) := by
      refine sum_le_sum fun z _ => ?_
      have he : p (2 * z.1 + a.val, 2 * z.2) -
          p (2 * z.1 + a.val, 2 * (z.2 + 1)) =
          (if a = 0 then x z - y z else y z - x z) := by
        fin_cases a <;>
          simp only [x, y, squareGridDiagonalDifference, add_zero, Fin.zero_eta, Fin.isValue,
            Fin.mk_one, one_ne_zero, zero_ne_one, ite_false, ite_true,
            decide_true, decide_false, Bool.false_eq_true] <;>
          rw [show 2 * (z.2 + 1) = 2 * z.2 + 1 + 1 by omega] <;> ring
      rw [he]
      split_ifs <;> nlinarith only [sq_nonneg (x z + y z)]
    _ = 2 * (∑ z ∈ range m ×ˢ range (m - 1), (x z) ^ 2) +
        2 * (∑ z ∈ range m ×ˢ range (m - 1), (y z) ^ 2) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := by change _ ≤ 4 * E; linarith only [h₁, h₂]

/-- The variance on each even-row checkerboard representative grid is
controlled by the physical diagonal energy of the fine square grid. -/
theorem squareGrid_checkerboardRepresentative_variance_le {m : ℕ} (hm : 0 < m)
    (p : ℕ × ℕ → ℝ) (a : Fin 2) :
    let cells := range m ×ˢ range m
    let u (z : ℕ × ℕ) := p (2 * z.1 + a.val, 2 * z.2)
    let c := (∑ z ∈ cells, u z) / (m : ℝ) ^ 2
    (∑ z ∈ cells, (u z - c) ^ 2) ≤
      16 * (m : ℝ) ^ 2 * squareGridDiagonalEnergy (2 * m) p := by
  intro cells u c
  have h := squareGrid_variance_le_neighborDifferences hm u
  have hh := horizontalCheckerboard_le p m a
  have hv := verticalCheckerboard_le p m a
  let E := squareGridDiagonalEnergy (2 * m) p
  refine h.trans ?_
  calc
    _ ≤ 2 * (m : ℝ) ^ 2 * (4 * E + 4 * E) :=
      mul_le_mul_of_nonneg_left (add_le_add hh hv) (by positivity)
    _ = _ := by ring

private theorem sum_range_double (m : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (2 * m), f i) = ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

private theorem sum_grid_double (m : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ z ∈ range (2 * m) ×ˢ range (2 * m), f z) =
      ∑ z ∈ range m ×ˢ range m,
        (f (2 * z.1, 2 * z.2) + f (2 * z.1 + 1, 2 * z.2) +
         f (2 * z.1, 2 * z.2 + 1) + f (2 * z.1 + 1, 2 * z.2 + 1)) := by
  simp only [sum_product, sum_range_double, sum_add_distrib]
  ring

/-- On an even square grid, the squared distance to a combination of the
constant and checkerboard modes is controlled by the diagonal jump energy. -/
theorem squareGrid_distance_to_checkerboard_le {m : ℕ} (hm : 0 < m) (p : ℕ × ℕ → ℝ) :
    ∃ c₀ c₁ : ℝ,
      (∑ z ∈ range (2 * m) ×ˢ range (2 * m),
        (p z - if (z.1 + z.2) % 2 = 0 then c₀ else c₁) ^ 2) ≤
        100 * (m : ℝ) ^ 2 * squareGridDiagonalEnergy (2 * m) p := by
  let cells := range m ×ˢ range m
  let u₀ (z : ℕ × ℕ) := p (2 * z.1, 2 * z.2)
  let u₁ (z : ℕ × ℕ) := p (2 * z.1 + 1, 2 * z.2)
  let c₀ := (∑ z ∈ cells, u₀ z) / (m : ℝ) ^ 2
  let c₁ := (∑ z ∈ cells, u₁ z) / (m : ℝ) ^ 2
  let E := squareGridDiagonalEnergy (2 * m) p
  let plus (z : ℕ × ℕ) := squareGridDiagonalDifference p true (2 * z.1, 2 * z.2)
  let minus (z : ℕ × ℕ) := squareGridDiagonalDifference p false (2 * z.1, 2 * z.2)
  have h₀ : (∑ z ∈ cells, (u₀ z - c₀) ^ 2) ≤ 16 * (m : ℝ) ^ 2 * E :=
    squareGrid_checkerboardRepresentative_variance_le hm p 0
  have h₁ : (∑ z ∈ cells, (u₁ z - c₁) ^ 2) ≤ 16 * (m : ℝ) ^ 2 * E :=
    squareGrid_checkerboardRepresentative_variance_le hm p 1
  have hplus : (∑ z ∈ cells, (plus z) ^ 2) ≤ E :=
    shiftedDiagonal_le p true 0 0 (fun i hi => by omega) (fun j hj => by omega)
  have hminus : (∑ z ∈ cells, (minus z) ^ 2) ≤ E :=
    shiftedDiagonal_le p false 0 0 (fun i hi => by omega) (fun j hj => by omega)
  refine ⟨c₀, c₁, ?_⟩
  let f (z : ℕ × ℕ) := (p z - if (z.1 + z.2) % 2 = 0 then c₀ else c₁) ^ 2
  change (∑ z ∈ range (2 * m) ×ˢ range (2 * m), f z) ≤ 100 * (m : ℝ) ^ 2 * E
  rw [sum_grid_double]
  calc
    _ ≤ ∑ z ∈ cells, (3 * (u₀ z - c₀) ^ 2 + 3 * (u₁ z - c₁) ^ 2 +
        2 * (plus z) ^ 2 + 2 * (minus z) ^ 2) := by
      refine sum_le_sum fun z _ => ?_
      have hm₀ : (2 * z.1 + 2 * z.2) % 2 = 0 := by omega
      have hm₁ : (2 * z.1 + 1 + 2 * z.2) % 2 ≠ 0 := by omega
      have hm₂ : (2 * z.1 + (2 * z.2 + 1)) % 2 ≠ 0 := by omega
      have hm₃ : (2 * z.1 + 1 + (2 * z.2 + 1)) % 2 = 0 := by omega
      simp only [f, hm₀, hm₁, hm₂, hm₃, ite_true, ite_false]
      have hP : p (2 * z.1 + 1, 2 * z.2 + 1) - c₀ = (u₀ z - c₀) - plus z := by
        dsimp [u₀, plus, squareGridDiagonalDifference]
        ring
      have hM : p (2 * z.1, 2 * z.2 + 1) - c₁ = (u₁ z - c₁) + minus z := by
        dsimp [u₁, minus, squareGridDiagonalDifference]
        ring
      rw [hP, hM]
      change (u₀ z - c₀) ^ 2 + (u₁ z - c₁) ^ 2 + ((u₁ z - c₁) + minus z) ^ 2 +
        ((u₀ z - c₀) - plus z) ^ 2 ≤ _
      nlinarith only [sq_nonneg (u₁ z - c₁ - minus z), sq_nonneg (u₀ z - c₀ + plus z)]
    _ = 3 * (∑ z ∈ cells, (u₀ z - c₀) ^ 2) + 3 * (∑ z ∈ cells, (u₁ z - c₁) ^ 2) +
        2 * (∑ z ∈ cells, (plus z) ^ 2) + 2 * (∑ z ∈ cells, (minus z) ^ 2) := by
      simp only [sum_add_distrib, ← mul_sum]
    _ ≤ 96 * (m : ℝ) ^ 2 * E + 4 * E := by linarith only [h₀, h₁, hplus, hminus]
    _ ≤ _ := by
      have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hs : 1 ≤ (m : ℝ) ^ 2 := by nlinarith only [hm', sq_nonneg ((m : ℝ) - 1)]
      nlinarith only [mul_le_mul_of_nonneg_right hs (diagonalEnergy_nonneg (2 * m) p)]


end

end ElmanSilvesterWathen.Chapter03
