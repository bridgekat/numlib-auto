/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedSquareSchurCheckerboard

/-! # The physical enclosed square Stokes divergence on its pressure quotient -/

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

open Finset Matrix

local notation "P[" n "]" => Fin (n + 1) × Fin (n + 1)
local notation "V[" n "]" => (_ : Fin 2) × (Fin n × Fin n)

/-- The signed assembled divergence transpose is the negative of the
pointwise physical Cartesian pressure stencil. -/
theorem stokesQ1P0SquareDivergence_transpose_apply (n : ℕ) (h : ℝ) (p : P[n] → ℝ)
    (a : Fin 2) (i : Fin n × Fin n) :
    ((stokesQ1P0SquareDivergence n h)ᵀ *ᵥ p) ⟨a, i⟩ =
      -q1p0CartesianPressureTranspose h h p i a := by
  rw [stokesQ1P0SquareDivergence, transpose_transpose, LinearMap.toMatrix'_mulVec]
  rfl

private def squarePressureArray {n : ℕ} (p : P[n] → ℝ) (z : ℕ × ℕ) : ℝ :=
  if h : z.1 < n + 1 ∧ z.2 < n + 1 then p (⟨z.1, h.1⟩, ⟨z.2, h.2⟩) else 0

private theorem squarePressureArray_of_lt {n : ℕ} (p : P[n] → ℝ)
    {i j : ℕ} (hi : i < n + 1) (hj : j < n + 1) :
    squarePressureArray p (i, j) = p (⟨i, hi⟩, ⟨j, hj⟩) :=
  dite_eq_left ⟨hi, hj⟩

private theorem sum_fin_grid_eq (n : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ z : Fin n × Fin n, f (z.1.val, z.2.val)) = ∑ z ∈ range n ×ˢ range n, f z := by
  rw [Fintype.sum_prod_type, sum_product]
  calc
    _ = ∑ i : Fin n, ∑ j ∈ range n, f (i.val, j) :=
      sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j => f (i.val, j)) n
    _ = _ := Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, f (i, j)) n

private theorem diagonalEnergy_eq_transpose {n : ℕ} (h : ℝ) (p : P[n] → ℝ) :
    let g := (stokesQ1P0SquareDivergence n h)ᵀ *ᵥ p
    g ⬝ᵥ g = h ^ 2 / 2 * squareGridDiagonalEnergy (n + 1) (squarePressureArray p) := by
  intro g
  let q := squarePressureArray p
  let f (z : ℕ × ℕ) := squareGridDiagonalDifference q true z ^ 2 +
    squareGridDiagonalDifference q false z ^ 2
  have hloc (i j : Fin n) :
      g ⟨0, (i, j)⟩ ^ 2 + g ⟨1, (i, j)⟩ ^ 2 = h ^ 2 / 2 * f (i.val, j.val) := by
    have hi₀ := i.castSucc.isLt
    have hi₁ := i.succ.isLt
    have hj₀ := j.castSucc.isLt
    have hj₁ := j.succ.isLt
    change i.val < n + 1 at hi₀
    change j.val < n + 1 at hj₀
    change i.val + 1 < n + 1 at hi₁
    change j.val + 1 < n + 1 at hj₁
    have hci₀ : (⟨i.val, hi₀⟩ : Fin (n + 1)) = i.castSucc := rfl
    have hcj₀ : (⟨j.val, hj₀⟩ : Fin (n + 1)) = j.castSucc := rfl
    have hci₁ : (⟨i.val + 1, hi₁⟩ : Fin (n + 1)) = i.succ := rfl
    have hcj₁ : (⟨j.val + 1, hj₁⟩ : Fin (n + 1)) = j.succ := rfl
    dsimp only [g, f, q]
    rw [stokesQ1P0SquareDivergence_transpose_apply, stokesQ1P0SquareDivergence_transpose_apply]
    simp only [q1p0CartesianPressureTranspose, Matrix.cons_val_zero, Matrix.cons_val_one,
      squareGridDiagonalDifference, Bool.false_eq_true,
      ite_true, ite_false, squarePressureArray_of_lt p hi₀ hj₀,
      squarePressureArray_of_lt p hi₀ hj₁, squarePressureArray_of_lt p hi₁ hj₀,
      squarePressureArray_of_lt p hi₁ hj₁, hci₀, hcj₀, hci₁, hcj₁]
    ring
  calc
    _ = ∑ z : Fin n × Fin n, (g ⟨0, z⟩ ^ 2 + g ⟨1, z⟩ ^ 2) := by
      simp only [dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, ← pow_two, sum_add_distrib]
    _ = ∑ z : Fin n × Fin n, h ^ 2 / 2 * f (z.1.val, z.2.val) :=
      sum_congr rfl fun z _ => hloc z.1 z.2
    _ = _ := by rw [← mul_sum, sum_fin_grid_eq]; rfl

private theorem parityPressure_eq {n : ℕ} (a b : ℝ) (z : P[n]) :
    (if (z.1.val + z.2.val) % 2 = 0 then a else b) =
      (a + b) / 2 + (a - b) / 2 * q1p0CartesianCheckerboard n n z := by
  rw [q1p0CartesianCheckerboard, neg_one_pow_eq_ite]
  by_cases h : (z.1.val + z.2.val) % 2 = 0
  · rw [ite_eq_left h, ite_eq_left (Nat.even_iff.mpr h)]
    ring
  · rw [ite_eq_right h, ite_eq_right (fun he => h (Nat.even_iff.mp he))]
    ring

/-- On the orthogonal complement of the two pressure null modes, the
physical divergence transpose has a lower bound of order $h^2$ in
coefficient norm with $h$ the grid width. -/
theorem stokesQ1P0SquareDivergence_transpose_sq_lower {n m : ℕ} (hn : n + 1 = 2 * m)
    (p : P[n] → ℝ) (h₀ : p ⬝ᵥ (1 : P[n] → ℝ) = 0)
    (h₁ : p ⬝ᵥ q1p0CartesianCheckerboard n n = 0) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    let g := (stokesQ1P0SquareDivergence n h)ᵀ *ᵥ p
    h ^ 4 / 50 * (p ⬝ᵥ p) ≤ g ⬝ᵥ g := by
  intro h g
  have hm : 0 < m := by omega
  let P := squarePressureArray p
  obtain ⟨a, b, hab⟩ := squareGrid_distance_to_checkerboard_le hm P
  let q (z : P[n]) := if (z.1.val + z.2.val) % 2 = 0 then a else b
  have hq : q = ((a + b) / 2) • (1 : P[n] → ℝ) +
      ((a - b) / 2) • q1p0CartesianCheckerboard n n := by
    funext z
    change q z = (a + b) / 2 * 1 + (a - b) / 2 * q1p0CartesianCheckerboard n n z
    rw [mul_one]
    exact parityPressure_eq a b z
  have hpq : p ⬝ᵥ q = 0 := by
    rw [hq, dotProduct_add, dotProduct_smul, dotProduct_smul, h₀, h₁]
    simp
  have hdist : p ⬝ᵥ p ≤ ∑ z, (p z - q z) ^ 2 := by
    have he : (∑ z, (p z - q z) ^ 2) = (p - q) ⬝ᵥ (p - q) := by
      simp only [dotProduct, Pi.sub_apply, pow_two]
    rw [he, sub_dotProduct, dotProduct_sub, dotProduct_sub, hpq, dotProduct_comm q p, hpq]
    have hqq : 0 ≤ q ⬝ᵥ q := sum_nonneg fun z _ => mul_self_nonneg (q z)
    linarith only [hqq]
  have harray : (∑ z, (p z - q z) ^ 2) =
      ∑ z ∈ range (n + 1) ×ˢ range (n + 1),
        (P z - (if (z.1 + z.2) % 2 = 0 then a else b)) ^ 2 := by
    let f (z : ℕ × ℕ) := (P z - (if (z.1 + z.2) % 2 = 0 then a else b)) ^ 2
    calc
      _ = ∑ z : P[n], f (z.1.val, z.2.val) := by
        refine sum_congr rfl fun z _ => ?_
        dsimp only [f, P, q]
        rw [squarePressureArray_of_lt p z.1.isLt z.2.isLt]
      _ = _ := sum_fin_grid_eq _ f
  have hE : p ⬝ᵥ p ≤ 100 * (m : ℝ) ^ 2 * squareGridDiagonalEnergy (n + 1) P := by
    exact hdist.trans (harray.trans_le (by rw [hn]; exact hab))
  have hh : 0 < h := by dsimp only [h]; positivity
  have hscale : (2 * (m : ℝ)) * h = 1 := by
    have hnm : (n : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast hn
    dsimp only [h]
    rw [← hnm, mul_one_div_cancel (by positivity : (n : ℝ) + 1 ≠ 0)]
  calc
    _ ≤ (h ^ 4 / 50) * (100 * (m : ℝ) ^ 2 * squareGridDiagonalEnergy (n + 1) P) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = (h ^ 2 / 2) * ((2 * (m : ℝ)) * h) ^ 2 * squareGridDiagonalEnergy (n + 1) P := by ring
    _ = _ := by rw [hscale, one_pow, mul_one]; exact (diagonalEnergy_eq_transpose h p).symm

end

end ElmanSilvesterWathen.Chapter03
