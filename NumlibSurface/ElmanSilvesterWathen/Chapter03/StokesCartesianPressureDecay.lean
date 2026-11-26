/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section05
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCartesianPressureKernel
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section05

/-! # A small positive Q₁–P₀ pressure quotient

An alternating pressure with a sign reversal across the center of an even
square grid couples to just one column of interior velocities. Alternating
summation by parts bounds the pressure work by the vertical edge energy.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter02 Matrix TopologicalSpace
open scoped Matrix Kronecker

noncomputable section

private abbrev axisK (n : ℕ) := symmTridiagonalToeplitz n (-1 : ℝ) 2
private abbrev axisM (n : ℕ) := symmTridiagonalToeplitz n (1 / 6 : ℝ) (2 / 3)

private theorem axisM_sub_third_posSemidef (n : ℕ) :
    (axisM n - (1 / 3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  rw [show axisM n - (1 / 3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (1 / 6 : ℝ) • symmTridiagonalToeplitz n 1 2 by
    ext i j
    simp only [axisM, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      symmTridiagonalToeplitz_apply', Fin.ext_iff]
    split_ifs <;> norm_num]
  have hplus : (symmTridiagonalToeplitz n (1 : ℝ) 2).PosDef := by
    rw [posDef_iff_isSymmetricCoercive]
    refine (isSymmetricBoundedBy_symmTridiagonalToeplitz n 1 2).isSymmetricCoercive ?_
    have harg : Real.pi / ((n : ℝ) + 1) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : 0 ≤ (0 : ℝ))
      harg (by positivity : 0 < Real.pi / ((n : ℝ) + 1))
    rw [Real.cos_zero] at hc
    norm_num
    linarith
  exact hplus.posSemidef.smul (by norm_num)

private theorem square_stiffness_vertical_psd (n : ℕ) :
    (poissonSquareQ1Stencil n -
      (1 / 3 : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ axisK n)).PosSemidef := by
  let M := axisM n
  have hK := (Matrix.posDef_symmTridiagonalToeplitz_neg_one_two n).posSemidef
  have hM : M.PosSemidef := (Matrix.posDef_symmTridiagonalToeplitz n
    (by norm_num : 2 * |(1 / 6 : ℝ)| < 2 / 3)).posSemidef
  have hz := (hK.kronecker hM).add ((axisM_sub_third_posSemidef n).kronecker hK)
  convert hz using 1
  ext i j
  simp only [poissonSquareQ1Stencil, M, axisK, axisM, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.add_apply, Matrix.kroneckerMap_apply]
  ring

private def axisExtension {n : ℕ} (v : Fin n → ℝ) (i : Fin (n + 2)) : ℝ :=
  if h : 0 < i.val ∧ i.val < n + 1 then v ⟨i.val - 1, by omega⟩ else 0

private theorem axisExtension_zero {n : ℕ} (v : Fin n → ℝ) : axisExtension v 0 = 0 := by
  simp [axisExtension]

private theorem axisExtension_last {n : ℕ} (v : Fin n → ℝ) :
    axisExtension v (Fin.last (n + 1)) = 0 := by
  simp [axisExtension]

private theorem axisExtension_interior {n : ℕ} (v : Fin n → ℝ) (j : Fin n) :
    axisExtension v j.succ.castSucc = v j := by
  simp [axisExtension]

private theorem axisScatter_apply_extension {n : ℕ} (v : Fin n → ℝ)
    (e : Fin (n + 1)) (k : Fin 2) :
    ((poissonInteriorAxisScatter n e)ᵀ *ᵥ v) k =
      axisExtension v (if k = 0 then e.castSucc else e.succ) := by
  classical
  let j := if k = 0 then e.castSucc else e.succ
  have hj : j.val = e.val + k.val := by
    fin_cases k <;> simp [j]
  simp only [mulVec, dotProduct, transpose_apply, poissonInteriorAxisScatter, of_apply,
    ite_mul, one_mul, zero_mul]
  change (∑ i : Fin n, (if e.val + k.val = i.val + 1 then v i else 0)) =
    axisExtension v j
  rw [← hj]
  unfold axisExtension
  split_ifs with h
  · let i₀ : Fin n := ⟨j.val - 1, by omega⟩
    have hi (i : Fin n) : j.val = i.val + 1 ↔ i = i₀ := by
      rw [Fin.ext_iff]
      simp only [i₀]
      omega
    simp [hi, i₀]
  · apply Finset.sum_eq_zero
    intro i _
    have hi : j.val ≠ i.val + 1 := by omega
    simp [hi]

private theorem axis_stiffness_edge_energy {n : ℕ} (v : Fin n → ℝ) :
    v ⬝ᵥ (axisK n *ᵥ v) =
      ∑ e : Fin (n + 1), (axisExtension v e.succ - axisExtension v e.castSucc) ^ 2 := by
  have ha := poissonAxisScatter_toeplitz n (-1 : ℝ) 1
  norm_num at ha
  unfold axisK
  rw [← ha]
  simp only [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  rw [show v ᵥ* poissonInteriorAxisScatter n e = (poissonInteriorAxisScatter n e)ᵀ *ᵥ v by
    rw [← vecMul_transpose, transpose_transpose]]
  let z := (poissonInteriorAxisScatter n e)ᵀ *ᵥ v
  change z ⬝ᵥ (symmTridiagonalToeplitz 2 (-1 : ℝ) 1 *ᵥ z) = _
  have h0 : z 0 = axisExtension v e.castSucc := by
    simpa [z] using axisScatter_apply_extension v e 0
  have h1 : z 1 = axisExtension v e.succ := by
    simpa [z] using axisScatter_apply_extension v e 1
  norm_num [mulVec, dotProduct, Fin.sum_univ_two, symmTridiagonalToeplitz_apply', h0, h1]
  ring

private theorem square_vertical_quadratic {n : ℕ} (v : Fin n × Fin n → ℝ) :
    v ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ axisK n) *ᵥ v) =
      ∑ i : Fin n, (fun j => v (i, j)) ⬝ᵥ (axisK n *ᵥ fun j => v (i, j)) := by
  have hv (i j : Fin n) :
      ((((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ axisK n) *ᵥ v) (i, j)) =
        (axisK n *ᵥ fun k => v (i, k)) j := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      have h : i ≠ k := Ne.symm hk
      simp [h]
    · simp
  simp only [dotProduct, Fintype.sum_prod_type, hv]

/-- One column of zero-extended vertical differences is bounded by three
times the physical square-grid scalar velocity stiffness energy. -/
theorem q1p0Square_verticalColumn_energy_le {n : ℕ} (v : Fin n × Fin n → ℝ) (i : Fin n) :
    ((fun j => v (i, j)) ⬝ᵥ (axisK n *ᵥ fun j => v (i, j))) ≤
      3 * (v ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ v)) := by
  have hC := (square_stiffness_vertical_psd n).dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    smul_eq_mul, square_vertical_quadratic] at hC
  have haxis := (Matrix.posDef_symmTridiagonalToeplitz_neg_one_two n).posSemidef
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun k : Fin n => (fun j => v (k, j)) ⬝ᵥ (axisK n *ᵥ fun j => v (k, j)))
    (fun k _ => by simpa only [star_trivial] using
      haxis.dotProduct_mulVec_nonneg (fun j => v (k, j))) (Finset.mem_univ i)
  linarith

private theorem alternating_axis_edge_pairing {n : ℕ} (v : Fin n → ℝ) :
    (∑ e : Fin (n + 1), (-1 : ℝ) ^ e.val *
        (axisExtension v e.succ - axisExtension v e.castSucc)) =
      2 * ∑ j : Fin n, (-1 : ℝ) ^ j.val * v j := by
  rw [show (∑ e : Fin (n + 1), (-1 : ℝ) ^ e.val *
        (axisExtension v e.succ - axisExtension v e.castSucc)) =
      (∑ e : Fin (n + 1), (-1 : ℝ) ^ e.val * axisExtension v e.succ) -
      (∑ e : Fin (n + 1), (-1 : ℝ) ^ e.val * axisExtension v e.castSucc) by
    simp only [mul_sub, Finset.sum_sub_distrib]]
  rw [Fin.sum_univ_castSucc (fun e : Fin (n + 1) => (-1 : ℝ) ^ e.val * axisExtension v e.succ),
    Fin.sum_univ_succ (fun e : Fin (n + 1) => (-1 : ℝ) ^ e.val * axisExtension v e.castSucc)]
  simp only [Fin.succ_last, Fin.castSucc_zero, axisExtension_zero, axisExtension_last, mul_zero,
    add_zero, zero_add, Fin.val_castSucc, Fin.val_succ, axisExtension_interior, pow_succ,
    mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add, two_mul]
  have h (j : Fin n) : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
  simp_rw [h, axisExtension_interior]

private theorem alternating_axis_pairing_sq_le {n : ℕ} (v : Fin n → ℝ) :
    (∑ j : Fin n, (-1 : ℝ) ^ j.val * v j) ^ 2 ≤
      ((n : ℝ) + 1) / 4 * (v ⬝ᵥ (axisK n *ᵥ v)) := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (fun e : Fin (n + 1) => (-1 : ℝ) ^ e.val)
    (fun e => axisExtension v e.succ - axisExtension v e.castSucc)
  have hsign (e : Fin (n + 1)) : ((-1 : ℝ) ^ e.val) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  simp only [hsign, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one,
    Nat.cast_add, Nat.cast_one, ← axis_stiffness_edge_energy, alternating_axis_edge_pairing] at hs
  nlinarith only [hs]

/-- A checkerboard with opposite signs on the two halves separated by
the vertical grid line after the first `m` columns. -/
def q1p0SquareMidlinePressure (n m : ℕ) (c : Fin (n + 1) × Fin (n + 1)) : ℝ :=
  q1p0CartesianCheckerboard n n c * (if c.1.val < m then 1 else -1)

private theorem midline_stencil {n m : ℕ} (h : ℝ) (i j : Fin n) :
    q1p0CartesianPressureTranspose h h (q1p0SquareMidlinePressure n m) (i, j) 0 = 0 ∧
      q1p0CartesianPressureTranspose h h (q1p0SquareMidlinePressure n m) (i, j) 1 =
        if i.val + 1 = m then 2 * h * ((-1 : ℝ) ^ i.val * (-1) ^ j.val) else 0 := by
  constructor
  · simp only [q1p0CartesianPressureTranspose, q1p0SquareMidlinePressure,
      q1p0CartesianCheckerboard, Matrix.cons_val_zero, pow_add, pow_one,
      Fin.val_castSucc, Fin.val_succ, mul_neg, mul_one]
    split_ifs <;> ring
  · simp only [q1p0CartesianPressureTranspose, q1p0SquareMidlinePressure,
      q1p0CartesianCheckerboard, Matrix.cons_val_one, pow_add, pow_one,
      Fin.val_castSucc, Fin.val_succ, mul_neg, mul_one]
    split_ifs
    all_goals first | omega | (simp only [Matrix.cons_val_zero]; ring)

/-- The mixed work of the grid-scale pressure mode is bounded by $3h$
times the scalar vertical-component energy after squaring. -/
theorem q1p0SquareMidlinePressure_work_sq_le {n m : ℕ} (hm : 0 < m) (hn : m ≤ n)
    (u : Fin 2 → Fin n × Fin n → ℝ) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 2,
      q1p0CartesianPressureTranspose h h (q1p0SquareMidlinePressure n m) (i, j) a *
        u a (i, j)) ^ 2 ≤ 3 * h * (u 1 ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ u 1)) := by
  dsimp only
  let h : ℝ := 1 / ((n : ℝ) + 1)
  let k : Fin n := ⟨m - 1, by omega⟩
  change (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 2,
    q1p0CartesianPressureTranspose h h (q1p0SquareMidlinePressure n m) (i, j) a * u a (i, j)) ^ 2
      ≤ 3 * h * _
  have hk : k.val + 1 = m := by dsimp [k]; omega
  have he (i : Fin n) : i.val + 1 = m ↔ i = k := by
    rw [Fin.ext_iff]
    omega
  have hw :
      (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 2,
        q1p0CartesianPressureTranspose h h (q1p0SquareMidlinePressure n m) (i, j) a * u a (i, j)) =
        (2 * h * (-1 : ℝ) ^ k.val) * ∑ j : Fin n, (-1 : ℝ) ^ j.val * u 1 (k, j) := by
    simp only [Fin.sum_univ_two, (midline_stencil h _ _).1, (midline_stencil h _ _).2,
      zero_mul, zero_add, he]
    rw [Finset.sum_eq_single k]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp; ring
    · intro i _ hi
      simp [hi]
    · simp
  rw [hw, mul_pow, mul_pow]
  have hkpow : ((-1 : ℝ) ^ k.val) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [hkpow, mul_one]
  have hnonneg : 0 ≤ h := by positivity
  calc
    _ ≤ (2 * h) ^ 2 * (((n : ℝ) + 1) / 4 *
          ((fun j => u 1 (k, j)) ⬝ᵥ (axisK n *ᵥ fun j => u 1 (k, j)))) :=
      mul_le_mul_of_nonneg_left (alternating_axis_pairing_sq_le _) (sq_nonneg _)
    _ = h * ((fun j => u 1 (k, j)) ⬝ᵥ (axisK n *ᵥ fun j => u 1 (k, j))) := by
      have hh : h * ((n : ℝ) + 1) = 1 := by
        exact div_mul_cancel₀ 1 (by positivity)
      have hscalar : (2 * h) ^ 2 * (((n : ℝ) + 1) / 4) = h := by
        calc
          _ = h * (h * ((n : ℝ) + 1)) := by ring
          _ = h := by rw [hh, mul_one]
      rw [← mul_assoc, hscalar]
    _ ≤ 3 * h * _ := by
      rw [mul_comm (3 : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (q1p0Square_verticalColumn_energy_le (u 1) k) hnonneg

private theorem sign_sq (r : ℕ) : ((-1 : ℝ) ^ r) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- On an even grid the midline pressure is orthogonal to both exact
null modes. Its coefficient norm squared is the number of cells. -/
theorem q1p0SquareMidlinePressure_gauge {n m : ℕ} (he : n + 1 = m + m) :
    let p := q1p0SquareMidlinePressure n m
    let c := q1p0CartesianCheckerboard n n
    (∑ i, p i) = 0 ∧ (∑ i, p i * c i) = 0 ∧
      (∑ i, p i ^ 2) = ((n : ℝ) + 1) ^ 2 := by
  let a (i : Fin (n + 1)) : ℝ := if i.val < m then 1 else -1
  let p := q1p0SquareMidlinePressure n m
  let c := q1p0CartesianCheckerboard n n
  have hrev (i : Fin (n + 1)) : a i.rev = -a i := by
    have hv : i.rev.val = (n + 1) - (i.val + 1) := rfl
    simp only [a, hv]
    split_ifs <;> first | omega | norm_num
  have ha : (∑ i, a i) = 0 := by
    have h := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n + 1))) a
    change (∑ i : Fin (n + 1), a i.rev) = ∑ i, a i at h
    simp only [hrev, Finset.sum_neg_distrib] at h
    linarith
  have hprod (i j : Fin (n + 1)) : p (i, j) =
      ((-1 : ℝ) ^ i.val * a i) * (-1 : ℝ) ^ j.val := by
    simp only [p, a, q1p0SquareMidlinePressure, q1p0CartesianCheckerboard, pow_add]
    ring
  have hsign (i : Fin (n + 1) × Fin (n + 1)) : c i ^ 2 = 1 :=
    sign_sq (i.1.val + i.2.val)
  have hEven : Even (n + 1) := ⟨m, he⟩
  change (∑ i, p i) = 0 ∧ (∑ i, p i * c i) = 0 ∧ (∑ i, p i ^ 2) = _
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [hprod, ← Finset.mul_sum, Fin.sum_neg_one_pow ℝ, ite_eq_left hEven, mul_zero,
      Finset.sum_const_zero]
  · have hc (i j : Fin (n + 1)) : p (i, j) * c (i, j) = a i := by
      change c (i, j) * a i * c (i, j) = a i
      calc
        _ = c (i, j) ^ 2 * a i := by ring
        _ = _ := by rw [hsign, one_mul]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hc, ha, Finset.sum_const_zero]
  · have hc (i : Fin (n + 1) × Fin (n + 1)) : p i ^ 2 = 1 := by
      change (c i * a i.1) ^ 2 = _
      rw [mul_pow, hsign, one_mul]
      unfold a
      split_ifs <;> norm_num
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_two]

private abbrev Cells (n : ℕ) := Fin (n + 1) × Fin (n + 1)
private abbrev Velocities (n : ℕ) := (_ : Fin 2) × (Fin n × Fin n)

private def squareTransposeL (n : ℕ) (h : ℝ) : (Cells n → ℝ) →ₗ[ℝ] (Velocities n → ℝ) where
  toFun p ai := -q1p0CartesianPressureTranspose h h p ai.2 ai.1
  map_add' p q := by
    funext ai
    rcases ai with ⟨a, i, j⟩
    fin_cases a <;> simp [q1p0CartesianPressureTranspose, Pi.add_apply] <;> ring
  map_smul' t p := by
    funext ai
    rcases ai with ⟨a, i, j⟩
    fin_cases a <;> simp [q1p0CartesianPressureTranspose, Pi.smul_apply] <;> ring

/-- Signed velocity-divergence entries from the uniform Cartesian stencil. -/
def stokesQ1P0SquareDivergence (n : ℕ) (h : ℝ) : Matrix (Cells n) (Velocities n) ℝ :=
  (LinearMap.toMatrix' (squareTransposeL n h))ᵀ

/-- Scalar square-grid stiffness on each of the two velocity components. -/
def stokesQ1P0SquareVelocity (n : ℕ) : Matrix (Velocities n) (Velocities n) ℝ :=
  Matrix.blockDiagonal' fun _ : Fin 2 => poissonSquareQ1Stencil n

/-- Volume mass of disjoint cell-constant basis functions on a square grid. -/
def stokesQ1P0SquareMass (n : ℕ) (h : ℝ) : Matrix (Cells n) (Cells n) ℝ :=
  h ^ 2 • 1

private theorem squareDivergence_transpose (n : ℕ) (h : ℝ) (p : Cells n → ℝ)
    (a : Fin 2) (ij : Fin n × Fin n) :
    ((stokesQ1P0SquareDivergence n h)ᵀ *ᵥ p) ⟨a, ij⟩ =
      -q1p0CartesianPressureTranspose h h p ij a := by
  rw [stokesQ1P0SquareDivergence, transpose_transpose, LinearMap.toMatrix'_mulVec]
  rfl

private theorem squareVelocity_quadratic (n : ℕ) (x : Velocities n → ℝ) :
    x ⬝ᵥ (stokesQ1P0SquareVelocity n *ᵥ x) =
      ∑ a : Fin 2, (fun i => x ⟨a, i⟩) ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ fun i => x ⟨a, i⟩) := by
  simp only [stokesQ1P0SquareVelocity, dotProduct, Fintype.sum_sigma, blockDiagonal'_mulVec]

private theorem squareVelocity_posDef (n : ℕ) : (stokesQ1P0SquareVelocity n).PosDef := by
  have hK := poissonSquareQ1Stencil_posDef n
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) ?_
  · change (stokesQ1P0SquareVelocity n)ᵀ = stokesQ1P0SquareVelocity n
    simp only [stokesQ1P0SquareVelocity, blockDiagonal'_transpose, hK.isSymm.eq]
  · intro x hx
    rw [star_trivial, squareVelocity_quadratic]
    have h : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext fun i => h i)
    obtain ⟨⟨a, i⟩, hi⟩ := h
    have hne : (fun j => x ⟨a, j⟩) ≠ 0 := fun h => hi (congrFun h i)
    exact Finset.sum_pos' (fun b _ => by simpa using
      hK.posSemidef.dotProduct_mulVec_nonneg (fun j => x ⟨b, j⟩))
      ⟨a, Finset.mem_univ _, by simpa using hK.dotProduct_mulVec_pos hne⟩

private theorem squareDivergence_work_transpose (n : ℕ) (h : ℝ)
    (p : Cells n → ℝ) (u : Velocities n → ℝ) :
    p ⬝ᵥ (stokesQ1P0SquareDivergence n h *ᵥ u) =
      ((stokesQ1P0SquareDivergence n h)ᵀ *ᵥ p) ⬝ᵥ u := by
  rw [dotProduct_comm _ u]
  simpa only [transpose_transpose] using
    dotProduct_transpose_mulVec (stokesQ1P0SquareDivergence n h)ᵀ p u

private theorem squareDivergence_work (n : ℕ) (h : ℝ)
    (p : Cells n → ℝ) (u : Velocities n → ℝ) :
    p ⬝ᵥ (stokesQ1P0SquareDivergence n h *ᵥ u) =
      -(∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 2,
        q1p0CartesianPressureTranspose h h p (i, j) a * u ⟨a, (i, j)⟩) := by
  rw [squareDivergence_work_transpose]
  simp only [dotProduct, Fintype.sum_sigma, squareDivergence_transpose, Fintype.sum_prod_type,
    neg_mul, Finset.sum_neg_distrib, neg_inj]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- For an even square grid with edge size $h=1/(n+1)$, the pressure
midline mode lies in the full Schur gauge. Its mass is one, and its
unstabilized Schur Rayleigh quotient is at most $3h$. -/
theorem q1p0SquareMidlinePressure_schur {n m : ℕ} (hn : n + 1 = m + m) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    let A := stokesQ1P0SquareVelocity n
    let B := stokesQ1P0SquareDivergence n h
    let Q := stokesQ1P0SquareMass n h
    let S := stokesPressureSchur A B
    let p := q1p0SquareMidlinePressure n m
    p ∈ stokesSchurGauge S Q ∧ p ⬝ᵥ (Q *ᵥ p) = 1 ∧
      (p ⬝ᵥ (S *ᵥ p)) / (p ⬝ᵥ (Q *ᵥ p)) ≤ 3 * h := by
  let h : ℝ := 1 / ((n : ℝ) + 1)
  let A := stokesQ1P0SquareVelocity n
  let B := stokesQ1P0SquareDivergence n h
  let Q := stokesQ1P0SquareMass n h
  let S := stokesPressureSchur A B
  let p := q1p0SquareMidlinePressure n m
  have hpos : 0 < h := by positivity
  have hA : A.PosDef := squareVelocity_posDef n
  have hm : 0 < m := by omega
  have hl : m ≤ n := by omega
  obtain ⟨h₀, h₁, hnorm⟩ := q1p0SquareMidlinePressure_gauge hn
  have hQp : Q *ᵥ p = h ^ 2 • p := by
    simp only [Q, stokesQ1P0SquareMass, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hmass : p ⬝ᵥ (Q *ᵥ p) = 1 := by
    rw [hQp, dotProduct_smul]
    have hp : p ⬝ᵥ p = ((n : ℝ) + 1) ^ 2 := by simpa [p, dotProduct, pow_two] using hnorm
    rw [hp, smul_eq_mul, ← mul_pow]
    have hh : h * ((n : ℝ) + 1) = 1 := by
      exact div_mul_cancel₀ 1 (by positivity)
    rw [hh, one_pow]
  refine ⟨?_, hmass, ?_⟩
  · apply (mem_stokesSchurGauge S Q p).mpr
    intro k hk
    have hk' := (stokesPressureSchur_mulVec_eq_zero_iff hA B k).mp hk
    have hkT : q1p0CartesianPressureTranspose h h k = 0 := by
      funext ij a
      have hh := congrFun hk' ⟨a, ij⟩
      change ((stokesQ1P0SquareDivergence n h)ᵀ *ᵥ k) ⟨a, ij⟩ = 0 at hh
      rwa [squareDivergence_transpose, neg_eq_zero] at hh
    have hkernel : ∀ i j, k (i, j) =
        (k (0, 0) + k (1, 0)) / 2 +
          (k (0, 0) - k (1, 0)) / 2 * q1p0CartesianCheckerboard n n (i, j) := by
      have hn₀ : n ≠ 0 := by omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
      exact (q1p0CartesianPressureTranspose_kernel (nx := d) (ny := d) hpos.ne' hpos.ne' k).mp hkT
    let a := (k (0, 0) + k (1, 0)) / 2
    let b := (k (0, 0) - k (1, 0)) / 2
    let c := q1p0CartesianCheckerboard n n
    have hrepr (i : Cells n) : k i * p i = a * p i + b * (p i * c i) := by
      rw [show k i = a + b * c i from hkernel i.1 i.2]
      ring
    rw [hQp, dotProduct_smul, dotProduct]
    simp only [hrepr, Finset.sum_add_distrib, ← Finset.mul_sum]
    change h ^ 2 • (a * (∑ i, p i) + b * (∑ i, p i * c i)) = 0
    rw [h₀, h₁, mul_zero, mul_zero, add_zero, smul_zero]
  · rw [hmass, div_one]
    have hp (x : Velocities n → ℝ) : (p ⬝ᵥ (B *ᵥ x)) ^ 2 ≤ 3 * h * (x ⬝ᵥ (A *ᵥ x)) := by
      rw [squareDivergence_work, neg_sq]
      refine (q1p0SquareMidlinePressure_work_sq_le hm hl (fun a ij => x ⟨a, ij⟩)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [squareVelocity_quadratic]
      refine Finset.single_le_sum
        (f := fun a : Fin 2 => (fun i => x ⟨a, i⟩) ⬝ᵥ
          (poissonSquareQ1Stencil n *ᵥ fun i => x ⟨a, i⟩)) ?_ (Finset.mem_univ (1 : Fin 2))
      intro a _
      simpa using (poissonSquareQ1Stencil_posDef n).posSemidef.dotProduct_mulVec_nonneg
        (fun j => x ⟨a, j⟩)
    let g := Bᵀ *ᵥ p
    let x := A⁻¹ *ᵥ g
    have hx : A *ᵥ x = g := by
      dsimp [x]
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit), one_mulVec]
    have hS : p ⬝ᵥ (S *ᵥ p) = g ⬝ᵥ x := stokesPressureSchur_quadratic A B p
    have hb := hp x
    change (p ⬝ᵥ (stokesQ1P0SquareDivergence n h *ᵥ x)) ^ 2 ≤ _ at hb
    rw [squareDivergence_work_transpose, hx, dotProduct_comm x] at hb
    change (g ⬝ᵥ x) ^ 2 ≤ (3 * h) * (g ⬝ᵥ x) at hb
    rw [hS]
    by_cases hzero : g ⬝ᵥ x = 0
    · rw [hzero]
      positivity
    · have hg : 0 < g ⬝ᵥ x := by
        apply lt_of_le_of_ne _ (Ne.symm hzero)
        rw [← hx, dotProduct_comm]
        simpa using hA.posSemidef.dotProduct_mulVec_nonneg x
      apply (mul_le_mul_iff_right₀ hg).mp
      change (g ⬝ᵥ x) * (g ⬝ᵥ x) ≤ (g ⬝ᵥ x) * (3 * h)
      rw [mul_comm (g ⬝ᵥ x) (3 * h)]
      simpa only [pow_two] using hb

/-- The signed matrix work is the negative physical weak divergence pairing
on a fitted square grid, with coefficients the physical nodal velocities. -/
theorem stokesQ1P0SquareDivergence_physical
    {D : Opens (FlowSpace 2)} {n : ℕ} {h : ℝ}
    (M : PoissonRectangleQ1Mesh D (Cells n))
    (R : PoissonRectangleSideRefinement M)
    (P : Fin (n + 2) → Fin (n + 2) → FlowSpace 2)
    (hw : ∀ i, (M.cells i).width = h) (hh : ∀ i, (M.cells i).height = h)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (p : Cells n → ℝ) (v : Fin 2 → FlowSpace 2 → ℝ)
    (hₓ : ∀ a j, v a (P 0 j) = 0 ∧ v a (P (Fin.last (n + 1)) j) = 0)
    (hᵧ : ∀ a i, v a (P i 0) = 0 ∧ v a (P i (Fin.last (n + 1))) = 0) :
    let x : Velocities n → ℝ := fun ai => v ai.1 (P ai.2.1.succ.castSucc ai.2.2.succ.castSucc)
    p ⬝ᵥ (stokesQ1P0SquareDivergence n h *ᵥ x) =
      -stokesPressureForm D (stokesRectanglePZeroExpansion M p)
        (WithLp.toLp 2 fun k => M.q1Interp (v k)) := by
  dsimp only
  rw [squareDivergence_work,
    stokesQ1P0CartesianPressureForm_eq_stencil M R P hw hh hcorner p v hₓ hᵧ]

/-- The constant cell volumes give precisely the scalar pressure mass used
in the square-grid Schur quotient. -/
theorem stokesQ1P0SquareMass_physical
    {D : Opens (FlowSpace 2)} {n : ℕ} {h : ℝ}
    (M : PoissonRectangleQ1Mesh D (Cells n))
    (hw : ∀ i, (M.cells i).width = h) (hh : ∀ i, (M.cells i).height = h)
    (p : Cells n → ℝ) :
    p ⬝ᵥ (stokesQ1P0SquareMass n h *ᵥ p) = ‖stokesRectanglePZeroExpansion M p‖ ^ 2 := by
  rw [stokesRectanglePZeroExpansion_norm_sq]
  simp only [stokesQ1P0SquareMass, hw, hh, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem squareMass_posDef (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (stokesQ1P0SquareMass n h).PosDef :=
  Matrix.PosDef.one.smul (pow_pos hh 2)

private theorem squarePositiveRayleigh {n : ℕ} [NeZero n] {h : ℝ} (hh : 0 < h) :
    let A := stokesQ1P0SquareVelocity n
    let B := stokesQ1P0SquareDivergence n h
    let Q := stokesQ1P0SquareMass n h
    let p : Cells n → ℝ := Pi.single (0, 0) 1
    (p ⬝ᵥ (Q *ᵥ p)) = h ^ 2 ∧
      3 / 32 ≤ (p ⬝ᵥ (stokesPressureSchur A B *ᵥ p)) / (p ⬝ᵥ (Q *ᵥ p)) := by
  classical
  let A := stokesQ1P0SquareVelocity n
  let B := stokesQ1P0SquareDivergence n h
  let Q := stokesQ1P0SquareMass n h
  let p : Cells n → ℝ := Pi.single (0, 0) 1
  let x : Velocities n → ℝ := Pi.single ⟨(0 : Fin 2), (0, 0)⟩ 1
  have hp : p ⬝ᵥ (Q *ᵥ p) = h ^ 2 := by
    rw [show Q *ᵥ p = h ^ 2 • p by
      simp only [Q, stokesQ1P0SquareMass, Matrix.smul_mulVec, Matrix.one_mulVec]]
    simp [p, dotProduct_smul]
  have hA : A.PosDef := squareVelocity_posDef n
  have hx : x ⬝ᵥ (A *ᵥ x) = 8 / 3 := by
    simp [A, x, stokesQ1P0SquareVelocity, Matrix.mulVec_single, Matrix.blockDiagonal'_apply_eq,
      poissonSquareQ1Stencil_apply]
  have hB : p ⬝ᵥ (B *ᵥ x) = -(h / 2) := by
    change p ⬝ᵥ (stokesQ1P0SquareDivergence n h *ᵥ x) = _
    rw [squareDivergence_work_transpose]
    have hsingle : ((stokesQ1P0SquareDivergence n h)ᵀ *ᵥ p) ⬝ᵥ x =
        ((stokesQ1P0SquareDivergence n h)ᵀ *ᵥ p) ⟨0, (0, 0)⟩ := by simp [x]
    rw [hsingle, squareDivergence_transpose]
    norm_num [q1p0CartesianPressureTranspose, p, Pi.single_apply, Fin.ext_iff]
  have hb := (stokesPressureSchur_isGreatest hA B p).2 (show
    |p ⬝ᵥ (B *ᵥ x)| / Real.sqrt (x ⬝ᵥ (A *ᵥ x)) ∈ _ from ⟨x, rfl⟩)
  have hSq := pow_le_pow_left₀ (by rw [hB, hx]; positivity) hb 2
  have hs : 0 ≤ p ⬝ᵥ (stokesPressureSchur A B *ᵥ p) := by
    simpa using (stokesPressureSchur_posSemidef hA B).dotProduct_mulVec_nonneg p
  rw [hB, hx, abs_neg, abs_of_nonneg (div_nonneg hh.le (by norm_num)), div_pow,
    Real.sq_sqrt (by norm_num : 0 ≤ (8 / 3 : ℝ)), Real.sq_sqrt hs] at hSq
  refine ⟨hp, ?_⟩
  change 3 / 32 ≤ (p ⬝ᵥ (stokesPressureSchur A B *ᵥ p)) / (p ⬝ᵥ (Q *ᵥ p))
  rw [hp, le_div_iff₀ (pow_pos hh 2)]
  nlinarith only [hSq]

set_option maxHeartbeats 1800000 in
-- The upper Rayleigh test is taken on the entire Schur gauge and the lower
-- Rayleigh test gives a nonzero pencil eigenvalue via the one-dimensional min–max.
/-- **Remark 3.31** of [elman2014finite], quantified for the enclosed even
square grids. The smallest positive pressure eigenvalue is at most $3h$.
The pencil has an eigenvalue at least $3/32$, so its effective condition
number is at least $1/(32h)$. -/
theorem remark_3_31_square_condition {n m : ℕ} (hn : n + 1 = m + m) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    let S := stokesPressureSchur (stokesQ1P0SquareVelocity n) (stokesQ1P0SquareDivergence n h)
    let Q := stokesQ1P0SquareMass n h
    ∃ μ Λ : ℝ,
      IsLeast {t : ℝ | t ∈ pencilSpectrum S Q ∧ 0 < t} μ ∧
      Λ ∈ pencilSpectrum S Q ∧ μ ≤ 3 * h ∧ 3 / 32 ≤ Λ ∧
        1 / (32 * h) ≤ Λ / μ := by
  let h : ℝ := 1 / ((n : ℝ) + 1)
  let A := stokesQ1P0SquareVelocity n
  let B := stokesQ1P0SquareDivergence n h
  let Q := stokesQ1P0SquareMass n h
  let S := stokesPressureSchur A B
  have hpos : 0 < h := by positivity
  have : NeZero n := ⟨by omega⟩
  have hA : A.PosDef := squareVelocity_posDef n
  have hS : S.PosSemidef := stokesPressureSchur_posSemidef hA B
  have hQ : Q.PosDef := squareMass_posDef n hpos
  let i : Fin (Fintype.card (Cells n)) := ⟨0, Fintype.card_pos⟩
  let Λ := pencilEigenvalues hS.1 hQ i
  have hΛspec : Λ ∈ pencilSpectrum S Q := by
    rw [pencilSpectrum_eq_range_pencilEigenvalues hS.1 hQ]
    exact ⟨i, rfl⟩
  let q : Cells n → ℝ := Pi.single (0, 0) 1
  have hq : q ≠ 0 := by
    intro hc
    have hv := congrFun hc (0, 0)
    simp [q] at hv
  have hRay := (squarePositiveRayleigh (n := n) hpos).2
  have hΛ : 3 / 32 ≤ Λ := by
    apply (isGreatest_pencilEigenvalues hS.1 hQ i).2
    refine ⟨ℝ ∙ q, ?_, ?_⟩
    · simpa only [i, Nat.zero_add] using finrank_span_singleton hq
    · intro z hz hzne
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have ht : t ≠ 0 := by rintro rfl; simp at hzne
      simp only [star_trivial, RCLike.re_to_real, Matrix.mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero ht ht)]
      exact hRay
  obtain ⟨μ, hμ, hmin⟩ :=
    stokesSchurGauge_leastPositive hS hQ ⟨Λ, hΛspec, (by norm_num : 0 < (3 / 32 : ℝ)).trans_le hΛ⟩
  let p := q1p0SquareMidlinePressure n m
  obtain ⟨hp, hmass, hupper⟩ := q1p0SquareMidlinePressure_schur hn
  have hpn : p ≠ 0 := by
    intro hpz
    change p ⬝ᵥ (Q *ᵥ p) = 1 at hmass
    simp [hpz] at hmass
  have hμup : μ ≤ 3 * h := (hmin.2 ⟨p, hp, hpn, rfl⟩).trans hupper
  refine ⟨μ, Λ, hμ, hΛspec, hμup, hΛ, ?_⟩
  have hratio (a : ℝ) : 1 / (32 * a) = (3 / 32) / (3 * a) := by
    rw [div_mul_eq_div_div, div_mul_eq_div_div]
    norm_num
  calc
    _ = (3 / 32 : ℝ) / (3 * h) := hratio h
    _ ≤ (3 / 32 : ℝ) / μ := div_le_div_of_nonneg_left (by norm_num) hμ.1.2 hμup
    _ ≤ _ := div_le_div_of_nonneg_right hΛ hμ.1.2.le

end

end ElmanSilvesterWathen.Chapter03
