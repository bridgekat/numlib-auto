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


/-- A checkerboard modulated by arbitrary column amplitudes. -/
def q1p0SquareEnvelopePressure {n : ℕ} (f : Fin (n + 1) → ℝ) (i : Cells n) : ℝ :=
  q1p0CartesianCheckerboard n n i * f i.1

private def envelopeJump {n : ℕ} (f : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  f i.castSucc - f i.succ

private theorem envelope_stencil {n : ℕ} (h : ℝ) (f : Fin (n + 1) → ℝ)
    (i j : Fin n) :
    q1p0CartesianPressureTranspose h h (q1p0SquareEnvelopePressure f) (i, j) 0 = 0 ∧
      q1p0CartesianPressureTranspose h h (q1p0SquareEnvelopePressure f) (i, j) 1 =
        h * ((-1 : ℝ) ^ i.val * (-1) ^ j.val) * envelopeJump f i := by
  constructor
  · simp only [q1p0CartesianPressureTranspose, q1p0SquareEnvelopePressure,
      q1p0CartesianCheckerboard, Matrix.cons_val_zero, pow_add, pow_one,
      Fin.val_castSucc, Fin.val_succ, mul_neg, mul_one]
    ring
  · simp only [q1p0CartesianPressureTranspose, q1p0SquareEnvelopePressure, envelopeJump,
      q1p0CartesianCheckerboard, Matrix.cons_val_one, Matrix.cons_val_zero, pow_add, pow_one,
      Fin.val_castSucc, Fin.val_succ, mul_neg, mul_one]
    ring

private theorem square_vertical_sumEnergy_le {n : ℕ} (v : Fin n × Fin n → ℝ) :
    (∑ i : Fin n, (fun j => v (i, j)) ⬝ᵥ (axisK n *ᵥ fun j => v (i, j))) ≤
      3 * (v ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ v)) := by
  have hc := (square_stiffness_vertical_psd n).dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    smul_eq_mul, square_vertical_quadratic] at hc
  linarith only [hc]

set_option maxHeartbeats 1700000 in
-- The vertical edge estimate is summed before Cauchy–Schwarz is applied across columns.
/-- The mixed work of a modulated checkerboard is controlled by the squared
discrete jumps of its column amplitude. -/
theorem q1p0SquareEnvelopePressure_work_sq_le {n : ℕ} (f : Fin (n + 1) → ℝ)
    (u : Fin 2 → Fin n × Fin n → ℝ) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 2,
      q1p0CartesianPressureTranspose h h (q1p0SquareEnvelopePressure f) (i, j) a *
        u a (i, j)) ^ 2 ≤ ((3 / 4 : ℝ) * h) * (∑ i : Fin n, (f i.castSucc - f i.succ) ^ 2) *
      (u 1 ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ u 1)) := by
  let h : ℝ := 1 / ((n : ℝ) + 1)
  let a (i : Fin n) := envelopeJump f i * (-1 : ℝ) ^ i.val
  let b (i : Fin n) := ∑ j : Fin n, (-1 : ℝ) ^ j.val * u 1 (i, j)
  let E (i : Fin n) := (fun j => u 1 (i, j)) ⬝ᵥ (axisK n *ᵥ fun j => u 1 (i, j))
  let K := u 1 ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ u 1)
  let Q := ∑ i : Fin n, (envelopeJump f i) ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha (i : Fin n) : (a i) ^ 2 = (envelopeJump f i) ^ 2 := by
    simp only [a, mul_pow, sign_sq, mul_one]
  have hrow (i j : Fin n) :
      (∑ k : Fin 2, q1p0CartesianPressureTranspose h h
        (q1p0SquareEnvelopePressure f) (i, j) k * u k (i, j)) =
        h * (a i * ((-1 : ℝ) ^ j.val * u 1 (i, j))) := by
    rw [Fin.sum_univ_two, (envelope_stencil h f i j).1,
      (envelope_stencil h f i j).2]
    unfold a
    ring
  have hwork :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin 2,
        q1p0CartesianPressureTranspose h h (q1p0SquareEnvelopePressure f) (i, j) k *
          u k (i, j)) = h * ∑ i, a i * b i := by
    simp_rw [hrow, ← Finset.mul_sum, b]
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) a b
  simp_rw [ha] at hC
  have hb : (∑ i, (b i) ^ 2) ≤ ((n : ℝ) + 1) / 4 * ∑ i, E i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => alternating_axis_pairing_sq_le _
  have hE : ∑ i, E i ≤ 3 * K := square_vertical_sumEnergy_le (u 1)
  have hh : h * ((n : ℝ) + 1) = 1 :=
    div_mul_cancel₀ 1 (by positivity)
  have hcoeff : h ^ 2 * (((n : ℝ) + 1) / 4 * 3) = (3 / 4 : ℝ) * h := by
    calc
      _ = (3 / 4 : ℝ) * h * (h * ((n : ℝ) + 1)) := by ring
      _ = _ := by rw [hh, mul_one]
  change (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin 2,
    q1p0CartesianPressureTranspose h h (q1p0SquareEnvelopePressure f) (i, j) k *
      u k (i, j)) ^ 2 ≤ ((3 / 4 : ℝ) * h) * Q * K
  rw [hwork, mul_pow]
  calc
    _ ≤ h ^ 2 * (Q * (∑ i, (b i) ^ 2)) := mul_le_mul_of_nonneg_left hC (sq_nonneg _)
    _ ≤ h ^ 2 * (Q * (((n : ℝ) + 1) / 4 * (3 * K))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hb.trans (mul_le_mul_of_nonneg_left hE (by positivity))) hQ) (sq_nonneg _)
    _ = h ^ 2 * (((n : ℝ) + 1) / 4 * 3) * Q * K := by ring
    _ = _ := by rw [hcoeff]


set_option maxHeartbeats 1700000 in
-- The pressure quotient uses the assembled two-component velocity matrix.
/-- The envelope energy bounds the exact unstabilized Schur quadratic form. -/
theorem q1p0SquareEnvelopePressure_schur_le {n : ℕ} (f : Fin (n + 1) → ℝ) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    let p := q1p0SquareEnvelopePressure f
    let S := stokesPressureSchur (stokesQ1P0SquareVelocity n) (stokesQ1P0SquareDivergence n h)
    p ⬝ᵥ (S *ᵥ p) ≤ ((3 / 4 : ℝ) * h) * ∑ i : Fin n, (f i.castSucc - f i.succ) ^ 2 := by
  let h : ℝ := 1 / ((n : ℝ) + 1)
  let A := stokesQ1P0SquareVelocity n
  let B := stokesQ1P0SquareDivergence n h
  let S := stokesPressureSchur A B
  let p := q1p0SquareEnvelopePressure f
  let C := ((3 / 4 : ℝ) * h) * ∑ i : Fin n, (envelopeJump f i) ^ 2
  have hC : 0 ≤ C := by
    dsimp [C]
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : A.PosDef := squareVelocity_posDef n
  have hwork (x : Velocities n → ℝ) : (p ⬝ᵥ (B *ᵥ x)) ^ 2 ≤ C * (x ⬝ᵥ (A *ᵥ x)) := by
    rw [squareDivergence_work, neg_sq]
    refine (q1p0SquareEnvelopePressure_work_sq_le f (fun a ij => x ⟨a, ij⟩)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC
    rw [squareVelocity_quadratic]
    apply Finset.single_le_sum
      (f := fun a : Fin 2 =>
        (fun i => x ⟨a, i⟩) ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ fun i => x ⟨a, i⟩))
      _ (Finset.mem_univ (1 : Fin 2))
    intro a _
    simpa using (poissonSquareQ1Stencil_posDef n).posSemidef.dotProduct_mulVec_nonneg
      (fun j => x ⟨a, j⟩)
  let g := Bᵀ *ᵥ p
  let x := A⁻¹ *ᵥ g
  have hx : A *ᵥ x = g := by
    dsimp [x]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit), one_mulVec]
  have hS : p ⬝ᵥ (S *ᵥ p) = g ⬝ᵥ x := stokesPressureSchur_quadratic A B p
  have hb := hwork x
  change (p ⬝ᵥ (stokesQ1P0SquareDivergence n h *ᵥ x)) ^ 2 ≤ _ at hb
  rw [squareDivergence_work_transpose, hx, dotProduct_comm x] at hb
  change (g ⬝ᵥ x) ^ 2 ≤ C * (g ⬝ᵥ x) at hb
  change p ⬝ᵥ (S *ᵥ p) ≤ C
  rw [hS]
  by_cases hzero : g ⬝ᵥ x = 0
  · exact hzero ▸ hC
  · have hg : 0 < g ⬝ᵥ x := by
      apply lt_of_le_of_ne _ (Ne.symm hzero)
      rw [← hx, dotProduct_comm (A *ᵥ x) x]
      simpa using hA.posSemidef.dotProduct_mulVec_nonneg x
    apply (mul_le_mul_iff_right₀ hg).mp
    simpa only [pow_two, mul_comm (g ⬝ᵥ x) C] using hb

/-- A zero-mean column envelope on an even square grid is orthogonal to
both physical null pressure modes. The exact mass is the one-dimensional
amplitude mass times the column count. -/
theorem q1p0SquareEnvelopePressure_gauge {n : ℕ} (he : Even (n + 1))
    (f : Fin (n + 1) → ℝ) (hf : ∑ i, f i = 0) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    let p := q1p0SquareEnvelopePressure f
    let A := stokesQ1P0SquareVelocity n
    let B := stokesQ1P0SquareDivergence n h
    let S := stokesPressureSchur A B
    let Q := stokesQ1P0SquareMass n h
    p ∈ stokesSchurGauge S Q ∧ p ⬝ᵥ (Q *ᵥ p) = h * ∑ i, (f i) ^ 2 := by
  let h : ℝ := 1 / ((n : ℝ) + 1)
  let p := q1p0SquareEnvelopePressure f
  let A := stokesQ1P0SquareVelocity n
  let B := stokesQ1P0SquareDivergence n h
  let S := stokesPressureSchur A B
  let Q := stokesQ1P0SquareMass n h
  let c := q1p0CartesianCheckerboard n n
  have hp : 0 < h := by positivity
  have hQp : Q *ᵥ p = h ^ 2 • p := by
    simp only [Q, stokesQ1P0SquareMass, smul_mulVec, one_mulVec]
  have hprod (i j : Fin (n + 1)) :
      p (i, j) = ((-1 : ℝ) ^ i.val * f i) * (-1 : ℝ) ^ j.val := by
    simp only [p, q1p0SquareEnvelopePressure, q1p0CartesianCheckerboard, pow_add]
    ring
  have hzero : ∑ i, p i = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [hprod, ← Finset.mul_sum, Fin.sum_neg_one_pow ℝ, ite_eq_left he, mul_zero,
      Finset.sum_const_zero]
  have hchecker : ∑ i, p i * c i = 0 := by
    have hc (i j : Fin (n + 1)) : p (i, j) * c (i, j) = f i := by
      change c (i, j) * f i * c (i, j) = f i
      calc
        _ = c (i, j) ^ 2 * f i := by ring
        _ = _ := by rw [show c (i, j) ^ 2 = 1 from sign_sq _, one_mul]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hc, hf, Finset.sum_const_zero]
  constructor
  · apply (mem_stokesSchurGauge S Q p).mpr
    intro k hk
    have hk' := (stokesPressureSchur_mulVec_eq_zero_iff (squareVelocity_posDef n) B k).mp hk
    have hkT : q1p0CartesianPressureTranspose h h k = 0 := by
      funext ij a
      have ht := congrFun hk' ⟨a, ij⟩
      change ((stokesQ1P0SquareDivergence n h)ᵀ *ᵥ k) ⟨a, ij⟩ = 0 at ht
      rwa [squareDivergence_transpose, neg_eq_zero] at ht
    have hkernel : ∀ i j, k (i, j) =
        (k (0, 0) + k (1, 0)) / 2 + (k (0, 0) - k (1, 0)) / 2 * c (i, j) := by
      have hn₀ : n ≠ 0 := by obtain ⟨r, hr⟩ := he; omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
      exact (q1p0CartesianPressureTranspose_kernel (nx := d) (ny := d) hp.ne' hp.ne' k).mp hkT
    let u := (k (0, 0) + k (1, 0)) / 2
    let v := (k (0, 0) - k (1, 0)) / 2
    have hz (j : Cells n) : k j * p j = u * p j + v * (p j * c j) := by
      rw [show k j = u + v * c j from hkernel j.1 j.2]
      ring
    rw [hQp, dotProduct_smul, dotProduct]
    simp only [hz, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, hchecker, mul_zero, add_zero,
      smul_zero]
  · change p ⬝ᵥ (Q *ᵥ p) = h * ∑ i, (f i) ^ 2
    rw [hQp, dotProduct_smul, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    have hsq (i j : Fin (n + 1)) : p (i, j) * p (i, j) = (f i) ^ 2 := by
      change (c (i, j) * f i) * (c (i, j) * f i) = _
      rw [← pow_two, mul_pow, show c (i, j) ^ 2 = 1 from sign_sq _, one_mul]
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, smul_eq_mul]
    have hh : h * ((n : ℝ) + 1) = 1 := div_mul_cancel₀ 1 (by positivity)
    calc
      _ = h * (h * ((n : ℝ) + 1)) * ∑ i, (f i) ^ 2 := by ring
      _ = _ := by rw [hh, mul_one]


private theorem sum_fin_value_real (n : ℕ) :
    (∑ i : Fin n, (i.val : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
      ring

private theorem sum_fin_valueSq_real (n : ℕ) :
    (∑ i : Fin n, (i.val : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
      ring

/-- The column coordinate centered at the midpoint of an equally spaced grid. -/
def q1p0SquareCenteredColumn (n : ℕ) (i : Fin (n + 1)) : ℝ := (i.val : ℝ) - (n : ℝ) / 2

private theorem centeredColumn_sum (n : ℕ) : (∑ i, q1p0SquareCenteredColumn n i) = 0 := by
  simp only [q1p0SquareCenteredColumn, Finset.sum_sub_distrib, sum_fin_value_real, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

private theorem centeredColumn_sumSq (n : ℕ) :
    (∑ i, (q1p0SquareCenteredColumn n i) ^ 2) = ((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) + 2) / 12 := by
  have hsum (i : Fin (n + 1)) :
      (q1p0SquareCenteredColumn n i) ^ 2 =
        (i.val : ℝ) ^ 2 - (n : ℝ) * (i.val : ℝ) + ((n : ℝ) / 2) ^ 2 := by
    unfold q1p0SquareCenteredColumn
    ring
  simp only [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_fin_value_real, sum_fin_valueSq_real, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

private theorem centeredColumn_jumpSq_sum (n : ℕ) :
    (∑ i : Fin n,
      (q1p0SquareCenteredColumn n i.castSucc - q1p0SquareCenteredColumn n i.succ) ^ 2) = n := by
  have hf (i : Fin n) :
      q1p0SquareCenteredColumn n i.castSucc - q1p0SquareCenteredColumn n i.succ = -1 := by
    simp only [q1p0SquareCenteredColumn, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
    ring
  simp [hf]

set_option maxHeartbeats 1100000 in
-- The mass normalization uses the exact second moment of the centered grid coordinates.
/-- A linearly modulated checkerboard gives a nonzero physical pressure
with Schur Rayleigh quotient at most $9h^2$ on every even square grid. -/
theorem q1p0SquareLinearEnvelope_rayleigh {n : ℕ} (he : Even (n + 1)) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    let p := q1p0SquareEnvelopePressure (q1p0SquareCenteredColumn n)
    let S := stokesPressureSchur (stokesQ1P0SquareVelocity n) (stokesQ1P0SquareDivergence n h)
    let Q := stokesQ1P0SquareMass n h
    p ∈ stokesSchurGauge S Q ∧ p ≠ 0 ∧
      (p ⬝ᵥ (S *ᵥ p)) / (p ⬝ᵥ (Q *ᵥ p)) ≤ 9 * h ^ 2 := by
  let h : ℝ := 1 / ((n : ℝ) + 1)
  let p := q1p0SquareEnvelopePressure (q1p0SquareCenteredColumn n)
  let S := stokesPressureSchur (stokesQ1P0SquareVelocity n) (stokesQ1P0SquareDivergence n h)
  let Q := stokesQ1P0SquareMass n h
  have hhpos : 0 < h := by positivity
  have hn : 0 < n := by obtain ⟨m, hm⟩ := he; omega
  have hnc : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh : h * ((n : ℝ) + 1) = 1 := div_mul_cancel₀ 1 (by positivity)
  obtain ⟨hg, hm⟩ := q1p0SquareEnvelopePressure_gauge he
    (q1p0SquareCenteredColumn n) (centeredColumn_sum n)
  change p ⬝ᵥ (Q *ᵥ p) = h * ∑ i, (q1p0SquareCenteredColumn n i) ^ 2 at hm
  rw [centeredColumn_sumSq] at hm
  have hm' : p ⬝ᵥ (Q *ᵥ p) = (n : ℝ) * ((n : ℝ) + 2) / 12 := by
    rw [hm]
    calc
      _ = (h * ((n : ℝ) + 1)) * ((n : ℝ) * ((n : ℝ) + 2) / 12) := by ring
      _ = _ := by rw [hh, one_mul]
  have hmass : 0 < p ⬝ᵥ (Q *ᵥ p) := by rw [hm']; positivity
  refine ⟨hg, ?_, ?_⟩
  · intro hp
    change p = 0 at hp
    rw [hp, zero_dotProduct] at hmass
    exact lt_irrefl _ hmass
  · change (p ⬝ᵥ (S *ᵥ p)) / (p ⬝ᵥ (Q *ᵥ p)) ≤ 9 * h ^ 2
    rw [div_le_iff₀ hmass, hm']
    have hb := q1p0SquareEnvelopePressure_schur_le (q1p0SquareCenteredColumn n)
    rw [centeredColumn_jumpSq_sum] at hb
    have hl : 1 ≤ h * ((n : ℝ) + 2) := by linarith only [hh, hhpos]
    exact hb.trans (calc
      _ = ((3 / 4 : ℝ) * h * (n : ℝ)) * 1 := by ring
      _ ≤ ((3 / 4 : ℝ) * h * (n : ℝ)) * (h * ((n : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by ring)

set_option maxHeartbeats 850000 in
-- The physical linear envelope is a positive-gauge test for the lowest pencil eigenvalue.
/-- **Remark 3.31** has the sharper upper bound $9h^2$ on the least
positive square-grid Schur eigenvalue and effective condition at least
$1/(96h^2)$. -/
theorem remark_3_31_square_quadratic_condition {n m : ℕ} (hn : n + 1 = m + m) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    let S := stokesPressureSchur (stokesQ1P0SquareVelocity n) (stokesQ1P0SquareDivergence n h)
    let Q := stokesQ1P0SquareMass n h
    ∃ μ Λ : ℝ,
      IsLeast {t : ℝ | t ∈ pencilSpectrum S Q ∧ 0 < t} μ ∧
        Λ ∈ pencilSpectrum S Q ∧ μ ≤ 9 * h ^ 2 ∧ 3 / 32 ≤ Λ ∧
        1 / (96 * h ^ 2) ≤ Λ / μ := by
  let h : ℝ := 1 / ((n : ℝ) + 1)
  let A := stokesQ1P0SquareVelocity n
  let B := stokesQ1P0SquareDivergence n h
  let S := stokesPressureSchur A B
  let Q := stokesQ1P0SquareMass n h
  have hh : 0 < h := by positivity
  obtain ⟨_, Λ, _, hΛspec, _, hΛ, _⟩ := remark_3_31_square_condition hn
  obtain ⟨μ, hμ, hmin⟩ := stokesSchurGauge_leastPositive
    (stokesPressureSchur_posSemidef (squareVelocity_posDef n) B) (squareMass_posDef n hh)
    ⟨Λ, hΛspec, (by norm_num : 0 < (3 / 32 : ℝ)).trans_le hΛ⟩
  obtain ⟨hp, hp₀, hquot⟩ := q1p0SquareLinearEnvelope_rayleigh (n := n) ⟨m, hn⟩
  have hupper : μ ≤ 9 * h ^ 2 := (hmin.2 ⟨_, hp, hp₀, rfl⟩).trans hquot
  refine ⟨μ, Λ, hμ, hΛspec, hupper, hΛ, ?_⟩
  have hμpos : 0 < μ := hμ.1.2
  calc
    _ = (3 / 32 : ℝ) / (9 * h ^ 2) := by ring
    _ ≤ (3 / 32 : ℝ) / μ :=
      div_le_div_of_nonneg_left (by norm_num) hμpos hupper
    _ ≤ Λ / μ := div_le_div_of_nonneg_right hΛ hμpos.le


/-- The alternating pressure envelope as a linear map into cell coefficients. -/
def q1p0SquareEnvelopeLinear (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] Cells n → ℝ where
  toFun := q1p0SquareEnvelopePressure
  map_add' u v := by
    funext i
    simp [q1p0SquareEnvelopePressure, mul_add]
  map_smul' t u := by
    funext i
    simp [q1p0SquareEnvelopePressure, mul_left_comm]

/-- The envelope map preserves the amplitude dimension. -/
theorem q1p0SquareEnvelopeLinear_injective (n : ℕ) :
    Function.Injective (q1p0SquareEnvelopeLinear n) := by
  intro u v h
  funext i
  have hv := congrFun h (i, 0)
  change q1p0CartesianCheckerboard n n (i, 0) * u i =
    q1p0CartesianCheckerboard n n (i, 0) * v i at hv
  exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))) hv

/-- The enclosed square-grid Schur kernel has exactly two independent pressure directions. -/
theorem stokesQ1P0SquareSchur_kernel_finrank {n : ℕ} (hn : n ≠ 0) {h : ℝ} (hh : h ≠ 0) :
    let S := stokesPressureSchur (stokesQ1P0SquareVelocity n) (stokesQ1P0SquareDivergence n h)
    Module.finrank ℝ (LinearMap.ker S.mulVecLin) = 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let n := r + 1
  let A := stokesQ1P0SquareVelocity n
  let B := stokesQ1P0SquareDivergence n h
  let S := stokesPressureSchur A B
  let c := q1p0CartesianCheckerboard n n
  let F : (ℝ × ℝ) →ₗ[ℝ] Cells n → ℝ :=
    { toFun := fun t i => t.1 + t.2 * c i
      map_add' := fun x y => by
        funext i
        change x.1 + y.1 + (x.2 + y.2) * c i = (x.1 + x.2 * c i) + (y.1 + y.2 * c i)
        ring
      map_smul' := fun a t => by
        funext i
        change a * t.1 + (a * t.2) * c i = a * (t.1 + t.2 * c i)
        ring }
  have hc₀ : c (0, 0) = 1 := by norm_num [c, q1p0CartesianCheckerboard]
  have hc₁ : c (1, 0) = -1 := by norm_num [c, q1p0CartesianCheckerboard, n]
  have hfinj : Function.Injective F := by
    intro x y hx
    have ha := congrFun hx (0, 0)
    have hb := congrFun hx (1, 0)
    change x.1 + x.2 * c (0, 0) = y.1 + y.2 * c (0, 0) at ha
    change x.1 + x.2 * c (1, 0) = y.1 + y.2 * c (1, 0) at hb
    rw [hc₀] at ha
    rw [hc₁] at hb
    exact Prod.ext (by linarith) (by linarith)
  have hT (q : Cells n → ℝ) :
      S *ᵥ q = 0 ↔ q1p0CartesianPressureTranspose h h q = 0 := by
    rw [stokesPressureSchur_mulVec_eq_zero_iff (squareVelocity_posDef n)]
    constructor
    · intro hq
      funext ij a
      have hz := congrFun hq ⟨a, ij⟩
      change ((stokesQ1P0SquareDivergence n h)ᵀ *ᵥ q) ⟨a, ij⟩ = 0 at hz
      rwa [squareDivergence_transpose, neg_eq_zero] at hz
    · intro hq
      funext ai
      change ((stokesQ1P0SquareDivergence n h)ᵀ *ᵥ q) ai = 0
      rw [squareDivergence_transpose, hq, Pi.zero_apply, Pi.zero_apply, neg_zero]
  have hker : LinearMap.range F = LinearMap.ker S.mulVecLin := by
    ext q
    change (∃ t, F t = q) ↔ S *ᵥ q = 0
    rw [hT, q1p0CartesianPressureTranspose_kernel (nx := r) (ny := r) hh hh]
    constructor
    · rintro ⟨t, rfl⟩ i j
      change t.1 + t.2 * c (i, j) =
        ((t.1 + t.2 * c (0, 0)) + (t.1 + t.2 * c (1, 0))) / 2 +
          ((t.1 + t.2 * c (0, 0)) - (t.1 + t.2 * c (1, 0))) / 2 * c (i, j)
      rw [hc₀, hc₁]
      ring
    · intro hq
      refine ⟨((q (0, 0) + q (1, 0)) / 2, (q (0, 0) - q (1, 0)) / 2), ?_⟩
      funext ij
      exact (hq ij.1 ij.2).symm
  change Module.finrank ℝ (LinearMap.ker S.mulVecLin) = 2
  rw [← hker, LinearMap.finrank_range_of_inj hfinj, Module.finrank_prod]
  simp

set_option maxHeartbeats 2200000 in
-- The trial subspace includes the two exact pressure kernel directions.
/-- A low-energy column-amplitude subspace gives a min–max trial
subspace of the same dimension in the positive pressure gauge. Adding the
two exact kernel modes bounds the associated full-pencil eigenvalue. -/
theorem q1p0SquareEnvelopePressure_minmax {n : ℕ} (he : Even (n + 1))
    (E : Submodule ℝ (Fin (n + 1) → ℝ)) {L : ℝ} (hL : 0 ≤ L)
    (hmean : ∀ f ∈ E, ∑ i, f i = 0)
    (hjumps : ∀ f ∈ E, (∑ i : Fin n, (f i.castSucc - f i.succ) ^ 2) ≤
      L * ∑ i, (f i) ^ 2) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    let B := stokesQ1P0SquareDivergence n h
    let hs := stokesPressureSchur_posSemidef (squareVelocity_posDef n) B
    let hq := squareMass_posDef n (by positivity : 0 < h)
    ∃ i : Fin (Fintype.card (Cells n)),
      i.val + (Module.finrank ℝ E + 2) = Fintype.card (Cells n) ∧
        pencilEigenvalues hs.1 hq i ≤ (3 / 4 : ℝ) * L := by
  let h : ℝ := 1 / ((n : ℝ) + 1)
  let A := stokesQ1P0SquareVelocity n
  let B := stokesQ1P0SquareDivergence n h
  let S := stokesPressureSchur A B
  let Q := stokesQ1P0SquareMass n h
  have hpos : 0 < h := by positivity
  have hn : n ≠ 0 := by obtain ⟨r, hr⟩ := he; omega
  have hS := stokesPressureSchur_posSemidef (squareVelocity_posDef n) B
  have hQ : Q.PosDef := squareMass_posDef n hpos
  let U := E.map (q1p0SquareEnvelopeLinear n)
  let K := LinearMap.ker S.mulVecLin
  have hU (p : Cells n → ℝ) (hp : p ∈ U) :
      p ∈ stokesSchurGauge S Q ∧ p ⬝ᵥ (S *ᵥ p) ≤ (3 / 4 : ℝ) * L * (p ⬝ᵥ (Q *ᵥ p)) := by
    obtain ⟨f, hf, rfl⟩ : ∃ f ∈ E, q1p0SquareEnvelopeLinear n f = p := hp
    let p := q1p0SquareEnvelopePressure f
    obtain ⟨hg, hm⟩ := q1p0SquareEnvelopePressure_gauge he f (hmean f hf)
    change p ⬝ᵥ (Q *ᵥ p) = h * ∑ i, (f i) ^ 2 at hm
    refine ⟨hg, ?_⟩
    change p ⬝ᵥ (S *ᵥ p) ≤ (3 / 4 : ℝ) * L * (p ⬝ᵥ (Q *ᵥ p))
    rw [hm]
    calc
      _ ≤ ((3 / 4 : ℝ) * h) * ∑ i : Fin n, (f i.castSucc - f i.succ) ^ 2 :=
        q1p0SquareEnvelopePressure_schur_le f
      _ ≤ ((3 / 4 : ℝ) * h) * (L * ∑ i, (f i) ^ 2) :=
        mul_le_mul_of_nonneg_left (hjumps f hf) (by positivity)
      _ = _ := by ring
  have hdis : Disjoint U K := by
    apply Submodule.disjoint_def.mpr
    intro p hpU hpK
    have hq := (mem_stokesSchurGauge S Q p).mp (hU p hpU).1 p hpK
    by_contra hp
    have hq' := hQ.dotProduct_mulVec_pos hp
    rw [star_trivial, hq] at hq'
    exact lt_irrefl _ hq'
  have hdimU : Module.finrank ℝ U = Module.finrank ℝ E := by
    let e := Submodule.equivMapOfInjective _ (q1p0SquareEnvelopeLinear_injective n) E
    exact e.finrank_eq.symm
  have hdimK : Module.finrank ℝ K = 2 :=
    stokesQ1P0SquareSchur_kernel_finrank hn hpos.ne'
  have hdim : Module.finrank ℝ (U ⊔ K : Submodule ℝ (Cells n → ℝ)) = Module.finrank ℝ E + 2 := by
    have hd := Submodule.finrank_sup_add_finrank_inf_eq U K
    rw [hdis.eq_bot, finrank_bot, add_zero, hdimU, hdimK] at hd
    exact hd
  have hcard : Module.finrank ℝ E + 2 ≤ Fintype.card (Cells n) := by
    have hle := Submodule.finrank_le (U ⊔ K)
    rw [hdim] at hle
    simpa [Module.finrank_pi_fintype] using hle
  let idx : Fin (Fintype.card (Cells n)) :=
    ⟨Fintype.card (Cells n) - (Module.finrank ℝ E + 2), by omega⟩
  refine ⟨idx, by dsimp [idx]; omega, (isLeast_pencilEigenvalues hS.1 hQ idx).2 ?_⟩
  refine ⟨U ⊔ K, by dsimp [idx]; omega, ?_⟩
  intro p hp hp₀
  have hpositive : 0 < p ⬝ᵥ (Q *ᵥ p) := by simpa using hQ.dotProduct_mulVec_pos hp₀
  obtain ⟨u, hu, k, hk, rfl⟩ := Submodule.mem_sup.mp hp
  have hkS : S *ᵥ k = 0 := hk
  have hexchange (A : Matrix (Cells n) (Cells n) ℝ) (x y : Cells n → ℝ) :
      x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_comm _ y]
    simpa only [transpose_transpose] using dotProduct_transpose_mulVec Aᵀ x y
  have hSq : (u + k) ⬝ᵥ (S *ᵥ (u + k)) = u ⬝ᵥ (S *ᵥ u) := by
    rw [mulVec_add, hkS, add_zero, add_dotProduct, hexchange S k u,
      (isHermitian_iff_isSymm.mp hS.1).eq, hkS, zero_dotProduct, add_zero]
  have huQ : k ⬝ᵥ (Q *ᵥ u) = 0 := (mem_stokesSchurGauge S Q u).mp (hU u hu).1 k hkS
  have hkQ : u ⬝ᵥ (Q *ᵥ k) = 0 := by
    rw [hexchange Q u k, hQ.isSymm.eq, dotProduct_comm, huQ]
  have hQn : 0 ≤ k ⬝ᵥ (Q *ᵥ k) := by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg k
  have hQq : u ⬝ᵥ (Q *ᵥ u) ≤ (u + k) ⬝ᵥ (Q *ᵥ (u + k)) := by
    simp only [mulVec_add, add_dotProduct, dotProduct_add, huQ, hkQ, add_zero, zero_add]
    linarith
  simp only [star_trivial, RCLike.re_to_real]
  rw [div_le_iff₀ hpositive, hSq]
  exact (hU u hu).2.trans (mul_le_mul_of_nonneg_left hQq (by positivity))


private def columnBlockIndex {n k m : ℕ} (h : n + 1 = k * m) (i : Fin (n + 1)) : Fin k :=
  (finProdFinEquiv.symm (Fin.cast h i)).1

private def columnBlockMap {n k m : ℕ} (h : n + 1 = k * m) :
    (Fin k → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ where
  toFun f i := f (columnBlockIndex h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem columnBlockMap_injective {n k m : ℕ} (h : n + 1 = k * m) (hm : 0 < m) :
    Function.Injective (columnBlockMap h) := by
  intro f g hfg
  funext j
  have h := congrFun hfg (Fin.cast h.symm (finProdFinEquiv (j, ⟨0, hm⟩)))
  change f (finProdFinEquiv.symm (Fin.cast _ (Fin.cast _ (finProdFinEquiv (j, ⟨0, hm⟩))))).1 =
    g (finProdFinEquiv.symm (Fin.cast _ (Fin.cast _ (finProdFinEquiv (j, ⟨0, hm⟩))))).1 at h
  simpa using h

private theorem columnBlock_sum {n k m : ℕ} (h : n + 1 = k * m) (g : Fin k → ℝ) :
    ∑ i : Fin (n + 1), g (columnBlockIndex h i) = (m : ℝ) * ∑ j, g j := by
  let e : Fin (n + 1) ≃ Fin k × Fin m := (finCongr h).trans finProdFinEquiv.symm
  change ∑ i : Fin (n + 1), g (e i).1 = _
  rw [Equiv.sum_comp e (fun j => g j.1), Fintype.sum_prod_type]
  simp [← Finset.mul_sum, nsmul_eq_mul]

set_option maxHeartbeats 1900000 in
-- Only the transitions between adjacent equal-width blocks can contribute jumps.
private theorem columnBlock_jumpSq_sum_le {n k m : ℕ} (h : n + 1 = k * m)
    (g : Fin k → ℝ) :
    let f := columnBlockMap h g
    (∑ i : Fin n, (f i.castSucc - f i.succ) ^ 2) ≤ 4 * ∑ j, (g j) ^ 2 := by
  classical
  let J := Finset.univ.filter fun i : Fin n => m ∣ i.val + 1
  let l (i : Fin n) := columnBlockIndex h i.castSucc
  let r (i : Fin n) := columnBlockIndex h i.succ
  have hin (i : Fin n) : i ∈ J ↔ m ∣ i.val + 1 := by simp [J]
  have hlv (i : Fin n) : (l i).val = i.val / m := rfl
  have hrv (i : Fin n) : (r i).val = (i.val + 1) / m := rfl
  have hstep (i : Fin n) (hi : i ∈ J) : (r i).val = (l i).val + 1 := by
    rw [hlv, hrv, Nat.succ_div_of_dvd ((hin i).mp hi)]
  have hjr : Set.InjOn r J := by
    intro i hi j hj hij
    have hd : (i.val + 1) / m = (j.val + 1) / m := by
      simpa only [hrv] using congrArg Fin.val hij
    have hleft := Nat.div_mul_cancel ((hin i).mp hi)
    have hright := Nat.div_mul_cancel ((hin j).mp hj)
    rw [hd] at hleft
    exact Fin.ext (Nat.succ.inj (hleft.symm.trans hright))
  have hjl : Set.InjOn l J := by
    intro i hi j hj hij
    have heb : r i = r j := by
      apply Fin.ext
      rw [hstep i hi, hstep j hj, hij]
    exact hjr hi hj heb
  have hz (i : Fin n) (hi : ¬ m ∣ i.val + 1) : l i = r i := by
    apply Fin.ext
    rw [hrv, hlv, Nat.succ_div_of_not_dvd hi]
  have hg (b : Fin n → Fin k) (hb : Set.InjOn b J) :
      (∑ i ∈ J, (g (b i)) ^ 2) ≤ ∑ j, (g j) ^ 2 := by
    rw [← Finset.sum_image (f := fun j : Fin k => (g j) ^ 2) (fun i hi j hj h => hb hi hj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  change (∑ i : Fin n, (g (l i) - g (r i)) ^ 2) ≤ 4 * ∑ j, (g j) ^ 2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => m ∣ i.val + 1)]
  rw [show (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ m ∣ i.val + 1),
      (g (l i) - g (r i)) ^ 2) = 0 by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hz i (Finset.mem_filter.mp hi).2, sub_self, zero_pow (by decide)]]
  rw [add_zero]
  change (∑ i ∈ J, (g (l i) - g (r i)) ^ 2) ≤ _
  calc
    _ ≤ ∑ i ∈ J, (2 * (g (l i)) ^ 2 + 2 * (g (r i)) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith only [sq_nonneg (g (l i) + g (r i))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [hg l hjl, hg r hjr]

private def blockSum (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∑ j, g j
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c g := by simp [Finset.mul_sum]

private theorem blockSum_ker_finrank {k : ℕ} (hk : 0 < k) :
    Module.finrank ℝ (LinearMap.ker (blockSum k)) = k - 1 := by
  have hsurj : Function.Surjective (blockSum k) := by
    intro c
    refine ⟨fun _ => c / (k : ℝ), ?_⟩
    have hk₀ : (k : ℝ) ≠ 0 := by positivity
    simp [blockSum, nsmul_eq_mul, div_eq_mul_inv, hk₀, mul_left_comm]
  have hd := LinearMap.finrank_range_add_finrank_ker (blockSum k)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hd
  simp at hd
  omega

set_option maxHeartbeats 1600000 in
-- The trial space has one arbitrary amplitude per block and one mean-zero condition.
/-- On an even square grid of $k$ blocks each having $m$ columns, the
Schur eigenvalue at the descending index for the bottom $k+1$ eigenvalues
is at most $3/m$. The bottom two eigenvalues are the exact null modes. -/
theorem q1p0Square_blockEnvelope_lowEigenvalue {n k m : ℕ}
    (he : Even (n + 1)) (hgrid : n + 1 = k * m) (hk : 0 < k) (hm : 0 < m) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    let B := stokesQ1P0SquareDivergence n h
    let hs := stokesPressureSchur_posSemidef (squareVelocity_posDef n) B
    let hq := squareMass_posDef n (by positivity : 0 < h)
    ∃ i : Fin (Fintype.card (Cells n)),
      i.val + (k + 1) = Fintype.card (Cells n) ∧
        pencilEigenvalues hs.1 hq i ≤ 3 / (m : ℝ) := by
  let E := (LinearMap.ker (blockSum k)).map (columnBlockMap hgrid)
  have hdim : Module.finrank ℝ E = k - 1 :=
    (Submodule.equivMapOfInjective _ (columnBlockMap_injective hgrid hm) _).finrank_eq.symm.trans
      (blockSum_ker_finrank hk)
  have hmean (f : Fin (n + 1) → ℝ) (hf : f ∈ E) : ∑ i, f i = 0 := by
    obtain ⟨g, hg, rfl⟩ : ∃ g ∈ LinearMap.ker (blockSum k), columnBlockMap hgrid g = f := hf
    change ∑ i, g (columnBlockIndex hgrid i) = 0
    change ∑ j, g j = 0 at hg
    rw [columnBlock_sum, hg, mul_zero]
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hdiff (f : Fin (n + 1) → ℝ) (hf : f ∈ E) :
      (∑ i : Fin n, (f i.castSucc - f i.succ) ^ 2) ≤
        (4 / (m : ℝ)) * ∑ i, (f i) ^ 2 := by
    obtain ⟨g, _, rfl⟩ : ∃ g ∈ LinearMap.ker (blockSum k), columnBlockMap hgrid g = f := hf
    have hs : (∑ i, ((columnBlockMap hgrid g) i) ^ 2) = (m : ℝ) * ∑ j, (g j) ^ 2 :=
      columnBlock_sum hgrid (fun j => (g j) ^ 2)
    rw [hs, ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
    exact columnBlock_jumpSq_sum_le hgrid g
  obtain ⟨i, hi, hbound⟩ := q1p0SquareEnvelopePressure_minmax he E
    (show 0 ≤ (4 / (m : ℝ)) by positivity) hmean hdiff
  rw [hdim] at hi
  refine ⟨i, by omega, hbound.trans_eq ?_⟩
  ring


/-- Four equal-width column blocks admit a mean-zero envelope supported
on the first two blocks and with bounded squared jump energy. -/
theorem exists_q1p0SquareOutletEnvelope {n m : ℕ} (hgrid : n + 1 = 4 * m) (hm : 0 < m) :
    ∃ f : Fin (n + 1) → ℝ, f (Fin.last n) = 0 ∧ (∑ i, f i) = 0 ∧
      (∑ i, (f i) ^ 2) = 2 * (m : ℝ) ∧
      (∑ i : Fin n, (f i.castSucc - f i.succ) ^ 2) ≤ 8 := by
  let a : Fin 4 → ℝ := ![1, -1, 0, 0]
  let f := columnBlockMap hgrid a
  have ha : ∑ j, a j = 0 := by norm_num [a, Fin.sum_univ_four]
  have ha2 : ∑ j, (a j) ^ 2 = 2 := by norm_num [a, Fin.sum_univ_four]
  have hindex : (columnBlockIndex hgrid (Fin.last n)) = 3 := by
    apply Fin.ext
    change n / m = 3
    have hupper : n / m < 4 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
    have hlower : 3 ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
    omega
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · change a (columnBlockIndex hgrid (Fin.last n)) = 0
    rw [hindex]
    rfl
  · change ∑ i, a (columnBlockIndex hgrid i) = 0
    rw [columnBlock_sum, ha, mul_zero]
  · change ∑ i, (a (columnBlockIndex hgrid i)) ^ 2 = 2 * (m : ℝ)
    rw [columnBlock_sum hgrid (fun j => (a j) ^ 2), ha2, mul_comm]
  · have h := columnBlock_jumpSq_sum_le hgrid a
    change (∑ i : Fin n, (f i.castSucc - f i.succ) ^ 2) ≤ 4 * ∑ j, (a j) ^ 2 at h
    rw [ha2] at h
    norm_num at h
    exact h


private def appendZeroBlock (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] Fin (k + 1) → ℝ where
  toFun f := Fin.lastCases 0 f
  map_add' f g := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' a f := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

private theorem appendZeroBlock_injective (k : ℕ) : Function.Injective (appendZeroBlock k) := by
  intro f g h
  funext i
  have he := congrFun h i.castSucc
  simpa [appendZeroBlock] using he

set_option maxHeartbeats 1300000 in
-- The zero block lies next to the outlet, and the first k amplitudes satisfy one mean constraint.
/-- Equal-width columns admit a low-jump amplitude space of dimension
$k-1$ on $k+1$ blocks, with zero pressure in the entire final block. -/
theorem exists_q1p0SquareOutletEnvelopeSubspace {n k m : ℕ}
    (hgrid : n + 1 = (k + 1) * m) (hk : 0 < k) (hm : 0 < m) :
    ∃ E : Submodule ℝ (Fin (n + 1) → ℝ),
      Module.finrank ℝ E = k - 1 ∧
      ∀ f ∈ E, f (Fin.last n) = 0 ∧ (∑ i, f i) = 0 ∧
        (∑ i : Fin n, (f i.castSucc - f i.succ) ^ 2) ≤ (4 / (m : ℝ)) * ∑ i, (f i) ^ 2 := by
  let L := (columnBlockMap hgrid).comp (appendZeroBlock k)
  let E := (LinearMap.ker (blockSum k)).map L
  have hinj : Function.Injective L :=
    (columnBlockMap_injective hgrid hm).comp (appendZeroBlock_injective k)
  let e := Submodule.equivMapOfInjective L hinj (LinearMap.ker (blockSum k))
  have hdim : Module.finrank ℝ E = k - 1 :=
    e.finrank_eq.symm.trans (blockSum_ker_finrank hk)
  have hindex : columnBlockIndex hgrid (Fin.last n) = Fin.last k := by
    apply Fin.ext
    change n / m = k
    have hplus : k * m + m = n + 1 := by rw [hgrid, Nat.succ_mul]
    have hupper : n / m < k + 1 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
    have hlower : k ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
    omega
  refine ⟨E, hdim, ?_⟩
  intro f hf
  obtain ⟨g, hg, rfl⟩ : ∃ g ∈ LinearMap.ker (blockSum k), L g = f := hf
  let a := appendZeroBlock k g
  have ha : ∑ j, a j = 0 := by
    change ∑ j, g j = 0 at hg
    rw [Fin.sum_univ_castSucc]
    simpa [a, appendZeroBlock] using hg
  refine ⟨?_, ?_, ?_⟩
  · change a (columnBlockIndex hgrid (Fin.last n)) = 0
    simp [hindex, a, appendZeroBlock]
  · change ∑ i, a (columnBlockIndex hgrid i) = 0
    rw [columnBlock_sum, ha, mul_zero]
  · have hs : (∑ i, ((columnBlockMap hgrid a) i) ^ 2) = (m : ℝ) * ∑ j, (a j) ^ 2 :=
      columnBlock_sum hgrid (fun j => (a j) ^ 2)
    have hm' : (m : ℝ) ≠ 0 := by positivity
    change (∑ i : Fin n, ((columnBlockMap hgrid a) i.castSucc -
      (columnBlockMap hgrid a) i.succ) ^ 2) ≤ (4 / (m : ℝ)) * ∑ i, ((columnBlockMap hgrid a) i) ^ 2
    rw [hs, ← mul_assoc, div_mul_cancel₀ _ hm']
    exact columnBlock_jumpSq_sum_le hgrid a

end

end ElmanSilvesterWathen.Chapter03
