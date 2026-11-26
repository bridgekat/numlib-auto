/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCartesianOutletEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCartesianOutletPressure
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCartesianPressureDecay

/-! # A checkerboard envelope estimate with mixed Cartesian traces -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Matrix SobolevMultiIndex TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2

private theorem alternating_full_column_pairing {n : ℕ} (u : Fin (n + 2) → ℝ)
    (hl : u 0 = 0) (hr : u (Fin.last (n + 1)) = 0) :
    (∑ e : Fin (n + 1), (-1 : ℝ) ^ e.val * (u e.succ - u e.castSucc)) =
      2 * ∑ j : Fin n, (-1 : ℝ) ^ j.val * u j.succ.castSucc := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (fun e : Fin (n + 1) => (-1 : ℝ) ^ e.val * u e.succ),
    Fin.sum_univ_succ (fun e : Fin (n + 1) => (-1 : ℝ) ^ e.val * u e.castSucc)]
  have h (j : Fin n) : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
  simp only [Fin.succ_last, Fin.castSucc_zero, hl, hr, mul_zero, add_zero, zero_add,
    Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib,
    sub_neg_eq_add, two_mul, h]

private theorem sign_sq (m : ℕ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem alternating_full_column_sq_le {n : ℕ} (u : Fin (n + 2) → ℝ)
    (hl : u 0 = 0) (hr : u (Fin.last (n + 1)) = 0) :
    (∑ j : Fin n, (-1 : ℝ) ^ j.val * u j.succ.castSucc) ^ 2 ≤
      ((n : ℝ) + 1) / 4 * ∑ e : Fin (n + 1), (u e.succ - u e.castSucc) ^ 2 := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (fun e : Fin (n + 1) => (-1 : ℝ) ^ e.val) (fun e => u e.succ - u e.castSucc)
  simp only [sign_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one,
    Nat.cast_add, Nat.cast_one, alternating_full_column_pairing u hl hr] at hs
  nlinarith only [hs]

/-- Rectangular checkerboard pressure with a scalar amplitude on each column. -/
def q1p0CartesianColumnEnvelopePressure {nx ny : ℕ} (f : Fin (nx + 1) → ℝ)
    (p : Fin (nx + 1) × Fin (ny + 1)) : ℝ :=
  q1p0CartesianCheckerboard nx ny p * f p.1

private theorem localized_envelope_row {nx ny : ℕ} (hx hy : ℝ) (f : Fin (nx + 1) → ℝ)
    (i : Fin nx) (j : Fin ny) :
    q1p0CartesianPressureTranspose hx hy (q1p0CartesianColumnEnvelopePressure f) (i, j) 0 = 0 ∧
      q1p0CartesianPressureTranspose hx hy (q1p0CartesianColumnEnvelopePressure f) (i, j) 1 =
        hx * ((-1 : ℝ) ^ i.val * (-1) ^ j.val) * (f i.castSucc - f i.succ) := by
  constructor
  · simp only [q1p0CartesianPressureTranspose, q1p0CartesianColumnEnvelopePressure,
      q1p0CartesianCheckerboard, Matrix.cons_val_zero, pow_add, pow_one,
      Fin.val_castSucc, Fin.val_succ, mul_neg, mul_one]
    ring
  · simp only [q1p0CartesianPressureTranspose, q1p0CartesianColumnEnvelopePressure,
      q1p0CartesianCheckerboard, Matrix.cons_val_one, Matrix.cons_val_zero, pow_add, pow_one,
      Fin.val_castSucc, Fin.val_succ, mul_neg, mul_one]
    ring

set_option maxHeartbeats 2200000 in
-- Apply two finite Cauchy–Schwarz inequalities and the physical assembled edge-energy bound.
/-- A checkerboard pressure whose column envelope is zero at the free
outlet satisfies the physical mixed work estimate in the squared gradient
energy of the vertical velocity component. -/
theorem stokesQ1P0CartesianOutletEnvelope_work_sq_le_rectangular
    {D : Opens V} {nx ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (Fin (nx + 1) × Fin (ny + 1)))
    (R : PoissonRectangleSideRefinement M) (P : Fin (nx + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (nx + 2) × Fin (ny + 2) => P z.1 z.2))
    {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy)
    (hw : ∀ i, (M.cells i).width = hx) (hh : ∀ i, (M.cells i).height = hy)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (f : Fin (nx + 1) → ℝ) (hf : f (Fin.last nx) = 0) (v : Fin 2 → V → ℝ)
    (hleft : ∀ a j, v a (P 0 j) = 0)
    (hwall : ∀ a i, v a (P i 0) = 0 ∧ v a (P i (Fin.last (ny + 1))) = 0) :
    (stokesPressureForm D (stokesRectanglePZeroExpansion M (q1p0CartesianColumnEnvelopePressure f))
      (WithLp.toLp 2 fun k => M.q1Interp (v k))) ^ 2 ≤
      ((3 / 2 : ℝ) * (hx * hy * ((ny : ℝ) + 1))) * (∑ i : Fin nx, (f i.castSucc - f i.succ) ^ 2) *
        gradNorm (M.q1Interp (v 1)) ^ 2 := by
  let K := gradNorm (M.q1Interp (v 1)) ^ 2
  let p := q1p0CartesianColumnEnvelopePressure (ny := ny) f
  let u (i : Fin nx) (j : Fin (ny + 2)) := v 1 (P i.succ.castSucc j)
  let a (i : Fin nx) := (f i.castSucc - f i.succ) * (-1 : ℝ) ^ i.val
  let b (i : Fin nx) := ∑ j : Fin ny, (-1 : ℝ) ^ j.val * u i j.succ.castSucc
  let E (i : Fin nx) := ∑ e : Fin (ny + 1), (u i e.succ - u i e.castSucc) ^ 2
  let Q := ∑ i : Fin nx, (f i.castSucc - f i.succ) ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp (j : Fin (ny + 1)) : p (Fin.last nx, j) = 0 := by
    simp [p, q1p0CartesianColumnEnvelopePressure, hf]
  have hrow (i : Fin nx) (j : Fin ny) :
      (∑ k : Fin 2, q1p0CartesianPressureTranspose hx hy p (i, j) k *
        v k (P i.succ.castSucc j.succ.castSucc)) =
        hx * (a i * ((-1 : ℝ) ^ j.val * u i j.succ.castSucc)) := by
    have he := localized_envelope_row hx hy f i j
    rw [Fin.sum_univ_two, he.1, he.2]
    unfold a u
    ring
  have hwork := stokesQ1P0CartesianOutletPressureForm_eq_stencil M R P hP hw hh hcorner p hp
    v hleft hwall
  change (stokesPressureForm D (stokesRectanglePZeroExpansion M p)
    (WithLp.toLp 2 fun k => M.q1Interp (v k))) ^ 2 ≤
      ((3 / 2 : ℝ) * (hx * hy * ((ny : ℝ) + 1))) * Q * K
  rw [hwork]
  change (∑ i : Fin nx, ∑ j : Fin ny, ∑ k : Fin 2,
    q1p0CartesianPressureTranspose hx hy p (i, j) k * v k (P i.succ.castSucc j.succ.castSucc)) ^ 2
      ≤ ((3 / 2 : ℝ) * (hx * hy * ((ny : ℝ) + 1))) * Q * K
  simp_rw [hrow, ← Finset.mul_sum]
  change (hx * ∑ i, a i * b i) ^ 2 ≤ ((3 / 2 : ℝ) * (hx * hy * ((ny : ℝ) + 1))) * Q * K
  rw [mul_pow]
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) a b
  have ha (i : Fin nx) : (a i) ^ 2 = (f i.castSucc - f i.succ) ^ 2 := by
    simp only [a, mul_pow, sign_sq, mul_one]
  simp_rw [ha] at hC
  have hb : (∑ i, (b i) ^ 2) ≤ ((ny : ℝ) + 1) / 4 * ∑ i, E i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => alternating_full_column_sq_le _ (hwall 1 _).1 (hwall 1 _).2
  have hE : (hx / hy / 6) * (∑ i, E i) ≤ K :=
    stokesQ1PCartesian_interiorVerticalEnergy_le_rectangular M P hw hh hcorner (v 1)
  calc
    _ ≤ hx ^ 2 * (Q * (∑ i, (b i) ^ 2)) := mul_le_mul_of_nonneg_left hC (sq_nonneg _)
    _ ≤ hx ^ 2 * (Q * (((ny : ℝ) + 1) / 4 * ∑ i, E i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hQ) (sq_nonneg _)
    _ = ((3 / 2 : ℝ) * (hx * hy * ((ny : ℝ) + 1))) * Q *
        ((hx / hy / 6) * ∑ i, E i) := by
      field_simp [hypos.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)


/-- In the unit-square specialization the area factor is the common mesh width. -/
theorem stokesQ1P0CartesianOutletEnvelope_work_sq_le
    {D : Opens V} {n : ℕ}
    (M : PoissonRectangleQ1Mesh D (Fin (n + 1) × Fin (n + 1)))
    (R : PoissonRectangleSideRefinement M) (P : Fin (n + 2) → Fin (n + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (n + 2) => P z.1 z.2))
    (hw : ∀ i, (M.cells i).width = 1 / ((n : ℝ) + 1))
    (hh : ∀ i, (M.cells i).height = 1 / ((n : ℝ) + 1))
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (f : Fin (n + 1) → ℝ) (hf : f (Fin.last n) = 0) (v : Fin 2 → V → ℝ)
    (hleft : ∀ a j, v a (P 0 j) = 0)
    (hwall : ∀ a i, v a (P i 0) = 0 ∧ v a (P i (Fin.last (n + 1))) = 0) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    (stokesPressureForm D (stokesRectanglePZeroExpansion M (q1p0SquareEnvelopePressure f))
      (WithLp.toLp 2 fun k => M.q1Interp (v k))) ^ 2 ≤
      ((3 / 2 : ℝ) * h) * (∑ i : Fin n, (f i.castSucc - f i.succ) ^ 2) *
        gradNorm (M.q1Interp (v 1)) ^ 2 := by
  let h : ℝ := 1 / ((n : ℝ) + 1)
  have hh₀ : 0 < h := by positivity
  have hwidth : h * ((n : ℝ) + 1) = 1 := div_mul_cancel₀ 1 (by positivity)
  have hcoef : h * h * ((n : ℝ) + 1) = h := by rw [mul_assoc, hwidth, mul_one]
  have hrect := stokesQ1P0CartesianOutletEnvelope_work_sq_le_rectangular
    M R P hP hh₀ hh₀ hw hh hcorner f hf v hleft hwall
  rw [hcoef] at hrect
  exact hrect


set_option maxHeartbeats 1600000 in
-- Convert the exact scalar-mass normalization to the physical pressure norm.
/-- An actual nonzero cellwise pressure on a fitted square mesh with one
free side has a squared divergence pairing of order $h$ in physical
gradient energy. The pressure is orthogonal to the full enclosed kernel
and vanishes on all cells touching the free side. -/
theorem stokesQ1P0CartesianOutlet_smallPressureWork
    {D : Opens V} {n m : ℕ} (hgrid : n + 1 = 4 * m) (hm : 0 < m)
    (M : PoissonRectangleQ1Mesh D (Fin (n + 1) × Fin (n + 1)))
    (R : PoissonRectangleSideRefinement M) (P : Fin (n + 2) → Fin (n + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (n + 2) => P z.1 z.2))
    (hw : ∀ i, (M.cells i).width = 1 / ((n : ℝ) + 1))
    (hh : ∀ i, (M.cells i).height = 1 / ((n : ℝ) + 1))
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    let A := stokesQ1P0SquareVelocity n
    let B := stokesQ1P0SquareDivergence n h
    let Q := stokesQ1P0SquareMass n h
    ∃ p : Fin (n + 1) × Fin (n + 1) → ℝ,
      p ∈ stokesSchurGauge (stokesPressureSchur A B) Q ∧
      ‖stokesRectanglePZeroExpansion M p‖ ^ 2 = 1 / 2 ∧
      (∀ j, p (Fin.last n, j) = 0) ∧
      ∀ (v : Fin 2 → V → ℝ), (∀ a j, v a (P 0 j) = 0) →
        (∀ a i, v a (P i 0) = 0 ∧ v a (P i (Fin.last (n + 1))) = 0) →
        (stokesPressureForm D (stokesRectanglePZeroExpansion M p)
          (WithLp.toLp 2 fun k => M.q1Interp (v k))) ^ 2 ≤
          24 * h * ‖stokesRectanglePZeroExpansion M p‖ ^ 2 * gradNorm (M.q1Interp (v 1)) ^ 2 := by
  let h : ℝ := 1 / ((n : ℝ) + 1)
  let Q := stokesQ1P0SquareMass n h
  obtain ⟨f, hf, hf0, hsq, hjump⟩ := exists_q1p0SquareOutletEnvelope hgrid hm
  let p := q1p0SquareEnvelopePressure f
  have he : Even (n + 1) := ⟨2 * m, by omega⟩
  obtain ⟨hg, hmass⟩ := q1p0SquareEnvelopePressure_gauge he f hf0
  change p ⬝ᵥ (Q *ᵥ p) = h * ∑ i, (f i) ^ 2 at hmass
  rw [hsq] at hmass
  have hscale : h * (2 * (m : ℝ)) = 1 / 2 := by
    have hN : (n : ℝ) + 1 = 4 * (m : ℝ) := by exact_mod_cast hgrid
    have hp : 0 < (m : ℝ) := by exact_mod_cast hm
    unfold h
    rw [hN]
    field_simp
    ring
  have hp : ‖stokesRectanglePZeroExpansion M p‖ ^ 2 = 1 / 2 := by
    rw [← stokesQ1P0SquareMass_physical M hw hh p]
    exact hmass.trans hscale
  refine ⟨p, hg, hp, ?_, ?_⟩
  · intro j
    simp [p, q1p0SquareEnvelopePressure, hf]
  · intro v hv₀ hv₁
    have hw₀ := stokesQ1P0CartesianOutletEnvelope_work_sq_le M R P hP hw hh hcorner f hf
      v hv₀ hv₁
    change _ ≤ 24 * h * ‖stokesRectanglePZeroExpansion M p‖ ^ 2 * gradNorm (M.q1Interp (v 1)) ^ 2
    rw [hp]
    refine hw₀.trans ?_
    have hh₀ : 0 ≤ (3 / 2 : ℝ) * h := by positivity
    calc
      _ ≤ ((3 / 2 : ℝ) * h) * 8 * gradNorm (M.q1Interp (v 1)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjump hh₀) (sq_nonneg _)
      _ = _ := by ring

end

end ElmanSilvesterWathen.Chapter03
