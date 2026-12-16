/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import NumlibSurface.Texts.Ye.Chapter08.Section02.ComparisonHessian

/-!
# Ye, Section 8.2.3: The sum of comparison radii

Lemma 8.8 of [ye1997interior] bounds the sum of the squared comparison radii.
The comparison Hessian increases by a rank-one update at each cut. Its log
determinant bounds the accumulated inverse quadratic forms, and its trace
bounds the final determinant.
-/

open Matrix
open scoped Matrix MatrixOrder

namespace Ye

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The comparison Hessian after the first `j` cut normals of a sequence. -/
noncomputable def prefixComparisonHessian (a : ℕ → m → ℝ) (j : ℕ) : Matrix m m ℝ :=
  cutComparisonHessian (fun i (t : Fin j) ↦ a t i)

private theorem prefixComparisonHessian_eq_sum (a : ℕ → m → ℝ) (j : ℕ) :
    prefixComparisonHessian a j =
      (8 : ℝ) • 1 +
        (Fintype.card m : ℝ)⁻¹ • (∑ t ∈ Finset.range j, vecMulVec (a t) (a t)) := by
  unfold prefixComparisonHessian cutComparisonHessian
  congr 1
  congr 1
  ext i l
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  exact Fin.sum_univ_eq_sum_range (fun t ↦ a t i * a t l) j

/-- The comparison Hessian before the first cut is $8I$. -/
@[simp] theorem prefixComparisonHessian_zero (a : ℕ → m → ℝ) :
    prefixComparisonHessian a 0 = (8 : ℝ) • 1 :=
  cutComparisonHessian_empty _

/-- Extending the prefix adds the scaled outer product of the next cut normal. -/
theorem prefixComparisonHessian_succ (a : ℕ → m → ℝ) (j : ℕ) :
    prefixComparisonHessian a (j + 1) =
      prefixComparisonHessian a j + (Fintype.card m : ℝ)⁻¹ • vecMulVec (a j) (a j) := by
  simp only [prefixComparisonHessian_eq_sum, Finset.sum_range_succ, smul_add, add_assoc]

/-- Every prefix comparison Hessian is positive definite. -/
theorem prefixComparisonHessian_posDef (a : ℕ → m → ℝ) (j : ℕ) :
    (prefixComparisonHessian a j).PosDef :=
  cutComparisonHessian_posDef _

private theorem eight_one_le_prefixComparisonHessian (a : ℕ → m → ℝ) (j : ℕ) :
    (8 : ℝ) • (1 : Matrix m m ℝ) ≤ prefixComparisonHessian a j := by
  rw [Matrix.le_iff, prefixComparisonHessian_eq_sum, add_sub_cancel_left]
  refine (Matrix.posSemidef_sum _ fun t _ ↦ ?_).smul (by positivity)
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (a t)

private theorem norm_sq_mul_eight_le_of_eight_one_le {B : Matrix m m ℝ}
    (hB : (8 : ℝ) • (1 : Matrix m m ℝ) ≤ B) (v : m → ℝ) :
    8 * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ m)‖ ^ 2 ≤ v ⬝ᵥ (B *ᵥ v) := by
  have h := (Matrix.le_iff.mp hB).dotProduct_mulVec_nonneg v
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, Matrix.dotProduct_self_eq_norm_sq] at h
  exact sub_nonneg.mp h

/-- The squared comparison radius in the direction of the next cut normal. -/
noncomputable def cutComparisonRadiusSq (a : ℕ → m → ℝ) (j : ℕ) : ℝ :=
  a j ⬝ᵥ ((prefixComparisonHessian a j)⁻¹ *ᵥ a j)

/-- A comparison radius has nonnegative square. -/
theorem cutComparisonRadiusSq_nonneg (a : ℕ → m → ℝ) (j : ℕ) :
    0 ≤ cutComparisonRadiusSq a j := by
  simpa only [cutComparisonRadiusSq, star_trivial] using
    (prefixComparisonHessian_posDef a j).inv.posSemidef.dotProduct_mulVec_nonneg (a j)

/-- A unit cut normal has squared comparison radius at most $1/8$. -/
theorem cutComparisonRadiusSq_le_eighth (a : ℕ → m → ℝ) (j : ℕ)
    (hunit : ‖(WithLp.toLp 2 (a j) : EuclideanSpace ℝ m)‖ = 1) :
    cutComparisonRadiusSq a j ≤ 1 / 8 := by
  let B := prefixComparisonHessian a j
  let u := B⁻¹ *ᵥ a j
  let r := ‖(WithLp.toLp 2 u : EuclideanSpace ℝ m)‖
  have hBu : B *ᵥ u = a j :=
    Matrix.mulVec_nonsing_inv_mulVec (prefixComparisonHessian_posDef a j).isUnit (a j)
  have hl := norm_sq_mul_eight_le_of_eight_one_le (eight_one_le_prefixComparisonHessian a j) u
  change 8 * r ^ 2 ≤ u ⬝ᵥ (B *ᵥ u) at hl
  rw [hBu, dotProduct_comm] at hl
  have hr := real_inner_le_norm (WithLp.toLp 2 (a j) : EuclideanSpace ℝ m)
    (WithLp.toLp 2 u : EuclideanSpace ℝ m)
  rw [hunit, one_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hr
  change a j ⬝ᵥ u ≤ r at hr
  refine hr.trans ?_
  by_contra! hgt
  have hpos : 0 < r := by linarith only [hgt]
  have hprod : r * (1 / 8) < r * r := mul_lt_mul_of_pos_left hgt hpos
  nlinarith only [hl, hr, hprod]

private theorem det_add_smul_outer {B : Matrix m m ℝ} (hB : B.PosDef) (w : m → ℝ) (c : ℝ) :
    (B + c • vecMulVec w w).det = B.det * (1 + c * (w ⬝ᵥ (B⁻¹ *ᵥ w))) := by
  let u := B⁻¹ *ᵥ w
  have hBu : B *ᵥ u = w := Matrix.mulVec_nonsing_inv_mulVec hB.isUnit w
  have hfactor : B + c • vecMulVec w w = B * (1 + c • vecMulVec u w) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_vecMulVec, hBu]
  rw [hfactor, Matrix.det_mul, ← Matrix.smul_vecMulVec, Matrix.vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]

/-- The determinant changes by the rank-one update factor for the next cut. -/
theorem prefixComparisonHessian_det_succ (a : ℕ → m → ℝ) (j : ℕ) :
    (prefixComparisonHessian a (j + 1)).det =
      (prefixComparisonHessian a j).det * (1 + cutComparisonRadiusSq a j / Fintype.card m) := by
  rw [prefixComparisonHessian_succ,
    det_add_smul_outer (prefixComparisonHessian_posDef a j), cutComparisonRadiusSq]
  rw [div_eq_inv_mul]

/-- The trace increases by the reciprocal dimension for each unit cut normal. -/
theorem prefixComparisonHessian_trace [Nonempty m] (a : ℕ → m → ℝ) (j : ℕ)
    (hunit : ∀ t < j, ‖(WithLp.toLp 2 (a t) : EuclideanSpace ℝ m)‖ = 1) :
    (prefixComparisonHessian a j).trace = 8 * (Fintype.card m : ℝ) + j / Fintype.card m := by
  induction j with
  | zero => simp [Matrix.trace_smul]
  | succ j ih =>
    rw [prefixComparisonHessian_succ, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_vecMulVec, Matrix.dotProduct_self_eq_norm_sq, hunit j (Nat.lt_succ_self j),
      ih (fun t ht ↦ hunit t (Nat.lt_succ_of_lt ht))]
    rw [one_pow, smul_eq_mul, mul_one, Nat.cast_succ, add_div, one_div]
    ring

private theorem log_det_le_trace_mean [Nonempty m] {B : Matrix m m ℝ} (hB : B.PosDef) :
    Real.log B.det ≤ Fintype.card m * Real.log (B.trace / Fintype.card m) := by
  let g := hB.isHermitian.eigenvalues
  let N : ℝ := Fintype.card m
  have hN : 0 < N := by positivity
  have hg (i : m) : 0 < g i := hB.eigenvalues_pos i
  have htrace : B.trace = ∑ i, g i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hB.isHermitian.trace_eq_sum_eigenvalues
  have hdet : B.det = ∏ i, g i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hB.isHermitian.det_eq_prod_eigenvalues
  let μ := B.trace / N
  have htr : 0 < B.trace := htrace ▸ Finset.sum_pos (fun i _ ↦ hg i) Finset.univ_nonempty
  have hμ : 0 < μ := div_pos htr hN
  have hsum : ∑ i : m, (g i / μ - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← htrace]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change B.trace / μ - N = 0
    dsimp only [μ]
    field_simp [hN.ne', htr.ne']
    ring
  have hle := Real.sum_log_sub_sum_log_le_sum_div_sub_one (fun _ ↦ hμ) hg
  simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  rw [hdet, Real.log_prod (fun i _ ↦ (hg i).ne')]
  exact sub_nonpos.mp hle

/-- **Lemma 8.8** of [ye1997interior]. The accumulated squared comparison
radii after the first `k + 1` unit-normal cuts obey the log determinant bound. -/
theorem lemma_8_8 [Nonempty m] (a : ℕ → m → ℝ) (k : ℕ)
    (hunit : ∀ j < k + 1, ‖(WithLp.toLp 2 (a j) : EuclideanSpace ℝ m)‖ = 1) :
    ∑ j ∈ Finset.range (k + 1), cutComparisonRadiusSq a j ≤
      2 * (Fintype.card m : ℝ) ^ 2 *
        Real.log (1 + (k + 1 : ℝ) / (8 * (Fintype.card m : ℝ) ^ 2)) := by
  let N : ℝ := Fintype.card m
  let L := fun j ↦ Real.log (prefixComparisonHessian a j).det
  have hN : 0 < N := by positivity
  have hN₁ : 1 ≤ N := by
    change 1 ≤ (Fintype.card m : ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card m from Fintype.card_pos)
  have hstep (j : ℕ) (hj : j < k + 1) :
      cutComparisonRadiusSq a j / (2 * N) ≤ L (j + 1) - L j := by
    let t := cutComparisonRadiusSq a j / N
    have ht₀ : 0 ≤ t := div_nonneg (cutComparisonRadiusSq_nonneg a j) hN.le
    have ht₁ : t ≤ 1 := (div_le_iff₀ hN).mpr (by
      simpa only [one_mul] using (cutComparisonRadiusSq_le_eighth a j (hunit j hj)).trans
        ((by norm_num : (1 / 8 : ℝ) ≤ 1).trans hN₁))
    have hd := (prefixComparisonHessian_posDef a j).det_pos
    have hpos : 0 < 1 + t := by positivity
    have hlog : L (j + 1) - L j = Real.log (1 + t) := by
      dsimp only [L, t, N]
      rw [prefixComparisonHessian_det_succ, Real.log_mul hd.ne' hpos.ne', add_sub_cancel_left]
    rw [hlog, show cutComparisonRadiusSq a j / (2 * N) = t / 2 by unfold t; ring]
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg ht₀)
    have hden : 0 < t + 2 := by positivity
    apply (le_div_iff₀ hden).mpr
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos ht₀ (sub_nonpos.mpr ht₁), ht₀]
  have hlower := Finset.sum_le_sum (s := Finset.range (k + 1))
    (fun j hj ↦ hstep j (Finset.mem_range.mp hj))
  rw [← Finset.sum_div, Finset.sum_range_sub L] at hlower
  have hL₀ : L 0 = N * Real.log 8 := by
    simp [L, N, Real.log_pow]
  have hupper := log_det_le_trace_mean (prefixComparisonHessian_posDef a (k + 1))
  change L (k + 1) ≤ N * Real.log ((prefixComparisonHessian a (k + 1)).trace / N) at hupper
  rw [prefixComparisonHessian_trace a (k + 1) hunit, Nat.cast_add, Nat.cast_one] at hupper
  change L (k + 1) ≤ N * Real.log ((8 * N + (k + 1) / N) / N) at hupper
  have heq : (8 * N + (k + 1) / N) / N = 8 * (1 + (k + 1) / (8 * N ^ 2)) := by
    field_simp [hN.ne']
  have hpos : 0 < 1 + (k + 1 : ℝ) / (8 * N ^ 2) := by positivity
  rw [heq, Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hpos.ne'] at hupper
  rw [hL₀] at hlower
  have hfinal : (∑ j ∈ Finset.range (k + 1), cutComparisonRadiusSq a j) / (2 * N) ≤
      N * Real.log (1 + (k + 1 : ℝ) / (8 * N ^ 2)) := by
    linarith only [hlower, hupper]
  have h := (div_le_iff₀ (by positivity : 0 < 2 * N)).mp hfinal
  convert h using 1
  ring

end Ye
