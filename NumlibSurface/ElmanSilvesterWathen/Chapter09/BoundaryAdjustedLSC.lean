/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.LeastSquaresCommutatorSpectrum

/-!
# Boundary-weighted least-squares commutator factors

The velocity residual metric in (9.46) becomes a simple diagonal metric
when the consistent velocity mass is replaced by its diagonal. The
middle factor of (9.47) is an asymmetric compression of the actual
momentum operator. A quantitative perturbation condition gives
accretivity of that compression.
-/

open Matrix

namespace ElmanSilvesterWathen.Chapter09

noncomputable section

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

omit [Fintype p] [DecidableEq p] in
/-- **Equation (9.46)** of [elman2014finite]. With diagonal velocity mass,
the residual metric is the product of the boundary diagonal and the
inverse mass diagonal. The identity includes the zero-weight limit. -/
theorem leastSquaresCommutatorBoundaryWeight_eq_diagonal (t : n → ℝ)
    (tag : n → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    leastSquaresCommutatorBoundaryWeight (diagonal t) tag ε =
      diagonal (fun i => if tag i then ε else 1) * (diagonal t)⁻¹ := by
  simp only [leastSquaresCommutatorBoundaryWeight, inv_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : tag i = true
  · simp only [hi, ↓reduceIte]
    calc
      _ = (√ε) ^ 2 * Ring.inverse t i := by ring
      _ = _ := by rw [Real.sq_sqrt hε]
  · simp [hi]

omit [Fintype p] [DecidableEq p] in
private theorem boundaryLSC_diagonal_inv (t : n → ℝ) (ht : ∀ i, 0 < t i) :
    (diagonal t)⁻¹ = diagonal (fun i => (t i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  have hf : (fun i => t i * (t i)⁻¹) = fun _ => (1 : ℝ) :=
    funext fun i => mul_inv_cancel₀ (ht i).ne'
  rw [hf, diagonal_one]

omit [Fintype p] [DecidableEq p] in
/-- In physical diagonal coordinates the residual weight at index $i$
is its boundary factor divided by the velocity mass diagonal entry. -/
theorem leastSquaresCommutatorBoundaryWeight_diagonal_entries (t : n → ℝ)
    (ht : ∀ i, 0 < t i) (tag : n → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    leastSquaresCommutatorBoundaryWeight (diagonal t) tag ε =
      diagonal (fun i => (if tag i then ε else 1) / t i) := by
  rw [leastSquaresCommutatorBoundaryWeight_eq_diagonal t tag hε,
    boundaryLSC_diagonal_inv t ht, diagonal_mul_diagonal]
  simp only [div_eq_mul_inv]

omit [DecidableEq p] in
/-- The left pressure factor in (9.47) lies between the ordinary pressure
Laplacian and the latter scaled by the smallest boundary weight. -/
theorem boundaryAdjustedLSC_laplacian_comparison (t : n → ℝ) (ht : ∀ i, 0 < t i)
    (tag : n → Bool) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (B : Matrix p n ℝ) (q : p → ℝ) :
    let T := diagonal t
    let G := pressureDivergenceLaplacian T B
    let Gε := B * leastSquaresCommutatorBoundaryWeight T tag ε * Bᵀ
    ε * energy G q ≤ energy Gε q ∧ energy Gε q ≤ energy G q := by
  intro T G Gε
  let d (i : n) : ℝ := if tag i then ε else 1
  let u := Bᵀ *ᵥ q
  let e (i : n) := (t i)⁻¹ * (u i) ^ 2
  have hg : energy G q = ∑ i, e i := by
    change energy (B * (diagonal t)⁻¹ * Bᵀ) q = _
    rw [lscCompression_pair, boundaryLSC_diagonal_inv t ht]
    simp only [dotProduct, mulVec_diagonal, e, u]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hge : energy Gε q = ∑ i, d i * e i := by
    change energy (B * leastSquaresCommutatorBoundaryWeight (diagonal t) tag ε * Bᵀ) q = _
    rw [lscCompression_pair, leastSquaresCommutatorBoundaryWeight_diagonal_entries t ht tag hε]
    simp only [dotProduct, mulVec_diagonal, e, u, d, div_eq_mul_inv]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have he (i : n) : 0 ≤ e i := mul_nonneg (inv_nonneg.mpr (ht i).le) (sq_nonneg _)
  have hd (i : n) : ε ≤ d i ∧ d i ≤ 1 := by
    dsimp only [d]
    split
    · exact ⟨le_rfl, hε₁⟩
    · exact ⟨hε₁, le_rfl⟩
  rw [hg, hge, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i).1 (he i),
    Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (hd i).2 (he i)).trans_eq
      (one_mul _)⟩

omit [DecidableEq p] in
/-- With positive boundary weights the first pressure Laplacian in (9.47)
is positive definite on a full rank pressure gauge. -/
theorem boundaryAdjustedLSC_laplacian_posDef (t : n → ℝ) (ht : ∀ i, 0 < t i)
    (tag : n → Bool) {ε : ℝ} (hε : 0 < ε)
    (B : Matrix p n ℝ) (hB : Function.Injective Bᵀ.mulVec) :
    (B * leastSquaresCommutatorBoundaryWeight (diagonal t) tag ε * Bᵀ).PosDef := by
  let W := leastSquaresCommutatorBoundaryWeight (diagonal t) tag ε
  have hW : W.PosDef := by
    dsimp only [W]
    rw [leastSquaresCommutatorBoundaryWeight_eq_diagonal t tag hε.le,
      boundaryLSC_diagonal_inv t ht, diagonal_mul_diagonal, posDef_diagonal_iff]
    intro i
    change 0 < (if tag i then ε else 1) * (t i)⁻¹
    exact mul_pos (by split <;> positivity) (inv_pos.mpr (ht i))
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, ← Matrix.mul_assoc] using
    hW.conjTranspose_mul_mul_same hB

omit [Fintype p] [DecidableEq p] in
private theorem boundaryDiagonal_error_energy (t : n → ℝ) (ht : ∀ i, 0 < t i)
    (tag : n → Bool) (ε : ℝ) (u : n → ℝ) :
    let error := diagonal (fun i => if tag i then 1 - ε else (0 : ℝ))
    energy (diagonal t) (error *ᵥ u) ≤ (1 - ε) ^ 2 * energy (diagonal t) u := by
  intro E
  simp only [E, dotProduct, mulVec_diagonal, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : tag i = true
  · simp only [hi, ↓reduceIte]
    exact le_of_eq (by ring)
  · simp only [ite_eq_right hi, zero_mul, mul_zero]
    exact mul_nonneg (sq_nonneg _) (by nlinarith [mul_nonneg (ht i).le (sq_nonneg (u i))])

omit [DecidableEq p] in
private theorem boundaryAdjustedLSC_middle_energy (t : n → ℝ) (tag : n → Bool)
    {ε : ℝ} (hε : 0 ≤ ε) (F : Matrix n n ℝ) (B : Matrix p n ℝ) (q : p → ℝ) :
    let T := diagonal t
    let W := leastSquaresCommutatorBoundaryWeight T tag ε
    let D := diagonal (fun i => if tag i then ε else 1)
    let y := T⁻¹ *ᵥ (Bᵀ *ᵥ q)
    energy (B * T⁻¹ * F * W * Bᵀ) q = y ⬝ᵥ (F *ᵥ (D *ᵥ y)) := by
  intro T W D y
  have hW : W = D * T⁻¹ := leastSquaresCommutatorBoundaryWeight_eq_diagonal t tag hε
  have hs : (T⁻¹)ᵀ = T⁻¹ := by simp [T, inv_diagonal]
  have h := lscCompression_pair (B * T⁻¹) (F * D) q q
  simpa only [transpose_mul, hs, Matrix.mul_assoc, ← mulVec_mulVec, hW, y] using h

/-- **Equation (9.47)** of [elman2014finite]. The physical change from unit
weights has size at most $1-\varepsilon$ in the diagonal velocity metric.
If this times the momentum continuity constant is smaller than its
accretivity, both pressure Laplacians, the middle factor, and the
boundary-adjusted pressure operator are invertible. -/
theorem boundaryAdjustedLSC_factors_of_small_weight_change (t : n → ℝ) (ht : ∀ i, 0 < t i)
    (tag : n → Bool) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (F : Matrix n n ℝ)
    (B : Matrix p n ℝ) (hB : Function.Injective Bᵀ.mulVec) {η L : ℝ} (hL : 0 ≤ L)
    (hmargin : (1 - ε) * L < η)
    (hcoer : ∀ x, η * energy (diagonal t) x ≤ energy F x)
    (hcont : ∀ x y, (y ⬝ᵥ (F *ᵥ x)) ^ 2 ≤ L ^ 2 * energy (diagonal t) x *
      energy (diagonal t) y) :
    let T := diagonal t
    let W := leastSquaresCommutatorBoundaryWeight T tag ε
    (B * W * Bᵀ).PosDef ∧ (B * T⁻¹ * F * W * Bᵀ).hermitianPart.PosDef ∧
      IsUnit (boundaryAdjustedLeastSquaresCommutator T F W B) := by
  intro T W
  let D : Matrix n n ℝ := diagonal (fun i => if tag i then ε else 1)
  let E : Matrix n n ℝ := diagonal (fun i => if tag i then 1 - ε else 0)
  have hT : T.PosDef := posDef_diagonal_iff.mpr ht
  have hG₀ := pressureDivergenceLaplacian_posDef_of_injective hT B hB
  have hG := boundaryAdjustedLSC_laplacian_posDef t ht tag hε B hB
  have hC : (B * T⁻¹ * F * W * Bᵀ).hermitianPart.PosDef := by
    apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos _).mpr
    intro q hq
    simp only [star_trivial, RCLike.re_to_real]
    rw [show energy (B * T⁻¹ * F * W * Bᵀ) q = _ from
      boundaryAdjustedLSC_middle_energy t tag hε.le F B q]
    let y := T⁻¹ *ᵥ (Bᵀ *ᵥ q)
    change 0 < y ⬝ᵥ (F *ᵥ (D *ᵥ y))
    have hq' : Bᵀ *ᵥ q ≠ 0 := fun h => hq (hB (h.trans (mulVec_zero _).symm))
    have hy : y ≠ 0 := fun h =>
      hq' ((mulVec_injective_iff_isUnit.mpr (posDef_inv_iff.mpr hT).isUnit)
        (h.trans (mulVec_zero _).symm))
    have hTy : 0 < energy T y := by simpa only [star_trivial] using hT.dotProduct_mulVec_pos hy
    have hEy : energy T (E *ᵥ y) ≤ (1 - ε) ^ 2 * energy T y :=
      boundaryDiagonal_error_energy t ht tag ε y
    have herror : |y ⬝ᵥ (F *ᵥ (E *ᵥ y))| ≤ (1 - ε) * L * energy T y := by
      apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mul_nonneg (sub_nonneg.mpr hε₁) hL)
        hTy.le)).mp
      rw [sq_abs]
      refine (hcont (E *ᵥ y) y).trans ?_
      calc
        _ ≤ L ^ 2 * ((1 - ε) ^ 2 * energy T y) * energy T y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEy (sq_nonneg _)) hTy.le
        _ = _ := by ring
    have hDy : D *ᵥ y = y - E *ᵥ y := by
      ext i
      simp only [D, E, mulVec_diagonal, Pi.sub_apply]
      split <;> ring
    rw [hDy, mulVec_sub, dotProduct_sub]
    have hh := (le_abs_self _).trans herror
    linarith only [hcoer y, hh, mul_pos (sub_pos.mpr hmargin) hTy]
  exact ⟨hG, hC, (hG.isUnit.mul (isUnit_nonsing_inv_iff.mpr
    (isUnit_of_posDef_hermitianPart hC))).mul hG₀.isUnit⟩

/-- The ordered inverse in (9.47) solves the weighted pressure Laplacian
first and the ordinary pressure Laplacian last. -/
theorem boundaryAdjustedLSC_inv (T F W : Matrix n n ℝ) (B : Matrix p n ℝ)
    (h₀ : IsUnit (pressureDivergenceLaplacian T B)) (hW : IsUnit (B * W * Bᵀ))
    (hC : IsUnit (B * T⁻¹ * F * W * Bᵀ)) :
    (boundaryAdjustedLeastSquaresCommutator T F W B)⁻¹ =
      (pressureDivergenceLaplacian T B)⁻¹ * (B * T⁻¹ * F * W * Bᵀ) * (B * W * Bᵀ)⁻¹ := by
  let G := pressureDivergenceLaplacian T B
  let A := B * W * Bᵀ
  let C := B * T⁻¹ * F * W * Bᵀ
  change (A * C⁻¹ * G)⁻¹ = G⁻¹ * C * A⁻¹
  apply Matrix.inv_eq_right_inv
  calc
    _ = A * (C⁻¹ * (G * (G⁻¹ * (C * A⁻¹)))) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp h₀),
        nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hC),
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW)]

/-- A common nonzero scaling of the weighted inverse mass cancels
exactly between the first two factors of (9.47). -/
theorem boundaryAdjustedLSC_eq_unweighted_of_scalar (T F : Matrix n n ℝ) (B : Matrix p n ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (hC : IsUnit (pressureCommutatorCompressed T F B)) :
    boundaryAdjustedLeastSquaresCommutator T F (ε • T⁻¹) B =
      leastSquaresCommutatorPreconditioner T F B := by
  let C := pressureCommutatorCompressed T F B
  have h : (ε • C)⁻¹ = ε⁻¹ • C⁻¹ :=
    Matrix.inv_smul' C (Units.mk0 ε hε) ((isUnit_iff_isUnit_det _).mp hC)
  unfold boundaryAdjustedLeastSquaresCommutator leastSquaresCommutatorPreconditioner
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  change ε • (pressureDivergenceLaplacian T B * (ε • C)⁻¹ *
    pressureDivergenceLaplacian T B) = _
  rw [h, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hε, one_smul]

end

end ElmanSilvesterWathen.Chapter09
