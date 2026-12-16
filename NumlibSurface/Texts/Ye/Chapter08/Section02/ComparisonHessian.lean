/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Numlib.Analysis.Normed.Lp.PiLp
import Numlib.LinearAlgebra.Matrix.NonsingularInverse
import NumlibSurface.Texts.Ye.Chapter02.Section02.AnalyticCentralCut

/-!
# Ye, Section 8.2.3: The comparison Hessian for cuts in the unit cube

The original cube contributes at least $8I$ to the scaled slack Gram matrix.
Each appended unit-normal cut contributes at least its outer product divided
by the dimension. The resulting comparison matrix bounds the squared inverse
Gram radius in the subsequent cut direction [ye1997interior].

## Main results

* Lemma 8.5, `Ye.lemma_8_5`: the slacks of cube and cut inequalities are bounded.
* Lemma 8.6, `Ye.lemma_8_6`: the weighted slack Gram matrix dominates the comparison Hessian.
* Lemma 8.7, `Ye.lemma_8_7`: the comparison Hessian bounds the squared cut radius.

## Deviations from the source

* **Lemmas 8.6 and 8.7** (reading). The source takes any $y\in\Omega^k$; the lemmas take
  strictly feasible $y$, where the weights $S^{-2}$ are defined. See `Ye.lemma_8_6`.
-/

open Matrix Set
open scoped Matrix MatrixOrder

namespace Ye

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]

/-- The inequalities of the unit cube followed by the columns of the cut-normal matrix. -/
def cubeCutMatrix (C : Matrix m k ℝ) : Matrix m ((m ⊕ m) ⊕ k) ℝ :=
  Matrix.fromCols (Matrix.fromCols 1 (-1)) C

/-- The initial cube right-hand sides and the new cuts through their query points. -/
def cubeCutRightHandSide (C : Matrix m k ℝ) (q : k → m → ℝ) : (m ⊕ m) ⊕ k → ℝ :=
  Sum.elim (Sum.elim 1 0) (fun j ↦ C.col j ⬝ᵥ q j)

omit [Fintype k] in
private theorem cubeCutMatrix_transpose_mulVec (C : Matrix m k ℝ) (v : m → ℝ) :
    (cubeCutMatrix C)ᵀ *ᵥ v = Sum.elim (Sum.elim v (-v)) (Cᵀ *ᵥ v) := by
  simp [cubeCutMatrix, transpose_fromCols, fromRows_mulVec, neg_mulVec]

omit [Fintype k] in
/-- The slack of the upper cube facet at coordinate $i$ is $1-y_i$. -/
@[simp] theorem cubeCutSlack_upper (C : Matrix m k ℝ) (q : k → m → ℝ) (y : m → ℝ) (i : m) :
    polytopeSlack (cubeCutMatrix C) (cubeCutRightHandSide C q) y (.inl (.inl i)) = 1 - y i := by
  rw [polytopeSlack, cubeCutMatrix_transpose_mulVec]
  rfl

omit [Fintype k] in
/-- The slack of the lower cube facet at coordinate $i$ is $y_i$. -/
@[simp] theorem cubeCutSlack_lower (C : Matrix m k ℝ) (q : k → m → ℝ) (y : m → ℝ) (i : m) :
    polytopeSlack (cubeCutMatrix C) (cubeCutRightHandSide C q) y (.inl (.inr i)) = y i := by
  rw [polytopeSlack, cubeCutMatrix_transpose_mulVec]
  change 0 - -y i = y i
  simp

omit [Fintype k] in
/-- The slack of a cut is the displacement from its query point projected onto the normal. -/
@[simp] theorem cubeCutSlack_cut (C : Matrix m k ℝ) (q : k → m → ℝ) (y : m → ℝ) (j : k) :
    polytopeSlack (cubeCutMatrix C) (cubeCutRightHandSide C q) y (.inr j) =
      C.col j ⬝ᵥ (q j - y) := by
  rw [polytopeSlack, cubeCutMatrix_transpose_mulVec, dotProduct_sub]
  rfl

omit [Fintype k] in
/-- **Lemma 8.5** of [ye1997interior]. Cube slacks lie in $[0,1]$ and cut
slacks lie in $[0,\sqrt m]$ for unit normals and query points in the cube. -/
theorem lemma_8_5 (C : Matrix m k ℝ) (q : k → m → ℝ)
    (hq : ∀ j i, q j i ∈ Icc (0 : ℝ) 1)
    (hunit : ∀ j, ‖(WithLp.toLp 2 (C.col j) : EuclideanSpace ℝ m)‖ = 1)
    {y : m → ℝ} (hy : y ∈ analyticPolytope (cubeCutMatrix C) (cubeCutRightHandSide C q)) :
    let s := polytopeSlack (cubeCutMatrix C) (cubeCutRightHandSide C q) y
    (∀ i, s (.inl (.inl i)) ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, s (.inl (.inr i)) ∈ Icc (0 : ℝ) 1) ∧
      (∀ j, s (.inr j) ∈ Icc 0 (Real.sqrt (Fintype.card m))) := by
  have hy₀ (i : m) : 0 ≤ y i := by
    simpa only [cubeCutSlack_lower] using (mem_analyticPolytope.mp hy) (.inl (.inr i))
  have hy₁ (i : m) : y i ≤ 1 := by
    simpa only [cubeCutSlack_upper, sub_nonneg] using (mem_analyticPolytope.mp hy) (.inl (.inl i))
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ⟨hy (.inr j), ?_⟩⟩
  · rw [cubeCutSlack_upper]
    exact ⟨sub_nonneg.mpr (hy₁ i), sub_le_self _ (hy₀ i)⟩
  · rw [cubeCutSlack_lower]
    exact ⟨hy₀ i, hy₁ i⟩
  · rw [cubeCutSlack_cut]
    let d : EuclideanSpace ℝ m := WithLp.toLp 2 (q j - y)
    have hdn : ‖d‖ ≤ Real.sqrt (Fintype.card m) := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hd (i : m) : ‖d i‖ ^ 2 ≤ 1 := by
        have habs : |q j i - y i| ≤ 1 := abs_le.mpr
          ⟨by linarith [(hq j i).1, hy₁ i], by linarith [(hq j i).2, hy₀ i]⟩
        change ‖q j i - y i‖ ^ 2 ≤ 1
        rw [Real.norm_eq_abs, ← one_pow 2]
        exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr habs
      exact (Finset.sum_le_sum fun i _ ↦ hd i).trans_eq (by simp)
    have h := real_inner_le_norm (WithLp.toLp 2 (C.col j) : EuclideanSpace ℝ m) d
    rw [hunit j, one_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    exact (by simpa only [d, WithLp.ofLp_toLp, dotProduct_comm] using h :
      C.col j ⬝ᵥ (q j - y) ≤ ‖d‖).trans hdn

/-- **Section 8.2.3** of [ye1997interior]. The comparison Hessian is $8I$ plus
$1/m$ times the sum of outer products of the previous cut normals. -/
noncomputable def cutComparisonHessian (C : Matrix m k ℝ) : Matrix m m ℝ :=
  (8 : ℝ) • 1 + (Fintype.card m : ℝ)⁻¹ • (C * Cᵀ)

/-- With no added cuts, the comparison Hessian is $8I$. -/
theorem cutComparisonHessian_empty [IsEmpty k] (C : Matrix m k ℝ) :
    cutComparisonHessian C = (8 : ℝ) • 1 := by
  have hz : C * Cᵀ = 0 := by
    ext i j
    simp [Matrix.mul_apply]
  rw [cutComparisonHessian, hz, smul_zero, add_zero]

/-- Appending a cut adds its scaled outer product to the comparison Hessian. -/
theorem cutComparisonHessian_append (C : Matrix m k ℝ) (a : m → ℝ) :
    cutComparisonHessian (Matrix.fromCols C (Matrix.replicateCol Unit a)) =
      cutComparisonHessian C + (Fintype.card m : ℝ)⁻¹ • Matrix.vecMulVec a a := by
  rw [cutComparisonHessian, cutComparisonHessian, transpose_fromCols, fromCols_mul_fromRows,
    transpose_replicateCol, ← Matrix.vecMulVec_eq Unit, smul_add, add_assoc]

/-- The comparison Hessian is positive definite for every cut matrix. -/
theorem cutComparisonHessian_posDef (C : Matrix m k ℝ) :
    (cutComparisonHessian C).PosDef := by
  have h₁ : ((8 : ℝ) • (1 : Matrix m m ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have h₂ : (C * Cᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose C
  exact h₁.add_posSemidef (h₂.smul (inv_nonneg.mpr (Nat.cast_nonneg _)))

private theorem reciprocal_square_pair_ge_eight {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    8 ≤ (1 - t)⁻¹ ^ 2 + t⁻¹ ^ 2 := by
  have hu : 0 < 1 - t := sub_pos.mpr ht₁
  have hprod : t * (1 - t) ≤ 1 / 4 := by nlinarith only [sq_nonneg (t - 1 / 2)]
  have hrecip : 4 ≤ (1 - t)⁻¹ + t⁻¹ := by
    have he : (1 - t)⁻¹ + t⁻¹ = (t * (1 - t))⁻¹ := by
      field_simp [ht₀.ne', hu.ne']
      ring
    rw [he, ← one_div]
    exact (le_div_iff₀ (mul_pos ht₀ hu)).mpr (by nlinarith only [hprod])
  have hsquare := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 4)
    (add_nonneg (inv_nonneg.mpr hu.le) (inv_nonneg.mpr ht₀.le))).mpr hrecip
  nlinarith only [hsquare, sq_nonneg ((1 - t)⁻¹ - t⁻¹)]

omit [DecidableEq m] in
private theorem weightedGram_quadraticForm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (w : n → ℝ) (v : m → ℝ) :
    v ⬝ᵥ ((A * diagonal w * Aᵀ) *ᵥ v) = ∑ j, w j * (Aᵀ *ᵥ v) j ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have h := dotProduct_transpose_mulVec Aᵀ v (diagonal w *ᵥ (Aᵀ *ᵥ v))
  rw [transpose_transpose] at h
  rw [h]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro j _
  rw [mulVec_diagonal]
  ring

private theorem comparison_quadraticForm (C : Matrix m k ℝ) (v : m → ℝ) :
    v ⬝ᵥ (cutComparisonHessian C *ᵥ v) =
      (∑ i, 8 * v i ^ 2) + ∑ j, (Fintype.card m : ℝ)⁻¹ * (Cᵀ *ᵥ v) j ^ 2 := by
  classical
  rw [cutComparisonHessian, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, smul_mulVec,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have h := weightedGram_quadraticForm C (1 : k → ℝ) v
  rw [show diagonal (1 : k → ℝ) = (1 : Matrix k k ℝ) by exact Matrix.diagonal_one,
    Matrix.mul_one] at h
  simp only [Pi.one_apply, one_mul] at h
  rw [h]
  simp only [dotProduct, pow_two]

/-- **Lemma 8.6** of [ye1997interior]. The weighted slack Gram matrix at any
strictly feasible point of a cube cut by unit normals dominates the
comparison Hessian in the positive-semidefinite order.

**Reading.** The source states the lemma for any $y\in\Omega^k$. The matrix $S^{-2}$ is defined
only at strictly positive slacks, so the lemma is stated at strictly feasible points. -/
theorem lemma_8_6 [Nonempty m] [DecidableEq k] (C : Matrix m k ℝ) (q : k → m → ℝ)
    (hq : ∀ j i, q j i ∈ Icc (0 : ℝ) 1)
    (hunit : ∀ j, ‖(WithLp.toLp 2 (C.col j) : EuclideanSpace ℝ m)‖ = 1)
    {y : m → ℝ}
    (hy : y ∈ strictAnalyticPolytope (cubeCutMatrix C) (cubeCutRightHandSide C q)) :
    let A := cubeCutMatrix C
    let s := polytopeSlack A (cubeCutRightHandSide C q) y
    cutComparisonHessian C ≤ A * diagonal (fun i ↦ (s i)⁻¹ ^ 2) * Aᵀ := by
  classical
  let A := cubeCutMatrix C
  let s := polytopeSlack A (cubeCutRightHandSide C q) y
  let w := fun i ↦ (s i)⁻¹ ^ 2
  have hG : (A * diagonal w * Aᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      isHermitian_conjTranspose_mul_mul Aᵀ (isHermitian_diagonal w)
  apply Matrix.le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hG.sub (cutComparisonHessian_posDef C).isHermitian)
  intro v
  rw [star_trivial, sub_mulVec, dotProduct_sub]
  apply sub_nonneg.mpr
  refine (comparison_quadraticForm C v).trans_le ?_
  rw [weightedGram_quadraticForm, show A = cubeCutMatrix C from rfl,
    cubeCutMatrix_transpose_mulVec, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [w, s, A, Sum.elim_inl, Sum.elim_inr, cubeCutSlack_upper, cubeCutSlack_lower,
    Pi.neg_apply, neg_sq]
  rw [← Finset.sum_add_distrib]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    have hy₀ : 0 < y i := by
      simpa only [cubeCutSlack_lower] using (mem_strictAnalyticPolytope.mp hy) (.inl (.inr i))
    have hy₁ : y i < 1 := by
      simpa only [cubeCutSlack_upper, sub_pos] using
        (mem_strictAnalyticPolytope.mp hy) (.inl (.inl i))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (reciprocal_square_pair_ge_eight hy₀ hy₁) (sq_nonneg _)
  · apply Finset.sum_le_sum
    intro j _
    have hM : 0 < (Fintype.card m : ℝ) := by positivity
    have hs₀ : 0 < C.col j ⬝ᵥ (q j - y) := by
      simpa only [cubeCutSlack_cut] using (mem_strictAnalyticPolytope.mp hy) (.inr j)
    have hs₁ : C.col j ⬝ᵥ (q j - y) ≤ Real.sqrt (Fintype.card m : ℝ) := by
      simpa only [cubeCutSlack_cut] using (lemma_8_5 C q hq hunit
        (fun i ↦ (hy i).le)).2.2 j |>.2
    have hsq := (sq_le_sq₀ hs₀.le (Real.sqrt_nonneg _)).mpr hs₁
    rw [Real.sq_sqrt hM.le] at hsq
    rw [cubeCutSlack_cut, inv_pow]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hM (pow_pos hs₀ _)).mpr hsq) (sq_nonneg _)

private theorem inv_quadraticForm_le_of_le {B G : Matrix m m ℝ}
    (hB : B.PosDef) (hG : G.PosDef) (hBG : B ≤ G) (a : m → ℝ) :
    a ⬝ᵥ (G⁻¹ *ᵥ a) ≤ a ⬝ᵥ (B⁻¹ *ᵥ a) := by
  let u := G⁻¹ *ᵥ a
  let v := B⁻¹ *ᵥ a
  have hGu : G *ᵥ u = a := Matrix.mulVec_nonsing_inv_mulVec hG.isUnit a
  have hBv : B *ᵥ v = a := Matrix.mulVec_nonsing_inv_mulVec hB.isUnit a
  have hBtrans : Bᵀ = B := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  have hcross : v ⬝ᵥ (B *ᵥ u) = u ⬝ᵥ a := by
    have h := dotProduct_transpose_mulVec B v u
    rwa [hBtrans, hBv] at h
  have h₁ := (Matrix.le_iff.mp hBG).dotProduct_mulVec_nonneg u
  rw [star_trivial, sub_mulVec, dotProduct_sub, hGu] at h₁
  have h₂ := hB.posSemidef.dotProduct_mulVec_nonneg (u - v)
  rw [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross, hBv] at h₂
  change a ⬝ᵥ u ≤ a ⬝ᵥ v
  rw [dotProduct_comm a u, dotProduct_comm a v]
  linarith only [h₁, h₂]

/-- **Lemma 8.7** of [ye1997interior]. The inverse comparison Hessian bounds
the squared inverse-Gram radius for any subsequent normal.

**Reading.** As in Lemma 8.6, the slack weights are taken at a strictly feasible point. -/
theorem lemma_8_7 [Nonempty m] [DecidableEq k] (C : Matrix m k ℝ) (q : k → m → ℝ)
    (hq : ∀ j i, q j i ∈ Icc (0 : ℝ) 1)
    (hunit : ∀ j, ‖(WithLp.toLp 2 (C.col j) : EuclideanSpace ℝ m)‖ = 1)
    {y : m → ℝ}
    (hy : y ∈ strictAnalyticPolytope (cubeCutMatrix C) (cubeCutRightHandSide C q))
    (a : m → ℝ) :
    cutRadius (cubeCutMatrix C)
        (polytopeSlack (cubeCutMatrix C) (cubeCutRightHandSide C q) y) a ^ 2 ≤
      a ⬝ᵥ ((cutComparisonHessian C)⁻¹ *ᵥ a) := by
  classical
  let A := cubeCutMatrix C
  let s := polytopeSlack A (cubeCutRightHandSide C q) y
  let G := A * diagonal (fun i ↦ (s i)⁻¹ ^ 2) * Aᵀ
  let B := cutComparisonHessian C
  have hBG : B ≤ G := lemma_8_6 C q hq hunit hy
  have hB : B.PosDef := cutComparisonHessian_posDef C
  have hG : G.PosDef := by
    have hp := hB.add_posSemidef (Matrix.le_iff.mp hBG)
    rwa [add_comm B, sub_add_cancel] at hp
  rw [cutRadius, Real.sq_sqrt]
  · exact inv_quadraticForm_le_of_le hB hG hBG a
  · simpa only [star_trivial] using hG.inv.posSemidef.dotProduct_mulVec_nonneg a

end Ye
