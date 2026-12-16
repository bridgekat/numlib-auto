/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section05.PredictorCorrector
import NumlibSurface.Texts.Ye.Chapter07.Section02

/-!
# Ye, Section 7.2: Estimates on the affine predictor blocks

The central neighborhood controls the complementary products. A positive lower
bound on one coordinate in a complementary pair then bounds the direction in
the opposite coordinate [ye1997interior].

## Main results

* Equation (7.5), `Ye.centralNeighborhoodTwo_product_bounds`.
* Lemma 7.3, `Ye.lemma_7_3`. The first primal and slack direction blocks are
  at most linear in the current mean, with an explicit squared-norm bound.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]

omit [Nonempty n] in
/-- **Equation (7.5)** of [ye1997interior]. The Euclidean neighborhood bounds
every complementary product between $(1-\eta)\mu$ and $(1+\eta)\mu$. -/
theorem centralNeighborhoodTwo_product_bounds {P : LinearProgram m n} {η : ℝ}
    {q : PrimalDualPotentialState P} (hq : q ∈ centralNeighborhoodTwo P η) (j : n) :
    let μ := pathFollowingMean q.x q.ys.2
    (1 - η) * μ ≤ q.x j * q.ys.2 j ∧ q.x j * q.ys.2 j ≤ (1 + η) * μ := by
  intro μ
  have h := (PiLp.norm_apply_le (WithLp.toLp 2 (pathFollowingResidual q.x q.ys.2)) j).trans hq
  change |q.x j * q.ys.2 j - μ| ≤ η * μ at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

omit [Fintype m] [Nonempty n] in
private theorem restrict_scaled_norm_sq_le (I : Finset n) {f w : n → ℝ} {C : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hC : 0 ≤ C) (hweights : ∀ i ∈ I, 1 ≤ C * w i) :
    ‖(WithLp.toLp 2 (fun i : I ↦ f i) : EuclideanSpace ℝ I)‖ ^ 2 ≤
      C * ‖(WithLp.toLp 2 (fun i ↦ Real.sqrt (w i) * f i) : EuclideanSpace ℝ n)‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, mul_pow]
  simp_rw [Real.sq_sqrt (hw _)]
  rw [Finset.sum_coe_sort I (fun j ↦ f j ^ 2)]
  calc
    ∑ i ∈ I, f i ^ 2 ≤ ∑ i ∈ I, C * (w i * f i ^ 2) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have h := mul_le_mul_of_nonneg_right (hweights i hi) (sq_nonneg (f i))
      nlinarith only [h]
    _ = C * ∑ i ∈ I, w i * f i ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        (fun i _ _ ↦ mul_nonneg (hw i) (sq_nonneg _))) hC

omit [Fintype m] in
/-- **Lemma 7.3** of [ye1997interior]. The squared norms of the primal direction
on the zero block and slack direction on the positive block are both at most
$n(1+\eta)\mu^2/\xi^2$ when the opposite coordinates are bounded below by $\xi$. -/
theorem lemma_7_3 [DecidableEq n] (I : Finset n) {x s dx ds : n → ℝ} {η ξ : ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (hη : 0 ≤ η) (hξ : 0 < ξ)
    (hprod : ∀ i, x i * s i ≤ (1 + η) * pathFollowingMean x s)
    (hP : ∀ i ∈ I, ξ ≤ x i) (hZ : ∀ i ∈ Iᶜ, ξ ≤ s i)
    (hdir : ∀ i, x i * ds i + s i * dx i = -(x i * s i))
    (hmono : 0 ≤ dx ⬝ᵥ ds) :
    let μ := pathFollowingMean x s
    let C := ((Fintype.card n : ℝ) * (1 + η) / ξ ^ 2) * μ ^ 2
    ‖(WithLp.toLp 2 (fun i : ↥(Iᶜ) ↦ dx i) : EuclideanSpace ℝ ↥(Iᶜ))‖ ^ 2 ≤ C ∧
      ‖(WithLp.toLp 2 (fun i : I ↦ ds i) : EuclideanSpace ℝ I)‖ ^ 2 ≤ C := by
  intro μ C
  let N : ℝ := Fintype.card n
  let g := x ⬝ᵥ s
  let K := (1 + η) * μ / ξ ^ 2
  let U := ‖(WithLp.toLp 2 (fun i ↦ Real.sqrt (s i / x i) * dx i) : EuclideanSpace ℝ n)‖
  let V := ‖(WithLp.toLp 2 (fun i ↦ Real.sqrt (x i / s i) * ds i) : EuclideanSpace ℝ n)‖
  have hN : 0 < N := by positivity
  have hg : 0 < g := Finset.sum_pos (fun i _ ↦ mul_pos (hx i) (hs i)) Finset.univ_nonempty
  have hμ : 0 < μ := div_pos hg hN
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hscale (a b : ℝ) (ha : 0 < a) (hb : ξ ≤ b) (hab : a * b ≤ (1 + η) * μ) :
      1 ≤ K * (b / a) := by
    have hb₀ := hξ.trans_le hb
    rw [← mul_div_assoc]
    apply (le_div_iff₀ ha).2
    dsimp only [K]
    rw [one_mul, div_mul_eq_mul_div]
    change a ≤ ((1 + η) * μ * b) / ξ ^ 2
    apply (le_div_iff₀ (sq_pos_of_pos hξ)).2
    have hsq := pow_le_pow_left₀ hξ.le hb 2
    calc
      a * ξ ^ 2 ≤ a * b ^ 2 := mul_le_mul_of_nonneg_left hsq ha.le
      _ = (a * b) * b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hab hb₀.le
  have hdx := restrict_scaled_norm_sq_le (Iᶜ)
    (f := dx) (w := fun i ↦ s i / x i) (fun i ↦ div_nonneg (hs i).le (hx i).le)
    hK (fun i hi ↦ hscale (x i) (s i) (hx i) (hZ i hi) (hprod i))
  have hds := restrict_scaled_norm_sq_le I
    (f := ds) (w := fun i ↦ x i / s i) (fun i ↦ div_nonneg (hx i).le (hs i).le)
    hK (fun i hi ↦ hscale (s i) (x i) (hs i) (hP i hi) (by simpa only [mul_comm] using hprod i))
  have hE : U ^ 2 + V ^ 2 ≤ g := lemma_7_2 x s dx ds hx hs hdir hmono
  have hC : K * g = C := by
    have h := div_mul_cancel₀ g hN.ne'
    change μ * N = g at h
    rw [← h]
    dsimp only [K, C, N]
    ring
  have hU : U ^ 2 ≤ g := by linarith only [hE, sq_nonneg V]
  have hV : V ^ 2 ≤ g := by linarith only [hE, sq_nonneg U]
  exact ⟨hdx.trans ((mul_le_mul_of_nonneg_left hU hK).trans_eq hC),
    hds.trans ((mul_le_mul_of_nonneg_left hV hK).trans_eq hC)⟩

/-- The columns indexed by the positive and zero blocks of the primal solution. -/
def lpColumnBlock (A : Matrix m n ℝ) (I : Finset n) : Matrix m I ℝ :=
  A.submatrix id Subtype.val

omit [Fintype m] [Nonempty n] in
/-- The two column blocks split the original matrix–vector product. -/
theorem lpColumnBlock_mulVec_add_compl [DecidableEq n] (A : Matrix m n ℝ)
    (I : Finset n) (v : n → ℝ) :
    lpColumnBlock A I *ᵥ (fun j : I ↦ v j) +
      lpColumnBlock A (Iᶜ) *ᵥ (fun j : ↥(Iᶜ) ↦ v j) = A *ᵥ v := by
  funext i
  simp only [Pi.add_apply, mulVec, dotProduct, lpColumnBlock, submatrix_apply, id_eq]
  rw [Finset.sum_coe_sort I (fun j ↦ A i j * v j),
    Finset.sum_coe_sort (Iᶜ) (fun j ↦ A i j * v j), add_comm, Finset.sum_compl_add_sum]

omit [Fintype n] [Nonempty n] in
/-- Taking a transpose product and then restricting is the block transpose product. -/
theorem lpColumnBlock_transpose_mulVec (A : Matrix m n ℝ) (I : Finset n) (y : m → ℝ) :
    (lpColumnBlock A I)ᵀ *ᵥ y = fun j : I ↦ (Aᵀ *ᵥ y) j := rfl

end Ye
