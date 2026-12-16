/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.Dual
import Numlib.Analysis.Convex.Set.Simplicial

/-!
# Ye, Section 6.2.2: Polynomial witnesses from a translated convex hull

This module supports the proof of Theorem 6.15 of [ye1997interior]. The convex hull of the centered
columns of a matrix contains zero. If the common shift lies outside the shell between the hull
contracted by $t$ and the hull itself, then the shifted matrix has a strict primal or dual witness
whose positive coordinates are bounded below polynomially and above by the number of columns.

## Main definitions

* `Ye.HasPolynomialHomogeneousWitness`: (6.5) or (6.11) has a normalized witness with coordinates
  between a given lower bound and the number of columns.
-/

open ConvexAnalysis Matrix Set
open scoped Matrix Pointwise

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]

/-- The convex hull of the columns of the centered matrix. -/
def gaussianFeasibilityHull (G : Matrix m n ℝ) : Set (m → ℝ) :=
  convexHull ℝ (range fun j ↦ Gᵀ j)

omit [Fintype m] [Nonempty n] in
/-- Barycentric coordinates give every point of the column hull. -/
theorem gaussianFeasibilityHull_eq_image (G : Matrix m n ℝ) :
    gaussianFeasibilityHull G = (fun w : n → ℝ ↦ G *ᵥ w) '' stdSimplexSet n := by
  rw [gaussianFeasibilityHull, convexHull_range_eq_image_stdSimplex]
  have h : weightPt (fun j ↦ Gᵀ j) = fun w : n → ℝ ↦ G *ᵥ w := by
    funext w i
    simp only [weightPt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose_apply,
      mulVec, dotProduct]
    exact Finset.sum_congr rfl (fun j _ ↦ mul_comm _ _)
  rw [h]

omit [Fintype m] [Fintype n] [Nonempty n] in
private theorem gaussianFeasibilityHull_convex (G : Matrix m n ℝ) :
    Convex ℝ (gaussianFeasibilityHull G) := convex_convexHull _ _

omit [Fintype m] [Fintype n] [Nonempty n] in
/-- A finite column hull is compact. -/
theorem gaussianFeasibilityHull_isCompact [Finite n] (G : Matrix m n ℝ) :
    IsCompact (gaussianFeasibilityHull G) := by
  let _ := Fintype.ofFinite n
  rw [gaussianFeasibilityHull_eq_image]
  apply (isCompact_stdSimplexSet n).image
  apply continuous_pi
  intro i
  simp only [mulVec, dotProduct]
  exact continuous_finsetSum _ (fun j _ ↦ continuous_const.mul (continuous_apply j))

omit [Fintype m] in
/-- The column hull of a centered matrix contains zero. -/
theorem gaussianFeasibilityHull_zero_mem {G : Matrix m n ℝ}
    (hG : G *ᵥ (1 : n → ℝ) = 0) : 0 ∈ gaussianFeasibilityHull G := by
  rw [gaussianFeasibilityHull_eq_image]
  let N : ℝ := Fintype.card n
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast (Fintype.card_pos (α := n))
  refine ⟨N⁻¹ • (1 : n → ℝ), ?_, ?_⟩
  · change (∀ i, 0 ≤ (N⁻¹ • (1 : n → ℝ)) i) ∧ ∑ i, (N⁻¹ • (1 : n → ℝ)) i = 1
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact ⟨fun _ ↦ inv_nonneg.mpr hN.le, mul_inv_cancel₀ hN.ne'⟩
  · change G *ᵥ (N⁻¹ • (1 : n → ℝ)) = 0
    rw [mulVec_smul, hG, smul_zero]

/-- A translation subtracts the same vector from every column. -/
def gaussianShiftedMatrix (G : Matrix m n ℝ) (v : m → ℝ) : Matrix m n ℝ :=
  of (fun i j ↦ G i j - v i)

/-- The primal or dual normalized witness has the displayed lower bound
and coordinates at most the number of columns. -/
def HasPolynomialHomogeneousWitness (A : Matrix m n ℝ) (a : ℝ) : Prop :=
  (∃ x : n → ℝ, A *ᵥ x = 0 ∧ ∀ j, a ≤ x j ∧ x j ≤ Fintype.card n) ∨
    ∃ y : m → ℝ, ∀ j, a ≤ (Aᵀ *ᵥ y) j ∧ (Aᵀ *ᵥ y) j ≤ Fintype.card n

omit [Fintype m] [Nonempty n] in
private theorem shiftedMulVec (G : Matrix m n ℝ) (v : m → ℝ) (x : n → ℝ) :
    gaussianShiftedMatrix G v *ᵥ x = G *ᵥ x - (∑ j, x j) • v := by
  funext i
  simp only [gaussianShiftedMatrix, mulVec, dotProduct, of_apply, sub_mul, Finset.sum_sub_distrib,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl (fun j _ ↦ mul_comm (v i) (x j))

omit [Fintype m] [Nonempty n] in
private theorem gaussianWitness_primal_of_inner {G : Matrix m n ℝ} {v : m → ℝ} {t : ℝ}
    (hG : G *ᵥ (1 : n → ℝ) = 0) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hv : v ∈ t • gaussianFeasibilityHull G) :
    ∃ x : n → ℝ, gaussianShiftedMatrix G v *ᵥ x = 0 ∧
      ∀ j, 1 - t ≤ x j ∧ x j ≤ Fintype.card n := by
  rw [gaussianFeasibilityHull_eq_image] at hv
  obtain ⟨_, ⟨w, hw, rfl⟩, hv⟩ := hv
  let N : ℝ := Fintype.card n
  let x := (N * t) • w + (1 - t) • (1 : n → ℝ)
  change (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 at hw
  have hN : 0 ≤ N := by positivity
  have hsum : ∑ j, x j = N := by
    simp only [x, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_add_distrib, ← Finset.mul_sum, hw.2, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    change N * t + N * (1 - t) = N
    ring
  refine ⟨x, ?_, fun j ↦ ⟨?_, ?_⟩⟩
  · rw [shiftedMulVec, hsum, ← hv]
    simp only [x, mulVec_add, mulVec_smul, hG, smul_zero, add_zero, smul_smul, sub_self]
  · change 1 - t ≤ (N * t) * w j + (1 - t) * 1
    linarith only [mul_nonneg (mul_nonneg hN ht) (hw.1 j)]
  · change x j ≤ N
    rw [← hsum]
    apply Finset.single_le_sum _ (Finset.mem_univ j)
    intro i _
    change 0 ≤ (N * t) * w i + (1 - t) * 1
    exact add_nonneg (mul_nonneg (mul_nonneg hN ht) (hw.1 i))
      (mul_nonneg (sub_nonneg.mpr ht') zero_le_one)

private theorem gaussianWitness_dual_of_outer {G : Matrix m n ℝ} {v : m → ℝ} {t : ℝ}
    (hG : G *ᵥ (1 : n → ℝ) = 0) (ht : 0 < t) (ht' : t ≤ 1)
    (hv : t • v ∉ gaussianFeasibilityHull G) :
    ∃ y : m → ℝ, ∀ j, 1 - t ≤ ((gaussianShiftedMatrix G v)ᵀ *ᵥ y) j ∧
      ((gaussianShiftedMatrix G v)ᵀ *ᵥ y) j ≤ Fintype.card n := by
  classical
  obtain ⟨f, r, htq, hGq⟩ := geometric_hahn_banach_point_closed (gaussianFeasibilityHull_convex G)
    (gaussianFeasibilityHull_isCompact G).isClosed hv
  have h₀ := hGq 0 (gaussianFeasibilityHull_zero_mem hG)
  rw [map_zero] at h₀
  have hv₀ : f v < 0 := by
    have hs : f (t • v) = t * f v := by rw [map_smul, smul_eq_mul]
    rw [hs] at htq
    by_contra! h
    linarith only [htq, h₀, mul_nonneg ht.le h]
  let d := -(f v)
  have hd : 0 < d := neg_pos.mpr hv₀
  let L : (m → ℝ) →ₗ[ℝ] ℝ := d⁻¹ • f.toLinearMap
  obtain ⟨y, hy⟩ := (dotProductEquiv ℝ m).surjective L
  let s := (gaussianShiftedMatrix G v)ᵀ *ᵥ y
  have hyval (w : m → ℝ) : w ⬝ᵥ y = f w / d := by
    have h := LinearMap.congr_fun hy w
    change y ⬝ᵥ w = d⁻¹ * f w at h
    rw [dotProduct_comm, h, div_eq_mul_inv, mul_comm]
  have hslack (j : n) : s j = (f (Gᵀ j) - f v) / d := by
    change (Gᵀ j - v) ⬝ᵥ y = _
    rw [hyval, map_sub]
  have hlo (j : n) : 1 - t ≤ s j := by
    have hj : Gᵀ j ∈ gaussianFeasibilityHull G := subset_convexHull ℝ _ ⟨j, rfl⟩
    have hG' := hGq (Gᵀ j) hj
    rw [hslack]
    apply (le_div_iff₀ hd).mpr
    unfold d
    rw [map_smul, smul_eq_mul] at htq
    linarith only [htq, hG']
  have hsum : ∑ j, s j = (Fintype.card n : ℝ) := by
    have h : (1 : n → ℝ) ⬝ᵥ s =
        (gaussianShiftedMatrix G v *ᵥ (1 : n → ℝ)) ⬝ᵥ y :=
      (dotProduct_transpose_mulVec _ _ _).trans (dotProduct_comm _ _)
    rw [shiftedMulVec, hG, zero_sub, ← neg_smul, smul_dotProduct, smul_eq_mul, hyval] at h
    simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    have hfv : f v / d = -1 := by dsimp [d]; rw [div_neg]; simp [hv₀.ne]
    rw [hfv] at h
    change (∑ j, 1 * s j) = _ at h
    simp only [one_mul, mul_neg, mul_one, neg_neg] at h
    exact h
  refine ⟨y, fun j ↦ ⟨hlo j, ?_⟩⟩
  change s j ≤ _
  rw [← hsum]
  exact Finset.single_le_sum (fun i _ ↦ (sub_nonneg.mpr ht').trans (hlo i)) (Finset.mem_univ j)

/-- A translation lying outside the shell between the contracted and expanded
hulls has a uniformly bounded strict primal or dual witness. -/
theorem polynomialHomogeneousWitness_of_outside_shell {G : Matrix m n ℝ} {v : m → ℝ} {t : ℝ}
    (hG : G *ᵥ (1 : n → ℝ) = 0) (ht : 0 < t) (ht' : t ≤ 1)
    (hv : v ∉ (t⁻¹ • gaussianFeasibilityHull G) \ (t • gaussianFeasibilityHull G)) :
    HasPolynomialHomogeneousWitness (gaussianShiftedMatrix G v) (1 - t) := by
  by_cases hi : v ∈ t • gaussianFeasibilityHull G
  · exact Or.inl (gaussianWitness_primal_of_inner hG ht.le ht' hi)
  · refine Or.inr (gaussianWitness_dual_of_outer hG ht ht' ?_)
    intro hh
    apply hv
    exact ⟨⟨t • v, hh, inv_smul_smul₀ ht.ne' v⟩, hi⟩

end Ye
