/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Numlib.Analysis.InnerProductSpace.Projection.Compression

/-!
# Uniform lower estimates for positive operator combinations
-/

open InnerProductSpace
open scoped BigOperators

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a positive operator in finite dimension, its squared image norm
is bounded by a constant times its quadratic form. -/
theorem IsPositive.exists_norm_sq_le_mul_inner {A : E →L[ℝ] E} (hA : A.IsPositive) :
    ∃ C > (0 : ℝ), ∀ x, ‖A x‖ ^ 2 ≤ C * inner ℝ (A x) x := by
  obtain ⟨m, u, rfl⟩ := isPositive_iff_eq_sum_rankOne.mp hA
  let C := ∑ i, ‖u i‖ ^ 2
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨C + 1, by linarith, fun x => ?_⟩
  let k (i : Fin m) := inner ℝ (u i) x
  have hAx : (∑ i, rankOne ℝ (u i) (u i) : E →L[ℝ] E) x = ∑ i, k i • u i := by
    simp only [_root_.sum_apply, rankOne_apply, k]
  rw [hAx]
  have hp : inner ℝ (∑ i, k i • u i) x = ∑ i, (k i) ^ 2 := by
    simp only [sum_inner, real_inner_smul_left, k, pow_two]
  have hnorm : ‖∑ i, k i • u i‖ ≤ ∑ i, |k i| * ‖u i‖ := by
    simpa only [norm_smul, Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i => k i • u i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |k i|) (fun i => ‖u i‖)
  simp only [sq_abs] at hcs
  rw [hp]
  calc
    _ ≤ (∑ i, |k i| * ‖u i‖) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
    _ ≤ (∑ i, k i ^ 2) * C := hcs
    _ ≤ (C + 1) * ∑ i, k i ^ 2 := by
      rw [mul_comm (C + 1)]
      gcongr
      linarith

/-- A finite family of linear measurements has a representative of each
fiber with norm controlled by the supremum norm of its measured values. -/
theorem exists_norm_le_of_same_apply_family {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : ι → E →L[ℝ] F) :
    ∃ C > (0 : ℝ), ∀ x, ∃ y, (∀ i, A i y = A i x) ∧ ‖y‖ ≤ C * ‖fun i => A i x‖ := by
  let L := ContinuousLinearMap.pi A
  let R := L.rangeRestrict
  have hR : Function.Surjective R := by
    rintro ⟨w, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨C, hC, hC'⟩ := R.exists_preimage_norm_le hR
  refine ⟨C, hC, fun x => ?_⟩
  obtain ⟨y, he, hy⟩ := hC' (R x)
  exact ⟨y, fun i => congrFun (congrArg Subtype.val he) i, hy⟩

/-- A positive linear combination of a fixed finite family of positive
operators controls all their images if each coefficient has a positive lower bound. -/
theorem exists_norm_sum_smul_lower_of_positive {ι : Type*} [Fintype ι]
    (A : ι → E →L[ℝ] E) (hA : ∀ i, (A i).IsPositive) {η : ℝ} (hη : 0 < η) :
    ∃ c > (0 : ℝ), ∀ (a : ι → ℝ), (∀ i, η ≤ a i) → ∀ x,
      c * ‖fun i => A i x‖ ≤ ‖∑ i, a i • A i x‖ := by
  classical
  choose B hB hBound using fun i => (hA i).exists_norm_sq_le_mul_inner
  obtain ⟨M, hM, hRep⟩ := exists_norm_le_of_same_apply_family A
  let C := 1 + ∑ i, B i
  have hC : 0 < C := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hB i).le)
    dsimp [C]
    linarith
  refine ⟨η / (C * M), div_pos hη (mul_pos hC hM), fun a ha x => ?_⟩
  obtain ⟨y, he, hy⟩ := hRep x
  let P := ‖fun i => A i x‖
  let v := ∑ i, a i • A i x
  change η / (C * M) * P ≤ ‖v‖
  rcases eq_or_lt_of_le (show 0 ≤ P from norm_nonneg _) with hP | hP
  · rw [← hP, mul_zero]
    exact norm_nonneg _
  have hs (i : ι) : ‖A i x‖ ^ 2 ≤ C / η * inner ℝ (a i • A i x) y := by
    have hBi : B i ≤ C := by
      have hle := Finset.single_le_sum (s := Finset.univ) (fun j _ => (hB j).le) (Finset.mem_univ i)
      dsimp [C]
      linarith
    have hyi := (hA i).inner_nonneg_left y
    rw [← he i]
    calc
      _ ≤ B i * inner ℝ (A i y) y := hBound i y
      _ ≤ C * inner ℝ (A i y) y := mul_le_mul_of_nonneg_right hBi hyi
      _ ≤ C / η * inner ℝ (a i • A i y) y := by
        rw [real_inner_smul_left, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hyi
        calc
          C = C / η * η := by field_simp
          _ ≤ C / η * a i := mul_le_mul_of_nonneg_left (ha i) (div_nonneg hC.le hη.le)
  have hnon (i : ι) : 0 ≤ inner ℝ (a i • A i x) y := by
    rw [← he i, real_inner_smul_left]
    exact mul_nonneg (hη.le.trans (ha i)) ((hA i).inner_nonneg_left y)
  have hcoord (i : ι) : ‖A i x‖ ^ 2 ≤ C / η * inner ℝ v y := by
    apply (hs i).trans
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hC.le hη.le)
    simpa only [v, sum_inner] using
      Finset.single_le_sum (s := Finset.univ) (fun j _ => hnon j) (Finset.mem_univ i)
  have hb (i : ι) : ‖A i x‖ ^ 2 ≤ C / η * (‖v‖ * (M * P)) :=
    (hcoord i).trans (mul_le_mul_of_nonneg_left
      ((real_inner_le_norm v y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
      (div_nonneg hC.le hη.le))
  let K := C / η * (‖v‖ * (M * P))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsqrt : P ≤ Real.sqrt K := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hK]
    exact hb i
  have hsq : P ^ 2 ≤ K := calc
    _ ≤ (Real.sqrt K) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hsqrt
    _ = K := Real.sq_sqrt hK
  have hcancel : P ≤ (C * M / η) * ‖v‖ := by
    apply le_of_mul_le_mul_right _ hP
    calc
      P * P = P ^ 2 := by ring
      _ ≤ K := hsq
      _ = (C * M / η * ‖v‖) * P := by dsimp [K]; ring
  have hcoef : 0 < C * M / η := div_pos (mul_pos hC hM) hη
  calc
    η / (C * M) * P = P / (C * M / η) := by field_simp
    _ ≤ ‖v‖ := (div_le_iff₀ hcoef).mpr (by simpa only [mul_comm] using hcancel)

/-- An individual linear measurement admits norm-controlled representatives of its fibers. -/
theorem exists_norm_le_of_same_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) : ∃ C > (0 : ℝ), ∀ x, ∃ y, A y = A x ∧ ‖y‖ ≤ C * ‖A x‖ := by
  let R := A.rangeRestrict
  have hR : Function.Surjective R := by
    rintro ⟨w, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨C, hC, hC'⟩ := R.exists_preimage_norm_le hR
  refine ⟨C, hC, fun x => ?_⟩
  obtain ⟨y, he, hy⟩ := hC' (R x)
  exact ⟨y, congrArg Subtype.val he, hy⟩

/-- The quadratic form of a positive operator is bounded by a constant
times the squared norm of its image in finite dimension. -/
theorem IsPositive.exists_inner_le_mul_norm_sq {A : E →L[ℝ] E} (hA : A.IsPositive) :
    ∃ C > (0 : ℝ), ∀ x, inner ℝ (A x) x ≤ C * ‖A x‖ ^ 2 := by
  obtain ⟨C, hC, hrep⟩ := exists_norm_le_of_same_apply A
  refine ⟨C, hC, fun x => ?_⟩
  obtain ⟨y, he, hy⟩ := hrep x
  calc
    _ = inner ℝ (A y) x := by rw [he]
    _ = inner ℝ y (A x) := hA.inner_left_eq_inner_right _ _
    _ ≤ ‖y‖ * ‖A x‖ := real_inner_le_norm _ _
    _ ≤ C * ‖A x‖ ^ 2 := by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

/-- Orthogonal compression preserves positivity. -/
theorem IsPositive.compression {A : E →L[ℝ] E} (hA : A.IsPositive) (K : Submodule ℝ E) :
    (_root_.compression A.toLinearMap K).toContinuousLinearMap.IsPositive := by
  rw [isPositive_iff]
  refine ⟨_root_.compression.isSymmetric _ _ hA.isSymmetric, fun x => ?_⟩
  change 0 ≤ inner ℝ (_root_.compression A.toLinearMap K x) x
  rw [_root_.compression.inner_apply]
  exact hA.inner_nonneg_left _

/-- On a subspace, the norm of a positive operator's image is controlled
by the norm of its orthogonal compression there. -/
theorem IsPositive.exists_norm_apply_le_mul_norm_compression {A : E →L[ℝ] E}
    (hA : A.IsPositive) (K : Submodule ℝ E) :
    ∃ C > (0 : ℝ), ∀ x : K, ‖A (x : E)‖ ≤ C * ‖_root_.compression A.toLinearMap K x‖ := by
  let B := (_root_.compression A.toLinearMap K).toContinuousLinearMap
  obtain ⟨M, hM, hrep⟩ := exists_norm_le_of_same_apply B
  obtain ⟨N, _, hN⟩ := hA.exists_norm_sq_le_mul_inner
  refine ⟨(‖A‖ + 1) * M, mul_pos (by positivity) hM, fun x => ?_⟩
  obtain ⟨y, he, hy⟩ := hrep x
  have hzero : A ((x - y : K) : E) = 0 := by
    have hz : B (x - y) = 0 := by simp [he]
    have h := hN ((x - y : K) : E)
    change _root_.compression A.toLinearMap K (x - y) = 0 at hz
    have hv := _root_.compression.inner_apply A.toLinearMap K (x - y) (x - y)
    change inner ℝ (_root_.compression A.toLinearMap K (x - y)) (x - y) =
      inner ℝ (A ((x - y : K) : E)) ((x - y : K) : E) at hv
    rw [hz, inner_zero_left] at hv
    rw [← hv, mul_zero] at h
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (A ((x - y : K) : E))])
  have hxy : A (x : E) = A (y : E) := by
    simpa only [Submodule.coe_sub, map_sub, sub_eq_zero] using hzero
  change ‖A (x : E)‖ ≤ (‖A‖ + 1) * M * ‖B x‖
  rw [hxy, mul_assoc]
  exact (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hy (by positivity)))

end ContinuousLinearMap
