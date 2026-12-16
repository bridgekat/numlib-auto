/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalEliminationArithmetic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Ye, Section 9.3.3: Width of the exact rational square solves used by the HSD run

Clearing all denominators of a nonsingular rational linear system with one common positive
denominator gives an integer system with explicit magnitudes, which bounds the binary width of
its solution. The bounds apply to the square solves of the homogeneous
self-dual Phase I run used for Corollary 9.25 of [ye1997interior].
-/

open Matrix
open scoped Matrix

namespace Ye

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
/-- Clear an entire rational system with a common positive denominator and
explicit polynomial magnitudes for all resulting integer entries. -/
theorem rationalSystem_commonIntegerEncoding {n : Type*} [Fintype n]
    (A : Matrix m n ℚ) (b : m → ℚ) (L : ℕ)
    (hA : ∀ i j, RatBinaryWidth L (A i j)) (hb : ∀ i, RatBinaryWidth L (b i)) :
    let M := Fintype.card m
    let N := Fintype.card n
    let W := M * (N + 1) * (2 * L + 3)
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ 2 ^ W ∧
      ∃ F : Matrix m n ℤ, ∃ g : m → ℤ,
        (∀ i j, |(F i j : ℝ)| ≤ 2 ^ W) ∧ (∀ i, |(g i : ℝ)| ≤ 2 ^ W) ∧
        F.map (Int.castRingHom ℚ) = (D : ℚ) • A ∧
        (fun i ↦ (g i : ℚ)) = (D : ℚ) • b := by
  classical
  intro M N
  let f : m × Option n → ℚ := fun ij ↦ ij.2.elim (b ij.1) (A ij.1)
  let a : m × Option n → BinaryRational := fun i ↦ ⟨(f i).num, (f i).den, (f i).den_pos⟩
  have hW (i : m × Option n) : (a i).bitSize ≤ 2 * L + 3 := by
    obtain ⟨i, k | k⟩ := i
    · exact (hb i).bitSize
    · exact (hA i k).bitSize
  intro W
  have hsum : ∑ i, (a i).bitSize ≤ W := by
    refine (Finset.sum_le_sum fun i _ ↦ hW i).trans_eq ?_
    simp [W, M, N, Fintype.card_prod, Fintype.card_option]
  let D := BinaryRational.rowDenominator a
  let F : Matrix m n ℤ := fun i j ↦ BinaryRational.clearedEntry a (i, some j)
  let g : m → ℤ := fun i ↦ BinaryRational.clearedEntry a (i, none)
  have hD : 0 < D := BinaryRational.rowDenominator_pos _
  have hv (i : m × Option n) : (a i).value = (f i : ℝ) := by
    change ((f i).num : ℝ) / (f i).den = (f i : ℝ)
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hc (i : m × Option n) : (BinaryRational.clearedEntry a i : ℚ) = (D : ℚ) * f i := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, BinaryRational.cast_clearedEntry, hv]
  have hF : F.map (Int.castRingHom ℚ) = (D : ℚ) • A := by
    funext i j
    exact hc (i, some j)
  have hg : (fun i ↦ (g i : ℚ)) = (D : ℚ) • b := funext fun i ↦ hc (i, none)
  have hw (i : m × Option n) := (BinaryRational.abs_cast_clearedEntry_le a i).trans
    (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hsum)
  exact ⟨D, hD, (BinaryRational.rowDenominator_le_pow a).trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hsum), F, g,
    fun i j ↦ hw (i, some j), fun i ↦ hw (i, none), hF, hg⟩

/-- Clear all coefficient and right-hand-side denominators together to
bound a solution of a nonsingular rational system. -/
theorem rationalSquareSolve_ratWidth (A : Matrix m m ℚ) (b x : m → ℚ) (L : ℕ)
    (hA : ∀ i j, RatBinaryWidth L (A i j)) (hb : ∀ i, RatBinaryWidth L (b i))
    (hdet : A.det ≠ 0) (hx : A *ᵥ x = b) (j : m) :
    let N := Fintype.card m
    RatBinaryWidth ((N + 1) ^ 2 * (N * (N + 1) * (2 * L + 3) + 1)) (x j) := by
  intro N
  obtain ⟨D, hD, _, F, g, hFmag, hgmag, hF, hg⟩ := rationalSystem_commonIntegerEncoding A b L hA hb
  have hs : F.map (Int.castRingHom ℚ) *ᵥ x = fun i ↦ (g i : ℚ) := by
    rw [hF, hg, smul_mulVec, hx]
  have hFdet : F.det ≠ 0 := by
    have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have hm : (F.map (Int.castRingHom ℚ)).det = (F.det : ℚ) :=
      ((Int.castRingHom ℚ).map_det F).symm
    have h : (F.det : ℚ) = (D : ℚ) ^ Fintype.card m * A.det := by
      rw [← hm, hF, det_smul]
    exact_mod_cast h.symm ▸ mul_ne_zero (pow_ne_zero _ hd) hdet
  exact integerSquareSolve_ratWidth F g hFmag hgmag hFdet hs j

section Basic

variable {n : Type*} [Fintype n]

omit [DecidableEq m] in
/-- A rational solution with independent supporting columns has polynomial width
even when the original system is rectangular or singular. -/
theorem rationalBasicSolve_ratWidth (A : Matrix m n ℚ) (b : m → ℚ) (x : n → ℚ) (L : ℕ)
    (hA : ∀ i j, RatBinaryWidth L (A i j)) (hb : ∀ i, RatBinaryWidth L (b i))
    (hx : A *ᵥ x = b)
    (hbasic : ∀ y : n → ℚ, (∀ j, x j = 0 → y j = 0) → A *ᵥ y = 0 → y = 0) :
    let M := Fintype.card m
    let N := Fintype.card n
    let G := (2 * L + 1) * M
    ∀ j, RatBinaryWidth ((N + 1) ^ 2 * (N * (N + 1) * (2 * G + 3) + 1)) (x j) := by
  intro M N G j
  classical
  let s := {i : n // x i ≠ 0}
  let B : Matrix m s ℚ := A.submatrix id Subtype.val
  let extn (v : s → ℚ) (i : n) : ℚ := if h : x i ≠ 0 then v ⟨i, h⟩ else 0
  have hext (v : s → ℚ) : A *ᵥ extn v = B *ᵥ v := by
    funext i
    rw [mulVec_apply_eq_sum, mulVec_apply_eq_sum]
    let p : n → ℚ := fun k ↦ A i k * extn v k
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ x k ≠ 0) p]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬x k ≠ 0), p k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp [p, extn, (Finset.mem_filter.mp hk).2]
    rw [hzero, add_zero, Finset.sum_subtype (p := fun k : n ↦ x k ≠ 0) _ (fun k ↦ by simp) p]
    exact Finset.sum_congr rfl (fun k _ ↦ by simp [p, extn, B, k.2])
  have hsub : B *ᵥ (fun i : s ↦ x i) = b := by
    rw [← hext]
    convert hx using 2
    funext i
    by_cases h : x i = 0 <;> simp [extn, h]
  have hker : LinearMap.ker B.mulVecLin = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv ↦ ?_
    have hz := hbasic (extn v) (fun k hk ↦ by simp [extn, hk]) ((hext v).trans hv)
    exact funext fun k ↦ by simpa [extn, k.2] using congrFun hz (k : n)
  have hgram : (Bᵀ * B).det ≠ 0 := by
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective (Bᵀ * B).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [ker_mulVecLin_transpose_mul_self, hker]
  have hB (i : m) (k : s) : RatBinaryWidth L (B i k) := hA i k
  have hgramW (i k : s) : RatBinaryWidth G ((Bᵀ * B) i k) := by
    rw [Matrix.mul_apply]
    have hprod (l : m) := ((hB l i).mul_with_intermediate (hB l k)).2.2
    simpa only [G, M, two_mul, Finset.card_univ, transpose_apply] using
      ratBinaryWidth_sum Finset.univ (fun l ↦ B l i * B l k) (L + L) (fun l _ ↦ hprod l)
  have hnormW (i : s) : RatBinaryWidth G ((Bᵀ *ᵥ b) i) := by
    rw [mulVec_apply_eq_sum]
    have hprod (l : m) := ((hB l i).mul_with_intermediate (hb l)).2.2
    simpa only [G, M, two_mul, Finset.card_univ, transpose_apply] using
      ratBinaryWidth_sum Finset.univ (fun l ↦ B l i * b l) (L + L) (fun l _ ↦ hprod l)
  have hnorm : (Bᵀ * B) *ᵥ (fun i : s ↦ x i) = Bᵀ *ᵥ b := by
    rw [← mulVec_mulVec, hsub]
  by_cases hj : x j = 0
  · rw [hj]
    norm_num [RatBinaryWidth, one_le_pow₀]
  · have h := rationalSquareSolve_ratWidth _ _ _ G hgramW hnormW hgram hnorm (⟨j, hj⟩ : s)
    have hs : Fintype.card s ≤ N := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    exact h.mono (by gcongr)

end Basic

universe u

/-- The same polynomial bound applies along any rational Gaussian pivot
trace after clearing the original input's denominators once. -/
theorem rationalEliminationTrace_ratWidth {r c r' c' : Type u}
    [Fintype r] [Fintype c]
    (A : Matrix r c ℚ) (b : r → ℚ) (L : ℕ)
    (hA : ∀ i j, RatBinaryWidth L (A i j)) (hb : ∀ i, RatBinaryWidth L (b i))
    {f : r' → r} {g : c' → c} {R : Matrix r' c' ℚ} {s : r' → ℚ} {k : ℕ}
    (trace : EliminationPivotTrace A b f g R s k) :
    let W := Fintype.card r * (Fintype.card c + 1) * (2 * L + 3)
    let E := (k + 1) ^ 2 * (W + 1) + W
    (∀ i j, RatBinaryWidth E (R i j)) ∧ ∀ i, RatBinaryWidth E (s i) := by
  obtain ⟨D, hD, hDW, F, g, hFmag, hgmag, hF, hg⟩ :=
    rationalSystem_commonIntegerEncoding A b L hA hb
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hf : A = (D : ℚ)⁻¹ • F.map (Int.castRingHom ℚ) := by
    rw [hF, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hbb : b = (D : ℚ)⁻¹ • (fun i ↦ (g i : ℚ)) := by
    rw [hg, smul_smul, inv_mul_cancel₀ hd, one_smul]
  rw [hf, hbb] at trace
  exact trace.ratWidth F g hD hDW hFmag hgmag

end Ye
