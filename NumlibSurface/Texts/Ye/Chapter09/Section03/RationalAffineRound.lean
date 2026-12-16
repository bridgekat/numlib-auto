/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Rat.Floor
import NumlibSurface.Texts.Ye.Chapter09.Section03.AffineDyadicRounding

/-!
# Ye, Section 9.3.3: Executable dyadic rounding of an encoded affine chart

A dyadic floor $\lfloor 2^p a \rfloor / 2^p$ of a binary fraction is evaluated with one integer
division. Rounding the coordinates of an encoded affine chart in this way gives the executable
rounding step of the rational GLCP algorithm for Corollary 9.25 of [ye1997interior].
-/

open Matrix

namespace Ye

namespace BinaryRational

/-- Evaluate a dyadic floor with one integer division after scaling the
numerator by a power of two. The fraction need not be reduced. -/
def dyadicFloorEncoded (p : ℕ) (a : BinaryRational) : BinaryRational :=
  ⟨a.numerator * (2 : ℤ) ^ p / a.denominator, 2 ^ p, pow_pos (by decide) _⟩

/-- Integer Euclidean division evaluates the real floor even for negative
numerators, since the encoded denominator is positive. -/
theorem dyadicFloorEncoded_eq (p : ℕ) (a : BinaryRational) :
    dyadicFloorEncoded p a = dyadicFloor p a.value := by
  let q : ℚ := ((a.numerator * (2 : ℤ) ^ p : ℤ) : ℚ) / (a.denominator : ℚ)
  have hreal : (q : ℝ) = a.value * 2 ^ p := by
    dsimp [q, value]
    push_cast
    ring
  have hfloor : ⌊q⌋ = a.numerator * (2 : ℤ) ^ p / a.denominator :=
    Rat.floor_intCast_div_natCast _ _
  rw [← Rat.floor_cast (α := ℝ) q, hreal] at hfloor
  simp [dyadicFloorEncoded, dyadicFloor, hfloor]

/-- The numerator supplied to the integer division has at most the input
magnitude exponent plus the grid precision. -/
theorem dyadicFloorEncoded_scaledNumerator_le (p : ℕ) (a : BinaryRational) :
    |((a.numerator * (2 : ℤ) ^ p : ℤ) : ℝ)| ≤ 2 ^ (a.bitSize + p) := by
  have hp : (0 : ℝ) ≤ 2 ^ p := by positivity
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, abs_mul, abs_of_nonneg hp, pow_add,
    ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_right a.magnitude_le_pow.1 (by positivity)

/-- The quotient in an encoded floor still fits the scaled numerator's
magnitude bound. -/
theorem dyadicFloorEncoded_numerator_le (p : ℕ) (a : BinaryRational) :
    |((dyadicFloorEncoded p a).numerator : ℝ)| ≤ 2 ^ (a.bitSize + p) := by
  have h := Int.natAbs_ediv_le_natAbs (a.numerator * (2 : ℤ) ^ p) a.denominator
  have h' : |((dyadicFloorEncoded p a).numerator : ℝ)| ≤
      |((a.numerator * (2 : ℤ) ^ p : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast h
  exact h'.trans (dyadicFloorEncoded_scaledNumerator_le p a)

end BinaryRational

variable {i j : Type*} [Fintype j]

/-- Reconstruct the rounded affine point with integer arithmetic on its
encoded parameters and integral chart coefficients. -/
def affineDyadicRoundEncoded (D : ℕ) (hD : 0 < D) (b : i → ℤ)
    (V : Matrix i j ℤ) (p : ℕ) (v : j → BinaryRational) (r : i) : BinaryRational :=
  ⟨(2 ^ p : ℤ) * b r + ∑ c, V r c * (BinaryRational.dyadicFloorEncoded p (v c)).numerator,
    D * 2 ^ p, Nat.mul_pos hD (pow_pos (by decide) _)⟩

/-- The integer implementation gives exactly the real affine rounding. -/
theorem affineDyadicRoundEncoded_eq (D : ℕ) (hD : 0 < D) (b : i → ℤ)
    (V : Matrix i j ℤ) (p : ℕ) (v : j → BinaryRational) :
    affineDyadicRoundEncoded D hD b V p v =
      affineDyadicRound D hD b V p (fun c ↦ (v c).value) := by
  funext r
  simp [affineDyadicRoundEncoded, affineDyadicRound, BinaryRational.dyadicFloorEncoded_eq]

/-- The encoded reconstruction inherits the same entry width estimate. -/
theorem affineDyadicRoundEncoded_bitSize_le {D : ℕ} (hD : 0 < D) (b : i → ℤ)
    (V : Matrix i j ℤ) (p L R : ℕ) (v : j → BinaryRational) (hDen : (D : ℝ) ≤ 2 ^ L)
    (hb : ∀ r, |(b r : ℝ)| ≤ 2 ^ L) (hV : ∀ r c, |(V r c : ℝ)| ≤ 2 ^ L)
    (hv : ∀ c, (v c).bitSize ≤ R) (r : i) :
    (affineDyadicRoundEncoded D hD b V p v r).bitSize ≤
      2 * (L + p + R + Fintype.card j + 2) + 3 := by
  rw [affineDyadicRoundEncoded_eq]
  exact affineDyadicRound_bitSize_le hD b V p L R _ hDen hb hV
    (fun c ↦ (v c).abs_value_le_pow.trans (pow_le_pow_right₀ (by norm_num) (hv c))) r


/-- Each integer product, the scaled origin, and all partial sums in affine
reconstruction stay within the grid and input magnitude bounds. -/
theorem affineDyadicRoundEncoded_intermediateWidths {D : ℕ} (b : i → ℤ)
    (V : Matrix i j ℤ) (p L R : ℕ) (v : j → BinaryRational) (hD : (D : ℝ) ≤ 2 ^ L)
    (hb : ∀ k, |(b k : ℝ)| ≤ 2 ^ L) (hV : ∀ k c, |(V k c : ℝ)| ≤ 2 ^ L)
    (hv : ∀ c, (v c).bitSize ≤ R) (r : i) :
    let E := L + (R + p)
    let t := fun c ↦ V r c * (BinaryRational.dyadicFloorEncoded p (v c)).numerator
    ((D * 2 ^ p : ℕ) : ℝ) ≤ 2 ^ (L + p) ∧
    |(((2 ^ p : ℤ) * b r : ℤ) : ℝ)| ≤ 2 ^ E ∧
    (∀ c, |(t c : ℝ)| ≤ 2 ^ E) ∧
    ∀ s : Finset j, |((∑ c ∈ s, t c : ℤ) : ℝ)| ≤ 2 ^ (E + Fintype.card j) := by
  intro E t
  have hp : (0 : ℝ) ≤ 2 ^ p := by positivity
  have hU (c) : |(t c : ℝ)| ≤ 2 ^ E := by
    dsimp only [t]
    rw [Int.cast_mul, abs_mul, show E = L + (R + p) from rfl, pow_add]
    have hd := (BinaryRational.dyadicFloorEncoded_numerator_le p (v c)).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (hv c) p))
    exact mul_le_mul (hV r c) hd (abs_nonneg _) (by positivity)
  refine ⟨?_, ?_, hU, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    exact mul_le_mul_of_nonneg_right hD hp
  · rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, abs_mul, abs_of_nonneg hp]
    have ht : 2 ^ p * |(b r : ℝ)| ≤ 2 ^ (p + L) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (hb r) hp
    exact ht.trans (pow_le_pow_right₀ (by norm_num) (by dsimp [E]; omega))
  · intro s
    rw [Int.cast_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _c ∈ s, (2 : ℝ) ^ E := Finset.sum_le_sum fun c _ ↦ hU c
      _ = (s.card : ℝ) * (2 : ℝ) ^ E := by simp
      _ ≤ (2 : ℝ) ^ (E + Fintype.card j) := by
        rw [pow_add (2 : ℝ) E (Fintype.card j), mul_comm (s.card : ℝ)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h : s.card ≤ 2 ^ Fintype.card j :=
          (Finset.card_le_univ s).trans Nat.lt_two_pow_self.le
        exact_mod_cast h

/-- The integer products, scaled origin, and partial sums of the dyadic
affine reconstruction at each row fit the grid and input magnitude bounds. -/
def AffineDyadicRoundWithin (D : ℕ) (b : i → ℤ) (V : Matrix i j ℤ) (p L R : ℕ)
    (v : j → BinaryRational) : Prop :=
  let E := L + (R + p)
  ∀ r,
    let t := fun c ↦ V r c * (BinaryRational.dyadicFloorEncoded p (v c)).numerator
    ((D * 2 ^ p : ℕ) : ℝ) ≤ 2 ^ (L + p) ∧
      |(((2 ^ p : ℤ) * b r : ℤ) : ℝ)| ≤ 2 ^ E ∧
      (∀ c, |(t c : ℝ)| ≤ 2 ^ E) ∧
        ∀ s : Finset j, |((∑ c ∈ s, t c : ℤ) : ℝ)| ≤ 2 ^ (E + Fintype.card j)

/-- The native reconstruction respects the stated product and partial-sum
widths when the supplied coordinate and chart bounds hold. -/
theorem affineDyadicRoundWithin {D : ℕ} (b : i → ℤ) (V : Matrix i j ℤ) (p L R : ℕ)
    (v : j → BinaryRational) (hD : (D : ℝ) ≤ 2 ^ L) (hb : ∀ k, |(b k : ℝ)| ≤ 2 ^ L)
    (hV : ∀ k c, |(V k c : ℝ)| ≤ 2 ^ L) (hv : ∀ c, (v c).bitSize ≤ R) :
    AffineDyadicRoundWithin D b V p L R v :=
  fun r ↦ affineDyadicRoundEncoded_intermediateWidths b V p L R v hD hb hV hv r

end Ye
