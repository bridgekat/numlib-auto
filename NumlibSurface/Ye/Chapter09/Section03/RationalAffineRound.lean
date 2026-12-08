import Mathlib.Data.Rat.Floor
import NumlibSurface.Ye.Chapter09.Section03.AffineDyadicRounding

/-! # Executable dyadic rounding of an encoded affine chart -/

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

end Ye
