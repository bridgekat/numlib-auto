/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalEliminationArithmetic
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalStep

/-!
# Ye, Section 9.3.3: Intermediate widths of the rational GLCP update

Every intermediate quantity of the rational GLCP update (the scaled gradient, the dyadic norm
search and the rounded step) has a binary width bounded polynomially in the input width. This
gives the operand bounds for the rounded algorithm of Corollary 9.25 of [ye1997interior].
-/

namespace Ye

/-- Reducing the value of a binary fraction preserves its magnitude bound. -/
theorem BinaryRational.ratBinaryWidth (v : BinaryRational) :
    RatBinaryWidth v.bitSize ((v.numerator : ℚ) / (v.denominator : ℚ)) := by
  rw [← Rat.intCast_natCast, ← Rat.divInt_eq_div]
  apply ratBinaryWidth_of_divInt (Int.natCast_ne_zero.mpr v.denominator_pos.ne')
  · rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact v.magnitude_le_pow.1
  · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact v.magnitude_le_pow.2

private theorem ratBinaryWidth_twoPow (k : ℕ) : RatBinaryWidth k ((2 : ℚ) ^ k) := by
  have h : (2 : ℚ) ^ k = ((2 ^ k : ℕ) : ℚ) := by push_cast; rfl
  rw [h]
  unfold RatBinaryWidth
  rw [Rat.num_natCast, Rat.den_natCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat,
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ k), Nat.cast_one]
  exact ⟨le_rfl, one_le_pow₀ (by norm_num)⟩

/-- In the dyadic norm search, every tested integer product has exponent
at most three times the width of the squared norm. -/
theorem BinaryRational.dyadicSearchProduct_le (w : BinaryRational) (k : ℕ) (hk : k ≤ w.bitSize) :
    (((2 : ℕ) ^ k) ^ 2 * w.denominator : ℕ) ≤ 2 ^ (3 * w.bitSize) := by
  have hD : w.denominator ≤ 2 ^ w.bitSize := by exact_mod_cast w.magnitude_le_pow.2
  calc
    _ ≤ (((2 : ℕ) ^ w.bitSize) ^ 2) * 2 ^ w.bitSize := by
      gcongr
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- The rational parameter, scaled direction, relative factor and new
coordinate all have an explicit common width exponent. The component
arithmetic lemmas also cover their unreduced integer operands. -/
theorem glcpDyadicStepCoordinates_width {ι : Type*} (x g : ι → ℚ) (ν : ℚ) (w : BinaryRational)
    (i : ι) (X G V : ℕ) (hx : RatBinaryWidth X (x i)) (hg : RatBinaryWidth G (g i))
    (hν : RatBinaryWidth V ν) (hν₀ : 0 ≤ ν) :
    let e := w.upperSquareRootExponent
    let E := X + G + V + w.bitSize + 3
    RatBinaryWidth E (ν + 2) ∧ RatBinaryWidth E ((2 : ℚ) ^ e) ∧
      RatBinaryWidth E ((ν + 2) * (2 : ℚ) ^ e) ∧
      RatBinaryWidth E (glcpDyadicStepParameter ν w) ∧
      RatBinaryWidth E (glcpDyadicStepParameter ν w * g i) ∧
      RatBinaryWidth E (1 - glcpDyadicStepParameter ν w * g i) ∧
      RatBinaryWidth E (glcpDyadicStepCoordinates x g ν w i) := by
  intro e E
  have he : e ≤ w.bitSize := w.upperSquareRootExponent_le
  have h2 : RatBinaryWidth 1 (2 : ℚ) := by simpa using ratBinaryWidth_twoPow 1
  have h1 : RatBinaryWidth 0 (1 : ℚ) := by simpa using ratBinaryWidth_twoPow 0
  have hweight := (hν.add_sub_with_intermediate h2).2.2.2.2.2.1
  have he2 := ratBinaryWidth_twoPow e
  have hscale := (hweight.mul_with_intermediate he2).2.2
  have hscale₀ : (ν + 2) * (2 : ℚ) ^ e ≠ 0 := by positivity
  have hstep := (h1.div_with_intermediate hscale hscale₀).2.2
  change RatBinaryWidth _ (glcpDyadicStepParameter ν w) at hstep
  have hdir := (hstep.mul_with_intermediate hg).2.2
  have hrel := (h1.add_sub_with_intermediate hdir).2.2.2.2.2.2
  have hup := (hx.mul_with_intermediate hrel).2.2
  change RatBinaryWidth _ (glcpDyadicStepCoordinates x g ν w i) at hup
  refine ⟨hweight.mono ?_, he2.mono ?_, hscale.mono ?_, hstep.mono ?_,
    hdir.mono ?_, hrel.mono ?_, hup.mono ?_⟩ <;> dsimp only [E] <;> omega

/-- Width for the norm, step parameter and trial point before affine rounding. -/
def glcpEncodedTrialWidth (N X G V : ℕ) : ℕ :=
  X + G + V + (4 * (N * G) + N + 3) + 3

/-- The actual encoded norm and trial point have polynomial width in the
input point, projected direction, and potential weight. -/
theorem glcpEncodedDyadicStepCoordinates_width {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x g : ι → BinaryRational) (ν : BinaryRational) (X G V : ℕ)
    (hx : ∀ i, (x i).bitSize ≤ X) (hg : ∀ i, (g i).bitSize ≤ G) (hν : ν.bitSize ≤ V)
    (hν₀ : 0 ≤ (ν.numerator / (ν.denominator : ℚ))) :
    let N := Fintype.card ι
    (glcpEncodedSquaredNorm g).bitSize ≤ 4 * (N * G) + N + 3 ∧
      ∀ i, RatBinaryWidth (glcpEncodedTrialWidth N X G V)
        (glcpEncodedDyadicStepCoordinates (fun j ↦ (x j).numerator / ((x j).denominator : ℚ))
          g (ν.numerator / (ν.denominator : ℚ)) i) := by
  intro N
  have hs : ∑ i, (g i).bitSize ≤ N * G := by
    exact (Finset.sum_le_sum fun i _ ↦ hg i).trans_eq (by simp [N])
  have hnorm : (glcpEncodedSquaredNorm g).bitSize ≤ 4 * (N * G) + N + 3 :=
    (glcpEncodedSquaredNorm_bitSize_le g).trans (by gcongr)
  refine ⟨hnorm, fun i ↦ ?_⟩
  have hi := (glcpDyadicStepCoordinates_width (fun j ↦ (x j).numerator / ((x j).denominator : ℚ))
    (fun j ↦ (g j).numerator / ((g j).denominator : ℚ)) (ν.numerator / (ν.denominator : ℚ))
    (glcpEncodedSquaredNorm g) i X G V
    ((x i).ratBinaryWidth.mono (hx i)) ((g i).ratBinaryWidth.mono (hg i))
    (ν.ratBinaryWidth.mono hν) hν₀).2.2.2.2.2.2
  exact hi.mono (by unfold glcpEncodedTrialWidth; omega)

end Ye
