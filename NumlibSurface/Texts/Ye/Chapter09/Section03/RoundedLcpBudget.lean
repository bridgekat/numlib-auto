/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpDenseRoundedRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.RoundedEncodedLcp

/-!
# Ye, Section 9.3.3: Computable stopping horizon for encoded rounded LCP

The stopping horizon of the rounded LCP algorithm is computed from the encoded data: the
inverse accuracy $\lceil 1/\epsilon \rceil$ in rational arithmetic and the iteration bound of
Theorem 9.23 of [ye1997interior] with the initial potential bounded by the encoded width.
-/

open Matrix

namespace Ye

/-- Round up the inverse of the accuracy using rational arithmetic. -/
def encodedInverseAccuracy (ε : BinaryRational) : ℕ := ⌈(1 : ℚ) / ε.toRat⌉₊

/-- The integer inverse accuracy overestimates the desired scale by less
than one and is well defined on every positive tolerance. -/
theorem encodedInverseAccuracy_bounds {ε : BinaryRational} (hε : 0 < ε.value) :
    1 / ε.value ≤ (encodedInverseAccuracy ε : ℝ) ∧
      (encodedInverseAccuracy ε : ℝ) < 1 / ε.value + 1 := by
  have he : 0 < ε.toRat := by exact_mod_cast ((ε.toRat_cast).symm ▸ hε)
  have hl := Nat.le_ceil ((1 : ℚ) / ε.toRat)
  have hu := Nat.ceil_lt_add_one (one_div_nonneg.mpr he.le)
  constructor
  · have h : (((1 : ℚ) / ε.toRat : ℚ) : ℝ) ≤ ((⌈(1 : ℚ) / ε.toRat⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast hl
    simpa only [encodedInverseAccuracy, Rat.cast_div, Rat.cast_one,
      BinaryRational.toRat_cast] using h
  · have h : ((⌈(1 : ℚ) / ε.toRat⌉₊ : ℕ) : ℝ) < ((((1 : ℚ) / ε.toRat) + 1 : ℚ) : ℝ) := by
      exact_mod_cast hu
    simpa only [encodedInverseAccuracy, Rat.cast_add, Rat.cast_div, Rat.cast_one,
      BinaryRational.toRat_cast] using h

/-- The natural horizon polynomial in the packed dimension, start width,
cap exponent, and the rounded-up inverse accuracy. -/
def encodedRoundedLcpBudgetForInverse (N S L R : ℕ) : ℕ :=
  let V := 2 * N * R
  2 + 8 * (V + 2) * (V * (N + 2 * S) + S + N * L + V * R)

/-- Compute the natural horizon from the encoded accuracy. -/
def encodedRoundedLcpBudget (N S L : ℕ) (ε : BinaryRational) : ℕ :=
  encodedRoundedLcpBudgetForInverse N S L (encodedInverseAccuracy ε)

/-- Upper bounds for the packed dimension, widths, and inverse accuracy
can be substituted into the horizon polynomial. -/
theorem encodedRoundedLcpBudget_le {N S L N' S' L' R : ℕ} {ε : BinaryRational}
    (hN : N ≤ N') (hS : S ≤ S') (hL : L ≤ L') (hR : encodedInverseAccuracy ε ≤ R) :
    encodedRoundedLcpBudget N S L ε ≤ encodedRoundedLcpBudgetForInverse N' S' L' R := by
  dsimp only [encodedRoundedLcpBudget, encodedRoundedLcpBudgetForInverse]
  gcongr

/-- The integer horizon bounds the real polynomial used for the rounded
LCP stopping certificate. -/
theorem encodedRoundedLcpBudget_ge (N S L : ℕ) {ε : BinaryRational} (hε : 0 < ε.value) :
    let V := 2 * (N : ℝ) / ε.value
    2 + 8 * (V + 2) * (V * (N + 2 * S) + S + N * L + V / ε.value) ≤
      (encodedRoundedLcpBudget N S L ε : ℝ) := by
  intro V
  let R := encodedInverseAccuracy ε
  let U := 2 * (N : ℝ) * (R : ℝ)
  have hR : 1 / ε.value ≤ (R : ℝ) := (encodedInverseAccuracy_bounds hε).1
  have hV : V ≤ U := by
    dsimp only [V, U]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hR (by positivity)
  have hdiv : V / ε.value ≤ U * (R : ℝ) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hV hR (by positivity) (by dsimp [U]; positivity)
  unfold encodedRoundedLcpBudget encodedRoundedLcpBudgetForInverse
  push_cast
  change _ ≤ 2 + 8 * (U + 2) * (U * ((N : ℝ) + 2 * S) + S + N * L + U * R)
  have hleft : 0 ≤ V := by dsimp [V]; positivity
  have hright : 0 ≤ U := by dsimp [U]; positivity
  gcongr

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The rounded LCP certificate is reached within the computable natural
horizon obtained directly from the encoded problem and accuracy. -/
theorem corollary_9_25_rounded_lcp_natural_budget (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational)
    (hf : ∃ x s, LinearComplementarityFeasible (Matrix.of fun i j ↦ (M₀ i j).value)
      (fun i ↦ (q₀ i).value) x s)
    (ε : BinaryRational) (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1) :
    let M := Matrix.of fun i j ↦ (M₀ i j).value
    let q := fun i ↦ (q₀ i).value
    let C : Matrix n PEmpty.{1} ℝ := 0
    let D := encodedLcpPhaseIProgram M₀ q₀
    let N := 2 * Fintype.card n + 1
    let S := N * D.phaseIStartWidth
    let L := D.sumCapExponent + 1
    ∃ p ∈ glcpFeasible M (-1) C (-q), ∃ k ≤ encodedRoundedLcpBudget N S L ε,
      glcpObjective p < ε.value ∨ ∃ π, IsApproxGlcpKKTPoint M (-1) C (-q) p π ε.value := by
  intro M q C D N S L
  obtain ⟨p, hp, k, hk, hc⟩ := corollary_9_25_rounded_encoded_lcp M₀ q₀ hf ε hε hε₁
  refine ⟨p, hp, k, ?_, hc⟩
  exact Nat.cast_le.mp (hk.trans (encodedRoundedLcpBudget_ge N S L hε))

end Ye
