/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousRoundedMagnitude

/-!
# Ye, Section 5.3.2: Dyadic predictor–corrector steps

Above the dyadic target for $\theta$, an exact predictor and corrector of the homogeneous algorithm
of Section 5.3.2 of [ye1997interior] followed by the dyadic affine rounding produces a point of
$\mathcal{N}(1/4)$ with bounded encoding width.

## Main results

* `Ye.exists_homogeneousDyadicRoundedStep`: the rounded step.
-/

open Matrix Set

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private abbrev Col (m n : Type*) := HomogeneousSupportColumn m n

/-- A dyadic precision chosen from the supplied chart exponent. -/
def homogeneousDyadicPrecisionWithWidth (m n : Type*) [Fintype m] [Fintype n]
    (L T : ℕ) : ℕ :=
  L + Fintype.card (Col m n) + (T + 3 * Fintype.card (n ⊕ Unit) + 13)

/-- The dyadic chart precision for target artificial scale (2^{-T}). -/
def homogeneousDyadicPrecision (I : IntegerLinearProgram m n) (T : ℕ) : ℕ :=
  homogeneousDyadicPrecisionWithWidth m n (homogeneousIntegerAffineChartWidth I) T

/-- The iterate width when the affine chart uses exponent `L`. -/
def homogeneousDyadicWidthWithWidth (I : IntegerLinearProgram m n) (L T : ℕ) : ℕ :=
  2 * (L + homogeneousDyadicPrecisionWithWidth m n L T +
    (5 * I.bitSize + 4) + Fintype.card (Col m n) + 2) + 3

/-- The binary value width of a rounded homogeneous iterate. -/
def homogeneousDyadicWidth (I : IntegerLinearProgram m n) (T : ℕ) : ℕ :=
  homogeneousDyadicWidthWithWidth I (homogeneousIntegerAffineChartWidth I) T

omit [Fintype m] [Fintype n] in
/-- Decode the packed binary rational homogeneous coordinates and augmented slack. -/
noncomputable def homogeneousDecodeBinaryPoint (z : Col m n → BinaryRational) :
    HomogeneousSelfDualPoint m n :=
  homogeneousSelfDualOfSkewCoordinates (fun i ↦ (z (.inl i)).value) (fun j ↦ (z (.inr j)).value)

private theorem homogeneousTolerance_dyadic_le {N : ℕ} (hN : 1 ≤ N) (T : ℕ) :
    ((2 : ℝ) ^ (T + 3 * N + 13))⁻¹ ≤
      (homogeneousRoundingTolerance N : ℝ) * (((2 : ℝ) ^ T)⁻¹ / (8 * (N : ℝ))) := by
  let a : ℝ := homogeneousRationalPredictorFraction N
  have hspec := homogeneousRationalPredictorFraction_spec hN
  have ha : 0 < a := hspec.1
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := zero_lt_one.trans_le hN'
  have hNpow : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast N.lt_two_pow_self.le
  have hsqrt : Real.sqrt N ≤ (N : ℝ) := by
    apply (Real.sqrt_le_left hN₀.le).2
    nlinarith only [mul_nonneg hN₀.le (sub_nonneg.mpr hN')]
  have haInv : a⁻¹ ≤ (2 : ℝ) ^ (N + 2) := by
    rw [pow_add]
    norm_num
    nlinarith only [hspec.2.2, hsqrt, hNpow]
  have haLo : ((2 : ℝ) ^ (N + 2))⁻¹ ≤ a := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr ha) haInv
  have hD (P : ℕ) : (2 : ℝ) ^ P * (N : ℝ) ≤ 2 ^ (N + P) := by
    rw [pow_add, mul_comm ((2 : ℝ) ^ N)]
    exact mul_le_mul_of_nonneg_left hNpow (by positivity)
  have hε : ((2 : ℝ) ^ (2 * N + 10))⁻¹ ≤ (homogeneousRoundingTolerance N : ℝ) := by
    simp only [homogeneousRoundingTolerance, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast]
    change _ ≤ a / (256 * (N : ℝ))
    calc
      _ = ((2 : ℝ) ^ (N + 2))⁻¹ / ((2 : ℝ) ^ (N + 8)) := by
        rw [div_eq_mul_inv, ← mul_inv, ← pow_add]
        congr 2
        omega
      _ ≤ a / ((2 : ℝ) ^ (N + 8)) := div_le_div_of_nonneg_right haLo (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left ha.le (by positivity)
        (by simpa only [show (2 : ℝ) ^ 8 = 256 by norm_num] using hD 8)
  have hτ : ((2 : ℝ) ^ (T + N + 3))⁻¹ ≤ ((2 : ℝ) ^ T)⁻¹ / (8 * (N : ℝ)) := by
    rw [show T + N + 3 = T + (N + 3) by omega, pow_add, mul_inv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using hD 3)
  calc
    _ = ((2 : ℝ) ^ (2 * N + 10))⁻¹ * ((2 : ℝ) ^ (T + N + 3))⁻¹ := by
      rw [← mul_inv, ← pow_add]
      congr 2
      omega
    _ ≤ _ := mul_le_mul hε hτ (by positivity) (le_trans (by positivity) hε)

private theorem homogeneousDyadicMesh_le (L T D : ℕ)
    (hD : 0 < D) :
    let N := Fintype.card (n ⊕ Unit)
    let K := Fintype.card (Col m n)
    let p := homogeneousDyadicPrecisionWithWidth m n L T
    (D : ℝ)⁻¹ * ((K : ℝ) * 2 ^ L * ((2 : ℝ) ^ p)⁻¹) ≤
      (homogeneousRoundingTolerance N : ℝ) * (((2 : ℝ) ^ T)⁻¹ / (8 * (N : ℝ))) := by
  intro N K p
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast Nat.succ_le_of_lt hD
  have hK : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast K.lt_two_pow_self.le
  have hp : p = K + L + (T + 3 * N + 13) := by
    change L + K + (T + 3 * N + 13) = _
    omega
  calc
    _ ≤ 1 * ((2 : ℝ) ^ K * 2 ^ L * ((2 : ℝ) ^ p)⁻¹) :=
      mul_le_mul (inv_le_one_of_one_le₀ hD')
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity))
          (by positivity)) (by positivity) zero_le_one
    _ = ((2 : ℝ) ^ (T + 3 * N + 13))⁻¹ := by
      rw [one_mul, ← pow_add, hp, pow_add (2 : ℝ) (K + L), mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ _ := homogeneousTolerance_dyadic_le Fintype.card_pos T

/-- Above the dyadic stopping threshold, an exact predictor and corrector followed
by affine dyadic rounding produces a bounded-width point in the quarter neighborhood. -/
theorem exists_homogeneousDyadicRoundedStep_withWidth (I : IntegerLinearProgram m n)
    (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (L : ℕ) (hC : (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L) ∧
        ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L)
    (T : ℕ) {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousCentralNeighborhood I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) (1 / 4))
    (hτ : ((2 : ℝ) ^ T)⁻¹ ≤ q.theta) (hqθ : q.theta ≤ 1) :
    let P := I.toLinearProgram
    let o := homogeneousSelfDualOffsets P 1 0 1
    let a : ℝ := homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit))
    ∃ u : HomogeneousSelfDualPoint m n,
      IsHomogeneousFractionPredictorCorrectorStep P o a q u ∧
        let z := homogeneousAffineDyadicRound I C (homogeneousDyadicPrecisionWithWidth m n L T) u
        let v := homogeneousDecodeBinaryPoint z
        (∀ i, (z i).bitSize ≤ homogeneousDyadicWidthWithWidth I L T) ∧
          v ∈ homogeneousCentralNeighborhood P o (1 / 4) ∧
          v.theta ≤ (1 - a / 2) * q.theta := by
  intro P o a
  have hspec :=
    homogeneousRationalPredictorFraction_spec (Fintype.card_pos (α := n ⊕ Unit))
  have ha : a ∈ Icc 0 (predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit))) :=
    ⟨hspec.1.le, hspec.2.1⟩
  have hg : o.gap ≠ 0 := by
    dsimp only [o]
    rw [homogeneousSelfDualOffsets_unitStart]
    change (Fintype.card n : ℝ) + 1 ≠ 0
    positivity
  obtain ⟨u, hstep⟩ := exists_homogeneousFractionPredictorCorrectorStep hA hg hq ha
  let hqLP : q ∈ homogeneousSelfDualLP P o :=
    ⟨hq.1.1, fun i ↦ (hq.1.2.1 i).le, hq.1.2.2.1.le,
      fun i ↦ (hq.1.2.2.2.1 i).le, hq.1.2.2.2.2.le⟩
  have hu := u.property
  let huLP : u.1 ∈ homogeneousSelfDualLP P o :=
    ⟨hu.1.1, fun i ↦ (hu.1.2.1 i).le, hu.1.2.2.1.le,
      fun i ↦ (hu.1.2.2.2.1 i).le, hu.1.2.2.2.2.le⟩
  have huθ : u.1.theta ≤ 1 := by
    have h := hstep.mean_eq hq ha
    rw [homogeneousSelfDualMean_eq_theta_of_unitStart huLP,
      homogeneousSelfDualMean_eq_theta_of_unitStart hqLP] at h
    rw [h]
    nlinarith only [hqθ, mul_nonneg ha.1 ((by positivity : 0 ≤ ((2 : ℝ) ^ T)⁻¹).trans hτ)]
  have huR := homogeneousAffineCoordinates_abs_le_binary I hA (by norm_num) (by norm_num) hu huθ
  obtain ⟨hv, he, hw⟩ := homogeneousAffineDyadicRound_spec_withWidth I C u.1
    (homogeneousDyadicPrecisionWithWidth m n L T) (5 * I.bitSize + 4) L hu.1.1 hC huR
  let z := homogeneousAffineDyadicRound I C (homogeneousDyadicPrecisionWithWidth m n L T) u.1
  let v := homogeneousDecodeBinaryPoint z
  have he' (i : Col m n) := (he i).trans (homogeneousDyadicMesh_le L T _ C.denominator_pos)
  have hAErr : let N := Fintype.card (n ⊕ Unit)
      let E := (homogeneousRoundingTolerance N : ℝ) * (((2 : ℝ) ^ T)⁻¹ / (8 * (N : ℝ)))
      (∀ i, |hsdAugmentedPrimal v i - hsdAugmentedPrimal u.1 i| ≤ E) ∧
      (∀ i, |homogeneousSelfDualSkewSlack v i - homogeneousSelfDualSkewSlack u.1 i| ≤ E) := by
    constructor
    · intro i
      cases i with
      | inl i => exact he' (.inl (.inr (.inl i)))
      | inr i => exact he' (.inl (.inr (.inr i)))
    · intro i
      cases i with
      | inl i => exact he' (.inr (.inl i))
      | inr i => exact he' (.inr (.inr i))
  have hrounded := homogeneousRoundedPredictorCorrectorStep_of_absoluteError hq
    (by positivity) hτ hqθ hstep hv hAErr
  exact ⟨u.1, hstep, hw, hrounded⟩

/-- Above the dyadic stopping threshold, an exact predictor and corrector followed
by affine dyadic rounding produces a bounded-width point in the quarter neighborhood. -/
theorem exists_homogeneousDyadicRoundedStep (I : IntegerLinearProgram m n)
    (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (hC : let L := homogeneousIntegerAffineChartWidth I
      (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L) ∧
        ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L)
    (T : ℕ) {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousCentralNeighborhood I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) (1 / 4))
    (hτ : ((2 : ℝ) ^ T)⁻¹ ≤ q.theta) (hqθ : q.theta ≤ 1) :
    let P := I.toLinearProgram
    let o := homogeneousSelfDualOffsets P 1 0 1
    let a : ℝ := homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit))
    ∃ u : HomogeneousSelfDualPoint m n,
      IsHomogeneousFractionPredictorCorrectorStep P o a q u ∧
        let z := homogeneousAffineDyadicRound I C (homogeneousDyadicPrecision I T) u
        let v := homogeneousDecodeBinaryPoint z
        (∀ i, (z i).bitSize ≤ homogeneousDyadicWidth I T) ∧
          v ∈ homogeneousCentralNeighborhood P o (1 / 4) ∧
          v.theta ≤ (1 - a / 2) * q.theta :=
  exists_homogeneousDyadicRoundedStep_withWidth I hA C (homogeneousIntegerAffineChartWidth I)
    hC T hq hτ hqθ

end Ye
