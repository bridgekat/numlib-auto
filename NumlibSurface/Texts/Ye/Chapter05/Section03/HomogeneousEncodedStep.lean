/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousRationalSolve
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousDyadicRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalAffineRound

/-!
# Ye, Section 5.3.2: Rational homogeneous steps with integer rounding

An executable step of the bit-complexity version of the homogeneous algorithm of Section 5.3.2 of
[ye1997interior]: two exact rational Newton solves, then the dyadic floor and affine reconstruction
in integer arithmetic. The step computes the rounded transition exactly, with bounded operand
widths, at cubic cost.

## Main results

* `Ye.homogeneousEncodedPredictorCorrectorStep_spec`: the executable step computes the rounded
  transition.
* `Ye.homogeneousEncodedListedStepWithWork_operations_le`: the cost of a step.
-/

open Matrix Set

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private abbrev Row (m n : Type*) := (m ⊕ Unit) ⊕ (n ⊕ Unit)
private abbrev Col (m n : Type*) := HomogeneousSupportColumn m n

omit [Fintype m] [Fintype n] in
/-- Interpret the integer numerator and denominator as a rational coordinate. -/
def homogeneousBinaryPointToRat (z : Col m n → BinaryRational) (i : Col m n) : ℚ :=
  (z i).numerator / ((z i).denominator : ℚ)

omit [Fintype m] [Fintype n] in
/-- The rational decoding agrees with the real value of the binary coordinates. -/
theorem homogeneousBinaryPointToRat_decode (z : Col m n → BinaryRational) :
    homogeneousDecodeRationalPoint (homogeneousBinaryPointToRat z) =
      homogeneousDecodeBinaryPoint z := by
  simp only [homogeneousDecodeRationalPoint, homogeneousDecodeBinaryPoint,
    homogeneousBinaryPointToRat, BinaryRational.value, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast]

private def rationalRay (q d : Col m n → ℚ) (a : ℚ) : Col m n → ℚ :=
  fun i ↦ q i + a * d i

omit [Fintype m] [Fintype n] in
private theorem rationalRay_decode (q d : Col m n → ℚ) (a : ℚ) :
    homogeneousDecodeRationalPoint (rationalRay q d a) =
      homogeneousSelfDualRay (homogeneousDecodeRationalPoint q) (homogeneousDecodeRationalPoint d)
        a := by
  simp only [rationalRay, homogeneousDecodeRationalPoint, homogeneousSelfDualOfSkewCoordinates,
    homogeneousSelfDualRay, Rat.cast_add, Rat.cast_mul]
  rfl

private def rationalEncoding (x : ℚ) : BinaryRational := ⟨x.num, x.den, x.den_pos⟩

private theorem rationalEncoding_value (x : ℚ) : (rationalEncoding x).value = (x : ℝ) := by
  change (x.num : ℝ) / (x.den : ℝ) = (x : ℝ)
  rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]

/-- Use the chosen rational square solver twice, then perform the fixed dyadic floor and
reconstruction with integer arithmetic in the given affine chart. -/
def homogeneousEncodedPredictorCorrectorStepWithWidth [DecidableEq m] [DecidableEq n]
    (solve : Matrix (Row m n) (Row m n) ℚ → (Row m n → ℚ) → Option (Row m n → ℚ))
    (I : IntegerLinearProgram m n)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (L T : ℕ) (z : Col m n → BinaryRational) : Option (Col m n → BinaryRational) := do
  let q := homogeneousBinaryPointToRat z
  let a := homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit))
  let d ← homogeneousRationalNewtonDirection solve I q 0
  let p := rationalRay q d a
  let e ← homogeneousRationalNewtonDirection solve I p 1
  let u := rationalRay p e 1
  pure <| affineDyadicRoundEncoded C.denominator C.denominator_pos C.origin C.directions
    (homogeneousDyadicPrecisionWithWidth m n L T) (fun i ↦ rationalEncoding (u i))

/-- The rational predictor and corrector with the default chart width. -/
def homogeneousEncodedPredictorCorrectorStep [DecidableEq m] [DecidableEq n]
    (solve : Matrix (Row m n) (Row m n) ℚ → (Row m n → ℚ) → Option (Row m n → ℚ))
    (I : IntegerLinearProgram m n)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (T : ℕ) (z : Col m n → BinaryRational) : Option (Col m n → BinaryRational) :=
  homogeneousEncodedPredictorCorrectorStepWithWidth solve I C
    (homogeneousIntegerAffineChartWidth I) T z

private theorem fractionStep_unique {P : LinearProgram m n} {o : HomogeneousSelfDualOffsets m n}
    {q u v : HomogeneousSelfDualPoint m n} {a : ℝ}
    (hA : LinearIndependent ℝ P.A) (hg : o.gap ≠ 0)
    (hq : q ∈ homogeneousSelfDualInterior P o)
    (hu : IsHomogeneousFractionPredictorCorrectorStep P o a q u)
    (hv : IsHomogeneousFractionPredictorCorrectorStep P o a q v) : u = v := by
  obtain ⟨d, hd, hp, e, he, rfl⟩ := hu
  obtain ⟨d', hd', _, e', he', rfl⟩ := hv
  have heq := homogeneousSelfDualNewtonSystem_unique hA hg hq hd hd'
  subst d'
  have heeq := homogeneousSelfDualNewtonSystem_unique hA hg hp.1 he he'
  rw [heeq]

private theorem affineRoundEncoded_decode (I : IntegerLinearProgram m n)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (p : ℕ) (u : Col m n → ℚ) :
    affineDyadicRoundEncoded C.denominator C.denominator_pos C.origin C.directions p
        (fun i ↦ rationalEncoding (u i)) =
      homogeneousAffineDyadicRound I C p (homogeneousDecodeRationalPoint u) := by
  have hu : (fun i ↦ (rationalEncoding (u i)).value) =
      homogeneousAffineCoordinates (homogeneousDecodeRationalPoint u) := by
    funext i
    rw [rationalEncoding_value]
    rcases i with (i | i) <;>
      simp [homogeneousAffineCoordinates, homogeneousDecodeRationalPoint]
  funext i
  rw [affineDyadicRoundEncoded_eq, hu]
  rfl

/-- Above the target, the two rational solves and the integer rounder compute exactly
the feasible bounded-width dyadic transition. -/
theorem homogeneousEncodedPredictorCorrectorStep_spec_withWidth [DecidableEq m] [DecidableEq n]
    (solve : Matrix (Row m n) (Row m n) ℚ → (Row m n → ℚ) → Option (Row m n → ℚ))
    (hsolve : ∀ A b, (∃ v, A *ᵥ v = b) → ∃ v, solve A b = some v ∧ A *ᵥ v = b)
    (I : IntegerLinearProgram m n) (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (L : ℕ) (hC : (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L) ∧
        ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L)
    (T : ℕ) (z : Col m n → BinaryRational)
    (hq : homogeneousDecodeBinaryPoint z ∈ homogeneousCentralNeighborhood I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) (1 / 4))
    (ht : ((2 : ℝ) ^ T)⁻¹ < (homogeneousDecodeBinaryPoint z).theta)
    (hθ : (homogeneousDecodeBinaryPoint z).theta ≤ 1) :
    ∃ w, homogeneousEncodedPredictorCorrectorStepWithWidth solve I C L T z = some w ∧
      IsHomogeneousDyadicTransitionWithWidth I C L T z w ∧
      homogeneousDecodeBinaryPoint w ∈ homogeneousCentralNeighborhood I.toLinearProgram
        (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) (1 / 4) ∧
      ∀ i, (w i).bitSize ≤ homogeneousDyadicWidthWithWidth I L T := by
  let q := homogeneousBinaryPointToRat z
  let qr := homogeneousDecodeBinaryPoint z
  let a := homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit))
  let P := I.toLinearProgram
  let o := homogeneousSelfDualOffsets P 1 0 1
  have hqDecode : homogeneousDecodeRationalPoint q = qr := homogeneousBinaryPointToRat_decode z
  have hspec :=
    homogeneousRationalPredictorFraction_spec (Fintype.card_pos (α := n ⊕ Unit))
  have ha : (a : ℝ) ∈ Icc 0 (predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit))) :=
    ⟨hspec.1.le, hspec.2.1⟩
  have hg : o.gap ≠ 0 := by
    dsimp only [o]
    rw [homogeneousSelfDualOffsets_unitStart]
    change (Fintype.card n : ℝ) + 1 ≠ 0
    positivity
  obtain ⟨d, hd, hd'⟩ := homogeneousRationalNewtonDirection_spec solve hsolve I hA q 0
    (hqDecode.symm ▸ hq.1)
  rw [hqDecode, Rat.cast_zero] at hd'
  let p := rationalRay q d a
  let pr := homogeneousSelfDualRay qr (homogeneousDecodeRationalPoint d) a
  have hpDecode : homogeneousDecodeRationalPoint p = pr :=
    (rationalRay_decode q d a).trans (congrArg (fun v ↦ homogeneousSelfDualRay v _ _) hqDecode)
  have hp : pr ∈ homogeneousCentralNeighborhood P o (1 / 2) :=
    (homogeneousSelfDualPredictor_mem hq hd' ha).1
  obtain ⟨e, he, he'⟩ := homogeneousRationalNewtonDirection_spec solve hsolve I hA p 1
    (hpDecode.symm ▸ hp.1)
  rw [hpDecode, Rat.cast_one] at he'
  let u := rationalRay p e 1
  let ur := homogeneousDecodeRationalPoint u
  have hstep : IsHomogeneousFractionPredictorCorrectorStep P o a qr ur := by
    refine ⟨_, hd', hp, _, he', ?_⟩
    change homogeneousDecodeRationalPoint (rationalRay p e 1) = _
    rw [rationalRay_decode, hpDecode, Rat.cast_one]
  obtain ⟨v, hv, hw, hmem, hscale⟩ :=
    exists_homogeneousDyadicRoundedStep_withWidth I hA C L hC T hq ht.le hθ
  have hEq : ur = v := fractionStep_unique hA hg hq.1 hstep hv
  refine ⟨homogeneousAffineDyadicRound I C (homogeneousDyadicPrecisionWithWidth m n L T) v, ?_,
    Or.inr ⟨ht, hscale, v, hv, rfl⟩, hmem, hw⟩
  unfold homogeneousEncodedPredictorCorrectorStepWithWidth
  change ((homogeneousRationalNewtonDirection solve I q 0).bind fun d ↦
    (homogeneousRationalNewtonDirection solve I (rationalRay q d a) 1).bind fun e ↦
      some (affineDyadicRoundEncoded C.denominator C.denominator_pos C.origin C.directions
        (homogeneousDyadicPrecisionWithWidth m n L T) (fun i ↦ rationalEncoding (rationalRay
          (rationalRay q d a) e 1 i)))) = _
  rw [hd]
  change ((homogeneousRationalNewtonDirection solve I p 1).bind fun e ↦
    some (affineDyadicRoundEncoded C.denominator C.denominator_pos C.origin C.directions
      (homogeneousDyadicPrecisionWithWidth m n L T)
      (fun i ↦ rationalEncoding (rationalRay p e 1 i)))) = _
  rw [he]
  change some (affineDyadicRoundEncoded C.denominator C.denominator_pos C.origin C.directions
    (homogeneousDyadicPrecisionWithWidth m n L T) (fun i ↦ rationalEncoding (u i))) = _
  rw [affineRoundEncoded_decode, show homogeneousDecodeRationalPoint u = v from hEq]

/-- Above the target, the two rational solves and the integer rounder compute exactly
the feasible bounded-width dyadic transition. -/
theorem homogeneousEncodedPredictorCorrectorStep_spec [DecidableEq m] [DecidableEq n]
    (solve : Matrix (Row m n) (Row m n) ℚ → (Row m n → ℚ) → Option (Row m n → ℚ))
    (hsolve : ∀ A b, (∃ v, A *ᵥ v = b) → ∃ v, solve A b = some v ∧ A *ᵥ v = b)
    (I : IntegerLinearProgram m n) (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (hC : let L := homogeneousIntegerAffineChartWidth I
      (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L) ∧
        ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L)
    (T : ℕ) (z : Col m n → BinaryRational)
    (hq : homogeneousDecodeBinaryPoint z ∈ homogeneousCentralNeighborhood I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) (1 / 4))
    (ht : ((2 : ℝ) ^ T)⁻¹ < (homogeneousDecodeBinaryPoint z).theta)
    (hθ : (homogeneousDecodeBinaryPoint z).theta ≤ 1) :
    ∃ w, homogeneousEncodedPredictorCorrectorStep solve I C T z = some w ∧
      IsHomogeneousDyadicTransition I C T z w ∧
      homogeneousDecodeBinaryPoint w ∈ homogeneousCentralNeighborhood I.toLinearProgram
        (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) (1 / 4) ∧
      ∀ i, (w i).bitSize ≤ homogeneousDyadicWidth I T :=
  homogeneousEncodedPredictorCorrectorStep_spec_withWidth solve hsolve I hA C
    (homogeneousIntegerAffineChartWidth I) hC T z hq ht hθ



omit [Fintype m] [Fintype n] in
/-- Rational decoding does not increase the width bound of the binary coordinates. -/
theorem homogeneousBinaryPointToRat_width (z : Col m n → BinaryRational)
    (Q : ℕ) (hQ : ∀ i, (z i).bitSize ≤ Q) (i : Col m n) :
    RatBinaryWidth Q (homogeneousBinaryPointToRat z i) := by
  have hd : ((z i).denominator : ℤ) ≠ 0 := by exact_mod_cast (z i).denominator_pos.ne'
  have hn : |((z i).numerator : ℝ)| ≤ 2 ^ (z i).bitSize := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact (z i).magnitude_le_pow.1
  have hden : |(((z i).denominator : ℤ) : ℝ)| ≤ 2 ^ (z i).bitSize := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (z i).magnitude_le_pow.2
  unfold homogeneousBinaryPointToRat
  rw [← Int.cast_natCast, ← Rat.divInt_eq_div]
  exact (ratBinaryWidth_of_divInt hd hn hden).mono (hQ i)

private theorem homogeneousRationalPredictorFraction_width (N : ℕ) :
    RatBinaryWidth (N + 2) (homogeneousRationalPredictorFraction N) := by
  let d : ℤ := (2 * (Nat.sqrt N + 1) : ℕ)
  have hd : 0 < d := by positivity
  have hdW : |(d : ℝ)| ≤ 2 ^ (N + 2) := by
    rw [abs_of_pos (by exact_mod_cast hd)]
    have h : 2 * (Nat.sqrt N + 1) ≤ 2 ^ (N + 2) := by
      calc
        _ ≤ 2 * (N + 1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_self N) 1)
        _ ≤ _ := by
          rw [pow_succ, mul_comm (2 : ℕ)]
          exact Nat.mul_le_mul_right 2 (Nat.lt_two_pow_self (n := N + 1)).le
    simpa only [d, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le.mpr h :
      ((2 * (Nat.sqrt N + 1) : ℕ) : ℝ) ≤ ((2 ^ (N + 2) : ℕ) : ℝ))
  have hq : homogeneousRationalPredictorFraction N = Rat.divInt 1 d := by
    simp [homogeneousRationalPredictorFraction, d, Rat.divInt_eq_div]
  rw [hq]
  exact ratBinaryWidth_of_divInt hd.ne' (by norm_num [one_le_pow₀]) hdW

omit [Fintype m] [Fintype n] in
private theorem rationalRay_width (q d : Col m n → ℚ) (a : ℚ) (Q D A : ℕ)
    (hQ : ∀ i, RatBinaryWidth Q (q i)) (hD : ∀ i, RatBinaryWidth D (d i))
    (hA : RatBinaryWidth A a) (i : Col m n) :
    RatBinaryWidth (Q + A + D + 1) (rationalRay q d a i) := by
  have hp := (hA.mul_with_intermediate (hD i)).2.2
  simpa only [rationalRay, Nat.add_assoc] using
    ((hQ i).add_sub_with_intermediate hp).2.2.2.2.2.1

/-- Width of the rational predictor point before reconstruction in the affine chart. -/
def homogeneousRationalPredictorPointWidth (I : IntegerLinearProgram m n) (Q : ℕ) : ℕ :=
  Q + (Fintype.card (n ⊕ Unit) + 2) + homogeneousRationalNewtonDirectionWidth I Q 0 + 1

/-- Width of the rational corrected point before its coordinates are rounded. -/
def homogeneousRationalCorrectedPointWidth (I : IntegerLinearProgram m n) (Q : ℕ) : ℕ :=
  let W := homogeneousRationalPredictorPointWidth I Q
  W + homogeneousRationalNewtonDirectionWidth I W 0 + 1

/-- The operand and output bounds of both Newton solves and the rational
predictor and corrector points prior to affine reconstruction. -/
def HomogeneousEncodedListedStepWithin [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (z : Col m n → BinaryRational) (Q : ℕ)
    (rows : List (Row m n)) : Prop :=
    let q := homogeneousBinaryPointToRat z
    let a := homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit))
    let solve := fun A b ↦ (listedRationalCompatibleSolve A b rows rows).1
    HomogeneousListedNewtonWithin I q 0 Q 0 rows ∧
    ∃ d, homogeneousRationalNewtonDirection solve I q 0 = some d ∧
      (∀ i, RatBinaryWidth (homogeneousRationalNewtonDirectionWidth I Q 0) (d i)) ∧
      let p := rationalRay q d a
      (∀ i, RatBinaryWidth (homogeneousRationalPredictorPointWidth I Q) (p i)) ∧
      HomogeneousListedNewtonWithin I p 1 (homogeneousRationalPredictorPointWidth I Q) 0 rows ∧
      ∃ e, homogeneousRationalNewtonDirection solve I p 1 = some e ∧
        (∀ i, RatBinaryWidth
          (homogeneousRationalNewtonDirectionWidth I (homogeneousRationalPredictorPointWidth I Q) 0)
          (e i)) ∧
        ∀ i, RatBinaryWidth (homogeneousRationalCorrectedPointWidth I Q) (rationalRay p e 1 i)

/-- Both listed Newton solves have bounded elimination operands. Their rays
and the intermediate point used to assemble the corrector have polynomial width. -/
theorem homogeneousEncodedListedStep_rayWidths [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (z : Col m n → BinaryRational) (Q : ℕ) (hQ : ∀ i, (z i).bitSize ≤ Q)
    (hq : homogeneousDecodeBinaryPoint z ∈ homogeneousCentralNeighborhood I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) (1 / 4))
    (rows : List (Row m n)) (hrows : ∀ i : Row m n, i ∈ rows) :
    HomogeneousEncodedListedStepWithin I z Q rows := by
  unfold HomogeneousEncodedListedStepWithin
  intro q a solve
  let P := I.toLinearProgram
  let o := homogeneousSelfDualOffsets P 1 0 1
  let N := Fintype.card (n ⊕ Unit)
  let D := homogeneousRationalNewtonDirectionWidth I Q 0
  let W := homogeneousRationalPredictorPointWidth I Q
  have hqDecode : homogeneousDecodeRationalPoint q = homogeneousDecodeBinaryPoint z :=
    homogeneousBinaryPointToRat_decode z
  have hqI : homogeneousDecodeRationalPoint q ∈ homogeneousSelfDualInterior P o :=
    hqDecode.symm ▸ hq.1
  have hqW := homogeneousBinaryPointToRat_width z Q hQ
  have hzero : RatBinaryWidth 0 0 := by norm_num [RatBinaryWidth]
  have hone : RatBinaryWidth 0 1 := by norm_num [RatBinaryWidth]
  have haW := homogeneousRationalPredictorFraction_width N
  obtain ⟨d, hd, hdW⟩ :=
    homogeneousRationalListedNewtonDirection_width I hA q 0 Q 0 hqW hzero hqI rows hrows
  have hsolve A b (h : ∃ v, A *ᵥ v = b) : ∃ v, solve A b = some v ∧ A *ᵥ v = b := by
    have hs := listedRationalCompatibleSolve_correct A b rows rows hrows hrows
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hs.2.mpr h)
    exact ⟨v, hv, hs.1 v hv⟩
  obtain ⟨u, hu, huSpec⟩ := homogeneousRationalNewtonDirection_spec solve hsolve I hA q 0 hqI
  rw [hd] at hu
  cases hu
  rw [hqDecode, Rat.cast_zero] at huSpec
  have hspec := homogeneousRationalPredictorFraction_spec (Fintype.card_pos (α := n ⊕ Unit))
  have ha : (a : ℝ) ∈ Icc 0 (predictorCorrectorUniformStep N) := ⟨hspec.1.le, hspec.2.1⟩
  let p := rationalRay q d a
  have hpW (i) : RatBinaryWidth W (p i) := rationalRay_width q d a Q D (N + 2) hqW hdW haW i
  have hp : homogeneousDecodeRationalPoint p ∈ homogeneousSelfDualInterior P o := by
    rw [rationalRay_decode, hqDecode]
    exact (homogeneousSelfDualPredictor_mem hq huSpec ha).1.1
  obtain ⟨e, he, heW⟩ :=
    homogeneousRationalListedNewtonDirection_width I hA p 1 W 0 hpW hone hp rows hrows
  refine ⟨homogeneousRationalListedNewton_eliminationWidth I q 0 Q 0 hqW hzero hqI rows hrows,
    d, hd, hdW, hpW,
    homogeneousRationalListedNewton_eliminationWidth I p 1 W 0 hpW hone hp rows hrows,
    e, he, heW, fun i ↦ ?_⟩
  simpa only [Nat.add_zero, homogeneousRationalCorrectedPointWidth] using
    rationalRay_width p e 1 W _ 0 hpW heW hone i

/-- The floor and integer reconstruction of the exact corrected point have
bounded intermediates at the grid used by the native homogeneous step. -/
theorem homogeneousEncodedListedStep_roundWidth [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (z : Col m n → BinaryRational) (Q : ℕ)
    (rows : List (Row m n)) (hstep : HomogeneousEncodedListedStepWithin I z Q rows)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (L T : ℕ) (hC : (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L) ∧
      ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L) :
    let q := homogeneousBinaryPointToRat z
    let a := homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit))
    ∃ d, (homogeneousListedNewtonQuery I q 0 rows).1 = some d ∧
      let p := rationalRay q d a
      ∃ e, (homogeneousListedNewtonQuery I p 1 rows).1 = some e ∧
        AffineDyadicRoundWithin C.denominator C.origin C.directions
          (homogeneousDyadicPrecisionWithWidth m n L T) L
          (2 * homogeneousRationalCorrectedPointWidth I Q + 3)
          (fun i ↦ rationalEncoding (rationalRay p e 1 i)) := by
  intro q a
  obtain ⟨_, d, hd, _, _, _, e, he, _, hw⟩ := hstep
  exact ⟨d, hd, e, he, affineDyadicRoundWithin _ _ _ _ _ _ hC.1 hC.2.1 hC.2.2
    (fun i ↦ (hw i).bitSize)⟩

/-- Execute the listed predictor and corrector while counting their queries
and the remaining coordinate, floor, and reconstruction operations. -/
def homogeneousEncodedListedStepWithWork [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (rows : List (Row m n))
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (L T : ℕ) (z : Col m n → BinaryRational) : Option (Col m n → BinaryRational) × ℕ :=
  let q := homogeneousBinaryPointToRat z
  let a := homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit))
  let d := homogeneousListedNewtonQuery I q 0 rows
  let W := 256 * (Fintype.card (Col m n) + 1) ^ 3
  match d.1 with
  | none => (none, W + d.2)
  | some d' =>
    let p := rationalRay q d' a
    let e := homogeneousListedNewtonQuery I p 1 rows
    (e.1.map (fun e' ↦ affineDyadicRoundEncoded C.denominator C.denominator_pos
      C.origin C.directions (homogeneousDyadicPrecisionWithWidth m n L T)
      (fun i ↦ rationalEncoding (rationalRay p e' 1 i))), W + d.2 + e.2)

/-- The counted native step computes exactly the rounded predictor-corrector. -/
theorem homogeneousEncodedListedStepWithWork_result [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (rows : List (Row m n))
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (L T : ℕ) (z : Col m n → BinaryRational) :
    (homogeneousEncodedListedStepWithWork I rows C L T z).1 =
      homogeneousEncodedPredictorCorrectorStepWithWidth
        (fun A b ↦ (listedRationalCompatibleSolve A b rows rows).1) I C L T z := by
  unfold homogeneousEncodedListedStepWithWork homogeneousEncodedPredictorCorrectorStepWithWidth
  dsimp only
  rw [← homogeneousListedNewtonQuery_result]
  split
  · rename_i hd
    rw [hd]
    rfl
  · rename_i d hd
    rw [hd]
    let p := rationalRay (homogeneousBinaryPointToRat z) d
      (homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit)))
    let finish := fun e ↦ affineDyadicRoundEncoded C.denominator C.denominator_pos
      C.origin C.directions (homogeneousDyadicPrecisionWithWidth m n L T)
      (fun i ↦ rationalEncoding (rationalRay p e 1 i))
    change (homogeneousListedNewtonQuery I p 1 rows).1.map finish =
      (homogeneousRationalNewtonDirection
        (fun A b ↦ (listedRationalCompatibleSolve A b rows rows).1) I p 1).bind (some ∘ finish)
    rw [← homogeneousListedNewtonQuery_result]
    cases (homogeneousListedNewtonQuery I p 1 rows).1 <;> rfl

/-- A complete rational step makes at most two cubic Newton queries.
The other scalar arithmetic is bounded by the packed coordinate count. -/
theorem homogeneousEncodedListedStepWithWork_operations_le [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (rows : List (Row m n))
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (L T : ℕ) (z : Col m n → BinaryRational) {D : ℕ}
    (hr : rows.length ≤ D) (hN : Fintype.card (Row m n) ≤ D) (hD : 1 ≤ D) :
    (homogeneousEncodedListedStepWithWork I rows C L T z).2 ≤
      256 * (Fintype.card (Col m n) + 1) ^ 3 + 80 * (D + 1) ^ 3 := by
  unfold homogeneousEncodedListedStepWithWork
  dsimp only
  have hp := homogeneousListedNewtonQuery_operations_le I (homogeneousBinaryPointToRat z) 0
    rows hr hN hD
  split
  · omega
  · rename_i d hd
    have hc := homogeneousListedNewtonQuery_operations_le I
      (rationalRay (homogeneousBinaryPointToRat z) d
        (homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit)))) 1 rows hr hN hD
    omega

end Ye
