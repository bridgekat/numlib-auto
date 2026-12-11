import NumlibSurface.Ye.Chapter05.Section03.HomogeneousRationalSolve
import NumlibSurface.Ye.Chapter05.Section03.HomogeneousDyadicRun
import NumlibSurface.Ye.Chapter09.Section03.RationalAffineRound

/-!
# Ye, §5.3.2. Rational homogeneous steps with integer affine rounding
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
noncomputable def homogeneousEncodedPredictorCorrectorStepWithWidth [DecidableEq m] [DecidableEq n]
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
noncomputable def homogeneousEncodedPredictorCorrectorStep [DecidableEq m] [DecidableEq n]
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


end Ye
