/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousEncodedStep
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousRationalFace
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousDyadicTermination

/-!
# Ye, Section 5.3.2: A deterministic rational homogeneous run

The executable run of the bit-complexity version of the homogeneous algorithm of Section 5.3.2 of
[ye1997interior]: from the all-ones start, apply the rational step until the dyadic target is
reached, then the exact rational face correction. The run computes the verified trace, and the solve
returns an exact solution of (HSDP).

## Main results

* `Ye.homogeneousEncodedRun_spec`: the run computes the verified trace.
* `Ye.homogeneousEncodedSolve_spec`: the solve returns an exact solution.
-/

open Matrix Set

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private abbrev Row (m n : Type*) := (m ⊕ Unit) ⊕ (n ⊕ Unit)
private abbrev Col (m n : Type*) := HomogeneousSupportColumn m n

private def encodedUnitStart : Col m n → BinaryRational :=
  Sum.elim (Sum.elim (Sum.elim (fun _ ↦ ⟨0, 1, by decide⟩) (fun _ ↦ ⟨1, 1, by decide⟩))
    (fun _ ↦ ⟨1, 1, by decide⟩)) (fun _ ↦ ⟨1, 1, by decide⟩)

omit [Fintype m] [Fintype n] in
private theorem encodedUnitStart_decode :
    homogeneousDecodeBinaryPoint (encodedUnitStart : Col m n → BinaryRational) =
      homogeneousSelfDualUnitStart m n := by
  simp only [homogeneousDecodeBinaryPoint, homogeneousSelfDualUnitStart, encodedUnitStart,
    homogeneousSelfDualOfSkewCoordinates, BinaryRational.value, Sum.elim_inl, Sum.elim_inr,
    Int.cast_zero, Int.cast_one, Nat.cast_one, div_one]
  rfl

private def encodedReached (T : ℕ) (z : Col m n → BinaryRational) : Prop :=
  homogeneousBinaryPointToRat z (.inl (.inl (.inr ()))) ≤ ((2 : ℚ) ^ T)⁻¹

private instance (T : ℕ) (z : Col m n → BinaryRational) : Decidable (encodedReached T z) :=
  inferInstanceAs (Decidable
    (homogeneousBinaryPointToRat z (.inl (.inl (.inr ()))) ≤ ((2 : ℚ) ^ T)⁻¹))

omit [Fintype m] [Fintype n] in
private theorem encodedReached_iff (T : ℕ) (z : Col m n → BinaryRational) :
    encodedReached T z ↔ (homogeneousDecodeBinaryPoint z).theta ≤ ((2 : ℝ) ^ T)⁻¹ := by
  have h := congrArg HomogeneousSelfDualPoint.theta (homogeneousBinaryPointToRat_decode z)
  change ((homogeneousBinaryPointToRat z (.inl (.inl (.inr ())))) : ℝ) =
    (homogeneousDecodeBinaryPoint z).theta at h
  rw [← h, encodedReached, ← Rat.cast_le (K := ℝ)]
  simp only [Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat]

/-- Start at the unit point, apply the encoded rational transition until the target
is reached, and retain the successful binary encoding at later indices. -/
def homogeneousEncodedRunWithWidth [DecidableEq m] [DecidableEq n]
    (solve : Matrix (Row m n) (Row m n) ℚ → (Row m n → ℚ) → Option (Row m n → ℚ))
    (I : IntegerLinearProgram m n)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (L T : ℕ) : ℕ → Option (Col m n → BinaryRational)
  | 0 => some encodedUnitStart
  | k + 1 => (homogeneousEncodedRunWithWidth solve I C L T k).bind fun z ↦
      if encodedReached T z then some z
      else homogeneousEncodedPredictorCorrectorStepWithWidth solve I C L T z

/-- The bounded rational trace with the default chart width. -/
def homogeneousEncodedRun [DecidableEq m] [DecidableEq n]
    (solve : Matrix (Row m n) (Row m n) ℚ → (Row m n → ℚ) → Option (Row m n → ℚ))
    (I : IntegerLinearProgram m n)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (T : ℕ) : ℕ → Option (Col m n → BinaryRational) :=
  homogeneousEncodedRunWithWidth solve I C (homogeneousIntegerAffineChartWidth I) T

/-- Evaluate each rounded coordinate before the next iteration so later
Newton solves can reuse the current point. -/
def homogeneousEncodedRunBuffered [DecidableEq m] [DecidableEq n]
    (solve : Matrix (Row m n) (Row m n) ℚ → (Row m n → ℚ) → Option (Row m n → ℚ))
    (I : IntegerLinearProgram m n)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (cols : List (Col m n)) (L T : ℕ) : ℕ → Option (Col m n → BinaryRational)
  | 0 => some encodedUnitStart
  | k + 1 => (homogeneousEncodedRunBuffered solve I C cols L T k).bind fun z ↦
      if encodedReached T z then some z
      else (homogeneousEncodedPredictorCorrectorStepWithWidth solve I C L T z).map
        (materializeListed cols)

/-- Storing the rounded coordinates preserves the complete trace. -/
theorem homogeneousEncodedRunBuffered_eq [DecidableEq m] [DecidableEq n]
    (solve : Matrix (Row m n) (Row m n) ℚ → (Row m n → ℚ) → Option (Row m n → ℚ))
    (I : IntegerLinearProgram m n)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (cols : List (Col m n)) (L T k : ℕ) :
    homogeneousEncodedRunBuffered solve I C cols L T k =
      homogeneousEncodedRunWithWidth solve I C L T k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [homogeneousEncodedRunBuffered, homogeneousEncodedRunWithWidth, ih]
      have hm : materializeListed (α := BinaryRational) cols = id :=
        funext (materializeListed_eq cols)
      simp [hm]

/-- The buffered listed run with the arithmetic charge of each actual
predictor-corrector and of its rational stopping comparison. -/
def homogeneousEncodedListedRunWithWork [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (rows : List (Row m n)) (cols : List (Col m n))
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (L T : ℕ) : ℕ → Option (Col m n → BinaryRational) × ℕ
  | 0 => (some encodedUnitStart, 0)
  | k + 1 =>
    let prev := homogeneousEncodedListedRunWithWork I rows cols C L T k
    match prev.1 with
    | none => (none, prev.2)
    | some z =>
      if encodedReached T z then (some z, prev.2 + 16)
      else
        let out := homogeneousEncodedListedStepWithWork I rows C L T z
        (out.1.map (materializeListed cols), prev.2 + 16 + out.2)

/-- The work accounting preserves the rounded buffered state at every index. -/
theorem homogeneousEncodedListedRunWithWork_result [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (rows : List (Row m n)) (cols : List (Col m n))
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (L T k : ℕ) :
    (homogeneousEncodedListedRunWithWork I rows cols C L T k).1 =
      homogeneousEncodedRunBuffered (fun A b ↦ (listedRationalCompatibleSolve A b rows rows).1)
        I C cols L T k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [homogeneousEncodedListedRunWithWork, homogeneousEncodedRunBuffered, ← ih]
    dsimp only
    cases (homogeneousEncodedListedRunWithWork I rows cols C L T k).1 with
    | none => rfl
    | some z =>
      by_cases h : encodedReached T z
      · simp only [h, ite_true, Option.bind_some]
      · simp only [h, ite_false, Option.bind_some, homogeneousEncodedListedStepWithWork_result]

/-- Work is linear in the integer horizon, with the recorded bound for
two listed Newton queries at each active iteration. -/
theorem homogeneousEncodedListedRunWithWork_operations_le [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (rows : List (Row m n)) (cols : List (Col m n))
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (L T k : ℕ) {D : ℕ}
    (hr : rows.length ≤ D) (hN : Fintype.card (Row m n) ≤ D) (hD : 1 ≤ D) :
    let W := 256 * (Fintype.card (Col m n) + 1) ^ 3 + 80 * (D + 1) ^ 3 + 16
    (homogeneousEncodedListedRunWithWork I rows cols C L T k).2 ≤ k * W := by
  intro W
  induction k with
  | zero => simp [homogeneousEncodedListedRunWithWork]
  | succ k ih =>
    rw [homogeneousEncodedListedRunWithWork, Nat.succ_mul]
    dsimp only
    set prev := homogeneousEncodedListedRunWithWork I rows cols C L T k
    have hW : 16 ≤ W := by dsimp [W]; omega
    cases hp : prev.1 with
    | none =>
      exact (show prev.2 ≤ k * W from ih).trans (Nat.le_add_right _ _)
    | some z =>
      dsimp only
      split
      · exact Nat.add_le_add ih hW
      · have hs := homogeneousEncodedListedStepWithWork_operations_le I rows C L T z hr hN hD
        change (homogeneousEncodedListedStepWithWork I rows C L T z).2 ≤
          256 * (Fintype.card (Col m n) + 1) ^ 3 + 80 * (D + 1) ^ 3 at hs
        change prev.2 + 16 + (homogeneousEncodedListedStepWithWork I rows C L T z).2 ≤ k * W + W
        have hstep : 16 + (homogeneousEncodedListedStepWithWork I rows C L T z).2 ≤ W := by
          dsimp only [W]
          omega
        rw [Nat.add_assoc]
        exact Nat.add_le_add ih hstep

private theorem rationalDyadicTransition_eq_of_decode {I : IntegerLinearProgram m n}
    {C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs}
    {L T : ℕ} {z z' w w' : Col m n → BinaryRational}
    (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (hq : homogeneousDecodeBinaryPoint z ∈ homogeneousSelfDualInterior I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1))
    (ht : ((2 : ℝ) ^ T)⁻¹ < (homogeneousDecodeBinaryPoint z).theta)
    (he : homogeneousDecodeBinaryPoint z = homogeneousDecodeBinaryPoint z')
    (hw : IsHomogeneousDyadicTransitionWithWidth I C L T z w)
    (hw' : IsHomogeneousDyadicTransitionWithWidth I C L T z' w') : w = w' := by
  have hg : (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1).gap ≠ 0 := by
    rw [homogeneousSelfDualOffsets_unitStart]
    change (Fintype.card n : ℝ) + 1 ≠ 0
    positivity
  have ht' : ((2 : ℝ) ^ T)⁻¹ < (homogeneousDecodeBinaryPoint z').theta :=
    (congrArg HomogeneousSelfDualPoint.theta he) ▸ ht
  obtain ⟨_, _, u, hu, rfl⟩ := (hw.resolve_left fun h ↦ (not_le.mpr ht) h.1)
  obtain ⟨_, _, u', hu', rfl⟩ := (hw'.resolve_left fun h ↦ (not_le.mpr ht') h.1)
  rw [← he] at hu'
  obtain ⟨d, hd, hp, e, hE, rfl⟩ := hu
  obtain ⟨d', hd', _, e', hE', rfl⟩ := hu'
  have hdir := homogeneousSelfDualNewtonSystem_unique hA hg hq hd hd'
  subst d'
  rw [homogeneousSelfDualNewtonSystem_unique hA hg hp.1 hE hE']

/-- The deterministic run computes the verified centered trace with its fixed width.
At the prescribed index it satisfies the dyadic stopping test. -/
theorem homogeneousEncodedRun_spec_withWidth [DecidableEq m] [DecidableEq n]
    (solve : Matrix (Row m n) (Row m n) ℚ → (Row m n → ℚ) → Option (Row m n → ℚ))
    (hsolve : ∀ A b, (∃ v, A *ᵥ v = b) → ∃ v, solve A b = some v ∧ A *ᵥ v = b)
    (I : IntegerLinearProgram m n) (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (L : ℕ) (hC : (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L) ∧
        ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L)
    (T k : ℕ) :
    ∃ z, homogeneousEncodedRunWithWidth solve I C L T k = some z ∧
      homogeneousDecodeBinaryPoint z ∈ homogeneousCentralNeighborhood I.toLinearProgram
        (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) (1 / 4) ∧
      (∀ i, (z i).bitSize ≤ homogeneousDyadicWidthWithWidth I L T) ∧
      (k = homogeneousDyadicIterationBound (Fintype.card (n ⊕ Unit)) T →
        (homogeneousDecodeBinaryPoint z).theta ≤ ((2 : ℝ) ^ T)⁻¹) := by
  obtain ⟨f, hstart, hf, _, hfstep, hfθ⟩ := exists_homogeneousDyadicRun_withWidth I hA C L hC T
  have hcompute (k : ℕ) : ∃ z, homogeneousEncodedRunWithWidth solve I C L T k = some z ∧
      homogeneousDecodeBinaryPoint z = homogeneousDecodeBinaryPoint (f k) ∧
      ∀ i, (z i).bitSize ≤ homogeneousDyadicWidthWithWidth I L T := by
    induction k with
    | zero =>
      refine ⟨encodedUnitStart, rfl, encodedUnitStart_decode.trans hstart.symm, ?_⟩
      have h3 : 3 ≤ homogeneousDyadicWidthWithWidth I L T := by
        unfold homogeneousDyadicWidthWithWidth
        omega
      rintro (((i | i) | i) | i) <;> exact h3
    | succ k ih =>
      obtain ⟨z, hz, hDecode, hw⟩ := ih
      have hq := hDecode.symm ▸ hf k
      have hnext := hfstep k
      by_cases hhit : encodedReached T z
      · have hbelow := (encodedReached_iff T z).1 hhit
        have hbelow' : (homogeneousDecodeBinaryPoint (f k)).theta ≤ ((2 : ℝ) ^ T)⁻¹ :=
          (congrArg HomogeneousSelfDualPoint.theta hDecode) ▸ hbelow
        have hre := (hnext.resolve_right (fun h ↦ (not_lt.mpr hbelow') h.1)).2
        refine ⟨z, ?_, ?_, hw⟩
        · rw [homogeneousEncodedRunWithWidth, hz]
          exact ite_eq_left hhit
        · rw [show f (k + 1) = f k from hre]
          exact hDecode
      · have ht := lt_of_not_ge (mt (encodedReached_iff T z).2 hhit)
        have hθ : (homogeneousDecodeBinaryPoint z).theta ≤ 1 := by
          have hI : ∀ l, (homogeneousDecodeBinaryPoint (f l)).theta ≤ 1 := by
            intro l
            induction l with
            | zero =>
              rw [hstart]
              exact le_rfl
            | succ l ih =>
              rcases hfstep l with (⟨_, he⟩ | ⟨ht, hdec, _⟩)
              · rw [show f (l + 1) = f l from he]
                exact ih
              · have hs :=
                  homogeneousRationalPredictorFraction_spec (Fintype.card_pos (α := n ⊕ Unit))
                have hpos : 0 ≤ (homogeneousDecodeBinaryPoint (f l)).theta :=
                  (show 0 ≤ ((2 : ℝ) ^ T)⁻¹ by positivity).trans ht.le
                exact hdec.trans (by
                  nlinarith only [mul_nonneg hs.1.le hpos, ih])
          rw [hDecode]
          exact hI k
        obtain ⟨w, hcode, htrans, _, hw'⟩ :=
          homogeneousEncodedPredictorCorrectorStep_spec_withWidth
            solve hsolve I hA C L hC T z hq ht hθ
        have hEq := rationalDyadicTransition_eq_of_decode hA hq.1 ht hDecode htrans hnext
        refine ⟨w, ?_, congrArg homogeneousDecodeBinaryPoint hEq, hw'⟩
        rw [homogeneousEncodedRunWithWidth, hz]
        rw [show (some z : Option (Col m n → BinaryRational)).bind _ =
          if encodedReached T z then some z else
            homogeneousEncodedPredictorCorrectorStepWithWidth solve I C L T z from rfl,
          ite_eq_right hhit]
        exact hcode
  obtain ⟨z, hz, he, hw⟩ := hcompute k
  refine ⟨z, hz, he.symm ▸ hf k, hw, ?_⟩
  intro hk
  rw [he, hk]
  exact hfθ

/-- The deterministic run computes the verified centered trace with its fixed width.
At the prescribed index it satisfies the dyadic stopping test. -/
theorem homogeneousEncodedRun_spec [DecidableEq m] [DecidableEq n]
    (solve : Matrix (Row m n) (Row m n) ℚ → (Row m n → ℚ) → Option (Row m n → ℚ))
    (hsolve : ∀ A b, (∃ v, A *ᵥ v = b) → ∃ v, solve A b = some v ∧ A *ᵥ v = b)
    (I : IntegerLinearProgram m n) (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (hC : let L := homogeneousIntegerAffineChartWidth I
      (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L) ∧
        ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L)
    (T k : ℕ) :
    ∃ z, homogeneousEncodedRun solve I C T k = some z ∧
      homogeneousDecodeBinaryPoint z ∈ homogeneousCentralNeighborhood I.toLinearProgram
        (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) (1 / 4) ∧
      (∀ i, (z i).bitSize ≤ homogeneousDyadicWidth I T) ∧
      (k = homogeneousDyadicIterationBound (Fintype.card (n ⊕ Unit)) T →
        (homogeneousDecodeBinaryPoint z).theta ≤ ((2 : ℝ) ^ T)⁻¹) :=
  homogeneousEncodedRun_spec_withWidth solve hsolve I hA C (homogeneousIntegerAffineChartWidth I)
    hC T k

/-- Apply the bounded rational HSD trajectory and its final rational face correction. -/
noncomputable def homogeneousEncodedSolveWithWidth [DecidableEq m] [DecidableEq n]
    (solve : Matrix (Row m n) (Row m n) ℚ → (Row m n → ℚ) → Option (Row m n → ℚ))
    (I : IntegerLinearProgram m n)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (L : ℕ) :
    Option (Col m n → ℚ) :=
  let T := homogeneousDyadicTerminationExponent I
  let K := homogeneousDyadicIterationBound (Fintype.card (n ⊕ Unit)) T
  (homogeneousEncodedRunWithWidth solve I C L T K).bind
    (fun z ↦ homogeneousRationalFaceCorrection I (homogeneousBinaryPointToRat z))

/-- The bounded rational solve with the default chart width. -/
noncomputable def homogeneousEncodedSolve [DecidableEq m] [DecidableEq n]
    (solve : Matrix (Row m n) (Row m n) ℚ → (Row m n → ℚ) → Option (Row m n → ℚ))
    (I : IntegerLinearProgram m n)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs) :
    Option (Col m n → ℚ) :=
  homogeneousEncodedSolveWithWidth solve I C (homogeneousIntegerAffineChartWidth I)

/-- The deterministic rational solve returns a verifiable exact homogeneous solution. -/
theorem homogeneousEncodedSolve_spec_withWidth [DecidableEq m] [DecidableEq n] [Nonempty n]
    (solve : Matrix (Row m n) (Row m n) ℚ → (Row m n → ℚ) → Option (Row m n → ℚ))
    (hsolve : ∀ A b, (∃ v, A *ᵥ v = b) → ∃ v, solve A b = some v ∧ A *ᵥ v = b)
    (I : IntegerLinearProgram m n) (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (L : ℕ) (hC : (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L) ∧
        ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L) :
    ∃ sol, homogeneousEncodedSolveWithWidth solve I C L = some sol ∧
      IsHomogeneousTerminationSolution I.toLinearProgram (homogeneousDecodeRationalPoint sol) := by
  classical
  let T := homogeneousDyadicTerminationExponent I
  let K := homogeneousDyadicIterationBound (Fintype.card (n ⊕ Unit)) T
  obtain ⟨a, ha, hmem, _, hscale⟩ :=
    homogeneousEncodedRun_spec_withWidth solve hsolve I hA C L hC T K
  obtain ⟨z, hz, hlim⟩ := exists_homogeneousDyadicTolerance_le_supportTolerance I
  obtain ⟨q, hcorr, hq⟩ := homogeneousSupportCorrection_of_tolerance (by norm_num)
    (by norm_num) hmem hz ((hscale rfl).trans hlim)
  let aRat := homogeneousBinaryPointToRat a
  have hprobe : (homogeneousDenseExactProbe I.toLinearProgram (homogeneousDecodeRationalPoint
      aRat)).1 = some q := by
    rw [show homogeneousDecodeRationalPoint aRat = _ from homogeneousBinaryPointToRat_decode a]
    simp only [homogeneousDenseExactProbe, homogeneousDenseSupportCorrection_eq,
      Option.filter_eq_some_iff, decide_eq_true_eq]
    exact ⟨hcorr, hq⟩
  obtain ⟨sol, hsol, _, hverified⟩ := homogeneousRationalFaceCorrection_of_probe I aRat hprobe
  refine ⟨sol, ?_, hverified⟩
  change (homogeneousEncodedRunWithWidth solve I C L T K).bind
    (fun z ↦ homogeneousRationalFaceCorrection I (homogeneousBinaryPointToRat z)) = some sol
  rw [ha]
  exact hsol

/-- The deterministic rational solve returns a verifiable exact homogeneous solution. -/
theorem homogeneousEncodedSolve_spec [DecidableEq m] [DecidableEq n] [Nonempty n]
    (solve : Matrix (Row m n) (Row m n) ℚ → (Row m n → ℚ) → Option (Row m n → ℚ))
    (hsolve : ∀ A b, (∃ v, A *ᵥ v = b) → ∃ v, solve A b = some v ∧ A *ᵥ v = b)
    (I : IntegerLinearProgram m n) (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (hC : let L := homogeneousIntegerAffineChartWidth I
      (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L) ∧
        ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L) :
    ∃ sol, homogeneousEncodedSolve solve I C = some sol ∧
      IsHomogeneousTerminationSolution I.toLinearProgram (homogeneousDecodeRationalPoint sol) :=
  homogeneousEncodedSolve_spec_withWidth
    solve hsolve I hA C (homogeneousIntegerAffineChartWidth I) hC


end Ye
