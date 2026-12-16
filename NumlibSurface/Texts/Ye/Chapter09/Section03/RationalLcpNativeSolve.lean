/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseEncodedCappedLcpRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalLcpFaceLayout
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalLcpLinearizedDual
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalBitAccounting

/-!
# Ye, Section 9.3.3: Executable rounded LCP with Phase I and original rational recovery

The rational potential-reduction algorithm returns a small-gap feasible pair, a rational
approximate KKT certificate, or a normalized Farkas separator. The arithmetic work and
operand bounds give the dense binary charge in `Ye.corollary_9_25_bit_complexity`.

## Deviations from the source

* **Corollary 9.25** (reading). The approximation scheme is stated in an explicit binary cost model,
  with a Farkas certificate for infeasible data. See `Ye.corollary_9_25_bit_complexity`.
-/

open Matrix

namespace Ye

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

local notation "Start" => ((n ⊕ n) ⊕ Unit) → BinaryRational
local notation "OrigRow" => (n ⊕ Unit) ⊕ ((n ⊕ n) ⊕ Unit)
local notation "CapRow" => ((n ⊕ Unit) ⊕ Unit) ⊕ (((n ⊕ n) ⊕ Unit) ⊕ Unit)
local notation "Pair" a => GlcpPhaseIPaired (encodedLcpPhaseIPoint a)
local notation "Free" a => GlcpPhaseIFree (encodedLcpPhaseIPoint a)

private def encodeRational (x : ℚ) : BinaryRational := ⟨x.num, x.den, x.den_pos⟩

@[simp] private theorem encodeRational_value (x : ℚ) : (encodeRational x).value = (x : ℝ) := by
  change (x.num : ℝ) / x.den = (x : ℝ)
  rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]

private def encodedLcpCap (M : n → n → BinaryRational) (q : n → BinaryRational) : BinaryRational :=
  ⟨((2 ^ (encodedLcpPhaseIProgram M q).sumCapExponent + 1 : ℕ) : ℤ), 1, Nat.one_pos⟩

omit [Nonempty n] in
private theorem encodedLcpCap_bitSize_le (M : n → n → BinaryRational) (q : n → BinaryRational) :
    (encodedLcpCap M q).bitSize ≤ 2 * ((encodedLcpPhaseIProgram M q).sumCapExponent + 1) + 3 := by
  apply BinaryRational.bitSize_le_of_magnitudes
  · change ((((2 ^ (encodedLcpPhaseIProgram M q).sumCapExponent + 1 : ℕ) : ℤ).natAbs : ℕ) : ℝ) ≤ _
    rw [Int.natAbs_natCast, pow_succ]
    push_cast
    linarith only [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)
      (n := (encodedLcpPhaseIProgram M q).sumCapExponent)]
  · rw [show (encodedLcpCap M q).denominator = 1 from rfl, Nat.cast_one]
    exact one_le_pow₀ (by norm_num)

omit [Nonempty n] in
private theorem encodedLcpCap_value (M : n → n → BinaryRational) (q : n → BinaryRational) :
    (encodedLcpCap M q).value = (encodedLcpPhaseIProgram M q).phaseICap := by
  simp [encodedLcpCap, EncodedLinearProgram.phaseICap, BinaryRational.value]

omit [Nonempty n] in
private theorem encodedLcpCap_one_le (M : n → n → BinaryRational)
    (q : n → BinaryRational) : 1 ≤ (encodedLcpCap M q).value := by
  rw [encodedLcpCap_value]
  unfold EncodedLinearProgram.phaseICap
  linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (encodedLcpPhaseIProgram M q).sumCapExponent]

private def encodedLcpCappedFaceProgram (M : n → n → BinaryRational)
    (q : n → BinaryRational) (a : Start) :
    EncodedLinearProgram (n ⊕ Unit) ((Pair a) ⊕ (Pair a) ⊕ ((Free a) ⊕ Unit)) :=
  encodedGlcpSumCap (encodedLcpPhaseIReducedCoefficients M a)
    (encodedLcpPhaseIProgram M q).b (encodedLcpCap M q)

omit [Fintype n] [Nonempty n] in
private theorem encodedLcpCappedFace_rhs (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational) :
    (fun i ↦ ((encodedLcpPhaseIProgram M₀ q₀).b i).value) = -(fun i ↦ (q₀ i).value) := by
  exact (encodedLcpPhaseIProgram_eq M₀ q₀).2

private theorem encodedLcpNativeFaceStart (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    {u : (n ⊕ n) ⊕ Unit → ℚ}
    (hu : encodedRationalLcpPhaseI M₀ q₀ rowsCap hrowsCap rows hrows = some (.inl u)) :
    let a : Start := encodeRational ∘ u
    letI := encodedLcpPhaseIPairedFintype a
    letI := encodedLcpPhaseIFreeFintype a
    let M := Matrix.of fun i j ↦ (M₀ i j).value
    let q := fun i ↦ (q₀ i).value
    let C : Matrix n PEmpty.{1} ℝ := 0
    let p := encodedLcpPhaseIPoint a
    let R := (encodedLcpCap M₀ q₀).value
    let A' := glcpPhaseIPairedMatrix p M
    let B' := glcpPhaseIPairedMatrix p (-1 : Matrix n n ℝ)
    let C' := glcpPhaseIFreeMatrix p M (-1) C
    p ∈ glcpFeasible M (-1) C (-q) ∧
    (∀ i, glcpPotentialCoordinates p i = 0 →
      ∀ w ∈ glcpFeasible M (-1) C (-q), glcpPotentialCoordinates w i = 0) ∧
    glcpSumCapDominates A' B' C' (-q) R ∧
    glcpInteriorStart (glcpSumCapBlock A') (glcpSumCapBlock B') (glcpSumCapFreeBlock C')
      (glcpSumCapRhs (-q) R) (glcpEncodedPoint (encodedLcpFaceStartCoordinates a)) := by
  intro a M q C p R A' B' C'
  let _ := encodedLcpPhaseIPairedFintype a
  let _ := encodedLcpPhaseIFreeFintype a
  obtain ⟨hp, hmax, hdom, hstart, _⟩ :=
    encodedRationalLcpPhaseI_faceStart M₀ q₀ rowsCap hrowsCap rows hrows hu
  obtain ⟨ans, hans, hraw⟩ := encodedRationalLcpPhaseI_correct M₀ q₀ rowsCap hrowsCap rows hrows
  rw [hu] at hans
  cases hans
  have hSum : glcpSumCapTotal (glcpPhaseIFaceRestrict p p) = glcpSumCapTotal p := by
    convert glcpSumCapTotal_phaseIFaceRestrict_eq hp hp hmax using 2 <;> rfl
  have hMass : glcpSumCapTotal (glcpPhaseIFaceRestrict p p) + (a (.inr ())).value = R := by
    rw [hSum]
    rw [show R = _ from encodedLcpCap_value M₀ q₀]
    simpa [p, a, encodedLcpPhaseIPoint, lcpPotentialPoint, glcpSumCapTotal] using hraw.2.2.1
  have hs := encodedLcpFaceStartCoordinates_decode a R hMass
  rw [hs]
  refine ⟨hp, hmax, ?_, ?_⟩
  · change glcpSumCapDominates A' B' C' (-q) (encodedLcpCap M₀ q₀).value
    rw [encodedLcpCap_value]
    convert hdom using 2 <;> rfl
  · change glcpInteriorStart (glcpSumCapBlock A') (glcpSumCapBlock B') (glcpSumCapFreeBlock C')
      (glcpSumCapRhs (-q) (encodedLcpCap M₀ q₀).value)
      (glcpSumCapLift (encodedLcpCap M₀ q₀).value (glcpPhaseIFaceRestrict p p))
    rw [encodedLcpCap_value]
    convert hstart using 2 <;> rfl

private theorem encodedLcpCappedFaceCompatible (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    {u : (n ⊕ n) ⊕ Unit → ℚ}
    (hu : encodedRationalLcpPhaseI M₀ q₀ rowsCap hrowsCap rows hrows = some (.inl u)) :
    let a : Start := encodeRational ∘ u
    letI := encodedLcpPhaseIPairedFintype a
    letI := encodedLcpPhaseIFreeFintype a
    letI := encodedLcpPhaseIFreeDecidableEq a
    let D := encodedLcpCappedFaceProgram M₀ q₀ a
    ∃ x, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ x =
      D.toIntegerLinearProgram.toLinearProgram.b := by
  intro a D
  let _ := encodedLcpPhaseIPairedFintype a
  let _ := encodedLcpPhaseIFreeFintype a
  let _ := encodedLcpPhaseIFreeDecidableEq a
  let p := encodedLcpPhaseIPoint a
  let w := glcpEncodedPoint (encodedLcpFaceStartCoordinates a)
  let M := Matrix.of fun i j ↦ (M₀ i j).value
  let C : Matrix n PEmpty.{1} ℝ := 0
  let A' := glcpPhaseIPairedMatrix p M
  let B' := glcpPhaseIPairedMatrix p (-1 : Matrix n n ℝ)
  let C' := glcpPhaseIFreeMatrix p M (-1) C
  have ha : ∀ i j, (encodedLcpPhaseIReducedCoefficients M₀ a (i, j)).value =
      glcpPotentialConstraint A' B' C' i j := by
    rw [encodedLcpPhaseIReducedCoefficients_eq]
    exact encodedLcpReducedCoefficients_value M₀ p
  have hA := encodedGlcpSumCap_A _ (encodedLcpPhaseIProgram M₀ q₀).b
    (encodedLcpCap M₀ q₀) ha
  have hB := encodedGlcpSumCap_b (encodedLcpPhaseIReducedCoefficients M₀ a)
    (encodedLcpPhaseIProgram M₀ q₀).b (encodedLcpCap M₀ q₀)
  have hf := (encodedLcpNativeFaceStart M₀ q₀ rowsCap hrowsCap rows hrows hu).2.2.2.1
  refine ⟨glcpPotentialCoordinates w, ?_⟩
  rw [D.toIntegerLinearProgram_A, D.toIntegerLinearProgram_b, smul_mulVec]
  congr 1
  change (encodedGlcpSumCap (encodedLcpPhaseIReducedCoefficients M₀ a)
    (encodedLcpPhaseIProgram M₀ q₀).b (encodedLcpCap M₀ q₀)).toLinearProgram.A *ᵥ
      glcpPotentialCoordinates w = _
  rw [hA, show D.toLinearProgram.b = _ from hB, encodedLcpCappedFace_rhs]
  exact (glcpPhaseIProgram_feasible_iff.2 hf).1

omit [Nonempty n] in
private theorem encodedLcpCappedFaceProgram_bitSize_le (M : n → n → BinaryRational)
    (q : n → BinaryRational) (a : Start) :
    letI := encodedLcpPhaseIPairedFintype a
    letI := encodedLcpPhaseIFreeFintype a
    let N := Fintype.card n
    let P := 4 * N + 1
    let D := encodedLcpPhaseIProgram M q
    let B := D.bitSize + 2 * (D.sumCapExponent + 1) + 3
    (encodedLcpCappedFaceProgram M q a).bitSize ≤ ((N + 1) * P + (N + 1) + P) * B := by
  let _ := encodedLcpPhaseIPairedFintype a
  let _ := encodedLcpPhaseIFreeFintype a
  intro N P D B
  have hb : ∀ i, (D.b i).bitSize ≤ D.bitSize := by
    intro i
    unfold EncodedLinearProgram.bitSize
    have h := Finset.single_le_sum (f := fun j ↦ (D.b j).bitSize)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hA (i j : n) : (M i j).bitSize ≤ D.bitSize := by
    have hi := Finset.single_le_sum (f := fun k ↦ ∑ l, (D.A k l).bitSize)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hj := Finset.single_le_sum (f := fun l ↦ (D.A i l).bitSize)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Sum.inl j))
    exact (show (D.A i (Sum.inl j)).bitSize ≤ _ from hj.trans hi).trans (by
      unfold EncodedLinearProgram.bitSize
      omega)
  have hB : 3 ≤ B := by dsimp only [B]; omega
  have ha (ij : n × ((Pair a) ⊕ (Pair a) ⊕ (Free a))) :
      (encodedLcpPhaseIReducedCoefficients M a ij).bitSize ≤ B := by
    rcases ij with ⟨i, j | j | (j | j | j)⟩
    · exact (hA i j.val).trans (by dsimp only [B]; omega)
    · by_cases h : i = j.val <;>
        simp only [encodedLcpPhaseIReducedCoefficients, h, ite_true, ite_false] <;> exact hB
    · exact (hA i j.val).trans (by dsimp only [B]; omega)
    · by_cases h : i = j.val <;>
        simp only [encodedLcpPhaseIReducedCoefficients, h, ite_true, ite_false] <;> exact hB
    · exact PEmpty.elim j.val
  have hR : (encodedLcpCap M q).bitSize ≤ B := (encodedLcpCap_bitSize_le M q).trans (by
    dsimp only [B, D]
    omega)
  have hD := encodedGlcpSumCap_bitSize_le (encodedLcpPhaseIReducedCoefficients M a) D.b
    (encodedLcpCap M q) hB ha (fun i ↦ (hb i).trans (by dsimp only [B]; omega)) hR
  have hP := encodedLcpFacePackedCard_le a
  refine hD.trans ?_
  simp only [Fintype.card_sum (α := n) (β := Unit), Fintype.card_unit]
  gcongr

omit [Nonempty n] in
private theorem encodedLcpNativeStart_bitSize_le (M : n → n → BinaryRational)
    (q : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (u : (n ⊕ n) ⊕ Unit → ℚ)
    (hu : encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = some (.inl u)) (i) :
    (encodeRational (u i)).bitSize ≤ encodedRationalLcpPhaseIStartWidth M q := by
  let D := encodedLcpPhaseIProgram M q
  have hcap := encodedRationalPhaseIWithListedCharts_start_eq_of_inl D
    rowsCap hrowsCap rows hrows hu
  exact (encodedRationalPhaseICappedStartWithListedCharts_outputWidth D
    (encodedLcpPhaseIProgram_surjective M q) rowsCap hrowsCap hcap i).bitSize

omit [Nonempty n] in
private theorem encodedLcpFaceStartTotalWidth_le (M : n → n → BinaryRational)
    (q : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (u : (n ⊕ n) ⊕ Unit → ℚ)
    (hu : encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = some (.inl u)) :
    let a : Start := encodeRational ∘ u
    letI := encodedLcpPhaseIPairedFintype a
    letI := encodedLcpPhaseIFreeFintype a
    (∑ i, (encodedLcpFaceStartCoordinates a i).bitSize) ≤
      (4 * Fintype.card n + 1) * encodedRationalLcpPhaseIStartWidth M q := by
  intro a
  let _ := encodedLcpPhaseIPairedFintype a
  let _ := encodedLcpPhaseIFreeFintype a
  refine (Finset.sum_le_sum (fun i _ ↦
    encodedLcpNativeStart_bitSize_le M q rowsCap hrowsCap rows hrows u hu _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (encodedLcpFacePackedCard_le a)

private def lcpNativeFaceHorizon (N S H T : ℕ) : ℕ :=
  encodedRoundedLcpBudgetForInverse (4 * N + 1) ((4 * N + 1) * H) (2 * (S + 1) + 3) T

private def lcpNativeFaceOutputWidth (N B S H E T : ℕ) : ℕ :=
  let P := 4 * N + 1
  let Q := ((N + 1) * P + (N + 1) + P) * (B + 2 * (S + 1) + 3)
  let J := 2 * (2 * (2 * P + E) + 3) + P + 7
  let K := lcpNativeFaceHorizon N S H T
  3 + glcpNativeCappedOutputWidth (N + 1) P Q (P * H) J (2 * (S + 1) + 3) K

private def encodedLcpRoundedFacePoint (M : n → n → BinaryRational) (q : n → BinaryRational)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value) (u : (n ⊕ n) ⊕ Unit → ℚ)
    (hu : encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = some (.inl u)) :
    let a : Start := encodeRational ∘ u
    (Pair a) ⊕ (Pair a) ⊕ ((Free a) ⊕ Unit) → BinaryRational :=
  let a : Start := encodeRational ∘ u
  letI := encodedLcpPhaseIPairedFintype a
  letI := encodedLcpPhaseIFreeFintype a
  letI := encodedLcpPhaseIFreeDecidableEq a
  glcpNativeCappedSolve (encodedLcpCappedFaceProgram M q a) (encodedLcpFaceRowOrder rows)
    (mem_encodedLcpFaceRowOrder rows hrows) (encodedLcpFaceColumnOrder a rows)
    (encodedLcpCappedFaceCompatible M q rowsCap hrowsCap rows hrows hu)
    (encodedLcpFaceStartCoordinates a) (encodedLcpCap M q) ε hε

private def encodedLcpRoundedFacePointWithWork (M : n → n → BinaryRational)
    (q : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value) (u : (n ⊕ n) ⊕ Unit → ℚ)
    (hu : encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = some (.inl u)) :
    let a : Start := encodeRational ∘ u
    ((Pair a) ⊕ (Pair a) ⊕ ((Free a) ⊕ Unit) → BinaryRational) × ℕ :=
  let a : Start := encodeRational ∘ u
  letI := encodedLcpPhaseIPairedFintype a
  letI := encodedLcpPhaseIFreeFintype a
  letI := encodedLcpPhaseIFreeDecidableEq a
  glcpNativeCappedSolveWithWork (encodedLcpCappedFaceProgram M q a)
    (encodedLcpFaceRowOrder rows) (mem_encodedLcpFaceRowOrder rows hrows)
    (encodedLcpFaceColumnOrder a rows)
    (encodedLcpCappedFaceCompatible M q rowsCap hrowsCap rows hrows hu)
    (encodedLcpFaceStartCoordinates a) (encodedLcpCap M q) ε hε

private theorem encodedLcpRoundedFacePointWithWork_result (M : n → n → BinaryRational)
    (q : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value) (u : (n ⊕ n) ⊕ Unit → ℚ)
    (hu : encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = some (.inl u)) :
    (encodedLcpRoundedFacePointWithWork M q rowsCap hrowsCap rows hrows ε hε u hu).1 =
      encodedLcpRoundedFacePoint M q rowsCap hrowsCap rows hrows ε hε u hu := by
  let a : Start := encodeRational ∘ u
  let _ := encodedLcpPhaseIPairedFintype a
  let _ := encodedLcpPhaseIFreeFintype a
  let _ := encodedLcpPhaseIFreeDecidableEq a
  exact glcpNativeCappedSolveWithWork_result (encodedLcpCappedFaceProgram M q a) _ _ _ _ _ _ _ _

private def encodedLcpNativeGap (w : n ⊕ n → BinaryRational) : ℚ :=
  ∑ i, (w (.inl i)).toRat * (w (.inr i)).toRat

omit [DecidableEq n] [Nonempty n] in
private theorem encodedLcpNativeGap_value (w : n ⊕ n → BinaryRational) :
    (encodedLcpNativeGap w : ℝ) =
      glcpObjective (lcpPotentialPoint
        ((fun i ↦ (w (.inl i)).value), fun i ↦ (w (.inr i)).value)) := by
  simp [encodedLcpNativeGap, glcpObjective, lcpPotentialPoint, dotProduct, Rat.cast_mul,
    BinaryRational.toRat_cast]

private theorem encodedLcpRoundedFacePoint_correct
    (M₀ : n → n → BinaryRational) (q₀ : n → BinaryRational)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1)
    (u : (n ⊕ n) ⊕ Unit → ℚ)
    (hu : encodedRationalLcpPhaseI M₀ q₀ rowsCap hrowsCap rows hrows = some (.inl u))
    (hpair : Nonempty (Pair (encodeRational ∘ u))) :
    let a : Start := encodeRational ∘ u
    let w := encodedLcpRoundedFacePoint M₀ q₀ rowsCap hrowsCap rows hrows ε hε u hu
    let out := encodedLcpFaceRecover a w
    let p := lcpPotentialPoint ((fun i ↦ (out (.inl i)).value), fun i ↦ (out (.inr i)).value)
    let M := Matrix.of fun i j ↦ (M₀ i j).value
    let q := fun i ↦ (q₀ i).value
    let C : Matrix n PEmpty.{1} ℝ := 0
    let D := encodedLcpPhaseIProgram M₀ q₀
    p ∈ glcpFeasible M (-1) C (-q) ∧
      (glcpObjective p < ε.value ∨ ∃ π, IsApproxGlcpKKTPoint M (-1) C (-q) p π ε.value) ∧
      ∀ i, (out i).bitSize ≤ lcpNativeFaceOutputWidth (Fintype.card n) D.bitSize D.sumCapExponent
        (encodedRationalLcpPhaseIStartWidth M₀ q₀) ε.bitSize (encodedInverseAccuracy ε) := by
  intro a w out p M q C D
  let _ := encodedLcpPhaseIPairedFintype a
  let _ := encodedLcpPhaseIFreeFintype a
  let _ := encodedLcpPhaseIFreeDecidableEq a
  let _ : Nonempty (Pair a) := hpair
  let p₀ := encodedLcpPhaseIPoint a
  let A' := glcpPhaseIPairedMatrix p₀ M
  let B' := glcpPhaseIPairedMatrix p₀ (-1 : Matrix n n ℝ)
  let C' := glcpPhaseIFreeMatrix p₀ M (-1) C
  let R := encodedLcpCap M₀ q₀
  let b := (encodedLcpPhaseIProgram M₀ q₀).b
  let G := encodedLcpPhaseIReducedCoefficients M₀ a
  have hG : ∀ i j, (G (i, j)).value = glcpPotentialConstraint A' B' C' i j := by
    change ∀ i j, (encodedLcpPhaseIReducedCoefficients M₀ a (i, j)).value = _
    rw [encodedLcpPhaseIReducedCoefficients_eq]
    exact encodedLcpReducedCoefficients_value M₀ p₀
  have hb : (fun i ↦ (b i).value) = -q := encodedLcpCappedFace_rhs M₀ q₀
  obtain ⟨hp₀, hmax, hdom, hstart⟩ := encodedLcpNativeFaceStart M₀ q₀ rowsCap hrowsCap rows hrows hu
  have hstart' : glcpInteriorStart (glcpSumCapBlock A') (glcpSumCapBlock B')
      (glcpSumCapFreeBlock C') (glcpSumCapRhs (fun i ↦ (b i).value) R.value)
      (glcpEncodedPoint (encodedLcpFaceStartCoordinates a)) := by
    rw [hb]
    exact hstart
  have hRun := glcpNativeCappedSolve_correct G b R hG (encodedLcpFaceRowOrder rows)
    (mem_encodedLcpFaceRowOrder rows hrows) (encodedLcpFaceColumnOrder a rows)
    (encodedLcpFaceStartCoordinates a) hstart' (encodedLcpCap_one_le M₀ q₀) ε hε hε₁
    (encodedLcpCappedFaceCompatible M₀ q₀ rowsCap hrowsCap rows hrows hu)
  change glcpInteriorStart _ _ _ _ (glcpEncodedPoint w) ∧ _ at hRun
  rw [hb] at hRun
  let z := glcpSumCapDrop (glcpEncodedPoint w)
  have he : p = glcpPhaseIFaceRecover p₀ z := encodedLcpFaceRecover_decode a w
  have hz : z ∈ glcpFeasible A' B' C' (-q) :=
    ((glcpSumCap_feasible_iff A' B' C' (-q) R.value _).mp hRun.1.1).1
  have hFeas := (glcpPhaseIFace_feasible_iff p₀ M (-1) C (-q) z).1
    (by convert hz using 2)
  refine ⟨he.symm ▸ hFeas, ?_, ?_⟩
  swap
  · intro i
    let P := Fintype.card ((Pair a) ⊕ (Pair a) ⊕ ((Free a) ⊕ Unit))
    let H := ∑ i, (encodedLcpFaceStartCoordinates a i).bitSize
    have hP := encodedLcpFacePackedCard_le a
    have hH := encodedLcpFaceStartTotalWidth_le M₀ q₀ rowsCap hrowsCap rows hrows u hu
    have hB := encodedLcpCappedFaceProgram_bitSize_le M₀ q₀ a
    have hR := encodedLcpCap_bitSize_le M₀ q₀
    have hN : 2 * Fintype.card (Pair a) + Fintype.card ((Free a) ⊕ Unit) = P := by
      simp only [P, Fintype.card_sum]
      omega
    have hJ := glcpEncodedRoundingWeight_bitSize_le P ε hε
    have hK := encodedRoundedLcpBudget_le (ε := ε) hP hH hR (le_refl (encodedInverseAccuracy ε))
    have hJ' : 2 * (glcpEncodedRoundingWeight P ε hε).bitSize + P + 7 ≤
        2 * (2 * (2 * (4 * Fintype.card n + 1) + ε.bitSize) + 3) + (4 * Fintype.card n + 1) + 7 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 (hJ.trans (by gcongr))) hP) 7
    apply encodedLcpFaceRecover_bitSize_le a w (by dsimp only [lcpNativeFaceOutputWidth]; omega)
    intro j
    have hw := hRun.2.2 j
    rw [hN] at hw
    have hM : Fintype.card (n ⊕ Unit) ≤ Fintype.card n + 1 := by simp
    apply hw.trans
    dsimp only [lcpNativeFaceOutputWidth, lcpNativeFaceHorizon]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact glcpNativeCappedOutputWidth_mono hM hP hB hH hJ' hR hK
  rcases hRun.2.1 with hg | ⟨π, hπ⟩
  · left
    rw [he, glcpPhaseIFace_objective]
    have hg' : glcpObjective z < ε.value := hg
    convert hg' using 1
    exact congrArg (fun f : Fintype (Pair a) ↦ @glcpObjective (Pair a) (Free a) f z)
      (Subsingleton.elim _ _)
  · right
    obtain ⟨π', hπ'⟩ := glcpSumCap_drop_approxKKT hdom hπ
    rw [he]
    exact glcpPhaseIFace_recover_approxKKT (u := z) hp₀ hmax
      (by
        convert hπ' using 2
        rfl)

private def lcpNativeFaceWorkBudget (N L S H T : ℕ) : ℕ :=
  let D := 4 * (N + L + 1) + 1
  glcpNativeCappedWorkBudget D (lcpNativeFaceHorizon N S H T) + 16 * (D + 1)

private theorem encodedLcpRoundedFacePointWithWork_operations_le (M : n → n → BinaryRational)
    (q : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value) (u : (n ⊕ n) ⊕ Unit → ℚ)
    (hu : encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = some (.inl u))
    {L : ℕ} (hL : rows.length ≤ L) :
    (encodedLcpRoundedFacePointWithWork M q rowsCap hrowsCap rows hrows ε hε u hu).2 ≤
      lcpNativeFaceWorkBudget (Fintype.card n) L (encodedLcpPhaseIProgram M q).sumCapExponent
        (encodedRationalLcpPhaseIStartWidth M q) (encodedInverseAccuracy ε) := by
  let a : Start := encodeRational ∘ u
  let _ := encodedLcpPhaseIPairedFintype a
  let _ := encodedLcpPhaseIFreeFintype a
  let _ := encodedLcpPhaseIFreeDecidableEq a
  let N := Fintype.card n
  let W := 4 * (N + L + 1) + 1
  let P := Fintype.card ((Pair a) ⊕ (Pair a) ⊕ ((Free a) ⊕ Unit))
  have hW : 1 ≤ W := by dsimp only [W]; omega
  have hRow : (encodedLcpFaceRowOrder rows).length ≤ W :=
    (encodedLcpFaceRowOrder_length_le rows).trans (by dsimp only [W]; omega)
  have hCol : (encodedLcpFaceColumnOrder a rows).length ≤ W :=
    (encodedLcpFaceColumnOrder_length_le a rows).trans (by dsimp only [W]; omega)
  have hM : Fintype.card (n ⊕ Unit) ≤ W := by
    rw [Fintype.card_sum, Fintype.card_unit]
    change N + 1 ≤ W
    dsimp only [W]
    omega
  have hP : P ≤ 4 * N + 1 := encodedLcpFacePackedCard_le a
  have hP' : P ≤ W := hP.trans (by dsimp only [W]; omega)
  have hH := encodedLcpFaceStartTotalWidth_le M q rowsCap hrowsCap rows hrows u hu
  have hR := encodedLcpCap_bitSize_le M q
  have hK := encodedRoundedLcpBudget_le (ε := ε) hP hH hR (le_refl (encodedInverseAccuracy ε))
  exact glcpNativeCappedSolveWithWork_operations_le (encodedLcpCappedFaceProgram M q a)
    (encodedLcpFaceRowOrder rows) (mem_encodedLcpFaceRowOrder rows hrows)
    (encodedLcpFaceColumnOrder a rows)
    (encodedLcpCappedFaceCompatible M q rowsCap hrowsCap rows hrows hu)
    (encodedLcpFaceStartCoordinates a) (encodedLcpCap M q) ε hε hW hRow hCol hM hP' hK

/-- The native routine returns primal and slack encodings with an optional
original multiplier, or a normalized rational separating witness. -/
abbrev EncodedLcpNativeAnswer (n : Type*) :=
  ((n ⊕ n → BinaryRational) × Option (n → ℚ)) ⊕ (n → ℚ)

private def encodedLcpNativeRunFromPhase (M : n → n → BinaryRational) (q : n → BinaryRational)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value)
    (ans : Option (((n ⊕ n) ⊕ Unit → ℚ) ⊕ (n → ℚ)))
    (hphase : encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = ans) :
    Option (EncodedLcpNativeAnswer n) :=
  match ans, hphase with
  | none, _ => none
  | some (.inr y), _ => some (.inr y)
  | some (.inl u), hu =>
    let a : Start := encodeRational ∘ u
    letI := encodedLcpPhaseIPairedFintype a
    if Fintype.card (Pair a) = 0 then some (.inl (a ∘ Sum.inl, none))
    else
      let w := encodedLcpRoundedFacePoint M q rowsCap hrowsCap rows hrows ε hε u hu
      let out := encodedLcpFaceRecover a w
      if encodedLcpNativeGap out < ε.toRat then some (.inl (out, none))
      else (encodedLcpLinearizedMultiplier M q out rows hrows).map
        (fun π ↦ .inl (out, some π))

/-- Execute Phase I, solve on its capped support face, and recover the
original rational certificate when the absolute gap test fails. -/
def encodedLcpNativeRun (M : n → n → BinaryRational) (q : n → BinaryRational)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value) : Option (EncodedLcpNativeAnswer n) :=
  encodedLcpNativeRunFromPhase M q rowsCap hrowsCap rows hrows ε hε
    (encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows) rfl

private def encodedLcpNativeRunFromPhaseWithWork (M : n → n → BinaryRational)
    (q : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value)
    (ans : Option (((n ⊕ n) ⊕ Unit → ℚ) ⊕ (n → ℚ)))
    (hphase : encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = ans) :
    Option (EncodedLcpNativeAnswer n) × ℕ :=
  let setup := 64 * (Fintype.card n + 1) ^ 3
  match ans, hphase with
  | none, _ => (none, 1)
  | some (.inr y), _ => (some (.inr y), 1)
  | some (.inl u), hu =>
    let a : Start := encodeRational ∘ u
    letI := encodedLcpPhaseIPairedFintype a
    if Fintype.card (Pair a) = 0 then (some (.inl (a ∘ Sum.inl, none)), setup)
    else
      let w := encodedLcpRoundedFacePointWithWork M q rowsCap hrowsCap rows hrows ε hε u hu
      let out := encodedLcpFaceRecover a w.1
      if encodedLcpNativeGap out < ε.toRat then (some (.inl (out, none)), setup + w.2)
      else
        let dual := encodedLcpLinearizedMultiplierWithWork M q out rows hrows
        (dual.1.map (fun π ↦ .inl (out, some π)), setup + w.2 + dual.2)

private theorem encodedLcpNativeRunFromPhaseWithWork_result (M : n → n → BinaryRational)
    (q : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value)
    (ans : Option (((n ⊕ n) ⊕ Unit → ℚ) ⊕ (n → ℚ)))
    (hphase : encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = ans) :
    (encodedLcpNativeRunFromPhaseWithWork M q rowsCap hrowsCap rows hrows ε hε ans hphase).1 =
      encodedLcpNativeRunFromPhase M q rowsCap hrowsCap rows hrows ε hε ans hphase := by
  cases ans with
  | none => rfl
  | some a =>
    cases a with
    | inr => rfl
    | inl u =>
      unfold encodedLcpNativeRunFromPhaseWithWork encodedLcpNativeRunFromPhase
      dsimp only
      split
      · rfl
      · simp only [encodedLcpRoundedFacePointWithWork_result]
        split <;> simp [*, encodedLcpLinearizedMultiplierWithWork_result]

private theorem encodedLcpNativeRunFromPhase_eq (M : n → n → BinaryRational)
    (q : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value)
    (ans : Option (((n ⊕ n) ⊕ Unit → ℚ) ⊕ (n → ℚ)))
    (hphase : encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = ans) :
    encodedLcpNativeRunFromPhase M q rowsCap hrowsCap rows hrows ε hε ans hphase =
      encodedLcpNativeRun M q rowsCap hrowsCap rows hrows ε hε := by
  subst ans
  rfl

/-- Return the original LCP answer together with the arithmetic charge of
Phase I and the branches executed on the retained support. -/
def encodedLcpNativeRunWithWork (M : n → n → BinaryRational) (q : n → BinaryRational)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value) : Option (EncodedLcpNativeAnswer n) × ℕ :=
  let phase := encodedRationalPhaseIWithWork (encodedLcpPhaseIProgram M q)
    rowsCap hrowsCap rows hrows
  let run := encodedLcpNativeRunFromPhaseWithWork M q rowsCap hrowsCap rows hrows ε hε phase.1
    (encodedRationalPhaseIWithWork_result _ _ _ _ _).symm
  (run.1, phase.2 + run.2)

/-- The accounting companion returns the same small-gap, KKT, or Farkas
answer as the native LCP procedure. -/
theorem encodedLcpNativeRunWithWork_result (M : n → n → BinaryRational) (q : n → BinaryRational)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value) :
    (encodedLcpNativeRunWithWork M q rowsCap hrowsCap rows hrows ε hε).1 =
      encodedLcpNativeRun M q rowsCap hrowsCap rows hrows ε hε := by
  let phase := encodedRationalPhaseIWithWork (encodedLcpPhaseIProgram M q)
    rowsCap hrowsCap rows hrows
  have hp : encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = phase.1 :=
    (encodedRationalPhaseIWithWork_result (encodedLcpPhaseIProgram M q)
      rowsCap hrowsCap rows hrows).symm
  exact (encodedLcpNativeRunFromPhaseWithWork_result M q rowsCap hrowsCap rows hrows ε hε
    phase.1 hp).trans
    (encodedLcpNativeRunFromPhase_eq M q rowsCap hrowsCap rows hrows ε hε phase.1 hp)

/-- The sum of the Phase I, support reduction, capped run, and multiplier
query budgets. The width parameters bound the Phase I input, cap exponent,
Phase I start, and accuracy encoding, respectively. -/
def encodedLcpNativeWorkBudget (N LCap L B S H E T : ℕ) : ℕ :=
  let Y := lcpNativeFaceOutputWidth N B S H E T
  let Q := B + 2 * N * Y
  rationalPhaseIWorkBudget N (2 * N) LCap L B S +
    (64 * (N + 1) ^ 3 + lcpNativeFaceWorkBudget N L S H T +
      rationalPhaseIQueryWorkBudget N (2 * N) L Q)

private theorem encodedLcpNativeRunFromPhaseWithWork_operations_le (M : n → n → BinaryRational)
    (q : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1)
    (ans : Option (((n ⊕ n) ⊕ Unit → ℚ) ⊕ (n → ℚ)))
    (hphase : encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = ans)
    {L : ℕ} (hL : rows.length ≤ L) :
    let N := Fintype.card n
    let D := encodedLcpPhaseIProgram M q
    let H := encodedRationalLcpPhaseIStartWidth M q
    let T := encodedInverseAccuracy ε
    let Y := lcpNativeFaceOutputWidth N D.bitSize D.sumCapExponent H ε.bitSize T
    (encodedLcpNativeRunFromPhaseWithWork M q rowsCap hrowsCap rows hrows ε hε ans hphase).2 ≤
      64 * (N + 1) ^ 3 + lcpNativeFaceWorkBudget N L D.sumCapExponent H T +
        rationalPhaseIQueryWorkBudget N (2 * N) L (D.bitSize + 2 * N * Y) := by
  intro N D H T Y
  let Q := rationalPhaseIQueryWorkBudget N (2 * N) L (D.bitSize + 2 * N * Y)
  let C := lcpNativeFaceWorkBudget N L D.sumCapExponent H T
  let S := 64 * (N + 1) ^ 3
  have hS : 1 ≤ S := Nat.succ_le_iff.mpr (by dsimp only [S]; positivity)
  have hStop : 1 ≤ S + C + Q := by omega
  rcases ans with (_ | u | y)
  · exact hStop
  · unfold encodedLcpNativeRunFromPhaseWithWork
    dsimp only
    split
    · exact (Nat.le_add_right S C).trans (Nat.le_add_right _ Q)
    · rename_i hpair
      have hW := encodedLcpRoundedFacePointWithWork_operations_le M q rowsCap hrowsCap rows hrows
        ε hε u hphase hL
      let w := encodedLcpRoundedFacePointWithWork M q rowsCap hrowsCap rows hrows ε hε u hphase
      let a : Start := encodeRational ∘ u
      let _ := encodedLcpPhaseIPairedFintype a
      have hne : Nonempty (Pair a) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hpair)
      let out := encodedLcpFaceRecover a w.1
      have hw₁ := encodedLcpRoundedFacePointWithWork_result M q rowsCap hrowsCap rows hrows
        ε hε u hphase
      have ho (i : n ⊕ n) : (out i).bitSize ≤ Y := by
        have ho' := (encodedLcpRoundedFacePoint_correct M q rowsCap hrowsCap rows hrows
          ε hε hε₁ u hphase hne).2.2 i
        exact (congrArg (fun x ↦ (encodedLcpFaceRecover a x i).bitSize) hw₁).trans_le
          ho'
      have hB := encodedLcpLinearizedProgram_bitSize_le M q out ho
      have hQ := encodedRationalOptimalPairWithWork_operations_le
        (encodedLcpLinearizedProgram M q out) rows hrows hL hB
      have hFinal : (encodedLcpLinearizedMultiplierWithWork M q out rows hrows).2 ≤ Q := by
        simpa only [encodedLcpLinearizedMultiplierWithWork, Q, N, D, Fintype.card_sum, ← two_mul]
          using hQ
      split
      · exact (Nat.add_le_add_left hW S).trans (Nat.le_add_right _ Q)
      · exact Nat.add_le_add (Nat.add_le_add_left hW S) hFinal
  · exact hStop

/-- The actual LCP procedure's arithmetic charge is bounded by the sum of
the component budgets, with the width of the multiplier query determined
by the recovered rounded coordinates. -/
theorem encodedLcpNativeRunWithWork_operations_le (M : n → n → BinaryRational)
    (q : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1)
    {LCap L : ℕ} (hCap : rowsCap.length ≤ LCap) (hL : rows.length ≤ L) :
    let D := encodedLcpPhaseIProgram M q
    (encodedLcpNativeRunWithWork M q rowsCap hrowsCap rows hrows ε hε).2 ≤
      encodedLcpNativeWorkBudget (Fintype.card n) LCap L D.bitSize D.sumCapExponent
        (encodedRationalLcpPhaseIStartWidth M q) ε.bitSize (encodedInverseAccuracy ε) := by
  intro D
  let phase := encodedRationalPhaseIWithWork D rowsCap hrowsCap rows hrows
  have hp : encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = phase.1 :=
    (encodedRationalPhaseIWithWork_result D rowsCap hrowsCap rows hrows).symm
  have hP := encodedRationalPhaseIWithWork_operations_le D rowsCap hrowsCap rows hrows
    hCap hL (le_refl D.bitSize) (le_refl D.sumCapExponent)
  have hRun := encodedLcpNativeRunFromPhaseWithWork_operations_le M q rowsCap hrowsCap rows hrows
    ε hε hε₁ phase.1 hp hL
  simpa only [encodedLcpNativeRunWithWork, encodedLcpNativeWorkBudget, phase, D,
    Fintype.card_sum, ← two_mul] using Nat.add_le_add hP hRun

/-- Verify the exact feasibility, small-gap, KKT, and Farkas alternatives
in the original data's coordinates. -/
def IsEncodedLcpNativeAnswer (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational) (ε : ℝ) : EncodedLcpNativeAnswer n → Prop :=
  let M := Matrix.of fun i j ↦ (M₀ i j).value
  let q := fun i ↦ (q₀ i).value
  let C : Matrix n PEmpty.{1} ℝ := 0
  fun ans ↦ match ans with
  | .inr y =>
    let z := fun i ↦ (y i : ℝ)
    (¬ ∃ x s, LinearComplementarityFeasible M q x s) ∧
      0 ≤ z ∧ Mᵀ *ᵥ z ≤ 0 ∧ q ⬝ᵥ z = -1
  | .inl (w, π) =>
    let p := lcpPotentialPoint ((fun i ↦ (w (.inl i)).value), fun i ↦ (w (.inr i)).value)
    p ∈ glcpFeasible M (-1) C (-q) ∧
      match π with
      | none => glcpObjective p < ε
      | some y => IsApproxGlcpKKTPoint M (-1) C (-q) p (fun i ↦ (y i : ℝ)) ε

/-- The complete native rational procedure returns a feasible small-gap
or approximate KKT point, or a normalized rational Farkas certificate. -/
theorem encodedLcpNativeRun_correct (M₀ : n → n → BinaryRational) (q₀ : n → BinaryRational)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1) :
    ∃ ans, encodedLcpNativeRun M₀ q₀ rowsCap hrowsCap rows hrows ε hε = some ans ∧
      IsEncodedLcpNativeAnswer M₀ q₀ ε.value ans := by
  obtain ⟨ans, hret, hcert⟩ := encodedRationalLcpPhaseI_correct M₀ q₀ rowsCap hrowsCap rows hrows
  have heval {value} (hv : encodedRationalLcpPhaseI M₀ q₀ rowsCap hrowsCap rows hrows = value) :
      encodedLcpNativeRun M₀ q₀ rowsCap hrowsCap rows hrows ε hε =
        encodedLcpNativeRunFromPhase M₀ q₀ rowsCap hrowsCap rows hrows ε hε value hv := by
    cases hv
    rfl
  cases ans with
  | inr y =>
    refine ⟨.inr y, ?_, hcert⟩
    rw [heval hret]
    rfl
  | inl u =>
    let a : Start := encodeRational ∘ u
    let _ := encodedLcpPhaseIPairedFintype a
    let _ := encodedLcpPhaseIFreeFintype a
    let p₀ := encodedLcpPhaseIPoint a
    by_cases hzero : Fintype.card (Pair a) = 0
    · let _ : IsEmpty (Pair a) := Fintype.card_eq_zero_iff.mp hzero
      obtain ⟨hp, hmax, _, _⟩ :=
        encodedLcpNativeFaceStart M₀ q₀ rowsCap hrowsCap rows hrows hret
      have he : glcpPhaseIFaceRecover p₀ (glcpPhaseIFaceRestrict p₀ p₀) = p₀ :=
        glcpPhaseIFaceRecover_restrict hp hmax hp
      have hg := glcpPhaseIFace_objective p₀ (glcpPhaseIFaceRestrict p₀ p₀)
      rw [he] at hg
      have hgap : glcpObjective p₀ = 0 := by
        rw [hg]
        simp [glcpObjective, dotProduct]
      refine ⟨.inl (a ∘ Sum.inl, none), ?_, ⟨hp, hgap ▸ hε⟩⟩
      rw [heval hret]
      simp [encodedLcpNativeRunFromPhase, a]
    · have hpair : Nonempty (Pair a) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hzero)
      let w := encodedLcpRoundedFacePoint M₀ q₀ rowsCap hrowsCap rows hrows ε hε u hret
      let out := encodedLcpFaceRecover a w
      let p := lcpPotentialPoint ((fun i ↦ (out (.inl i)).value), fun i ↦ (out (.inr i)).value)
      obtain ⟨hp, hstop, _⟩ := encodedLcpRoundedFacePoint_correct M₀ q₀ rowsCap hrowsCap rows hrows
        ε hε hε₁ u hret hpair
      by_cases hg : encodedLcpNativeGap out < ε.toRat
      · have hg' : glcpObjective p < ε.value := by
          rw [← encodedLcpNativeGap_value out, ← BinaryRational.toRat_cast]
          exact Rat.cast_lt.mpr hg
        refine ⟨.inl (out, none), ?_, ⟨hp, hg'⟩⟩
        rw [heval hret]
        simp [encodedLcpNativeRunFromPhase, a, w, out, hzero, hg]
      · have hge : ε.value ≤ glcpObjective p := by
          rw [← encodedLcpNativeGap_value out, ← BinaryRational.toRat_cast]
          exact Rat.cast_le.mpr (le_of_not_gt hg)
        have hΔ := hε.trans_le hge
        have hlin := (exists_isApproxGlcpKKTPoint_iff_linearized hp hΔ).1
          (hstop.resolve_left (not_lt_of_ge hge))
        obtain ⟨π, hπ, hπcert, _⟩ := encodedLcpLinearizedMultiplier_correct M₀ q₀ out rows hrows
          ε.value hp hΔ hlin
        refine ⟨.inl (out, some π), ?_, ⟨hp, hπcert⟩⟩
        rw [heval hret]
        simp [encodedLcpNativeRunFromPhase, a, w, out, hzero, hg, hπ]

private def homogeneousRowOrder {m n : Type*} (ys : List m) (xs : List n) :
    List ((m ⊕ Unit) ⊕ (n ⊕ Unit)) :=
  ys.map (fun i ↦ .inl (.inl i)) ++ [.inl (.inr ())] ++
    xs.map (fun i ↦ .inr (.inl i)) ++ [.inr (.inr ())]

private theorem mem_homogeneousRowOrder {m n : Type*} (ys : List m) (xs : List n)
    (hy : ∀ i, i ∈ ys) (hx : ∀ i, i ∈ xs) (i : (m ⊕ Unit) ⊕ (n ⊕ Unit)) :
    i ∈ homogeneousRowOrder ys xs := by
  rcases i with ((i | ⟨⟩) | (i | ⟨⟩)) <;> simp [homogeneousRowOrder, hx, hy]

private def phaseILcpColumnOrder (N : ℕ) : List (Fin N ⊕ Fin N) :=
  (List.finRange N).map Sum.inl ++ (List.finRange N).map Sum.inr

private theorem mem_phaseILcpColumnOrder (N : ℕ) (i : Fin N ⊕ Fin N) :
    i ∈ phaseILcpColumnOrder N := by
  cases i <;> simp [phaseILcpColumnOrder]

/-- Canonical Phase I row orders for a problem encoded in dense ordinal arrays. -/
def encodedLcpCanonicalRowOrders (N : ℕ) :
    List (((Fin N ⊕ Unit) ⊕ Unit) ⊕ (((Fin N ⊕ Fin N) ⊕ Unit) ⊕ Unit)) ×
      List ((Fin N ⊕ Unit) ⊕ ((Fin N ⊕ Fin N) ⊕ Unit)) :=
  (homogeneousRowOrder ((List.finRange N).map Sum.inl ++ [.inr ()])
      ((phaseILcpColumnOrder N).map Sum.inl ++ [.inr ()]),
    homogeneousRowOrder (List.finRange N) (phaseILcpColumnOrder N))

/-- Both canonical row orders cover their corresponding homogeneous systems. -/
theorem encodedLcpCanonicalRowOrders_mem (N : ℕ) :
    (∀ i, i ∈ (encodedLcpCanonicalRowOrders N).1) ∧
      ∀ i, i ∈ (encodedLcpCanonicalRowOrders N).2 := by
  constructor
  · apply mem_homogeneousRowOrder
    · rintro (i | ⟨⟩) <;> simp
    · rintro (i | ⟨⟩) <;> simp [mem_phaseILcpColumnOrder]
  · exact mem_homogeneousRowOrder _ _ (fun _ ↦ by simp) (mem_phaseILcpColumnOrder N)

/-- The canonical enumeration lengths are linear in the dense problem dimension. -/
theorem encodedLcpCanonicalRowOrders_lengths (N : ℕ) :
    (encodedLcpCanonicalRowOrders N).1.length = 3 * N + 4 ∧
      (encodedLcpCanonicalRowOrders N).2.length = 3 * N + 2 := by
  unfold encodedLcpCanonicalRowOrders homogeneousRowOrder phaseILcpColumnOrder
  simp
  omega

/-- The complete native rational procedure on dense ordinal arrays. -/
def encodedLcpNativeFinSolve {N : ℕ} (hN : 0 < N) (M : Fin N → Fin N → BinaryRational)
    (q : Fin N → BinaryRational) (ε : BinaryRational) (hε : 0 < ε.value) :
    Option (EncodedLcpNativeAnswer (Fin N)) :=
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let rows := encodedLcpCanonicalRowOrders N
  let hrows := encodedLcpCanonicalRowOrders_mem N
  encodedLcpNativeRun M q rows.1 hrows.1 rows.2 hrows.2 ε hε

/-- The ordinal-array entry point returns a verified original rational answer. -/
theorem encodedLcpNativeFinSolve_correct {N : ℕ} (hN : 0 < N)
    (M : Fin N → Fin N → BinaryRational) (q : Fin N → BinaryRational)
    (ε : BinaryRational) (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1) :
    ∃ ans, encodedLcpNativeFinSolve hN M q ε hε = some ans ∧
      IsEncodedLcpNativeAnswer M q ε.value ans := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let rows := encodedLcpCanonicalRowOrders N
  let hrows := encodedLcpCanonicalRowOrders_mem N
  exact encodedLcpNativeRun_correct M q rows.1 hrows.1 rows.2 hrows.2 ε hε hε₁

/-- The canonical dense LCP execution with its accumulated rational
arithmetic charge. -/
def encodedLcpNativeFinSolveWithWork {N : ℕ} (hN : 0 < N)
    (M : Fin N → Fin N → BinaryRational) (q : Fin N → BinaryRational)
    (ε : BinaryRational) (hε : 0 < ε.value) : Option (EncodedLcpNativeAnswer (Fin N)) × ℕ :=
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let rows := encodedLcpCanonicalRowOrders N
  let hrows := encodedLcpCanonicalRowOrders_mem N
  encodedLcpNativeRunWithWork M q rows.1 hrows.1 rows.2 hrows.2 ε hε

/-- Its arithmetic accounting preserves the canonical dense answer. -/
theorem encodedLcpNativeFinSolveWithWork_result {N : ℕ} (hN : 0 < N)
    (M : Fin N → Fin N → BinaryRational) (q : Fin N → BinaryRational)
    (ε : BinaryRational) (hε : 0 < ε.value) :
    (encodedLcpNativeFinSolveWithWork hN M q ε hε).1 = encodedLcpNativeFinSolve hN M q ε hε := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let rows := encodedLcpCanonicalRowOrders N
  let hrows := encodedLcpCanonicalRowOrders_mem N
  exact encodedLcpNativeRunWithWork_result M q rows.1 hrows.1 rows.2 hrows.2 ε hε

/-- The canonical dense LCP arithmetic budget substitutes the linear
lengths of its two row orders. -/
theorem encodedLcpNativeFinSolveWithWork_operations_le {N : ℕ} (hN : 0 < N)
    (M : Fin N → Fin N → BinaryRational) (q : Fin N → BinaryRational)
    (ε : BinaryRational) (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1) :
    let D := encodedLcpPhaseIProgram M q
    (encodedLcpNativeFinSolveWithWork hN M q ε hε).2 ≤
      encodedLcpNativeWorkBudget N (3 * N + 4) (3 * N + 2) D.bitSize D.sumCapExponent
        (encodedRationalLcpPhaseIStartWidth M q) ε.bitSize (encodedInverseAccuracy ε) := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let rows := encodedLcpCanonicalRowOrders N
  let hrows := encodedLcpCanonicalRowOrders_mem N
  have hlen := encodedLcpCanonicalRowOrders_lengths N
  simpa only [encodedLcpNativeFinSolveWithWork, rows, Fintype.card_fin] using
    encodedLcpNativeRunWithWork_operations_le M q rows.1 hrows.1 rows.2 hrows.2 ε hε hε₁
      hlen.1.le hlen.2.le

/-- The common operand width for the original and capped Phase I queries,
the capped support solve, and the original linearized multiplier query.
The final summands cover input clearing, output normalization, and the
averaging and gap arithmetic between solves. -/
def encodedLcpNativeOperandBudget (N B S H E T : ℕ) : ℕ :=
  let D := 16 * (N + 1)
  let R := 2 * (S + 1) + 3
  let W := ((N + 1) * (4 * N + 1) + (N + 1) + (4 * N + 1)) * (B + R)
  let K := lcpNativeFaceHorizon N S H T
  let Y := lcpNativeFaceOutputWidth N B S H E T
  let Z := B + 3 * N + 7 * (2 * N) + 2 * S + 15
  let Q := B + 2 * N * Y
  let V := 2 * (2 * (4 * N + 1) + E) + 3
  let I := (D ^ 2 + 2 * D) * (Z + Q + 1)
  let U := homogeneousNativeOperandBudget D I
  U + glcpNativeCappedOperandBudget D W ((4 * N + 1) * H) V R K +
    (D + 1) * (2 * (U + Z + Q + E + Y + H + T + K + R + 1))

private theorem encodedLcpNativeOperandBudget_query {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq r] [DecidableEq c] (A : EncodedLinearProgram r c) {N B S H E T : ℕ}
    (hr : Fintype.card r ≤ 16 * (N + 1)) (hc : Fintype.card c ≤ 16 * (N + 1))
    (hA : A.bitSize ≤ B + 3 * N + 7 * (2 * N) + 2 * S + 15 +
      (B + 2 * N * lcpNativeFaceOutputWidth N B S H E T)) :
    homogeneousNativeOperandBudget (16 * (N + 1)) A.toIntegerLinearProgram.bitSize ≤
      encodedLcpNativeOperandBudget N B S H E T := by
  let D := 16 * (N + 1)
  let Y := lcpNativeFaceOutputWidth N B S H E T
  let Z := B + 3 * N + 7 * (2 * N) + 2 * S + 15
  let Q := B + 2 * N * Y
  let I := (D ^ 2 + 2 * D) * (Z + Q + 1)
  have hDim : Fintype.card r * Fintype.card c + Fintype.card r + Fintype.card c ≤
      D ^ 2 + 2 * D := by
    have h := Nat.mul_le_mul hr hc
    change Fintype.card r * Fintype.card c ≤ D * D at h
    change Fintype.card r ≤ D at hr
    change Fintype.card c ≤ D at hc
    rw [pow_two]
    omega
  have hWidth : A.toIntegerLinearProgram.bitSize ≤ I :=
    A.toIntegerLinearProgram_bitSize_le.trans
      (Nat.mul_le_mul hDim (Nat.add_le_add_right hA 1))
  apply (homogeneousNativeOperandBudget_mono D hWidth).trans
  unfold encodedLcpNativeOperandBudget
  dsimp only
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

omit [Nonempty n] in
/-- The common binary operand budget covers the integerized original and
all capped Phase I queries, including the cap-slack feasibility query. -/
theorem encodedLcpNativeOperandBudget_phase (M : n → n → BinaryRational)
    (q : n → BinaryRational) (ε : BinaryRational) :
    let N := Fintype.card n
    let D := encodedLcpPhaseIProgram M q
    let W := encodedLcpNativeOperandBudget N D.bitSize D.sumCapExponent
      (encodedRationalLcpPhaseIStartWidth M q) ε.bitSize (encodedInverseAccuracy ε)
    homogeneousNativeOperandBudget (16 * (N + 1)) D.toIntegerLinearProgram.bitSize ≤ W ∧
      ∀ i : (n ⊕ n) ⊕ Unit,
        homogeneousNativeOperandBudget (16 * (N + 1))
          (D.phaseICoordinateQuery i).toIntegerLinearProgram.bitSize ≤ W := by
  intro N D W
  have hN : Fintype.card n ≤ 16 * (N + 1) := by dsimp only [N]; omega
  have hN' : Fintype.card (n ⊕ n) ≤ 16 * (N + 1) := by
    simp only [N, Fintype.card_sum]
    omega
  have hc : Fintype.card ((n ⊕ n) ⊕ Unit) ≤ 16 * (N + 1) := by
    simp only [N, Fintype.card_sum, Fintype.card_unit]
    omega
  have hr : Fintype.card (n ⊕ Unit) ≤ 16 * (N + 1) := by
    simp only [N, Fintype.card_sum, Fintype.card_unit]
    omega
  refine ⟨encodedLcpNativeOperandBudget_query D hN hN' (by omega), ?_⟩
  intro i
  refine encodedLcpNativeOperandBudget_query (D.phaseICoordinateQuery i) hr hc
    ((D.phaseICoordinateQuery_bitSize i).le.trans (D.phaseICapped_bitSize_le.trans ?_))
  rw [Fintype.card_sum]
  dsimp only [N]
  omega

omit [Nonempty n] in
/-- The original linearized LP uses the common binary operand budget when
its objective comes from the bounded rounded face coordinates. -/
theorem encodedLcpNativeOperandBudget_linearized (M : n → n → BinaryRational)
    (q : n → BinaryRational) (ε : BinaryRational) (out : n ⊕ n → BinaryRational)
    (hOut : ∀ i, (out i).bitSize ≤ lcpNativeFaceOutputWidth (Fintype.card n)
      (encodedLcpPhaseIProgram M q).bitSize (encodedLcpPhaseIProgram M q).sumCapExponent
      (encodedRationalLcpPhaseIStartWidth M q) ε.bitSize (encodedInverseAccuracy ε)) :
    let N := Fintype.card n
    let D := encodedLcpPhaseIProgram M q
    homogeneousNativeOperandBudget (16 * (N + 1))
        (encodedLcpLinearizedProgram M q out).toIntegerLinearProgram.bitSize ≤
      encodedLcpNativeOperandBudget N D.bitSize D.sumCapExponent
        (encodedRationalLcpPhaseIStartWidth M q) ε.bitSize (encodedInverseAccuracy ε) := by
  intro N D
  have hr : Fintype.card n ≤ 16 * (N + 1) := by dsimp only [N]; omega
  have hc : Fintype.card (n ⊕ n) ≤ 16 * (N + 1) := by simp only [N, Fintype.card_sum]; omega
  refine encodedLcpNativeOperandBudget_query (encodedLcpLinearizedProgram M q out) hr hc
    ((encodedLcpLinearizedProgram_bitSize_le M q out hOut).trans ?_)
  exact Nat.le_add_left _ _

omit [Nonempty n] in
/-- The common operand budget includes the actual chart, Gram projection,
and affine reconstruction widths for the start returned by Phase I. -/
theorem encodedLcpNativeOperandBudget_capped (M : n → n → BinaryRational)
    (q : n → BinaryRational) (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List OrigRow) (hrows : ∀ i : OrigRow, i ∈ rows)
    (ε : BinaryRational) (hε : 0 < ε.value) (u : (n ⊕ n) ⊕ Unit → ℚ)
    (hu : encodedRationalLcpPhaseI M q rowsCap hrowsCap rows hrows = some (.inl u)) :
    let a : Start := encodeRational ∘ u
    letI := encodedLcpPhaseIPairedFintype a
    letI := encodedLcpPhaseIFreeFintype a
    let N := Fintype.card n
    let P := Fintype.card ((Pair a) ⊕ (Pair a) ⊕ ((Free a) ⊕ Unit))
    let D := encodedLcpPhaseIProgram M q
    let H := ∑ i, (encodedLcpFaceStartCoordinates a i).bitSize
    let R := (encodedLcpCap M q).bitSize
    let K := encodedRoundedLcpBudget P H R ε
    glcpNativeCappedOperandBudget (16 * (N + 1)) (encodedLcpCappedFaceProgram M q a).bitSize
        H (glcpEncodedRoundingWeight P ε hε).bitSize R K ≤
      encodedLcpNativeOperandBudget N D.bitSize D.sumCapExponent
        (encodedRationalLcpPhaseIStartWidth M q) ε.bitSize (encodedInverseAccuracy ε) := by
  intro a N P D H R K
  have hP : P ≤ 4 * N + 1 := encodedLcpFacePackedCard_le a
  have hB := encodedLcpCappedFaceProgram_bitSize_le M q a
  have hH := encodedLcpFaceStartTotalWidth_le M q rowsCap hrowsCap rows hrows u hu
  have hR := encodedLcpCap_bitSize_le M q
  have hK := encodedRoundedLcpBudget_le (ε := ε) hP hH hR (le_refl (encodedInverseAccuracy ε))
  have hV : (glcpEncodedRoundingWeight P ε hε).bitSize ≤ 2 * (2 * (4 * N + 1) + ε.bitSize) + 3 :=
    (glcpEncodedRoundingWeight_bitSize_le P ε hε).trans (by gcongr)
  refine (glcpNativeCappedOperandBudget_mono hB hH hV hR hK).trans ?_
  unfold encodedLcpNativeOperandBudget
  dsimp only
  exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

/-- The dense binary cost model allocates one rational-operation budget and
charges list searches and index manipulation per unit of arithmetic work.
It includes setup and output generation even on the first stopping branch. -/
def encodedLcpNativeBinaryCharge (N B S H E T arithmeticWork : ℕ) : ℕ :=
  let W := encodedLcpNativeOperandBudget N B S H E T
  let D := 16 * (N + 1)
  (arithmeticWork + 1) * (D + 1) ^ 3 * rationalBinaryOperationBudget W

/-- The explicit polynomial bound on the binary charge of the canonical
dense algorithm in the dimensions, widths, and rounded-up inverse accuracy. -/
def encodedLcpNativeFinBitBudget (N B S H E T : ℕ) : ℕ :=
  let work := encodedLcpNativeWorkBudget N (3 * N + 4) (3 * N + 2) B S H E T
  encodedLcpNativeBinaryCharge N B S H E T work

/-- The bit charge of the executed branches of the canonical dense solver. -/
def encodedLcpNativeFinBitCharge {N : ℕ} (hN : 0 < N)
    (M : Fin N → Fin N → BinaryRational) (q : Fin N → BinaryRational)
    (ε : BinaryRational) (hε : 0 < ε.value) : ℕ :=
  let D := encodedLcpPhaseIProgram M q
  let work := (encodedLcpNativeFinSolveWithWork hN M q ε hε).2
  encodedLcpNativeBinaryCharge N D.bitSize D.sumCapExponent
    (encodedRationalLcpPhaseIStartWidth M q) ε.bitSize (encodedInverseAccuracy ε) work

/-- The actual canonical arithmetic charges and their binary operand budget
give a polynomial bit charge for every exit of the native rational LCP run. -/
theorem encodedLcpNativeFinBitCharge_le {N : ℕ} (hN : 0 < N)
    (M : Fin N → Fin N → BinaryRational) (q : Fin N → BinaryRational)
    (ε : BinaryRational) (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1) :
    let D := encodedLcpPhaseIProgram M q
    encodedLcpNativeFinBitCharge hN M q ε hε ≤
      encodedLcpNativeFinBitBudget N D.bitSize D.sumCapExponent
        (encodedRationalLcpPhaseIStartWidth M q) ε.bitSize (encodedInverseAccuracy ε) := by
  intro D
  have hw := encodedLcpNativeFinSolveWithWork_operations_le hN M q ε hε hε₁
  dsimp only [encodedLcpNativeFinBitCharge, encodedLcpNativeFinBitBudget,
    encodedLcpNativeBinaryCharge]
  gcongr

/-- The dense LCP input length is the sum of the numerator, denominator,
and sign widths of the original matrix and right-hand side entries. -/
def encodedLcpDenseInputWidth {N : ℕ} (M : Fin N → Fin N → BinaryRational)
    (q : Fin N → BinaryRational) : ℕ :=
  (∑ i, ∑ j, (M i j).bitSize) + ∑ i, (q i).bitSize

/-- The dense bit-charge polynomial is expressed in the original dimension,
input length, accuracy encoding length, and rounded-up inverse accuracy. -/
def encodedLcpNativeDenseBitBudget (N B E T : ℕ) : ℕ :=
  let A := B + 3 * N ^ 2 + 6 * N
  let S := N ^ 2 + 4 * N + 2 * N + 2 * A
  let Z := A + 3 * N + 7 * (2 * N) + 2 * S + 15
  let X := encodedRationalPhaseIQueryOutputWidthForBits (Fin N ⊕ Unit) ((Fin N ⊕ Fin N) ⊕ Unit) Z
  let H := 2 * ((2 * N + 1) + (X + 1) * (2 * N + 1)) + 3
  encodedLcpNativeFinBitBudget N A S H E T

/-- Substituting the exact dense input width also bounds the charge of the
native procedure, including its feasible-start and infeasibility branches. -/
theorem encodedLcpNativeFinBitCharge_le_dense {N : ℕ} (hN : 0 < N)
    (M : Fin N → Fin N → BinaryRational) (q : Fin N → BinaryRational)
    (ε : BinaryRational) (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1) :
    encodedLcpNativeFinBitCharge hN M q ε hε ≤
      encodedLcpNativeDenseBitBudget N (encodedLcpDenseInputWidth M q) ε.bitSize
        (encodedInverseAccuracy ε) := by
  let D := encodedLcpPhaseIProgram M q
  let B := encodedLcpDenseInputWidth M q
  let A := B + 3 * N ^ 2 + 6 * N
  let S := N ^ 2 + 4 * N + 2 * N + 2 * A
  let Z := A + 3 * N + 7 * (2 * N) + 2 * S + 15
  let X := encodedRationalPhaseIQueryOutputWidthForBits (Fin N ⊕ Unit) ((Fin N ⊕ Fin N) ⊕ Unit) Z
  let H := 2 * ((2 * N + 1) + (X + 1) * (2 * N + 1)) + 3
  have hA : D.bitSize = A := by
    simpa only [D, A, B, encodedLcpDenseInputWidth, Fintype.card_fin] using
      encodedLcpPhaseIProgram_bitSize M q
  have hS : D.sumCapExponent = S := by
    dsimp only [EncodedLinearProgram.sumCapExponent, S]
    rw [hA, Fintype.card_sum, Fintype.card_fin, two_mul N]
  have hH : encodedRationalLcpPhaseIStartWidth M q = H := by
    unfold encodedRationalLcpPhaseIStartWidth encodedRationalPhaseICappedStartWidth
    dsimp only [H, X, Z]
    simp only [show (encodedLcpPhaseIProgram M q).bitSize = A from hA,
      show (encodedLcpPhaseIProgram M q).sumCapExponent = S from hS,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, two_mul N]
  have h := encodedLcpNativeFinBitCharge_le hN M q ε hε hε₁
  change _ ≤ encodedLcpNativeFinBitBudget N D.bitSize D.sumCapExponent
    (encodedRationalLcpPhaseIStartWidth M q) ε.bitSize (encodedInverseAccuracy ε) at h
  rw [hA, hS, hH] at h
  exact h

/-- **Corollary 9.25** of [ye1997interior], in the binary arithmetic cost model for the executable
rational potential-reduction algorithm. For encoded row-sufficient LCP data the procedure returns a
small-gap feasible pair, an approximate KKT certificate with the original multiplier, or a
normalized Farkas separator. Its bit charge is polynomial in the input length and inverse accuracy.
Every exact KKT point for these data solves the complementarity problem.

**Reading.** The source states that the algorithm is a fully polynomial-time approximation scheme
without a computational model. The declaration fixes one: dense arrays of binary rationals, a bit
charge for normalized rational arithmetic and array operations, the rounded potential-reduction run
on the capped face of maximal support, and the infeasible outcome certified by a normalized Farkas
vector. -/
theorem corollary_9_25_bit_complexity {N : ℕ} (hN : 0 < N)
    (M : Fin N → Fin N → BinaryRational) (q : Fin N → BinaryRational)
    (ε : BinaryRational) (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1)
    (hM : IsRowSufficient (Matrix.of fun i j ↦ (M i j).value)) :
    let A := Matrix.of fun i j ↦ (M i j).value
    let b := fun i ↦ (q i).value
    (∃ ans, encodedLcpNativeFinSolve hN M q ε hε = some ans ∧
      IsEncodedLcpNativeAnswer M q ε.value ans) ∧
    (encodedLcpNativeFinBitCharge hN M q ε hε ≤
      encodedLcpNativeDenseBitBudget N (encodedLcpDenseInputWidth M q) ε.bitSize
        (encodedInverseAccuracy ε)) ∧
    ∀ (p : GlcpPotentialPoint (Fin N) PEmpty) π, IsGlcpKKTPoint A (-1) 0 (-b) p π →
      LinearComplementaritySolution A b p.1 p.2.1 := by
  intro A b
  exact ⟨encodedLcpNativeFinSolve_correct hN M q ε hε hε₁,
    encodedLcpNativeFinBitCharge_le_dense hN M q ε hε hε₁,
    fun _ _ hk ↦ corollary_9_25_exact hM hk⟩

end Ye
