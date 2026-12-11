import NumlibSurface.Ye.Chapter05.Section03.HomogeneousEncodedRun
import NumlibSurface.Ye.Chapter09.Section03.ListedAffineChart

/-! # Rational homogeneous termination with a computed chart -/

open Matrix

namespace Ye

variable {m n : Type*}

local notation "Row" => (m ⊕ Unit) ⊕ (n ⊕ Unit)
local notation "Col" => HomogeneousSupportColumn m n

private def homogeneousPositiveIndices (rows : List Row) : List (n ⊕ Unit) :=
  rows.filterMap fun i ↦ i.elim (fun _ ↦ none) some

private theorem mem_homogeneousPositiveIndices (rows : List Row) (hrows : ∀ i : Row, i ∈ rows)
    (i : n ⊕ Unit) : i ∈ homogeneousPositiveIndices rows :=
  List.mem_filterMap.mpr ⟨.inr i, hrows (.inr i), rfl⟩

private def homogeneousFaceRows (rows : List Row) : List (HomogeneousSupportRow m n) :=
  rows.map Sum.inl ++ [.inr (.inl ())] ++
    (homogeneousPositiveIndices rows).map (fun i ↦ .inr (.inr (.inl i))) ++
    (homogeneousPositiveIndices rows).map (fun i ↦ .inr (.inr (.inr i)))

private theorem mem_homogeneousFaceRows (rows : List Row) (hrows : ∀ i : Row, i ∈ rows)
    (i : HomogeneousSupportRow m n) : i ∈ homogeneousFaceRows rows := by
  rcases i with (i | ⟨⟩ | i | i) <;>
    simp [homogeneousFaceRows, hrows, mem_homogeneousPositiveIndices rows hrows]

private def homogeneousChartColumns (rows : List Row) : List Col :=
  rows.map Sum.inl ++ (homogeneousPositiveIndices rows).map Sum.inr

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Construct the native integer affine chart for the unit-start embedding. -/
def homogeneousListedAffineChart (I : IntegerLinearProgram m n) (rows : List Row)
    (hrows : ∀ i : Row, i ∈ rows) :
    IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs :=
  let A := homogeneousIntegerAffineMatrixNative I
  let b := homogeneousIntegerAffineRhs (m := m) (n := n)
  have ha := homogeneousIntegerAffineMatrixNative_eq I
  let C := listedIntegerAffineChart A b rows hrows (by
    rw [show A = _ from ha]
    exact homogeneousIntegerAffine_compatible I) (homogeneousChartColumns rows)
  ⟨C.denominator, C.denominator_pos, C.origin, C.directions,
    by rw [← ha]; exact C.origin_eq,
    by rw [← ha]; exact C.directions_eq,
    by rw [← ha]; exact C.represent⟩

/-- Reading the actual chart magnitudes gives an exponent bounded by the
polynomial in the integer input encoding. -/
theorem homogeneousListedAffineChart_magnitudeExponent_le (I : IntegerLinearProgram m n)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) :
    (homogeneousListedAffineChart I rows hrows).magnitudeExponent ≤
      listedIntegerAffineChartExponent (Fintype.card Row) (Fintype.card Col)
        (homogeneousIntegerAffineInputWidth I) := by
  let A := homogeneousIntegerAffineMatrixNative I
  let b := homogeneousIntegerAffineRhs (m := m) (n := n)
  let W := homogeneousIntegerAffineInputWidth I
  let C := homogeneousListedAffineChart I rows hrows
  have ha : A = homogeneousIntegerAffineMatrix I := homogeneousIntegerAffineMatrixNative_eq I
  have hcompatible : ∃ x, A.map (Int.castRingHom ℝ) *ᵥ x = (fun i ↦ (b i : ℝ)) := by
    rw [ha]
    exact homogeneousIntegerAffine_compatible I
  obtain ⟨hW, hT, hb⟩ := homogeneousIntegerAffineInputWidth_bounds I
  obtain ⟨hd, ho, hv⟩ := listedIntegerAffineChart_width A b rows hrows W
    (by rw [ha]; exact hW) (by rw [ha]; exact hT) hb hcompatible (homogeneousChartColumns rows)
  exact C.magnitudeExponent_le hd ho hv

/-- Run the encoded homogeneous method with a computed affine chart,
stored rounded iterates, and listed rational face correction. -/
def homogeneousEncodedSolveWithListedChart (I : IntegerLinearProgram m n)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) : Option (Col → ℚ) := do
  let C := homogeneousListedAffineChart I rows hrows
  let L := integerAffineMagnitudeExponent C.denominator C.origin C.directions
  let T := homogeneousDyadicTerminationExponent I
  let K := homogeneousDyadicIterationBound (Fintype.card (n ⊕ Unit)) T
  let cols := homogeneousChartColumns rows
  let solve := fun A b ↦ (listedRationalCompatibleSolve A b rows rows).1
  let z ← homogeneousEncodedRunBuffered solve I C cols L T K
  homogeneousListedRationalFaceCorrection I (homogeneousBinaryPointToRat z)
    (homogeneousFaceRows rows)

/-- The rational trace with its computed chart and exact face recovery
returns a verified homogeneous termination solution. -/
theorem homogeneousEncodedSolveWithListedChart_spec [Nonempty n] (I : IntegerLinearProgram m n)
    (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) :
    ∃ sol, homogeneousEncodedSolveWithListedChart I rows hrows = some sol ∧
      IsHomogeneousTerminationSolution I.toLinearProgram (homogeneousDecodeRationalPoint sol) := by
  let solve := fun A b ↦ (listedRationalCompatibleSolve A b rows rows).1
  let C := homogeneousListedAffineChart I rows hrows
  let L := C.magnitudeExponent
  have hsolve A' b' (h : ∃ x, A' *ᵥ x = b') :
      ∃ x, solve A' b' = some x ∧ A' *ᵥ x = b' := by
    have hs := listedRationalCompatibleSolve_correct A' b' rows rows hrows hrows
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hs.2.mpr h)
    exact ⟨x, hx, hs.1 x hx⟩
  have heq : homogeneousEncodedSolveWithListedChart I rows hrows =
      homogeneousEncodedSolveWithWidth solve I C L := by
    unfold homogeneousEncodedSolveWithListedChart homogeneousEncodedSolveWithWidth
    dsimp only
    rw [homogeneousEncodedRunBuffered_eq]
    congr 1
    funext z
    exact homogeneousListedRationalFaceCorrection_eq I _ _ (mem_homogeneousFaceRows rows hrows)
  rw [heq]
  exact homogeneousEncodedSolve_spec_withWidth solve hsolve I hA C L C.magnitudeExponent_spec

/-- Polynomial width bound for an output of the fully executable HSD solver. -/
def homogeneousEncodedSolveOutputWidth (I : IntegerLinearProgram m n) : ℕ :=
  let L := listedIntegerAffineChartExponent (Fintype.card Row) (Fintype.card Col)
    (homogeneousIntegerAffineInputWidth I)
  let Q := homogeneousDyadicWidthWithWidth I L (homogeneousDyadicTerminationExponent I)
  homogeneousRationalFaceRecoveryWidth I Q

/-- After bounded-width rounding, the actual exact face solve still returns
only polynomial-width rational coordinates. -/
theorem homogeneousEncodedSolveWithListedChart_outputWidth (I : IntegerLinearProgram m n)
    (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) {z : Col → ℚ}
    (hz : homogeneousEncodedSolveWithListedChart I rows hrows = some z) :
    ∀ i, RatBinaryWidth (homogeneousEncodedSolveOutputWidth I) (z i) := by
  let C := homogeneousListedAffineChart I rows hrows
  let L := C.magnitudeExponent
  let Lmax := listedIntegerAffineChartExponent (Fintype.card Row) (Fintype.card Col)
    (homogeneousIntegerAffineInputWidth I)
  let T := homogeneousDyadicTerminationExponent I
  let K := homogeneousDyadicIterationBound (Fintype.card (n ⊕ Unit)) T
  let Q := homogeneousDyadicWidthWithWidth I Lmax T
  let solve := fun A b ↦ (listedRationalCompatibleSolve A b rows rows).1
  have hsolve A b (h : ∃ x, A *ᵥ x = b) :
      ∃ x, solve A b = some x ∧ A *ᵥ x = b := by
    have hs := listedRationalCompatibleSolve_correct A b rows rows hrows hrows
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hs.2.mpr h)
    exact ⟨x, hx, hs.1 x hx⟩
  obtain ⟨a, ha, _, hw, _⟩ :=
    homogeneousEncodedRun_spec_withWidth solve hsolve I hA C L C.magnitudeExponent_spec T K
  have hL : L ≤ Lmax := homogeneousListedAffineChart_magnitudeExponent_le I rows hrows
  have hQ : homogeneousDyadicWidthWithWidth I L T ≤ Q := by
    dsimp only [Q, homogeneousDyadicWidthWithWidth, homogeneousDyadicPrecisionWithWidth]
    gcongr
  unfold homogeneousEncodedSolveWithListedChart at hz
  dsimp only at hz
  rw [homogeneousEncodedRunBuffered_eq] at hz
  change (homogeneousEncodedRunWithWidth solve I C L T K).bind _ = some z at hz
  rw [ha] at hz
  exact homogeneousListedRationalFaceCorrection_width I (homogeneousBinaryPointToRat a) Q
    (homogeneousBinaryPointToRat_width a Q fun j ↦ (hw j).trans hQ) (homogeneousFaceRows rows)
    (mem_homogeneousFaceRows rows hrows) hz

/-- The end-to-end homogeneous output bound as a polynomial in an a priori
integer input length, with the dimensions fixed by the original input. -/
def homogeneousEncodedSolveOutputWidthForBits (m n : Type*) [Fintype m] [Fintype n]
    (B : ℕ) : ℕ :=
  let N := Fintype.card (n ⊕ Unit)
  let P := Fintype.card (HomogeneousSupportColumn m n)
  let M := Fintype.card (HomogeneousSupportRow m n)
  let W := 10 * B + 5 + N
  let L := listedIntegerAffineChartExponent (Fintype.card ((m ⊕ Unit) ⊕ (n ⊕ Unit))) P W
  let T := 30 * B + 25
  let p := homogeneousDyadicPrecisionWithWidth m n L T
  let Q := 2 * (L + p + (5 * B + 4) + P + 2) + 3
  let U := (2 * W + Q + 1) * P + W + 1
  let E := (2 * U + 1) * M
  let S := (M + 1) ^ 2 * (M * (M + 1) * (2 * E + 3) + 1)
  Q + (W + S + 1) * M + 1

omit [DecidableEq m] [DecidableEq n] in
/-- An upper bound on integer input length can be substituted in the rational
output-width polynomial. -/
theorem homogeneousEncodedSolveOutputWidth_le_of_bitSize (I : IntegerLinearProgram m n)
    {B : ℕ} (hB : I.bitSize ≤ B) :
    homogeneousEncodedSolveOutputWidth I ≤ homogeneousEncodedSolveOutputWidthForBits m n B := by
  change homogeneousEncodedSolveOutputWidthForBits m n I.bitSize ≤
    homogeneousEncodedSolveOutputWidthForBits m n B
  dsimp only [homogeneousEncodedSolveOutputWidthForBits, homogeneousDyadicPrecisionWithWidth,
    listedIntegerAffineChartExponent, rationalGramProjectionWidth]
  gcongr

/-- The integerized homogeneous solver's chart, buffered run, and exact
terminal face correction with their accumulated arithmetic charge. -/
def homogeneousEncodedSolveWithListedChartWithWork (I : IntegerLinearProgram m n)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) : Option (Col → ℚ) × ℕ :=
  let C := homogeneousListedAffineChart I rows hrows
  let L := integerAffineMagnitudeExponent C.denominator C.origin C.directions
  let T := homogeneousDyadicTerminationExponent I
  let K := homogeneousDyadicIterationBound (Fintype.card (n ⊕ Unit)) T
  let cols := homogeneousChartColumns rows
  let prep := listedIntegerAffineChartEntriesWithWork (homogeneousIntegerAffineMatrixNative I)
    homogeneousIntegerAffineRhs rows cols
  let run := homogeneousEncodedListedRunWithWork I rows cols C L T K
  match run.1 with
  | none => (none, prep.2 + run.2)
  | some a =>
    let finish := homogeneousListedRationalFaceCorrectionWithWork I (homogeneousBinaryPointToRat a)
      (homogeneousFaceRows rows)
    (finish.1, prep.2 + run.2 + finish.2)

/-- The accumulated charge leaves the executable homogeneous result unchanged. -/
theorem homogeneousEncodedSolveWithListedChartWithWork_result (I : IntegerLinearProgram m n)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) :
    (homogeneousEncodedSolveWithListedChartWithWork I rows hrows).1 =
      homogeneousEncodedSolveWithListedChart I rows hrows := by
  unfold homogeneousEncodedSolveWithListedChartWithWork homogeneousEncodedSolveWithListedChart
  dsimp only
  rw [← homogeneousEncodedListedRunWithWork_result]
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i a ha
    rw [ha]
    exact homogeneousListedRationalFaceCorrectionWithWork_result _ _ _

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private theorem homogeneousChartColumns_length_le (rows : List Row) :
    (homogeneousChartColumns rows).length ≤ 2 * rows.length := by
  have h : (homogeneousPositiveIndices rows).length ≤ rows.length := List.length_filterMap_le _ _
  simp only [homogeneousChartColumns, List.length_append, List.length_map]
  omega

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private theorem homogeneousFaceRows_length_le (rows : List Row) :
    (homogeneousFaceRows rows).length ≤ 3 * rows.length + 1 := by
  have h : (homogeneousPositiveIndices rows).length ≤ rows.length := List.length_filterMap_le _ _
  simp only [homogeneousFaceRows, List.length_append, List.length_map, List.length_cons,
    List.length_nil]
  omega

/-- Uniform arithmetic charge of the homogeneous procedure for a supplied
upper bound on its row, column, and face list sizes. -/
def homogeneousNativeSolveWorkBudget (D N B : ℕ) : ℕ :=
  let K := homogeneousDyadicIterationBound N (30 * B + 25)
  48 * (D + 1) ^ 5 + K * (336 * (D + 1) ^ 3 + 16) + 40 * (D + 1) ^ 3

/-- Chart preparation, the rounded Newton trace and the final exact face
solve have the stated polynomial arithmetic charge as a single procedure. -/
theorem homogeneousEncodedSolveWithListedChartWithWork_operations_le
    (I : IntegerLinearProgram m n) (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) {D B : ℕ}
    (hD : 1 ≤ D) (hrowsD : 3 * rows.length + 1 ≤ D)
    (hRow : Fintype.card Row ≤ D) (hCol : Fintype.card Col ≤ D)
    (hFace : Fintype.card (HomogeneousSupportRow m n) ≤ D) (hB : I.bitSize ≤ B) :
    (homogeneousEncodedSolveWithListedChartWithWork I rows hrows).2 ≤
      homogeneousNativeSolveWorkBudget D (Fintype.card (n ⊕ Unit)) B := by
  let C := homogeneousListedAffineChart I rows hrows
  let L := integerAffineMagnitudeExponent C.denominator C.origin C.directions
  let T := homogeneousDyadicTerminationExponent I
  let N := Fintype.card (n ⊕ Unit)
  let K := homogeneousDyadicIterationBound N T
  let cols := homogeneousChartColumns rows
  let prep := listedIntegerAffineChartEntriesWithWork (homogeneousIntegerAffineMatrixNative I)
    homogeneousIntegerAffineRhs rows cols
  let run := homogeneousEncodedListedRunWithWork I rows cols C L T K
  let F := 40 * (D + 1) ^ 3
  let P := 48 * (D + 1) ^ 5
  let Kmax := homogeneousDyadicIterationBound N (30 * B + 25)
  let J := 336 * (D + 1) ^ 3 + 16
  have hr : rows.length ≤ D := by omega
  have hc : cols.length ≤ D := (homogeneousChartColumns_length_le rows).trans (by omega)
  have hp : prep.2 ≤ P :=
    listedIntegerAffineChartEntriesWithWork_le _ _ rows cols hr hc hRow hCol hD
  have hrun := homogeneousEncodedListedRunWithWork_operations_le I rows cols C L T K hr hRow hD
  have hk : K ≤ Kmax := by dsimp [K, Kmax, T, homogeneousDyadicTerminationExponent,
    homogeneousDyadicIterationBound]; gcongr
  have hJ : 256 * (Fintype.card Col + 1) ^ 3 + 80 * (D + 1) ^ 3 + 16 ≤ J := by
    have he : 256 * (Fintype.card Col + 1) ^ 3 ≤ 256 * (D + 1) ^ 3 := by gcongr
    dsimp only [J]
    linarith only [he]
  have hR : run.2 ≤ Kmax * J := hrun.trans (Nat.mul_le_mul hk hJ)
  change (match run.1 with
    | none => (none, prep.2 + run.2)
    | some a =>
      let finish := homogeneousListedRationalFaceCorrectionWithWork I
        (homogeneousBinaryPointToRat a) (homogeneousFaceRows rows)
      (finish.1, prep.2 + run.2 + finish.2)).2 ≤ P + Kmax * J + F
  split
  · exact (Nat.add_le_add hp hR).trans (Nat.le_add_right _ _)
  · rename_i a ha
    have hf : (homogeneousFaceRows rows).length ≤ D :=
      (homogeneousFaceRows_length_le rows).trans hrowsD
    have hfinish := homogeneousListedRationalFaceCorrectionWithWork_operations_le I
      (homogeneousBinaryPointToRat a) (homogeneousFaceRows rows) hf hFace hCol hD
    exact Nat.add_le_add (Nat.add_le_add hp hR) hfinish

end Ye
