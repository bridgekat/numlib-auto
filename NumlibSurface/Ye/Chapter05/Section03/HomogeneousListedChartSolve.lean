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
    exact homogeneousIntegerAffine_compatible I)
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
    (by rw [ha]; exact hW) (by rw [ha]; exact hT) hb hcompatible
  exact C.magnitudeExponent_le hd ho hv

/-- Run the encoded homogeneous method with a computed affine chart,
stored rounded iterates, and listed rational face correction. -/
def homogeneousEncodedSolveWithListedChart (I : IntegerLinearProgram m n)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) : Option (Col → ℚ) := do
  let C := homogeneousListedAffineChart I rows hrows
  let L := integerAffineMagnitudeExponent C.denominator C.origin C.directions
  let T := homogeneousDyadicTerminationExponent I
  let K := homogeneousDyadicIterationBound (Fintype.card (n ⊕ Unit)) T
  let cols : List Col := rows.map Sum.inl ++ (homogeneousPositiveIndices rows).map Sum.inr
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

end Ye
