import NumlibSurface.Ye.Chapter05.Section03.HomogeneousEncodedRun
import NumlibSurface.Ye.Chapter09.Section03.ListedAffineChart

/-! # Rational homogeneous termination with a computed chart -/

open Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

local notation "Row" => (m ⊕ Unit) ⊕ (n ⊕ Unit)
local notation "Col" => HomogeneousSupportColumn m n

/-- Run the encoded homogeneous method using a chart computed by the
listed rational solver. The rounding grid uses that chart's width bound. -/
noncomputable def homogeneousEncodedSolveWithListedChart (I : IntegerLinearProgram m n)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) : Option (Col → ℚ) :=
  let A := homogeneousIntegerAffineMatrix I
  let b := homogeneousIntegerAffineRhs (m := m) (n := n)
  let C := listedIntegerAffineChart A b rows hrows (homogeneousIntegerAffine_compatible I)
  let L := listedIntegerAffineChartExponent (Fintype.card Row) (Fintype.card Col)
    (homogeneousIntegerAffineInputWidth I)
  homogeneousEncodedSolveWithWidth (fun A b ↦ (listedRationalCompatibleSolve A b rows rows).1) I C L

/-- The rational trace with its computed chart and exact face recovery
returns a verified homogeneous termination solution. -/
theorem homogeneousEncodedSolveWithListedChart_spec [Nonempty n] (I : IntegerLinearProgram m n)
    (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) :
    ∃ sol, homogeneousEncodedSolveWithListedChart I rows hrows = some sol ∧
      IsHomogeneousTerminationSolution I.toLinearProgram (homogeneousDecodeRationalPoint sol) := by
  let A := homogeneousIntegerAffineMatrix I
  let b := homogeneousIntegerAffineRhs (m := m) (n := n)
  let solve := fun A b ↦ (listedRationalCompatibleSolve A b rows rows).1
  let C := listedIntegerAffineChart A b rows hrows (homogeneousIntegerAffine_compatible I)
  let W := homogeneousIntegerAffineInputWidth I
  let L := listedIntegerAffineChartExponent (Fintype.card Row) (Fintype.card Col) W
  have hsolve A' b' (h : ∃ x, A' *ᵥ x = b') :
      ∃ x, solve A' b' = some x ∧ A' *ᵥ x = b' := by
    have hs := listedRationalCompatibleSolve_correct A' b' rows rows hrows hrows
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hs.2.mpr h)
    exact ⟨x, hx, hs.1 x hx⟩
  obtain ⟨hW, hT, hb⟩ := homogeneousIntegerAffineInputWidth_bounds I
  have hC := listedIntegerAffineChart_width A b rows hrows W hW hT hb
    (homogeneousIntegerAffine_compatible I)
  exact homogeneousEncodedSolve_spec_withWidth solve hsolve I hA C L hC

end Ye
