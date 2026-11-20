/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Stationary.BlockConsistentlyOrdered
import NumlibSurface.ElmanSilvesterWathen.Chapter07.Section02

/-! # The block Gauss–Seidel spectral radius -/

open Matrix

namespace ElmanSilvesterWathen.Chapter07

/-- Equation (7.19) for a consistently ordered line splitting.
The grading changes by one along every nonzero off-diagonal block. -/
theorem blockGaussSeidel_spectralRadius_eq_sq
    {ι β : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder β]
    (π : ι → β) (F : Matrix ι ι ℂ) (hD : IsUnit (blockDiagPart π F)) (c : β → ℕ)
    (hL : ∀ i j, π j < π i → F i j ≠ 0 → c (π i) = c (π j) + 1)
    (hU : ∀ i j, π i < π j → F i j ≠ 0 → c (π j) = c (π i) + 1) :
    let splits := blockSplittings π F hD (ω := 1) one_ne_zero
    spectralRadius ℂ splits.2.1.iterationOperator = spectralRadius ℂ splits.1.iterationOperator ^ 2 :=
  blockGaussSeidel_spectralRadius_eq_sq_of_labelling π F hD c hL hU

end ElmanSilvesterWathen.Chapter07
