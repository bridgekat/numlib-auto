/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Sensitivity.AffineGlobalErrorBound

/-!
# Global natural error bounds from the $R_0$ property

Corollary 6.3.16 of [facchinei2003finite] transfers the $R_0$ condition to
a global error bound at every solvable shift. A bounded nonempty solution
set makes the property necessary.
-/

open Bornology ConvexAnalysis Set

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- Corollary 6.3.16 of [facchinei2003finite]. A polyhedral $R_0$ pair
has a global natural residual bound at every solvable shift. The
converse holds if some solvable shift has a bounded solution set. -/
theorem corollary_6_3_16 {K : Set E} (hK : Polyhedral K) (M : Mat) :
    let A := M.toEuclideanLin
    let S (q : E) : Set E := {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x}
    let B := ∀ q ∈ AffineVI.range K A, AffineVI.HasGlobalNaturalErrorBound K A q
    (AffineVI.IsRZero K A → B) ∧
      ((∃ q ∈ AffineVI.range K A, IsBounded (S q)) → B → AffineVI.IsRZero K A) := by
  refine ⟨fun h _ hq => AffineVI.hasGlobalNaturalErrorBound_of_isRZero hK h hq, ?_⟩
  rintro ⟨q, hq, hbd⟩ h
  exact AffineVI.isRZero_of_hasGlobalNaturalErrorBound_of_isBounded hK hq hbd (h q hq)

end FacchineiPang.Chapter06
