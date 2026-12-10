/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Sensitivity.AffineRecessionErrorBound

/-!
# The recession criterion for a global error bound

Theorem 6.3.12 of [facchinei2003finite] is the equivalence between the global
natural residual estimate and equality of the solution ray directions and
the affine VI kernel. The proof uses a Hoffman correction on each recession
cone of the piecewise affine residual.
-/

open ConvexAnalysis Set

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- Theorem 6.3.12 of [facchinei2003finite]. A solvable polyhedral affine VI
has a global natural error bound exactly when all kernel directions are
directions of rays of solutions. -/
theorem theorem_6_3_12 {K : Set E} (hK : Polyhedral K) (M : Mat) {q : E}
    (hq : q ∈ AffineVI.range K M.toEuclideanLin) :
    let S : Set E := {x | IsVariationalInequalitySolution
      (fun y => q + M.toEuclideanLin y) 0 0 K x}
    AffineVI.HasGlobalNaturalErrorBound K M.toEuclideanLin q ↔
      AffineVI.rayDirections S = AffineVI.kernel K M.toEuclideanLin :=
  AffineVI.hasGlobalNaturalErrorBound_iff_rayDirections_eq_kernel hK hq

end FacchineiPang.Chapter06
