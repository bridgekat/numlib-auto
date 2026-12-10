/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.IsolatingHomotopy
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section01.Sensitivity

/-!
# The isolating homotopy of Proposition 5.1.6

The straight-line homotopy used by [facchinei2003finite] to compare local indices has no
other zeros in a common ball around the base point. This isolation statement only uses
positivity of the Bouligand derivative on critical directions.
-/

open Metric Set

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The homotopy isolation step in the proof of **Proposition 5.1.6** of [facchinei2003finite].
The natural and normal maps of the interpolating fields have a fixed zero in each of the
two balls and every zero within either ball is that fixed zero. The radius is uniform in
the homotopy parameter. -/
theorem proposition_5_1_6_homotopy_isolation {K : Set E} {F D : E → E} {x : E}
    (hK : IsClosed K) (hconv : Convex ℝ K) (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hF : HasBouligandDerivativeAt F D x) (hpos : equation_5_1_4 K F D x) :
    ∃ r > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ y ∈ ball x r,
        variationalInequalityNaturalMap K (variationalInequalityIsolatingHomotopy F x t) y = 0 ↔
          y = x) ∧
      (∀ z ∈ ball (x - F x) r,
        variationalInequalityNormalMap K (variationalInequalityIsolatingHomotopy F x t) z = 0 ↔
          z = x - F x) :=
  exists_pos_ball_unique_isolatingHomotopy_zeros hK hconv hx hF hpos

end FacchineiPang.Chapter05
