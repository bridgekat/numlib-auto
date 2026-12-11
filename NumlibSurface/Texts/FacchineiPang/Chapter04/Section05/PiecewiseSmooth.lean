/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.FiniteSelection

/-!
# Piecewise continuously differentiable maps

Definition 4.5.1 of [facchinei2003finite] gives a local representation of a
continuous map as a selection from finitely many continuously differentiable pieces.
-/

open Set

namespace FacchineiPang.Chapter04

variable {m n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- **Definition 4.5.1** of [facchinei2003finite]. A continuous map on the given domain is
piecewise continuously differentiable near the base point when it admits a finite smooth
selection on an open subneighborhood. -/
def definition_4_5_1 (D : Set E) (G : E → F) (a : E) : Prop :=
  ContinuousOn G D ∧ ∃ U ⊆ D, IsOpen U ∧ a ∈ U ∧
    ∃ k > 0, ∃ P : Fin k → E → F, IsPiecewiseC1WithOn G P U

end FacchineiPang.Chapter04
