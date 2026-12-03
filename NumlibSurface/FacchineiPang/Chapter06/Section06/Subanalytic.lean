/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.Subanalytic

/-!
# Subanalytic sets and functions

Definition 6.6.1 of [facchinei2003finite] tests local subanalyticity at
points of the set and defines subanalytic functions by their graphs.
For closed sets its quantification agrees with the usual ambient one.
-/

open RealAnalyticGeometry Set

namespace FacchineiPang.Chapter06

/-- A set is subanalytic in the sense of Definition 6.6.1 when it is
subanalytic at every one of its points. -/
def definition_6_6_1_set {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ S, IsSubanalyticAt S x

/-- A function on its specified domain is subanalytic if its graph is
subanalytic at every graph point. -/
def definition_6_6_1_function {n m : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  let G := (fun x ↦ (x, f x)) '' D
  ∀ z ∈ G, IsSubanalyticAt G z

/-- For closed sets the book's definition agrees with the ambient-point
definition. -/
theorem definition_6_6_1_set_iff_isSubanalytic_of_isClosed {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsClosed S) :
    definition_6_6_1_set S ↔ IsSubanalytic S :=
  hS.isSubanalytic_iff.symm

end FacchineiPang.Chapter06
