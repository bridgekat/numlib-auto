/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticComplement

/-!
# Subanalytic sets and functions

Definition 6.6.1 of [facchinei2003finite] tests local subanalyticity at
points of the set and defines subanalytic functions by their graphs.
For closed sets its quantification agrees with the usual ambient one.
Properties (p3) and (p9) in §6.6 use the ambient condition. The printed
pointwise condition permits a reciprocal sequence with its accumulation
point omitted. Its distance has a zero locus that is not subanalytic at
the accumulation point. A map on the discrete sequence can have an
isolated graph point above each input and have the sequence together with
its accumulation point as its image, which also fails the pointwise condition.
-/

open Bornology Metric RealAnalyticGeometry Set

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

/-- §6.6 property (p3) of [facchinei2003finite]. Distance to a subanalytic set
has a subanalytic graph. The hypothesis uses subanalyticity at every ambient point. -/
theorem property_6_6_p3 {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsSubanalytic S) :
    IsSubanalytic (univ.graphOn (fun x ↦ infDist x S)) :=
  isSubanalytic_graph_infDist hS

/-- The subanalytic image assertion of §6.6 property (p9) of [facchinei2003finite].
Both the input set and the graph of the map are subanalytic at every ambient point. -/
theorem property_6_6_p9 {n m : ℕ}
    {S D : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hSb : IsBounded S) (hS : IsSubanalytic S) (hSD : S ⊆ D)
    (hf : IsSubanalytic (D.graphOn f)) : IsSubanalytic (f '' S) :=
  isSubanalytic_image_of_isBounded hSb hS hSD hf

end FacchineiPang.Chapter06
