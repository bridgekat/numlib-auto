/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pointedness and solidity of cones

Section 2.4.1 of [facchinei2003finite] defines pointed cones and solid sets. Inner duality
interchanges these properties for closed convex cones.
-/

open Set
open scoped Pointwise

namespace FacchineiPang.Chapter02

variable {n : ℕ}

local notation "Rⁿ" => EuclideanSpace ℝ (Fin n)

/-- **Definition 2.4.2** of [facchinei2003finite]. Pointedness is salience of a cone
containing the origin. -/
abbrev definition_2_4_2_pointed (C : PointedCone ℝ Rⁿ) : Prop :=
  (C : ConvexCone ℝ Rⁿ).Salient

/-- A cone is pointed in the sense of Definition 2.4.2 exactly when its intersection
with its negative consists only of the origin. -/
theorem definition_2_4_2_pointed_iff (C : PointedCone ℝ Rⁿ) :
    definition_2_4_2_pointed C ↔ (C : Set Rⁿ) ∩ -(C : Set Rⁿ) = {0} :=
  C.salient_iff_inter_neg_eq_singleton

/-- **Definition 2.4.2** of [facchinei2003finite]. A solid set has nonempty
interior in the ambient Euclidean space. -/
def definition_2_4_2_solid (S : Set Rⁿ) : Prop :=
  (interior S).Nonempty

/-- **Proposition 2.4.3** of [facchinei2003finite]. A closed convex cone is solid
exactly when its inner dual is pointed, and it is pointed exactly when its inner
dual is solid. -/
theorem proposition_2_4_3 (C : PointedCone ℝ Rⁿ) (hC : IsClosed (C : Set Rⁿ)) :
    (definition_2_4_2_solid (C : Set Rⁿ) ↔
      definition_2_4_2_pointed (PointedCone.dual (innerₗ Rⁿ) (C : Set Rⁿ))) ∧
    (definition_2_4_2_pointed C ↔
      definition_2_4_2_solid (PointedCone.dual (innerₗ Rⁿ) (C : Set Rⁿ) : Set Rⁿ)) :=
  ⟨C.interior_nonempty_iff_salient_innerDual, C.salient_iff_interior_nonempty_innerDual hC⟩

end FacchineiPang.Chapter02
