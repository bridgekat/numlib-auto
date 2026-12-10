/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.PointwiseStability

/-!
# Strong stability and regularity of a VI solution
-/

open Set

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Definition 5.3.1** of [facchinei2003finite], pointwise stability
on a sufficiently small neighborhood. -/
abbrev definition_5_3_1_stable (K : Set E) (F : E → E) (a : E) : Prop :=
  IsVIStableSolution K F a

/-- **Definition 5.3.1** of [facchinei2003finite], pointwise strong stability
on a sufficiently small neighborhood. -/
abbrev definition_5_3_1_stronglyStable (K : Set E) (F : E → E) (a : E) : Prop :=
  IsVIStronglyStableSolution K F a

/-- **Definition 5.3.2(b)** of [facchinei2003finite], pointwise regularity. -/
abbrev definition_5_3_2_regular (K : Set E) (F : E → E) (a : E) : Prop :=
  IsVIRegularSolution K F a

/-- **Definition 5.3.2(c)** of [facchinei2003finite], pointwise strong regularity. -/
abbrev definition_5_3_2_stronglyRegular (K : Set E) (F : E → E) (a : E) : Prop :=
  IsVIStronglyRegularSolution K F a

/-- **Proposition 5.3.3** of [facchinei2003finite]. Strong regularity of a
solution implies strong stability. The implication only needs continuity
of the field, since the variational inequality at any solution uses the
perturbed field's value at that solution. -/
theorem proposition_5_3_3 {K : Set E} {F : E → E} {a : E}
    (hF : Continuous F) (ha : definition_5_3_2_stronglyRegular K F a) :
    definition_5_3_1_stronglyStable K F a :=
  ha.isVIStronglyStableSolution hF

end FacchineiPang.Chapter05
