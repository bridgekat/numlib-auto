/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Parameter
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section03.Monotonicity

/-!
# Solution parameters and field values

Section 2.3 of [facchinei2003finite] studies the solution as a function of a constant
forcing parameter, and the linear minimization description when the field has a
single value on the solution set.
-/

open Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 2.3.11** of [facchinei2003finite]. For a nonempty closed convex set and a
continuous strongly monotone field, the unique solutions of the inequalities with
field $F-q$ define a cocoercive function of $q$. -/
theorem proposition_2_3_11 {K : Set E} {F : E → E} (hne : K.Nonempty)
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hmono : IsStronglyMonotoneOn F K) :
    ∃ X : E → E, (∀ q, definition_1_1_1 K (fun x => F x - q) (X q)) ∧
      (∀ q y, definition_1_1_1 K (fun x => F x - q) y → y = X q) ∧ IsCocoerciveOn X univ := by
  obtain ⟨c, hc, h⟩ := isStronglyMonotoneOn_iff_exists_pos.mp hmono
  obtain ⟨X, hsol, hUn, hco⟩ :=
    exists_isCocoerciveOnWith_variationalInequalitySolution hne hcl hK hF hc h
  exact ⟨X, hsol, hUn, c, hc, hco⟩

/-- **Proposition 2.3.12**, solution set clause of [facchinei2003finite]. With a singleton field
image, the solution set is the intersection of the field fiber with the feasible minimizers
of the linear functional induced by the field value. -/
theorem proposition_2_3_12_solutionSet {K : Set E} {F : E → E} {w : E}
    (h : F '' solutionSet K F = {w}) :
    solutionSet K F = F ⁻¹' {w} ∩ {x ∈ K | IsMinOn (fun y => inner ℝ w y) K x} := by
  apply setOf_isVariationalInequalitySolution_eq_preimage_inter_isMinOn
  intro x hx
  exact mem_singleton_iff.mp (h ▸ mem_image_of_mem F (show x ∈ solutionSet K F from hx))

end FacchineiPang.Chapter02
