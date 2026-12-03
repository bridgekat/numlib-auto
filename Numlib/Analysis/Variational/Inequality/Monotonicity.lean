/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Recession.Cone
import Numlib.Analysis.InnerProductSpace.Monotonicity
import Numlib.Analysis.Variational.Inequality.Standard

/-!
# Monotonicity and solutions of variational inequalities

Strict monotonicity gives uniqueness. Under pseudomonotonicity, displacements of solutions
are orthogonal to the field at either solution. The same argument gives orthogonality to
every direction of a ray contained in the solution set. Under pseudomonotonicity plus, the
image of the solution set under the defining map is a subsingleton.
-/

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F : E → E} {x y : E}

/-- Strong monotonicity is the existing quantitative strong monotonicity property for some
positive constant. -/
theorem isStronglyMonotoneOn_iff_exists_pos :
    IsStronglyMonotoneOn F K ↔ ∃ c : ℝ, 0 < c ∧ IsStronglyMonotoneOnWith ℝ F K c := by
  simp only [IsStronglyMonotoneOn, IsPowerMonotoneOn, Real.rpow_two,
    isStronglyMonotoneOnWith_real_iff, show (1 : ℝ) < 2 by norm_num, true_and]

/-- A strictly monotone variational inequality has at most one solution. -/
theorem subsingleton_setOf_isVariationalInequalitySolution_of_strictlyMonotoneOn
    (hm : IsStrictlyMonotoneOn F K) :
    {x | IsVariationalInequalitySolution F 0 0 K x}.Subsingleton := by
  intro x hx y hy
  obtain ⟨hxK, hxvi⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  obtain ⟨hyK, hyvi⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hy
  by_contra hne
  have hxle := hxvi y hyK
  rw [← neg_sub x y, inner_neg_right, neg_nonneg] at hxle
  have hxy := hm hxK hyK hne
  rw [inner_sub_left, sub_pos] at hxy
  exact (hxy.trans_le hxle).not_ge (hyvi x hxK)

/-- Under pseudomonotonicity, the difference of two solutions is orthogonal to the field at
each of them. -/
theorem inner_solution_sub_eq_zero_of_pseudoMonotoneOn (hm : IsPseudoMonotoneOn F K)
    (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hy : IsVariationalInequalitySolution F 0 0 K y) :
    inner ℝ (F x) (x - y) = 0 ∧ inner ℝ (F y) (x - y) = 0 := by
  obtain ⟨hxK, hxvi⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  obtain ⟨hyK, hyvi⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hy
  have hxf := hxvi y hyK
  have hyf := hyvi x hxK
  have hx' := hm hxK hyK hyf
  have hy' := hm hyK hxK hxf
  rw [← neg_sub x y, inner_neg_right, neg_nonneg] at hxf hy'
  exact ⟨le_antisymm hxf hx', le_antisymm hy' hyf⟩

/-- If a solution can be shifted by $d$ to another solution, then $d$ is orthogonal to the
field at every solution. A ray contained in the solution set supplies such a pair. -/
theorem inner_ray_direction_eq_zero_of_pseudoMonotoneOn (hm : IsPseudoMonotoneOn F K)
    (hx : IsVariationalInequalitySolution F 0 0 K x) {a d : E}
    (ha : IsVariationalInequalitySolution F 0 0 K a)
    (had : IsVariationalInequalitySolution F 0 0 K (a + d)) :
    inner ℝ (F x) d = 0 := by
  have h₁ := (inner_solution_sub_eq_zero_of_pseudoMonotoneOn hm hx ha).1
  have h₂ := (inner_solution_sub_eq_zero_of_pseudoMonotoneOn hm hx had).1
  rw [show x - (a + d) = x - a - d by abel, inner_sub_right, h₁, zero_sub, neg_eq_zero] at h₂
  exact h₂

/-- At every solution of a pseudomonotone variational inequality, the field is orthogonal to
the recession cone of the solution set. -/
theorem inner_recessionCone_eq_zero_of_pseudoMonotoneOn (hm : IsPseudoMonotoneOn F K)
    (hx : IsVariationalInequalitySolution F 0 0 K x) {d : E}
    (hd : d ∈ ConvexAnalysis.recessionCone {y | IsVariationalInequalitySolution F 0 0 K y}) :
    inner ℝ (F x) d = 0 :=
  inner_ray_direction_eq_zero_of_pseudoMonotoneOn hm hx hx
    (ConvexAnalysis.add_mem_of_mem_recessionCone hd hx)

/-- A variational inequality is $F$-unique when the field takes at most one value on its
solution set. -/
def IsFUnique (K : Set E) (F : E → E) : Prop :=
  (F '' {x | IsVariationalInequalitySolution F 0 0 K x}).Subsingleton

/-- Pseudomonotonicity plus makes the field constant on the solution set. -/
theorem isFUnique_of_pseudoMonotonePlusOn (hm : IsPseudoMonotonePlusOn F K) :
    IsFUnique K F := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨hx0, hy0⟩ := inner_solution_sub_eq_zero_of_pseudoMonotoneOn hm.1 hx hy
  exact hm.2 (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
    (isVariationalInequalitySolution_zero_zero_iff.mp hy).1 hy0.ge hx0
