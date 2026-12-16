/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Dual
import Numlib.Analysis.Variational.Inequality.Recession
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section02

/-!
# Existence and dual gap for pseudomonotone variational inequalities

Section 2.3 of [facchinei2003finite] derives existence and convexity results from
pseudomonotonicity and reformulates the problem using an extended-real dual gap.
-/

open Bornology Set FacchineiPang.Chapter01
open scoped Pointwise

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

variable {K : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- **Theorem 2.3.4** of [facchinei2003finite]. Under pseudomonotonicity, the three conditions
of Proposition 2.2.3 are equivalent. -/
theorem theorem_2_3_4 (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hP : IsPseudoMonotoneOn F K) :
    List.TFAE [
      (∃ u ∈ K, IsBounded {x ∈ K | inner ℝ (F x) (x - u) < 0}),
      (∃ Ω : Set E, IsOpen Ω ∧ IsBounded Ω ∧
        ∃ u ∈ K ∩ Ω, ∀ x ∈ K, x ∈ frontier Ω → 0 ≤ inner ℝ (F x) (x - u)),
      (solutionSet K F).Nonempty] := by
  tfae_have 1 → 2 := proposition_2_2_3_a_b hcl hK hF
  tfae_have 2 → 3 := proposition_2_2_3_b_c hcl hK hF
  tfae_have 3 → 1 := by
    rintro ⟨u, hu⟩
    obtain ⟨huK, huV⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hu
    refine ⟨u, huK, ?_⟩
    have he : {x ∈ K | inner ℝ (F x) (x - u) < 0} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hlt⟩
      exact hlt.not_ge (hP hx huK (huV x hx))
    rw [he]
    exact isBounded_empty
  tfae_finish

/-- Equation (2.3.2) of [facchinei2003finite] expresses the solutions as an intersection
of feasible halfspaces. -/
theorem equation_2_3_2 (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hP : IsPseudoMonotoneOn F K) :
    solutionSet K F = {x ∈ K | ∀ y ∈ K, 0 ≤ inner ℝ (F y) (y - x)} := by
  ext x
  exact isVariationalInequalitySolution_iff_minty_of_pseudoMonotone hK hF hP

/-- **Theorem 2.3.5(a)** of [facchinei2003finite]. The solution set is convex. -/
theorem theorem_2_3_5_a (_hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hP : IsPseudoMonotoneOn F K) : Convex ℝ (solutionSet K F) :=
  convex_setOf_isVariationalInequalitySolution_of_pseudoMonotone hK hF hP

/-- **Theorem 2.3.5(b)** of [facchinei2003finite]. If a field value at a feasible point
lies in the interior of the dual of the recession cone, the solution set is
nonempty, convex and compact. -/
theorem theorem_2_3_5_b (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hP : IsPseudoMonotoneOn F K)
    (h : ∃ u ∈ K, F u ∈ interior (PointedCone.dual (innerₗ E)
      (ConvexAnalysis.recessionCone K) : Set E)) :
    (solutionSet K F).Nonempty ∧ Convex ℝ (solutionSet K F) ∧ IsCompact (solutionSet K F) := by
  obtain ⟨u, hu, hd⟩ := h
  obtain ⟨hne, hc⟩ := compact_nonempty_setOf_isVariationalInequalitySolution_of_mem_interior_dual
    hcl hK hF hP hu hd
  exact ⟨hne, theorem_2_3_5_a hcl hK hF hP, hc⟩

/-- **Proposition 2.3.15** of [facchinei2003finite]. A solution is a feasible maximizer of
the dual gap with objective value zero, and every such maximizer is a solution. -/
theorem proposition_2_3_15 (_hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hP : IsPseudoMonotoneOn F K) (x : E) :
    x ∈ solutionSet K F ↔
      x ∈ K ∧ IsMaxOn (variationalInequalityDualGap K F) K x ∧
        variationalInequalityDualGap K F x = 0 :=
  isVariationalInequalitySolution_iff_isMaxOn_dualGap hK hF hP

/-- **Theorem 2.3.16** of [facchinei2003finite]. A continuous pseudomonotone VI on a
nonempty closed convex set has a nonempty bounded solution set exactly when the recession
cone meets the negative dual of the field image only at zero. -/
theorem theorem_2_3_16 (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : ContinuousOn F K) (hP : IsPseudoMonotoneOn F K) :
    ((solutionSet K F).Nonempty ∧ IsBounded (solutionSet K F)) ↔
      ConvexAnalysis.recessionCone K ∩
        -(PointedCone.dual (innerₗ E) (F '' K) : Set E) = {0} := by
  have hcompact : IsCompact (solutionSet K F) ↔ IsBounded (solutionSet K F) :=
    ⟨IsCompact.isBounded, Metric.isCompact_of_isClosed_isBounded
      (isClosed_setOf_isVariationalInequalitySolution_zero_zero hcl hF)⟩
  rw [← hcompact]
  change ({x | IsVariationalInequalitySolution F 0 0 K x}.Nonempty ∧
    IsCompact {x | IsVariationalInequalitySolution F 0 0 K x}) ↔ _
  rw [compact_nonempty_setOf_isVariationalInequalitySolution_iff_recession hne hcl hK hF hP]
  have hmem (d : E) : d ∈ -(PointedCone.dual (innerₗ E) (F '' K) : Set E) ↔
      ∀ y ∈ K, inner ℝ (F y) d ≤ 0 := by
    rw [Set.mem_neg, SetLike.mem_coe, PointedCone.mem_dual]
    simp only [forall_mem_image, innerₗ_apply_apply, inner_neg_right, neg_nonneg]
  constructor
  · intro h
    refine subset_antisymm (fun d hd => mem_singleton_iff.mpr (h d hd.1 ((hmem d).mp hd.2))) ?_
    exact singleton_subset_iff.mpr ⟨ConvexAnalysis.zero_mem_recessionCone _, (hmem 0).mpr (by simp)⟩
  · intro h d hd hpair
    have hdm : d ∈ ConvexAnalysis.recessionCone K ∩
        -(PointedCone.dual (innerₗ E) (F '' K) : Set E) :=
      Set.mem_inter hd ((hmem d).mpr hpair)
    exact mem_singleton_iff.mp (h ▸ hdm)

end FacchineiPang.Chapter02
