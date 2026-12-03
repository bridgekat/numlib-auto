/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.Calculus
import Numlib.Analysis.Variational.Inequality.Parameter

/-!
# Variational inequalities for strictly monotone composite operators

If $F(x)=A^*G(Ax)+b$ with $G$ strictly monotone on the range of $A$, then a solution
determines the values of $Ax$ and $F(x)$ at every solution. The solution set is an
intersection of a linear fiber with the feasible minimizers of a linear functional.
-/

open Set ConvexAnalysis

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {K : Set V} {F : V → V} {G : W → W} {A : V →L[ℝ] W} {b u x : V}

private theorem composite_pairing {x y : V} (hF : ∀ z ∈ K, F z = A.adjoint (G (A z)) + b)
    (hx : x ∈ K) (hy : y ∈ K) :
    inner ℝ (F x - F y) (x - y) = inner ℝ (G (A x) - G (A y)) (A x - A y) := by
  rw [hF x hx, hF y hy, add_sub_add_right_eq_sub, ← map_sub,
    A.adjoint_inner_left, map_sub]

/-- A strictly monotone composite field has a constant inner linear image on the solution
set. Given one solution, all solutions are the feasible minimizers of its field pairing
that belong to the same fiber of the inner linear map. -/
theorem isVariationalInequalitySolution_composite_iff
    (hF : ∀ z ∈ K, F z = A.adjoint (G (A z)) + b)
    (hm : IsStrictlyMonotoneOn G (range A)) (hu : IsVariationalInequalitySolution F 0 0 K u) :
    IsVariationalInequalitySolution F 0 0 K x ↔
      A x = A u ∧ x ∈ K ∧ IsMinOn (fun y => inner ℝ (F u) y) K x := by
  have huK := (isVariationalInequalitySolution_zero_zero_iff.mp hu).1
  have hop : IsMonotoneOperatorOn F K := by
    rw [isMonotoneOperatorOn_iff]
    intro x hx y hy
    rw [composite_pairing hF hx hy]
    exact isMonotoneOperatorOn_iff.mp hm.isMonotoneOperatorOn (mem_range_self _) (mem_range_self _)
  constructor
  · intro h
    have hx := (isVariationalInequalitySolution_zero_zero_iff.mp h).1
    have hconst : A x = A u := by
      by_contra hne
      have hpos := hm (mem_range_self x) (mem_range_self u) hne
      obtain ⟨hzx, hzu⟩ := inner_solution_sub_eq_zero_of_pseudoMonotoneOn
        hop.isPseudoMonotoneOn h hu
      have hz : inner ℝ (F x - F u) (x - u) = 0 := by
        rw [inner_sub_left, hzx, hzu, sub_zero]
      rw [composite_pairing hF hx huK] at hz
      exact hpos.ne' hz
    have hfx : F x = F u := by rw [hF x hx, hF u huK, hconst]
    have hm := isVariationalInequalitySolution_zero_zero_iff_isMinOn.mp h
    rw [hfx] at hm
    exact ⟨hconst, hm⟩
  · rintro ⟨he, hx, hmin⟩
    have hfx : F x = F u := by rw [hF x hx, hF u huK, he]
    apply isVariationalInequalitySolution_zero_zero_iff_isMinOn.mpr
    exact ⟨hx, hfx.symm ▸ hmin⟩

/-- A strictly monotone composite variational inequality with a nonempty solution set over
a polyhedral feasible set has a polyhedral solution set. -/
theorem polyhedral_setOf_isVariationalInequalitySolution_composite
    [FiniteDimensional ℝ W]
    (hF : ∀ z ∈ K, F z = A.adjoint (G (A z)) + b) (hm : IsStrictlyMonotoneOn G (range A))
    (hu : IsVariationalInequalitySolution F 0 0 K u) (hK : Polyhedral K) :
    Polyhedral {x | IsVariationalInequalitySolution F 0 0 K x} := by
  let L : V →ₗ[ℝ] ℝ := (innerSL ℝ (F u)).toLinearMap
  obtain ⟨huK, huMin⟩ := isVariationalInequalitySolution_zero_zero_iff_isMinOn.mp hu
  have heq :
      {x | IsVariationalInequalitySolution F 0 0 K x} =
        (A.toLinearMap ⁻¹' {A u}) ∩ (K ∩ L ⁻¹' {L u}) := by
    ext x
    rw [mem_ofPred_eq, isVariationalInequalitySolution_composite_iff hF hm hu]
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, ContinuousLinearMap.coe_coe]
    refine and_congr_right fun _ => and_congr_right fun hx => ?_
    rw [isMinOn_iff] at huMin ⊢
    change (∀ y ∈ K, L x ≤ L y) ↔ L x = L u
    exact ⟨fun h => le_antisymm (h u huK) (huMin x hx), fun h y hy => h.symm ▸ huMin y hy⟩
  rw [heq]
  exact ((polyhedral_singleton (A u)).comap A.toLinearMap).inter
    (hK.inter ((polyhedral_singleton (L u)).comap L))
