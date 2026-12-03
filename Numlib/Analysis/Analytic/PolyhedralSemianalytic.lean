/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SemianalyticClosure
import Numlib.Analysis.Calculus.PiecewiseAffine.InverseGraph

/-!
# Semianalytic graphs of piecewise affine maps
-/

open ConvexAnalysis RealAnalyticGeometry Set

section Polyhedra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite-dimensional polyhedron is semianalytic. -/
theorem ConvexAnalysis.Polyhedral.isSemianalytic {S : Set E} (hS : Polyhedral S) :
    IsSemianalytic S := by
  classical
  obtain ⟨P, rfl⟩ := hS
  induction P using Finset.induction_on with
  | empty =>
    simpa using isSemianalytic_setOf_eq
      (analyticOnNhd_const (v := (0 : ℝ)) (s := (univ : Set E)))
      (analyticOnNhd_const (v := (0 : ℝ)))
  | insert a P ha hP =>
    have he : {x : E | ∀ q ∈ insert a P, q.1 x ≤ q.2} =
        {x | a.1 x ≤ a.2} ∩ {x | ∀ q ∈ P, q.1 x ≤ q.2} := by
      ext x
      simp
    rw [he]
    exact (isSemianalytic_setOf_le (a.1.toContinuousLinearMap.analyticOnNhd univ)
      analyticOnNhd_const).inter hP

/-- A finite union of polyhedra is semianalytic. -/
theorem ConvexAnalysis.PiecewisePolyhedral.isSemianalytic {S : Set E}
    (hS : PiecewisePolyhedral S) : IsSemianalytic S := by
  classical
  obtain ⟨n, C, hC, rfl⟩ := hS
  have h (I : Finset (Fin n)) : IsSemianalytic (⋃ i ∈ I, C i) := by
    induction I using Finset.induction_on with
    | empty => simpa using isSemianalytic_empty (E := E)
    | insert i I hi hI =>
      rw [Finset.set_biUnion_insert]
      exact (hC i).isSemianalytic.union hI
  simpa using h Finset.univ

end Polyhedra

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The graph of a piecewise affine map with real finite-dimensional domain
and codomain is semianalytic. -/
theorem IsPiecewiseAffine.isSemianalytic_graph {f : E → F}
    (hf : IsPiecewiseAffine f) : IsSemianalytic (range (fun x ↦ (x, f x))) := by
  have h := hf.isPolyhedralMultifunction_preimage_singleton
  change PiecewisePolyhedral {p : F × E | f p.2 = p.1} at h
  have hs : AnalyticOnNhd ℝ (Prod.swap : E × F → F × E) univ :=
    analyticOnNhd_snd.prod analyticOnNhd_fst
  convert h.isSemianalytic.preimage hs using 1
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro hp
    exact ⟨p.1, Prod.ext rfl hp⟩
