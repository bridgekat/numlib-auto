/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Semianalytic and subanalytic sets

A semianalytic set locally has a presentation by real analytic equations
and strict inequalities. A subanalytic set locally has a bounded
semianalytic set projecting to it.
-/

open Bornology Set

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A basic semianalytic piece in a neighborhood is defined by finitely many
real analytic equations and strict inequalities. -/
def IsBasicSemianalyticOn (U A : Set E) : Prop :=
  ∃ equations inequalities : Finset (E → ℝ),
    (∀ f ∈ equations, AnalyticOnNhd ℝ f U) ∧
    (∀ f ∈ inequalities, AnalyticOnNhd ℝ f U) ∧
    A = {x ∈ U | (∀ f ∈ equations, f x = 0) ∧ ∀ f ∈ inequalities, 0 < f x}

/-- A semianalytic set is locally a finite union of basic semianalytic
pieces at every point of the ambient space. -/
def IsSemianalytic (S : Set E) : Prop :=
  ∀ x, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
    ∃ pieces : Finset (Set E),
      (∀ A ∈ pieces, IsBasicSemianalyticOn U A) ∧ S ∩ U = ⋃ A ∈ pieces, A

/-- A set is subanalytic at a point if its restriction to some open
neighborhood of the point is the projection of a bounded semianalytic set. -/
def IsSubanalyticAt (S : Set E) (x : E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ m : ℕ, 0 < m ∧
    ∃ A : Set (E × EuclideanSpace ℝ (Fin m)),
      IsBounded A ∧ IsSemianalytic A ∧ S ∩ U = Prod.fst '' A

/-- A subanalytic set is subanalytic at every point of the ambient space. -/
def IsSubanalytic (S : Set E) : Prop := ∀ x, IsSubanalyticAt S x

/-- An empty set is semianalytic, using zero pieces in every neighborhood. -/
theorem isSemianalytic_empty : IsSemianalytic (∅ : Set E) := by
  intro x
  exact ⟨univ, isOpen_univ, mem_univ x, ∅, by simp, by simp⟩

/-- Outside its closure a set is subanalytic on a disjoint neighborhood. -/
theorem isSubanalyticAt_of_notMem_closure {S : Set E} {x : E} (hx : x ∉ closure S) :
    IsSubanalyticAt S x := by
  refine ⟨(closure S)ᶜ, isClosed_closure.isOpen_compl, hx, 1, Nat.one_pos,
    ∅, isBounded_empty, isSemianalytic_empty, ?_⟩
  rw [Set.image_empty]
  exact Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hy.2 (subset_closure hy.1)

/-- The ambient and point-of-set formulations agree on closed sets. -/
theorem _root_.IsClosed.isSubanalytic_iff {S : Set E} (hS : IsClosed S) :
    IsSubanalytic S ↔ ∀ x ∈ S, IsSubanalyticAt S x := by
  constructor
  · exact fun h x _ ↦ h x
  · intro h x
    by_cases hx : x ∈ S
    · exact h x hx
    · apply isSubanalyticAt_of_notMem_closure
      rwa [hS.closure_eq]

end RealAnalyticGeometry
