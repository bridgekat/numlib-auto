/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.Calculus

/-!
# Piecewise polyhedral sets

A piecewise polyhedral set is a finite union of polyhedra. It is closed and
the class is preserved by linear images and affine preimages.
-/

open Set

namespace ConvexAnalysis

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A set is piecewise polyhedral if it is a finite union of polyhedra. -/
def PiecewisePolyhedral (S : Set E) : Prop :=
  ∃ (n : ℕ) (C : Fin n → Set E), (∀ i, Polyhedral (C i)) ∧ S = ⋃ i, C i

/-- A finite family of polyhedra gives a piecewise polyhedral union. -/
theorem piecewisePolyhedral_iUnion {ι : Type*} [Finite ι] {C : ι → Set E}
    (h : ∀ i, Polyhedral (C i)) : PiecewisePolyhedral (⋃ i, C i) := by
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨_, fun i => C (e.symm i), fun i => h (e.symm i), ?_⟩
  exact (e.symm.surjective.iUnion_comp C).symm

/-- Taking the linear image of a piecewise polyhedral set preserves its finite decomposition. -/
theorem PiecewisePolyhedral.image {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {S : Set X} (hS : PiecewisePolyhedral S) (A : X →ₗ[ℝ] Y) :
    PiecewisePolyhedral (A '' S) := by
  obtain ⟨n, C, hC, rfl⟩ := hS
  rw [image_iUnion]
  exact piecewisePolyhedral_iUnion fun i => (hC i).image A

/-- Taking an affine preimage preserves the finite decomposition into polyhedra. -/
theorem PiecewisePolyhedral.comap_affine {S : Set F} (hS : PiecewisePolyhedral S)
    (A : E →ₗ[ℝ] F) (b : F) : PiecewisePolyhedral ((fun x => A x + b) ⁻¹' S) := by
  obtain ⟨n, C, hC, rfl⟩ := hS
  rw [preimage_iUnion]
  exact piecewisePolyhedral_iUnion fun i => (hC i).comap_affine A b

/-- A finite union of polyhedra in a finite-dimensional normed space is closed. -/
theorem PiecewisePolyhedral.isClosed {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S : Set V} (hS : PiecewisePolyhedral S) : IsClosed S := by
  obtain ⟨n, C, hC, rfl⟩ := hS
  exact isClosed_iUnion_of_finite fun i => (hC i).isClosed

/-- A convex finite union of polyhedra is a polyhedron. -/
theorem PiecewisePolyhedral.polyhedral_of_convex {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S : Set V} (hS : PiecewisePolyhedral S) (hc : Convex ℝ S) : Polyhedral S := by
  classical
  have hcl := hS.isClosed
  obtain ⟨n, C, hC, rfl⟩ := hS
  let I := Finset.univ.filter fun i => (C i).Nonempty
  have hne : ∀ i ∈ I, (C i).Nonempty := fun i hi => (Finset.mem_filter.mp hi).2
  have heq : (⋃ i ∈ I, C i) = ⋃ i, C i := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨i, _, hx⟩ => ⟨i, hx⟩, fun ⟨i, hx⟩ =>
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, hx⟩⟩, hx⟩⟩
  have hp := polyhedral_closure_convexHull_biUnion (fun i _ => hC i) hne
  rwa [heq, hc.convexHull_eq, hcl.closure_eq] at hp

end ConvexAnalysis
