/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.PiecewiseAffine.Selection
import Numlib.Analysis.InnerProductSpace.Projection.NormalCellGeometry

/-!
# Necessary affine pieces of polyhedral projection

Section 4.1.1 of [facchinei2003finite] shows that every representation of the projector
by a finite family of affine pieces contains all the pieces coming from faces.
-/

open ConvexAnalysis Set
open scoped Pointwise

namespace FacchineiPang.Chapter04

/-- **Proposition 4.1.9** of [facchinei2003finite]. Every finite family of affine pieces
of the projector onto a polyhedron contains the projector onto the affine hull of each
nonempty face. A strict feasible witness determines the active indices of the face. -/
theorem proposition_4_1_9 {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (I : Set (Fin m)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfspaceFace a b I)
    (hlt : ∀ i ∉ I, inner ℝ x (a i) < b i)
    (T : Finset (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hT : ∀ z, ∃ f ∈ T, bestApprox {y | ∀ i, inner ℝ y (a i) ≤ b i} z = f z) :
    ∃ f ∈ T, bestApprox (affineSpan ℝ (halfspaceFace a b I) : Set (EuclideanSpace ℝ (Fin n))) =
      (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let K : Set E := {y | ∀ i, inner ℝ y (a i) ≤ b i}
  let F := halfspaceFace a b I
  let C := normalCell K F x
  have hC : Convex ℝ C := by
    change Convex ℝ (F + normalCone (innerₗ E) K x)
    rw [normalCone_halfspaceFace_eq_hull hx hlt]
    exact (isFace_halfspaceFace a b I).convex.add (PointedCone.hull ℝ (a '' I)).convex
  have hf := (hC.interior_nonempty_iff_affineSpan_eq_top).2
    (affineSpan_normalCell_halfspaceFace_eq_top hx hlt)
  have hxA : x ∈ affineSpan ℝ F := subset_affineSpan ℝ _ hx
  obtain ⟨g, hg⟩ := exists_continuousAffine_bestApprox_affineSubspace hxA
  refine ⟨g, g.mem_finset_of_eqOn_open isOpen_interior hf ?_, hg⟩
  intro z hz
  have he := eqOn_bestApprox_normalCell_halfspaceFace hx hlt (interior_subset hz)
  obtain ⟨f, hfT, hfz⟩ := hT z
  refine ⟨f, hfT, ?_⟩
  rw [hg] at he
  exact he.symm.trans hfz

end FacchineiPang.Chapter04
