/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.InnerProductSpace.Projection.NormalCellGeometry

/-!
# The geometry of a polyhedral face and its normal cell

Section 4.1.1 of [facchinei2003finite] describes the relative interior of a face by its
strict constraints, gives its tangent and normal cones, and identifies a corresponding
affine piece of the projector.
-/

open ConvexAnalysis Set
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter04

/-- **Proposition 4.1.5** of [facchinei2003finite]. An active-index face has the relative
interior determined by its strict constraints. These constraints determine its tangent
and normal cones and the direction of its affine hull. Its normal cell is full-dimensional,
and projection onto the polyhedron agrees with projection onto the affine hull throughout
the cell. At each point of the face, its relative-interior normal cone is a face of the
normal cone there, cut out by the affine hull of the relative-interior normal cone. -/
theorem proposition_4_1_5 {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (I : Set (Fin m)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfspaceFace a b I)
    (hlt : ∀ i ∉ I, inner ℝ x (a i) < b i) :
    let E := EuclideanSpace ℝ (Fin n)
    let K : Set E := {y | ∀ i, inner ℝ y (a i) ≤ b i}
    let F := halfspaceFace a b I
    let N := (PointedCone.hull ℝ (a '' I) : Set E)
    let C := normalCell K F x
    intrinsicInterior ℝ F = {y ∈ F | ∀ i ∉ I, inner ℝ y (a i) < b i} ∧
    (∀ p ∈ intrinsicInterior ℝ F,
      posTangentConeAt K p = {d | ∀ i ∈ I, inner ℝ d (a i) ≤ 0} ∧
      normalCone (innerₗ E) K p = N ∧
      (Submodule.span ℝ ((· - p) '' F) : Set E) = {d | ∀ i ∈ I, inner ℝ d (a i) = 0}) ∧
    affineSpan ℝ C = ⊤ ∧
    (affineSpan ℝ F : Set E) = {y | ∀ i ∈ I, inner ℝ y (a i) = b i} ∧
    EqOn (bestApprox K) (bestApprox (affineSpan ℝ F : Set E)) C ∧
    (∃ f : E →ᴬ[ℝ] E, EqOn (bestApprox K) f C) ∧
    (∀ z ∈ interior C, DifferentiableAt ℝ (bestApprox K) z) ∧
    (∀ p ∈ F, N = normalCone (innerₗ E) K p ∩ (affineSpan ℝ N : Set E) ∧
      IsFace (normalCone (innerₗ E) K p) N) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin n)
  let K : Set E := {y | ∀ i, inner ℝ y (a i) ≤ b i}
  let F := halfspaceFace a b I
  have hr := intrinsicInterior_halfspaceFace hx hlt
  obtain ⟨hf, hdiff⟩ := exists_affine_eq_bestApprox_normalCell_halfspaceFace hx hlt
  refine ⟨hr, ?_, affineSpan_normalCell_halfspaceFace_eq_top hx hlt,
    affineSpan_halfspaceFace hx hlt, eqOn_bestApprox_normalCell_halfspaceFace hx hlt,
    hf, hdiff, ?_⟩
  · intro p hp
    have hp' := hr ▸ hp
    have hpK : ∀ i, inner ℝ p (a i) ≤ b i := hp'.1.1
    refine ⟨?_, normalCone_halfspaceFace_eq_hull hp'.1 hp'.2, ?_⟩
    · rw [posTangentConeAt_halfspaces hpK]
      ext d
      simp only [SetLike.mem_coe, mem_activeHalfspaceCone, mem_ofPred_eq]
      have hI (i : Fin m) : inner ℝ p (a i) = b i ↔ i ∈ I :=
        ⟨fun he ↦ by_contra fun hi ↦ (hp'.2 i hi).ne he, hp'.1.2 i⟩
      simp only [hI]
    · have he : vectorSpan ℝ F = Submodule.span ℝ ((· - p) '' F) :=
        vectorSpan_eq_span_vsub_set_right ℝ hp'.1
      rw [← he, ← direction_affineSpan]
      ext d
      have hpA : p ∈ affineSpan ℝ F := subset_affineSpan ℝ _ hp'.1
      rw [SetLike.mem_coe, ← AffineSubspace.vadd_mem_iff_mem_direction d hpA]
      change d + p ∈ (affineSpan ℝ F : Set E) ↔ _
      rw [affineSpan_halfspaceFace hx hlt]
      refine forall₂_congr fun i hi ↦ ?_
      rw [inner_add_left, hp'.1.2 i hi, add_eq_right]
  · intro p hp
    have hxri : x ∈ intrinsicInterior ℝ F := hr.symm ▸ ⟨hx, hlt⟩
    rw [← normalCone_halfspaceFace_eq_hull hx hlt]
    exact ⟨normalCone_eq_inter_affineSpan_of_mem_relint (isFace_halfspaceFace a b I).subset hxri hp,
      isFace_normalCone_of_mem_relint (isFace_halfspaceFace a b I).subset hxri hp⟩

/-- The converse about affine hulls used in the proof of Proposition 4.1.5(e) of
[facchinei2003finite] fails. The midpoint of a polyhedral interval is its intersection
with the affine hull of that midpoint, and the midpoint is interior to the interval. -/
theorem proposition_4_1_5_affineSpan_face_counterexample :
    let P : Set ℝ := Icc (-1) 1
    let S : Set ℝ := {0}
    Polyhedral P ∧ S = P ∩ (affineSpan ℝ S : Set ℝ) ∧ ¬ IsFace P S := by
  dsimp only
  let P : Set ℝ := Icc (-1) 1
  let S : Set ℝ := {0}
  have hP : Polyhedral P := by
    convert (polyhedral_halfSpace (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ)) 1).inter
      (polyhedral_halfSpace (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1) using 1
    ext r
    change (-1 ≤ r ∧ r ≤ 1) ↔ (-r ≤ 1 ∧ r ≤ 1)
    exact and_congr_left fun _ ↦ ⟨fun hr ↦ by linarith, fun hr ↦ by linarith⟩
  have hS : S = P ∩ (affineSpan ℝ S : Set ℝ) := by
    ext r
    simp only [S, AffineSubspace.affineSpan_singleton, AffineSubspace.coe_singleton, mem_inter_iff,
      mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨by norm_num [P], rfl⟩
    · exact And.right
  refine ⟨hP, hS, fun h ↦ ?_⟩
  have hl : (-1 : ℝ) ∈ P := by norm_num [P]
  have hr : (1 : ℝ) ∈ P := by norm_num [P]
  have hz : (0 : ℝ) ∈ openSegment ℝ (-1 : ℝ) 1 := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    norm_num [smul_eq_mul]
  have he := h.left_mem_of_mem_openSegment hl hr (show (0 : ℝ) ∈ S from rfl) hz
  norm_num [S] at he

end FacchineiPang.Chapter04
