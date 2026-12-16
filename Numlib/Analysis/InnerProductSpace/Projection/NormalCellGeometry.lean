/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Numlib.Analysis.Convex.Polyhedral.ActiveFace
import Numlib.Analysis.Convex.Polyhedral.Calculus
import Numlib.Analysis.InnerProductSpace.Projection.NormalManifold

/-!
# Geometry of polyhedral normal cells

Each normal cell spans the ambient space. Projection is affine on the cell and agrees
there with projection onto the affine hull of the corresponding face.
-/

open Set Filter
open scoped Pointwise Topology RealInnerProductSpace

namespace ConvexAnalysis

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a : ι → E} {b : ι → ℝ} {I : Set ι} {x : E} {K F : Set E}

/-- The normals at a relative interior point $x$ of a subset form the intersection of
its affine span with the normal cone at any point of that subset. -/
theorem normalCone_eq_inter_affineSpan_of_mem_relint (hsub : F ⊆ K)
    (hx : x ∈ intrinsicInterior ℝ F) {p : E} (hp : p ∈ F) :
    normalCone (innerₗ E) K x = normalCone (innerₗ E) K p ∩
      (affineSpan ℝ (normalCone (innerₗ E) K x) : Set E) := by
  have he := normalCone_eq_inter_orthogonal_of_mem_relint hsub hx hp
  refine Subset.antisymm (fun n hn ↦ ⟨(he ▸ hn).1, subset_affineSpan ℝ _ hn⟩) ?_
  rintro n ⟨hn, hspan⟩
  rw [he]
  refine ⟨hn, ?_⟩
  change inner ℝ (x - p) n = 0
  refine affineSpan_induction (p := fun w ↦ inner ℝ (x - p) w = 0) hspan
    (fun w hw ↦ (he ▸ hw).2) ?_
  intro t u v w hu hv hw
  change inner ℝ (x - p) (t • (u - v) + w) = 0
  rw [inner_add_right, real_inner_smul_right, inner_sub_right, hu, hv, hw]
  ring

variable [FiniteDimensional ℝ E]

private theorem affineSubspace_isClosed_of_mem {S : AffineSubspace ℝ E} (hx : x ∈ S) :
    IsClosed (S : Set E) := by
  have he : (S : Set E) = (fun y : E ↦ y - x) ⁻¹' (S.direction : Set E) := by
    ext y
    exact ⟨fun hy ↦ AffineSubspace.vsub_mem_direction hy hx,
      fun hy ↦ by simpa using AffineSubspace.vadd_mem_of_mem_direction (s := S) hy hx⟩
  rw [he]
  exact S.direction.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)

private theorem bestApprox_affineSubspace_eq {S : AffineSubspace ℝ E} (hx : x ∈ S) (z : E)
    [CompleteSpace E] :
    bestApprox (S : Set E) z = x + S.direction.starProjection (z - x) := by
  let d := S.direction.starProjection (z - x)
  have hd : d ∈ S.direction := S.direction.starProjection_apply_mem _
  have hxd : x + d ∈ S := by
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction hd hx
  refine (bestApprox_eq_iff ⟨x, hx⟩ (affineSubspace_isClosed_of_mem hx) S.convex).2
    ⟨hxd, fun q hq ↦ ?_⟩
  have hqD : q - (x + d) ∈ S.direction := AffineSubspace.vsub_mem_direction hq hxd
  have hr : z - (x + d) ∈ S.directionᗮ := by
    rw [← sub_sub]
    exact S.direction.sub_starProjection_mem_orthogonal _
  exact (Submodule.inner_left_of_mem_orthogonal hqD hr).le

/-- The metric projection onto a nonempty affine subspace is continuous affine. -/
theorem exists_continuousAffine_bestApprox_affineSubspace {S : AffineSubspace ℝ E}
    (hx : x ∈ S) : ∃ f : E →ᴬ[ℝ] E, bestApprox (S : Set E) = f := by
  let := FiniteDimensional.completeSpace ℝ E
  let L := S.direction.starProjection
  let f : E →ᴬ[ℝ] E := L.toContinuousAffineMap + ContinuousAffineMap.const ℝ E (x - L x)
  refine ⟨f, funext fun z ↦ ?_⟩
  rw [bestApprox_affineSubspace_eq hx]
  change x + L (z - x) = L z + (x - L x)
  rw [map_sub]
  abel

variable [Finite ι]

/-- The normal cell over a halfspace face with a strict witness has full affine span. -/
theorem affineSpan_normalCell_halfspaceFace_eq_top (hx : x ∈ halfspaceFace a b I)
    (hlt : ∀ i ∉ I, inner ℝ x (a i) < b i) :
    affineSpan ℝ (normalCell {y | ∀ i, inner ℝ y (a i) ≤ b i} (halfspaceFace a b I) x) = ⊤ := by
  let := FiniteDimensional.completeSpace ℝ E
  let K : Set E := {y | ∀ i, inner ℝ y (a i) ≤ b i}
  let F := halfspaceFace a b I
  let C := normalCell K F x
  let N := Submodule.span ℝ (a '' I)
  have heN := normalCone_halfspaceFace_eq_hull hx hlt
  have h0 : (0 : E) ∈ normalCone (innerₗ E) K x := heN.symm ▸ (PointedCone.hull ℝ (a '' I)).zero_mem
  have hFC : F ⊆ C := fun p hp ↦ ⟨p, hp, 0, h0, add_zero _⟩
  let A := affineSpan ℝ C
  have hxA : x ∈ A := subset_affineSpan ℝ _ (hFC hx)
  have hD : Nᗮ ≤ A.direction :=
    direction_affineSpan_halfspaceFace hx hlt ▸ AffineSubspace.direction_le (affineSpan_mono ℝ hFC)
  have hN : N ≤ A.direction := Submodule.span_le.2 (by
    rintro _ ⟨i, hi, rfl⟩
    have hai : a i ∈ normalCone (innerₗ E) K x := heN.symm ▸ PointedCone.subset_hull ⟨i, hi, rfl⟩
    have hpC : x + a i ∈ C := ⟨x, hx, a i, hai, rfl⟩
    have hd := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hpC) hxA
    change x + a i - x ∈ A.direction at hd
    rwa [add_sub_cancel_left] at hd)
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x, hxA⟩).1
  exact eq_top_iff.2 (N.sup_orthogonal_of_hasOrthogonalProjection ▸ sup_le hN hD)

/-- On a normal cell the projector onto a halfspace intersection agrees with the projector
onto the affine hull of the corresponding face. -/
theorem eqOn_bestApprox_normalCell_halfspaceFace
    (hx : x ∈ halfspaceFace a b I) (hlt : ∀ i ∉ I, inner ℝ x (a i) < b i) :
    EqOn (bestApprox {y | ∀ i, inner ℝ y (a i) ≤ b i})
      (bestApprox (affineSpan ℝ (halfspaceFace a b I) : Set E))
      (normalCell {y | ∀ i, inner ℝ y (a i) ≤ b i} (halfspaceFace a b I) x) := by
  let K : Set E := {y | ∀ i, inner ℝ y (a i) ≤ b i}
  let F := halfspaceFace a b I
  let A := affineSpan ℝ F
  have hK : Polyhedral K := by
    rw [show K = ⋂ i, {y | inner ℝ y (a i) ≤ b i} by ext q; simp [K]]
    exact polyhedral_iInter fun i ↦ polyhedral_halfSpace ((innerₗ E).flip (a i)) _
  have hf := isFace_halfspaceFace a b I
  have hxri : x ∈ intrinsicInterior ℝ F := by
    rw [intrinsicInterior_halfspaceFace hx hlt]
    exact ⟨hx, hlt⟩
  intro z hz
  obtain ⟨hp, hn⟩ := (mem_normalCell_iff hK.isClosed hK.convex hf.subset hxri).1 hz
  let p := bestApprox K z
  have hpA : p ∈ A := subset_affineSpan ℝ _ hp
  change p = bestApprox (A : Set E) z
  symm
  refine (bestApprox_eq_iff ⟨p, hpA⟩ (affineSubspace_isClosed_of_mem hpA) A.convex).2
    ⟨hpA, fun q hq ↦ ?_⟩
  have hD := AffineSubspace.vsub_mem_direction hq hpA
  rw [direction_affineSpan_halfspaceFace hx hlt] at hD
  rw [normalCone_halfspaceFace_eq_hull hx hlt] at hn
  have hN := PointedCone.hull_le_span ℝ (a '' I) hn
  exact (Submodule.inner_right_of_mem_orthogonal hN hD).le

/-- On a normal cell the projector is an affine map, and it is Fréchet differentiable
at each point in the interior of the cell. -/
theorem exists_affine_eq_bestApprox_normalCell_halfspaceFace
    (hx : x ∈ halfspaceFace a b I) (hlt : ∀ i ∉ I, inner ℝ x (a i) < b i) :
    let K : Set E := {y | ∀ i, inner ℝ y (a i) ≤ b i}
    let C := normalCell K (halfspaceFace a b I) x
    (∃ f : E →ᴬ[ℝ] E, EqOn (bestApprox K) f C) ∧
      ∀ z ∈ interior C, DifferentiableAt ℝ (bestApprox K) z := by
  dsimp only
  have hA : x ∈ affineSpan ℝ (halfspaceFace a b I) := subset_affineSpan ℝ _ hx
  obtain ⟨f, he⟩ := exists_continuousAffine_bestApprox_affineSubspace hA
  have hf : EqOn (bestApprox {y | ∀ i, inner ℝ y (a i) ≤ b i}) f
      (normalCell {y | ∀ i, inner ℝ y (a i) ≤ b i} (halfspaceFace a b I) x) :=
    he ▸ eqOn_bestApprox_normalCell_halfspaceFace hx hlt
  refine ⟨⟨f, hf⟩, fun z hz ↦ f.differentiableAt.congr_of_eventuallyEq ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 hz] with w hw
  exact hf hw

end ConvexAnalysis
