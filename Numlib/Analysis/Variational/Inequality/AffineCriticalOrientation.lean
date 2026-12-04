/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Topology
import Numlib.Analysis.Calculus.PiecewiseAffine.Orientation
import Numlib.Analysis.Calculus.PiecewiseAffine.Selection
import Numlib.Analysis.InnerProductSpace.Projection.NormalCellGeometry
import Numlib.Analysis.Variational.Inequality.AffineUniqueSolvability

/-!
# Orientation of normal maps of homogeneous halfspaces
-/

open ConvexAnalysis Set
open scoped Pointwise RealInnerProductSpace

namespace AffineVI

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Finite ι]

omit [FiniteDimensional ℝ E] [Finite ι] in
private theorem mem_orthogonal_span_image (a : ι → E) (I : Set ι) (v : E) :
    v ∈ (Submodule.span ℝ (a '' I))ᗮ ↔ ∀ i ∈ I, ⟪v, a i⟫ = 0 := by
  rw [Submodule.mem_orthogonal']
  refine ⟨fun h i hi => h _ (Submodule.subset_span ⟨i, hi, rfl⟩), fun h z hz => ?_⟩
  have hle : Submodule.span ℝ (a '' I) ≤ LinearMap.ker (innerₗ E v) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi
  exact hle hz

/-- For a cone given by homogeneous halfspaces, each realized active set
determines an orthogonal projector piece on a full-dimensional normal
cell. The determinants of these pieces characterize coherent orientation
of the affine normal map. -/
theorem isCoherentlyOriented_normalMap_homogeneousHalfspaces_iff
    (a : ι → E) (L : E →ₗ[ℝ] E) :
    let K := {p : E | ∀ i, ⟪p, a i⟫ ≤ 0}
    let P (p : E) := ((Submodule.span ℝ (a '' {i | ⟪p, a i⟫ = 0}))ᗮ).starProjection
    IsCoherentlyOriented (variationalInequalityNormalMap K L) ↔
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ p ∈ K,
        0 < σ * (L.comp (P p).toLinearMap + 1 - (P p).toLinearMap).det := by
  classical
  dsimp only
  let K := {p : E | ∀ i, ⟪p, a i⟫ ≤ 0}
  let I (p : E) : Set ι := {i | ⟪p, a i⟫ = 0}
  let R (J : Set ι) := (Submodule.span ℝ (a '' J))ᗮ
  let Q (J : Set ι) : E →L[ℝ] E :=
    L.toContinuousLinearMap.comp (R J).starProjection +
      ContinuousLinearMap.id ℝ E - (R J).starProjection
  let N := variationalInequalityNormalMap K L
  have hpoly : Polyhedral K := by
    rw [show K = ⋂ i, {x | ((innerₗ E).flip (a i)) x ≤ 0} by
      ext x
      simp only [K, flip_eq_self, innerₗ_apply_apply, mem_iInter, mem_ofPred_eq]
      exact forall_congr' fun i => by rw [real_inner_comm x]]
    exact polyhedral_iInter fun i => polyhedral_halfSpace ((innerₗ E).flip (a i)) 0
  have hne : K.Nonempty := ⟨0, by simp [K]⟩
  have hCell (p : E) (hp : p ∈ K) :
      let F := halfspaceFace a (fun _ => 0) (I p)
      let V := normalCell K F p
      p ∈ intrinsicInterior ℝ F ∧ (interior V).Nonempty ∧ EqOn N (Q (I p)) V := by
    dsimp only
    let F := halfspaceFace a (fun _ => 0) (I p)
    let V := normalCell K F p
    have hpF : p ∈ F := ⟨hp, fun _ h => h⟩
    have hlt (i : ι) (hi : i ∉ I p) : ⟪p, a i⟫ < 0 := lt_of_le_of_ne (hp i) hi
    have hSpan : (affineSpan ℝ F : Set E) = (R (I p) : Set E) := by
      rw [affineSpan_halfspaceFace hpF hlt]
      ext v
      exact (mem_orthogonal_span_image a (I p) v).symm
    have hconv : Convex ℝ V := by
      rw [show V = F + normalCone (innerₗ E) K p by rfl,
        normalCone_halfspaceFace_eq_hull hpF hlt]
      exact (isFace_halfspaceFace a _ _).convex.add (PointedCone.hull ℝ _).convex
    have hEq := eqOn_bestApprox_normalCell_halfspaceFace hpF hlt
    change EqOn (bestApprox K) (bestApprox (affineSpan ℝ F : Set E)) V at hEq
    rw [hSpan] at hEq
    refine ⟨mem_intrinsicInterior_halfspaceFace_active hp,
      hconv.interior_nonempty_iff_affineSpan_eq_top.mpr
        (affineSpan_normalCell_halfspaceFace_eq_top hpF hlt), fun y hy => ?_⟩
    change L (bestApprox K y) + y - bestApprox K y = Q (I p) y
    rw [hEq hy, bestApprox_eq_starProjection]
    rfl
  constructor
  · rintro ⟨_, S, hs, hS⟩
    have hmem (p : E) (hp : p ∈ K) : (Q (I p)).toContinuousAffineMap ∈ S := by
      obtain ⟨_, hne', he⟩ := hCell p hp
      apply ((Q (I p)).toContinuousAffineMap).mem_finset_of_eqOn_open isOpen_interior hne'
      intro y hy
      obtain ⟨r, hr, hr'⟩ := hs y
      exact ⟨r, hr, (he (interior_subset hy)).symm.trans hr'⟩
    change ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ p ∈ K,
      0 < σ * (Q (I p)).toLinearMap.det
    rcases hS with hp | hn
    · refine ⟨1, Or.inl rfl, fun p hpK => ?_⟩
      have he := hp _ (hmem p hpK)
      change 0 < (Q (I p)).toLinearMap.det at he
      simpa only [one_mul] using he
    · refine ⟨-1, Or.inr rfl, fun p hpK => ?_⟩
      have he := hn _ (hmem p hpK)
      change (Q (I p)).toLinearMap.det < 0 at he
      simpa only [neg_one_mul, neg_pos] using he
  · rintro ⟨σ, hσ, hs⟩
    change ∀ p ∈ K, 0 < σ * (Q (I p)).toLinearMap.det at hs
    let T := {J : Set ι // ∃ p ∈ K, I p = J}
    let := Fintype.ofFinite T
    let S := Finset.univ.image (fun i : T => (Q i.1).toContinuousAffineMap)
    have hn : Continuous N := (isPiecewiseAffine_normalMap L hpoly hne).1
    refine ⟨hn, S, fun y => ?_, ?_⟩
    · let p := bestApprox K y
      have hp : p ∈ K := bestApprox_mem hne hpoly.isClosed hpoly.convex y
      let F := halfspaceFace a (fun _ => 0) (I p)
      obtain ⟨hRel, _, he⟩ := hCell p hp
      have hsub : F ⊆ K := fun _ h => h.1
      have hy : y ∈ normalCell K F p :=
        (mem_normalCell_iff hpoly.isClosed hpoly.convex hsub hRel).mpr
          ⟨intrinsicInterior_subset hRel, (bestApprox_eq_iff_sub_mem_normalCone hne
            hpoly.isClosed hpoly.convex hp).mp rfl⟩
      let i : T := ⟨I p, p, hp, rfl⟩
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), he hy⟩
    have hS (r : E →ᴬ[ℝ] E) (hr : r ∈ S) : 0 < σ * r.toAffineMap.linear.det := by
      obtain ⟨⟨J, p, hp, rfl⟩, _, rfl⟩ := Finset.mem_image.mp hr
      exact hs p hp
    rcases hσ with rfl | rfl
    · exact Or.inl fun r hr => by simpa only [one_mul] using hS r hr
    · exact Or.inr fun r hr => by simpa only [neg_one_mul, neg_pos] using hS r hr

end AffineVI
