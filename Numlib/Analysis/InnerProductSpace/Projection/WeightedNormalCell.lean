/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Topology
import Numlib.Analysis.InnerProductSpace.Projection.NormalCellGeometry
import Numlib.Analysis.InnerProductSpace.Projection.SchurModel
import Numlib.Analysis.Variational.Inequality.CoerciveProjection

/-!
# Weighted projection on full-dimensional normal cells
-/

open ConvexAnalysis InnerProductSpace Set
open scoped Pointwise RealInnerProductSpace

namespace Constrained

variable {E U ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]

/-- The Schur projection operator gives the unique primal saddle solution,
even when the residual multiplier is specified only through its range. -/
theorem schurProjectionOperator_eq_of_saddle (G : E →ₗ[ℝ] E) (hG : G.IsCoercive)
    (T : U →ₗ[ℝ] E) (hT : Function.Injective T) {z p : E}
    (hp : p ∈ T.rangeᗮ) (hz : z - G p ∈ T.range) :
    schurProjectionOperator G hG T hT z = p := by
  let R := schurProjectionOperator G hG T hT
  obtain ⟨l, hl, he⟩ := schurProjectionOperator_exists_multiplier G hG T hT z
  have hr : R z ∈ T.rangeᗮ := by
    rw [T.orthogonal_range]
    exact he
  have hperp : R z - p ∈ T.rangeᗮ := (T.rangeᗮ).sub_mem hr hp
  have hGrange : G (R z - p) ∈ T.range := by
    have hTmem : T l ∈ T.range := LinearMap.mem_range_self T l
    have hGe : G (R z - p) = (z - G p) - T l := by
      have hl' : G (R z) = z - T l := eq_sub_of_add_eq hl
      rw [map_sub, hl']
      abel
    rw [hGe]
    exact T.range.sub_mem hz hTmem
  have hinner := Submodule.inner_right_of_mem_orthogonal hGrange hperp
  by_contra hne
  exact (hG.inner_self_pos (sub_ne_zero.mpr hne)).ne' hinner

variable [Finite ι]

/-- Let a direction realize a face of a cone given by homogeneous
halfspaces. On a nonempty open set of loads, its coercive weighted
projector is the Schur operator for any independent block spanning the
tight normals. -/
theorem exists_isOpen_eqOn_schurProjectionOperator_of_homogeneousHalfspaces
    (a : ι → E) {p : E} (hp : ∀ i, ⟪p, a i⟫ ≤ 0)
    (G : E →ₗ[ℝ] E) (hG : G.IsCoercive) (T : U →ₗ[ℝ] E) (hT : Function.Injective T)
    (hspan : T.range = Submodule.span ℝ (a '' {i | ⟪p, a i⟫ = 0}))
    (D : E → E)
    (hD : ∀ d, IsVariationalInequalitySolution G 0 d {y | ∀ i, ⟪y, a i⟫ ≤ 0} (D d)) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧ EqOn D (schurProjectionOperator G hG T hT) W := by
  classical
  let _ := FiniteDimensional.completeSpace ℝ E
  let C : Set E := {q | ∀ i, ⟪q, a i⟫ ≤ 0}
  let I : Set ι := {i | ⟪p, a i⟫ = 0}
  let F := halfspaceFace a (fun _ => 0) I
  let V := normalCell C F p
  have hpF : p ∈ F := ⟨hp, fun _ h => h⟩
  have hstrict (i : ι) (hi : i ∉ I) : ⟪p, a i⟫ < 0 := lt_of_le_of_ne (hp i) hi
  have hVcv : Convex ℝ V := by
    change Convex ℝ (F + normalCone (innerₗ E) C p)
    rw [normalCone_halfspaceFace_eq_hull hpF hstrict]
    exact (isFace_halfspaceFace a _ _).convex.add (PointedCone.hull ℝ _).convex
  have hVne : (interior V).Nonempty := hVcv.interior_nonempty_iff_affineSpan_eq_top.mpr
    (affineSpan_normalCell_halfspaceFace_eq_top hpF hstrict)
  have hC : Polyhedral C := by
    rw [show C = ⋂ i, {q | ((innerₗ E).flip (a i)) q ≤ 0} by
      ext q
      simp only [C, flip_eq_self, innerₗ_apply_apply, mem_iInter, mem_ofPred_eq]
      exact forall_congr' fun i => by rw [real_inner_comm q]]
    exact polyhedral_iInter fun i => polyhedral_halfSpace ((innerₗ E).flip (a i)) 0
  have hne : C.Nonempty := ⟨p, hp⟩
  let S := T.range
  have hSpan : (affineSpan ℝ F : Set E) = (Sᗮ : Set E) := by
    rw [affineSpan_halfspaceFace hpF hstrict]
    ext v
    change (∀ i ∈ I, ⟪v, a i⟫ = 0) ↔ v ∈ Sᗮ
    rw [Submodule.mem_orthogonal']
    refine ⟨fun hv => ?_, fun hv i hi => hv _ ?_⟩
    · have hs : S ≤ LinearMap.ker (innerₗ E v) := by
        change T.range ≤ _
        rw [hspan]
        apply Submodule.span_le.mpr
        rintro _ ⟨i, hi, rfl⟩
        exact hv i hi
      exact fun _ hz => hs hz
    · change a i ∈ T.range
      rw [hspan]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hProj : EqOn (bestApprox C) Sᗮ.starProjection V := by
    have hEq := eqOn_bestApprox_normalCell_halfspaceFace hpF hstrict
    change EqOn (bestApprox C) (bestApprox (affineSpan ℝ F : Set E)) V at hEq
    rw [hSpan] at hEq
    intro y hy
    exact (hEq hy).trans (bestApprox_eq_starProjection Sᗮ y)
  let P := AffineVI.coerciveProjection hne hC.isClosed hC.convex hG
  let N := variationalInequalityNormalMap C (G : E → E)
  obtain ⟨e, he, _, _, hPN, _, _, _, _⟩ :=
    AffineVI.normalMap_coercive_homeomorph hne hC.isClosed hC.convex hG
  have hPD (d : E) : P d = D d := by
    obtain ⟨c, hc, hcG⟩ := hG
    exact IsVariationalInequalitySolution.unique hc hcG.isStronglyMonotoneWith
      (AffineVI.coerciveProjection_spec hne hC.isClosed hC.convex ⟨c, hc, hcG⟩ d) (hD d)
  refine ⟨e '' interior V, e.isOpenMap _ isOpen_interior, hVne.image e, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  let q := bestApprox C y
  have hq : q = Sᗮ.starProjection y := hProj (interior_subset hy)
  have hqS : q ∈ Sᗮ := hq.symm ▸ Sᗮ.starProjection_apply_mem y
  have hres : y - q ∈ S := by
    rw [hq]
    exact S.orthogonal_orthogonal.le (Sᗮ.sub_starProjection_mem_orthogonal y)
  have hN : e y = G q + y - q := congrArg (fun f : E → E => f y) he
  have hGq : e y - G q = y - q := by rw [hN]; abel
  calc
    D (e y) = P (e y) := (hPD _).symm
    _ = q := by rw [he]; exact congrArg (fun f : E → E => f y) hPN
    _ = schurProjectionOperator G hG T hT (e y) :=
      (schurProjectionOperator_eq_of_saddle G hG T hT hqS (hGq.symm ▸ hres)).symm

end Constrained
