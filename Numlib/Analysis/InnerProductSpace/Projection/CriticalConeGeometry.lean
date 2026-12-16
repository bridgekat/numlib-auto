/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Polyhedral

/-!
# Dimension reduction for projection critical cones
-/

open ConvexAnalysis Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A projection critical cone of a nonempty polyhedron is polyhedral. -/
theorem ConvexAnalysis.Polyhedral.polyhedral_projectionCriticalCone {K : Set E}
    (hK : Polyhedral K) (hne : K.Nonempty) (x : E) :
    Polyhedral (projectionCriticalCone K x) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let p := bestApprox K x
  let r := x - p
  have hp : p ∈ K := bestApprox_mem hne hK.isClosed hK.convex x
  obtain ⟨m, a, b, hrep⟩ := hK.exists_inner_halfspaces
  rw [hrep] at hp
  let I := {i : Fin m // inner ℝ p (a i) = b i}
  have hT : Polyhedral (posTangentConeAt K p) := by
    rw [hrep, posTangentConeAt_halfspaces hp,
      show (activeHalfspaceCone a b p : Set E) = ⋂ i : I, {d | inner ℝ d (a i) ≤ 0} by
        ext d
        simp only [SetLike.mem_coe, mem_activeHalfspaceCone, mem_iInter, mem_ofPred_eq]
        exact ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩]
    exact polyhedral_iInter fun i => polyhedral_halfSpace ((innerₗ E).flip (a i)) 0
  let L := (innerₗ E).flip r
  have hO : Polyhedral {d | inner ℝ d r = 0} := by
    rw [show {d | inner ℝ d r = 0} = {d | L d ≤ 0} ∩ {d | (-L) d ≤ 0} by
      ext d
      simp [L, le_antisymm_iff, real_inner_comm r d]]
    exact (polyhedral_halfSpace L 0).inter (polyhedral_halfSpace (-L) 0)
  exact hT.inter hO

/-- At a nonzero point, the critical cone of a closed cone either lies in a
proper subspace or has nonzero lineality. The projection residual gives the
orthogonal subspace when nonzero. Otherwise the input and its negative are
both tangent directions. -/
theorem span_projectionCriticalCone_ne_top_or_nontrivial_lineal
    (C D : PointedCone ℝ E) (hC : IsClosed (C : Set E)) {x : E} (hx : x ≠ 0)
    (hD : (D : Set E) = projectionCriticalCone (C : Set E) x) :
    Submodule.span ℝ (D : Set E) ≠ ⊤ ∨ D.lineal ≠ ⊥ := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let p := bestApprox (C : Set E) x
  let r := x - p
  have hp : p ∈ C := bestApprox_mem ⟨0, C.zero_mem⟩ hC C.convex x
  by_cases hr : r = 0
  · right
    have hpx : x = p := sub_eq_zero.mp hr
    have hxC : x ∈ C := hpx ▸ hp
    have hp2 : x + x ∈ C := C.add_mem hxC hxC
    have hpT : x ∈ posTangentConeAt (C : Set E) x :=
      mem_posTangentConeAt_of_segment_subset (C.convex.segment_subset hxC hp2)
    have hnT : -x ∈ posTangentConeAt (C : Set E) x := by
      simpa using sub_mem_posTangentConeAt_of_segment_subset
        (C.convex.segment_subset hxC C.zero_mem)
    have he : (D : Set E) = posTangentConeAt (C : Set E) x := by
      rw [hD, projectionCriticalCone]
      change criticalConeAt (C : Set E) p r = _
      rw [hr, ← hpx, criticalConeAt_zero]
    have hxD : x ∈ D.lineal := by
      rw [PointedCone.mem_lineal]
      change x ∈ (D : Set E) ∧ -x ∈ (D : Set E)
      rw [he]
      exact ⟨hpT, hnT⟩
    exact fun h => hx (by simpa [h] using hxD)
  · left
    intro h
    let L := (innerₗ E).flip r
    have hspan : Submodule.span ℝ (D : Set E) ≤ LinearMap.ker L :=
      Submodule.span_le.mpr fun y hy =>
        (mem_criticalConeAt.mp (hD ▸ hy)).2
    have hrr : L r = 0 := hspan (h.symm ▸ Submodule.mem_top)
    exact hr (inner_self_eq_zero.mp hrr)
