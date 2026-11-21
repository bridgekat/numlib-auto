/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralNodalSpaces

/-! # Homogeneous interpolation in the tetrahedral nodal spaces -/

namespace ElmanSilvesterWathen.Chapter01.PoissonTetrahedralMesh

open Approximation MeasureTheory MvPolynomial Set TopologicalSpace SobolevMultiIndex
open scoped ENNReal

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)

private theorem interpolate_glue_eq_of_zero_trace {J : Type*} [Fintype J]
    (node : J → Fin 3 → ℝ) (shape : J → MvPolynomial (Fin 3) ℝ)
    (u : V → ℝ) (hu : EqOn u 0 (frontier (Ω : Set V))) :
    let a : M.freeNodes node → ℝ := fun x => u x
    M.partition.glue (fun i => poissonTetrahedronNodalInterpolate node shape (M.linear i)
      (M.origin i) (tetraNodalDataL (M.freeNodes node) a)) =
        M.partition.glue (fun i =>
          poissonTetrahedronNodalInterpolate node shape (M.linear i) (M.origin i) u) := by
  intro a
  have ha : EqOn (tetraNodalDataL (M.freeNodes node) a) u (M.nodes node) := by
    intro x hx
    by_cases hn : x ∈ M.freeNodes node
    · exact tetraNodalDataL_at _ a ⟨x, hn⟩
    · have hb : x ∈ frontier (Ω : Set V) := by
        by_contra he
        exact hn ⟨hx, he⟩
      exact (tetraNodalDataL_eqOn_zero disjoint_compl_right a hn).trans (hu hb).symm
  have he : (fun i => poissonTetrahedronNodalInterpolate node shape (M.linear i)
      (M.origin i) (tetraNodalDataL (M.freeNodes node) a)) =
        fun i => poissonTetrahedronNodalInterpolate node shape (M.linear i) (M.origin i) u := by
    funext i x
    simp only [poissonTetrahedronNodalInterpolate, nodalInterp_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [ha ⟨(i, j), rfl⟩]
  exact congrArg M.partition.glue he

/-- The homogeneous linear tetrahedral interpolant belongs to the conforming space. -/
theorem p1Interpolate_exists_mem_space [Finite I] (u : V → ℝ)
    (hu : EqOn u 0 (frontier (Ω : Set V))) :
    ∃ w : M.p1NodalSpace, fn w.val.val =ᵐ[volume.restrict (Ω : Set V)] M.p1Interpolate u := by
  let a : M.freeNodes SimplexLagrange.p1Node → ℝ := fun x => u x
  let w := M.p1FreeExpansion a
  refine ⟨⟨w, ⟨a, rfl⟩⟩, ?_⟩
  change fn w.val =ᵐ[volume.restrict (Ω : Set V)] M.p1Interpolate u
  have he : M.p1Interpolate (tetraNodalDataL (M.freeNodes SimplexLagrange.p1Node) a) =
      M.p1Interpolate u :=
    M.interpolate_glue_eq_of_zero_trace SimplexLagrange.p1Node SimplexLagrange.bary u hu
  rw [← he]
  exact M.p1FreeExpansion_ae_eq a

/-- The homogeneous quadratic tetrahedral interpolant belongs to the conforming space. -/
theorem p2Interpolate_exists_mem_space [Finite I] (u : V → ℝ)
    (hu : EqOn u 0 (frontier (Ω : Set V))) :
    ∃ w : M.p2NodalSpace, fn w.val.val =ᵐ[volume.restrict (Ω : Set V)] M.p2Interpolate u := by
  let a : M.freeNodes SimplexLagrange.p2Node → ℝ := fun x => u x
  let w := M.p2FreeExpansion a
  refine ⟨⟨w, ⟨a, rfl⟩⟩, ?_⟩
  change fn w.val =ᵐ[volume.restrict (Ω : Set V)] M.p2Interpolate u
  have he : M.p2Interpolate (tetraNodalDataL (M.freeNodes SimplexLagrange.p2Node) a) =
      M.p2Interpolate u :=
    M.interpolate_glue_eq_of_zero_trace SimplexLagrange.p2Node SimplexLagrange.p2Shape u hu
  rw [← he]
  exact M.p2FreeExpansion_ae_eq a

end
end ElmanSilvesterWathen.Chapter01.PoissonTetrahedralMesh
