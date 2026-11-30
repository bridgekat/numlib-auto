/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.FiniteElement.Assembly.AffineNodalAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BrickLocalNodal

/-!
# Elman, Silvester and Wathen, Chapter 1: Conforming trilinear and triquadratic spaces on affine brick meshes

This module accompanies Chapter 1 of [elman2014finite]. Each physical tensor basis function is
continuously differentiable.
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace MeasureTheory Set TopologicalSpace SobolevMultiIndex
open scoped ContDiff ENNReal

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

namespace PoissonBrickNodalFamily

variable {k : ℕ} (F : PoissonBrickNodalFamily k)

/-- Each physical tensor basis function is continuously differentiable. -/
theorem shape_contDiff (T : V ≃L[ℝ] V) (c : V) (a : Fin 3 → Fin (k + 1)) :
    ContDiff ℝ 1 (F.shape T c a) := by
  have ht : ContDiff ℝ 1 (fun x : V => T.symm (x - c)) :=
    T.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  unfold shape TensorLagrange.shape
  exact contDiff_prod fun j _ =>
    (Polynomial.contDiff_eval _ _).comp
      (((EuclideanSpace.proj j : V →L[ℝ] ℝ).contDiff).comp ht)

end PoissonBrickNodalFamily

namespace PoissonBrickMesh

variable {Ω : Opens V} {I : Type*} (M : PoissonBrickMesh Ω I) {k : ℕ}
  (F : PoissonBrickNodalFamily k)

private theorem compatible (u : V → ℝ) :
    M.partition.Compatible
      (fun i => poissonBrickTensorInterpolate (M.linear i) (M.origin i) F.axis u) := by
  intro i j x hx
  rcases M.shared_faces i j with hd | ⟨side, σ, rev, he, hr⟩
  · exact False.elim (Set.disjoint_left.1 hd hx.1 hx.2)
  · exact F.interpolate_eqOn_face (M.linear i) (M.linear j) (M.origin i) (M.origin j)
      side σ rev hr u (he ▸ hx)

private theorem zero_trace (u : V → ℝ) (hu : EqOn u 0 (frontier (Ω : Set V))) :
    EqOn (M.partition.glue
      (fun i => poissonBrickTensorInterpolate (M.linear i) (M.origin i) F.axis u))
      0 (frontier (Ω : Set V)) := by
  intro x hx
  obtain ⟨i, side, hface, hsub⟩ := M.boundary_faces x hx
  exact (M.partition.glue_eqOn (M.compatible F u) i hface.1).trans
    (F.interpolate_zero_on_face (M.linear i) (M.origin i) side (hu.mono hsub) hface)

/-- The shared brick grid gives a conforming physical nodal assembly. -/
def nodalAssembly : AffineNodalAssembly M.partition (Fin 3 → Fin (k + 1)) where
  node i := F.node (M.linear i) (M.origin i)
  shape i := F.shape (M.linear i) (M.origin i)
  node_mem i := F.node_mem_closure (M.linear i) (M.origin i)
  nodal i := F.isNodal (M.linear i) (M.origin i)
  smooth i := F.shape_contDiff (M.linear i) (M.origin i)
  compatible := M.compatible F
  zero_trace := M.zero_trace F

end PoissonBrickMesh

variable {Ω : Opens V} {I : Type*} (M : PoissonBrickMesh Ω I)

/-- The conforming trilinear and triquadratic spaces on the same brick mesh. -/
def globalBrickNodalSpaces [Finite I] :
    Submodule ℝ (SobolevEuclideanZero 3 1 2 Ω) ×
      Submodule ℝ (SobolevEuclideanZero 3 1 2 Ω) :=
  ((M.nodalAssembly poissonQ1BrickFamily).space (by decide),
    (M.nodalAssembly poissonQ2BrickFamily).space (by decide))

set_option maxHeartbeats 800000 in
-- Elaborate the two dependent nodal bases and their Sobolev representatives together.
/-- The conforming trilinear and triquadratic spaces have their respective
physical free nodal bases. -/
theorem globalBrickNodalSpaces_properties [Finite I] :
    (∃ basis : Module.Basis (M.nodalAssembly poissonQ1BrickFamily).freeNodes ℝ
      (globalBrickNodalSpaces M).1, ∀ a,
        fn (basis a).val.val =ᵐ[volume.restrict (Ω : Set V)]
          (M.nodalAssembly poissonQ1BrickFamily).nodalHat a ∧
        Function.support ((M.nodalAssembly poissonQ1BrickFamily).nodalHat a) ⊆
          (M.nodalAssembly poissonQ1BrickFamily).nodalPatch a) ∧
    (∃ basis : Module.Basis (M.nodalAssembly poissonQ2BrickFamily).freeNodes ℝ
      (globalBrickNodalSpaces M).2, ∀ a,
        fn (basis a).val.val =ᵐ[volume.restrict (Ω : Set V)]
          (M.nodalAssembly poissonQ2BrickFamily).nodalHat a ∧
        Function.support ((M.nodalAssembly poissonQ2BrickFamily).nodalHat a) ⊆
          (M.nodalAssembly poissonQ2BrickFamily).nodalPatch a) :=
  ⟨⟨(M.nodalAssembly poissonQ1BrickFamily).basis (by decide),
    fun a => ⟨(M.nodalAssembly poissonQ1BrickFamily).basis_ae_eq (by decide) a,
      (M.nodalAssembly poissonQ1BrickFamily).nodalHat_support a⟩⟩,
    ⟨(M.nodalAssembly poissonQ2BrickFamily).basis (by decide),
    fun a => ⟨(M.nodalAssembly poissonQ2BrickFamily).basis_ae_eq (by decide) a,
      (M.nodalAssembly poissonQ2BrickFamily).nodalHat_support a⟩⟩⟩

end
end ElmanSilvesterWathen.Chapter01
