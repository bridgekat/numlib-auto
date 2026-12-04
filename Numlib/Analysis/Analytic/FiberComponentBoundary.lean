/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Numlib.Topology.Connected.LocalHomeomorphComponents

/-!
# Boundary points of positive-dimensional fiber components
-/

open Bornology Set

namespace RealAnalyticGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A component of a fiber of a linear map on a bounded set has a limit
point outside the set if the fiber admits a local homeomorphism to a
positive-dimensional Euclidean space. -/
theorem fiber_component_closureDiff_nonempty {B : Set E} (hb : IsBounded B)
    (L : E →L[ℝ] F) (y : F) {d : ℕ} (hd : 0 < d)
    (Q : E →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hQ : IsLocalHomeomorph ((B ∩ L ⁻¹' {y}).domRestrict Q))
    (x : ↥(B ∩ L ⁻¹' {y})) :
    (closure (connectedComponentIn (B ∩ L ⁻¹' {y}) x.val) \ B).Nonempty := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hH : ¬IsCompact (univ : Set (EuclideanSpace ℝ (Fin d))) :=
    fun h => NormedSpace.unbounded_univ ℝ _ h.isBounded
  exact closure_connectedComponentIn_sdiff_nonempty_of_isLocalHomeomorph
    hb.isCompact_closure (isClosed_singleton.preimage L.continuous) hQ hH x

/-- A continuous barrier positive on the base and zero on its boundary
takes a different value somewhere on the component through any point of a
fiber admitting a local homeomorphism to a positive-dimensional Euclidean
space. -/
theorem exists_ne_on_fiber_component_of_boundary_barrier {B : Set E} (hb : IsBounded B)
    (L : E →L[ℝ] F) (y : F) {d : ℕ} (hd : 0 < d)
    (Q : E →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hQ : IsLocalHomeomorph ((B ∩ L ⁻¹' {y}).domRestrict Q))
    {g : E → ℝ} (hg : ContinuousOn g (closure B))
    (hpos : ∀ z ∈ B, 0 < g z) (hzero : ∀ z ∈ closure B \ B, g z = 0)
    (x : ↥(B ∩ L ⁻¹' {y})) :
    ∃ z ∈ connectedComponentIn (B ∩ L ⁻¹' {y}) x.val, g z ≠ g x.val := by
  let C := connectedComponentIn (B ∩ L ⁻¹' {y}) x.val
  have hCB : C ⊆ B := (connectedComponentIn_subset _ _).trans inter_subset_left
  obtain ⟨z, hz, hzB⟩ := fiber_component_closureDiff_nonempty hb L y hd Q hQ x
  have hcl := closure_mono hCB
  have hz0 : g z = 0 := hzero z ⟨hcl hz, hzB⟩
  by_contra! h
  have he : EqOn g (fun _ => g x.val) C := h
  have hEq := he.of_subset_closure (hg.mono hcl) continuousOn_const subset_closure subset_rfl
  exact (hpos x.val x.property.1).ne' ((hEq hz).symm.trans hz0)

end RealAnalyticGeometry
