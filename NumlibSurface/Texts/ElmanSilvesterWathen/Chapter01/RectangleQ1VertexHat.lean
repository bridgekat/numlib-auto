/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleQ1SideTrace

/-!
# Elman, Silvester and Wathen, Chapter 1: Support and side integrals of rectangular nodal hats

A fitted nodal hat is zero on a cell that misses its vertex. The arclength integral on a side is
determined by its endpoint values. This material accompanies Chapter 1 of [elman2014finite].
-/

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)

/-- The conforming scalar nodal hat at a physical $Q_1$ vertex. -/
def poissonRectangleQ1VertexHat (a : M.Vertex) : M.q1Space := by
  classical
  exact ⟨M.q1Interp (fun x => if x = a.val then 1 else 0), M.q1Interp_mem _⟩

/-- The nodal hat vanishes on every cell whose corners exclude its vertex. -/
theorem poissonRectangleQ1VertexHat_ae_zero {i : I} (a : M.Vertex)
    (hi : ∀ j, (M.cells i).vertex j ≠ a.val) :
    fn (poissonRectangleQ1VertexHat M a : SobolevEuclidean 2 1 2 Ω) =ᵐ[
      volume.restrict ((M.cells i).cell : Set V)] 0 := by
  classical
  let u (x : V) := if x = a.val then (1 : ℝ) else 0
  change fn (M.q1Interp u) =ᵐ[_] _
  have hI : (M.cells i).interpolate u = (M.cells i).interpolate 0 :=
    (M.cells i).interpolate_congr_vertices fun j => ite_eq_right (hi j)
  have hzero : M.q1Interp 0 = 0 := M.q1InterpLinear.map_zero
  have h₀ : fn (M.q1Interp 0) =ᵐ[volume.restrict ((M.cells i).cell : Set V)] 0 := by
    rw [hzero]
    exact (show fn (0 : SobolevEuclidean 2 1 2 Ω) =ᵐ[volume.restrict (Ω : Set V)] 0 from
      SobolevMultiIndex.fn_zero).filter_mono (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl))
  have h := M.fn_q1Interp_on_cell u i
  rw [hI] at h
  exact h.trans ((M.fn_q1Interp_on_cell 0 i).symm.trans h₀)

open Classical in
/-- The arclength integral of a nodal hat is one half of the side
length for each of its endpoints at the chosen vertex. -/
theorem poissonRectangleQ1VertexHat_side_integral [Finite I]
    (R : PoissonRectangleSideRefinement M) (a : M.Vertex) (e : I × Fin 4) :
    let P := (M.cells e.1).vertex (PoissonRectangle.edgeStart e.2)
    let Q := (M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2)
    (∫ x, poissonRectangleSideTrace M R e
      (poissonRectangleQ1VertexHat M a : SobolevEuclidean 2 1 2 Ω) x
        ∂poissonRectangleSideMeasure M e) =
      ‖Q - P‖ / 2 * ((if P = a.val then 1 else 0) + (if Q = a.val then 1 else 0)) := by
  refine (poissonRectangle_q1Interp_side_integral M R (fun x => if x =
    a.val then 1 else 0) e).trans ?_
  ring

end
end ElmanSilvesterWathen.Chapter01
