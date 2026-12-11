/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleCoordinates

/-!
# Elman, Silvester and Wathen, Chapter 1: Physical rectangle geometry and essential nodes

This module accompanies Chapter 1 of [elman2014finite]. The open rectangle is convex as an
intersection of coordinate strips.
-/

namespace ElmanSilvesterWathen.Chapter01

open MeasureTheory Set SobolevMultiIndex TopologicalSpace

local notation "V" => FlowSpace 2

/-- The open rectangle is convex as an intersection of coordinate strips. -/
theorem PoissonRectangle.convex_cell (T : PoissonRectangle) :
    Convex ℝ (T.cell : Set V) := by
  have he : (T.cell : Set V) = ⋂ k : Fin 2,
      (EuclideanSpace.proj k : V →L[ℝ] ℝ) ⁻¹' Ioo (T.coordLower k) (T.coordUpper k) := by
    ext x
    rw [T.mem_cell_iff_coords, Set.mem_iInter]
    rfl
  rw [he]
  exact convex_iInter fun k =>
    (convex_Ioo _ _).linear_preimage (EuclideanSpace.proj k).toLinearMap

/-- An open rectangle is the interior of its closure. -/
theorem PoissonRectangle.regularOpen_cell (T : PoissonRectangle) :
    interior (closure (T.cell : Set V)) = (T.cell : Set V) := by
  have hc : T.center ∈ (T.cell : Set V) := by
    rw [T.mem_cell_iff_coords]
    intro k
    fin_cases k <;>
      dsimp [PoissonRectangle.coordLower, PoissonRectangle.coordUpper, mem_Ioo] <;>
      constructor <;> linarith [T.width_pos, T.height_pos]
  have hn : (interior (T.cell : Set V)).Nonempty := by
    rw [T.cell.isOpen.interior_eq]
    exact ⟨_, hc⟩
  exact (T.convex_cell.interior_closure_eq_interior_of_nonempty_interior hn).trans
    T.cell.isOpen.interior_eq

/-- The homogeneous rectangular Q₁ space is zero when every mesh node is on a
selected essential side. The actual trace condition forces each nodal value to vanish. -/
theorem PoissonRectangleQ1Mesh.q1TestSpace_eq_bot_of_vertexSet_subset_essentialSides
    {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
    (hI : M.triangulation.InteriorEdgesSubset) (sides : Finset (I × Fin 4))
    (hs : M.AreBoundarySides sides) (hcover : M.vertexSet ⊆ M.essentialSides sides) :
    M.q1TestSpace (M.triangulation.traceFamily hI) sides = ⊥ := by
  refine le_antisymm (fun w hw => ?_) bot_le
  obtain ⟨hq, ht⟩ := hw
  obtain ⟨g, rfl⟩ := hq
  rw [Submodule.mem_bot]
  have hzero := M.eqOn_essentialSides_of_trace hI sides hs (M.q1Interp g)
    (M.fn_q1Interp g) (M.continuousOn_glued g) continuousOn_const
    (Lp.eq_zero_iff_ae_eq_zero.mp ht)
  have hg : Set.EqOn g 0 M.vertexSet := by
    rintro x ⟨⟨i, a⟩, rfl⟩
    rw [← M.glued_vertex g i a]
    exact hzero (hcover ⟨(i, a), rfl⟩)
  exact (M.q1Interp_congr_vertices hg).trans M.q1InterpLinear.map_zero

end ElmanSilvesterWathen.Chapter01
