/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementApproximation

/-!
# Elman, Silvester and Wathen, Chapter 3: Geometric containment of the fine rectangles

This module accompanies Chapter 3 of [elman2014finite]. The physical fine cell lies in its assigned
coarse rectangle. An almost-everywhere partition is sufficient since rectangles are regular open.
-/

open EuclideanSpace MeasureTheory Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2

private theorem poissonRectangle_regular_open (T : PoissonRectangle) :
    interior (closure (T.cell : Set V)) = T.cell := by
  have hC : Convex ℝ (T.cell : Set V) := by
    have he : (T.cell : Set V) = (((EuclideanSpace.proj 0 : V →L[ℝ] ℝ) ⁻¹'
        Ioo (T.center 0 - T.width / 2) (T.center 0 + T.width / 2)) ∩
        ((EuclideanSpace.proj 1 : V →L[ℝ] ℝ) ⁻¹'
          Ioo (T.center 1 - T.height / 2) (T.center 1 + T.height / 2))) := by
      ext x
      simp only [PoissonRectangle.cell, EuclideanSpace.mem_rect, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_Ioo]
      tauto
    rw [he]
    exact ((convex_Ioo _ _).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo _ _).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hN : (interior (T.cell : Set V)).Nonempty := by
    rw [T.cell.isOpen.interior_eq]
    refine ⟨T.center, ?_⟩
    simp only [PoissonRectangle.cell, EuclideanSpace.mem_rect]
    have hw := T.width_pos
    have hh := T.height_pos
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact (hC.interior_closure_eq_interior_of_nonempty_interior hN).trans T.cell.isOpen.interior_eq

/-- The physical fine cell lies in its assigned coarse rectangle.
An almost-everywhere partition is sufficient since rectangles are regular open. -/
theorem StokesRectangleMacroelementGeometry.fine_cell_le
    {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J]
    {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
    {A : StokesRectangleMacroelementPartition (J := J) M R}
    (G : StokesRectangleMacroelementGeometry A) (i : I) :
    (M.cells i).cell ≤ (G.coarse.cells (A.owner i)).cell := by
  classical
  let T := M.cells i
  let C := G.coarse.cells (A.owner i)
  have hi : i ∈ stokesRectangleMacroelementCells A (A.owner i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hAE : ∀ᵐ x ∂(volume : Measure V), x ∉ (T.cell : Set V) \ closure (C.cell : Set V) := by
    filter_upwards [G.fine_cover (A.owner i)] with x hx
    rintro ⟨hT, hC⟩
    exact hC (subset_closure (hx.mp (mem_iUnion₂.mpr ⟨i, hi, hT⟩)))
  have hnull : volume ((T.cell : Set V) \ closure (C.cell : Set V)) = 0 := by
    simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hAE
  have hsub : (T.cell : Set V) ⊆ closure (C.cell : Set V) := by
    intro x hx
    by_contra hn
    have hpos := (T.cell.isOpen.sdiff isClosed_closure).measure_pos volume ⟨x, hx, hn⟩
    rw [hnull] at hpos
    exact (lt_irrefl 0 hpos).elim
  change (T.cell : Set V) ⊆ (C.cell : Set V)
  rw [← poissonRectangle_regular_open C]
  exact T.cell.isOpen.subset_interior_iff.mpr hsub

end
end ElmanSilvesterWathen.Chapter03
