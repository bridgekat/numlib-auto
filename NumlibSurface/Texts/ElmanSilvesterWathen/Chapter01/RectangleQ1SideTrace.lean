/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleLift

/-!
# Elman, Silvester and Wathen, Chapter 1: Side integrals of conforming rectangular functions

The trace of a fitted nodal function on each side is the affine interpolant of the two endpoint
values. Its integral is their mean times the physical side length. This material accompanies Chapter
1 of [elman2014finite].
-/

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2

/-- The integral of a conforming rectangular $Q_1$ trace along one
physical cell side is the side length times the mean of its endpoint values. -/
theorem poissonRectangle_q1Interp_side_integral {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (u : V → ℝ) (e : I × Fin 4) :
    let P := (M.cells e.1).vertex (PoissonRectangle.edgeStart e.2)
    let Q := (M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2)
    (∫ x, poissonRectangleSideTrace M R e (M.q1Interp u) x ∂poissonRectangleSideMeasure M e) =
      ‖Q - P‖ * ((u P + u Q) / 2) := by
  let T := M.cells e.1
  let P := T.vertex (PoissonRectangle.edgeStart e.2)
  let Q := T.vertex (PoissonRectangle.edgeEnd e.2)
  have htrace := poissonRectangleSideTrace_of_representative M R e (M.q1Interp u)
    (M.continuousOn_glued u) (M.fn_q1Interp u)
  change (∫ x, poissonRectangleSideTrace M R e (M.q1Interp u) x ∂edgeMeasure P Q) = _
  change poissonRectangleSideTrace M R e (M.q1Interp u) =ᵐ[edgeMeasure P Q] M.glued u at htrace
  rw [integral_congr_ae htrace, integral_edgeMeasure]
  · congr 1
    have h (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        M.glued u (AffineMap.lineMap P Q t) = (1 - t) * u P + t * u Q := by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        simpa only [uIcc_of_le zero_le_one] using ht
      have hx : AffineMap.lineMap P Q t ∈ T.edge e.2 := lineMap_mem_segment' P Q ht'
      rw [M.glued_on_cell u e.1 (T.edge_subset_closure_cell e.2 hx), T.interpolate_lineMap]
    rw [intervalIntegral.integral_congr h]
    have hformula : (fun t : ℝ => (1 - t) * u P + t * u Q) =
        (fun t => u P + t * (u Q - u P)) := funext (by intro t; ring)
    have h₀ : IntervalIntegrable (fun _ : ℝ => u P) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have h₁ : IntervalIntegrable (fun t => t * (u Q - u P)) volume 0 1 :=
      (continuous_id.mul continuous_const).intervalIntegrable _ _
    change _ = (u P + u Q) / 2
    rw [hformula, intervalIntegral.integral_add h₀ h₁, intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const, integral_id]
    norm_num
    ring
  · exact (M.continuousOn_glued u).mono
      (fun _ hx => closure_mono (M.cell_le e.1) (T.edge_subset_closure_cell e.2 hx))

end
end ElmanSilvesterWathen.Chapter01
