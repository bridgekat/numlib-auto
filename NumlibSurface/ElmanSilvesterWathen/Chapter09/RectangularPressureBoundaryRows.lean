/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.RectangularPressureCellFlux
import NumlibSurface.ElmanSilvesterWathen.Chapter09.RectangularPressureNumericalFlux

/-! # Physical Robin data in a discontinuous cell-pressure operator

On exterior faces the cell row retains the integrated physical Robin flux.
On interior faces it replaces the raw Green flux on each cell by a shared
numerical flux with opposite orientations across the face.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V} {I : Type*}
  (M : PoissonRectangleQ1Mesh D I) (R : PoissonRectangleSideRefinement M)


/-- Assemble the physical exterior datum with the fitted interior numerical flux. -/
def pcdRectanglePressureRobinRow (ν : ℝ) (W : I → V → V)
    (p : I → ℝ) (u : ∀ i, SobolevEuclidean 2 2 2 (M.cells i).cell) (i : I) : ℝ :=
  pcdRectanglePressureFluxRow M R ν (fun j k x => W j x k) p
    (fun e => pcdRectangleCellRobinSide (M.cells e.1) ν (W e.1) (u e.1) e.2) i

local instance boundaryRowSideDecidable (e : I × Fin 4) :
    Decidable (poissonRectangleIsBoundarySide M R e) := Classical.propDecidable _

set_option maxHeartbeats 850000 in
-- The dependent branch retains the certified partner incidence used by the numerical flux.
/-- **Equations (9.35)–(9.37)** of [elman2014finite]. The boundary-modified
row is the conservative physical volume load plus the differences between
the shared numerical flux and the raw Green flux on its interior sides. -/
theorem pcdRectanglePressureRobinRow_eq_volume_add_replacements (ν : ℝ)
    (W : I → V → V)
    (hW₀ : ∀ i, ContinuousOn (W i) (closure ((M.cells i).cell : Set V)))
    (hW : ∀ i, ContDiffOnClosure ℝ 1 (W i) ((M.cells i).cell : Set V))
    (p : I → ℝ) (u : ∀ i, SobolevEuclidean 2 2 2 (M.cells i).cell) (i : I) :
    pcdRectanglePressureRobinRow M R ν W p u i =
      pcdRectangleCellConservativeLoad (M.cells i) ν (W i) (u i) +
        ∑ a : Fin 4, if hi : poissonRectangleIsBoundarySide M R (i, a) then 0 else
          pcdRectangleInteriorPressureFlux M R ν (fun j k x => W j x k) p ⟨(i, a), hi⟩ -
            pcdRectangleCellRobinSide (M.cells i) ν (W i) (u i) a := by
  rw [← pcdRectangleCell_robinSides_eq_volume (M.cells i) ν (hW₀ i) (hW i) (u i),
    ← Finset.sum_add_distrib]
  unfold pcdRectanglePressureRobinRow pcdRectanglePressureFluxRow
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

variable [Fintype I]

/-- A homogeneous physical Robin condition makes the exterior contribution
zero, so the assembled pressure rows have zero total. -/
theorem pcdRectanglePressureRobinRow_sum_eq_zero (ν : ℝ) (W : I → V → V)
    (p : I → ℝ) (u : ∀ i, SobolevEuclidean 2 2 2 (M.cells i).cell)
    (hR : ∀ e : I × Fin 4, poissonRectangleIsBoundarySide M R e →
      pcdRectangleCellRobinSide (M.cells e.1) ν (W e.1) (u e.1) e.2 = 0) :
    (∑ i, pcdRectanglePressureRobinRow M R ν W p u i) = 0 := by
  unfold pcdRectanglePressureRobinRow
  rw [pcdRectanglePressureFluxRow_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  split_ifs with h
  · exact hR e h
  · rfl

end

end ElmanSilvesterWathen.Chapter09
