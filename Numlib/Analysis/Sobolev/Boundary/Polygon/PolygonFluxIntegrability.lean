/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Polygon.PolygonFluxResidual

/-!
# Square-integrable polygon traction residuals
-/

open EuclideanSpace MeasureTheory Set TopologicalSpace

namespace Triangulation

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {D : Opens V} (M : Triangulation D)

local notation "λ[" K "," a "]" => edgeMeasure (K.1 a) (K.1 (a + 1))
local notation "ΓN[" ΓD "]" => frontier (D : Set V) \ ΓD

/-- The physical half-jump or natural flux difference is square-integrable
in arclength on every triangle edge incidence. -/
theorem memLp_boundaryFluxResidual
    (q : ∀ K : M.elems, Lp ℝ 2 (M.elemBoundaryData K).σ)
    {ΓD : Set V} (hΓD : MeasurableSet ΓD)
    (g : Lp ℝ 2 (M.boundaryMeasure.restrict ΓN[ΓD])) (K : M.elems) (a : Fin 3) :
    MemLp (M.boundaryFluxResidual q ΓD g K a) 2 λ[K,a] := by
  have hq : MemLp (q K : V → ℝ) 2 λ[K,a] :=
    (Lp.memLp (q K)).mono_measure (edgeMeasure_le_triangleBoundaryMeasure K.val a)
  by_cases hb : M.IsBoundaryEdge K a
  · have hΓN : MeasurableSet ΓN[ΓD] := isClosed_frontier.measurableSet.diff hΓD
    have hg : MemLp (ΓN[ΓD].indicator (g : V → ℝ)) 2 λ[K,a] :=
      ((memLp_indicator_iff_restrict hΓN.nullMeasurableSet).mpr (Lp.memLp g)).mono_measure
        (M.edgeMeasure_le_boundaryMeasure hb)
    rw [M.boundaryFluxResidual_boundary q g hb]
    refine ((hq.indicator hΓN.nullMeasurableSet).sub hg).ae_eq (.of_forall fun x => ?_)
    by_cases hx : x ∈ ΓN[ΓD] <;> simp [hx]
  · let L := M.partner K a hb
    have h : M.IsPartner K a L.1 L.2 := M.isPartner_partner K a hb
    have hr : MemLp (q L.1 : V → ℝ) 2 λ[K,a] := by
      rw [← h.edgeMeasure_eq]
      exact (Lp.memLp (q L.1)).mono_measure (edgeMeasure_le_triangleBoundaryMeasure L.1.val L.2)
    refine ((hq.add hr).const_mul ((2 : ℝ)⁻¹)).ae_eq (.of_forall fun x => ?_)
    rw [M.boundaryFluxResidual_interior q g h]
    exact (div_eq_inv_mul _ _).symm

end
end Triangulation
