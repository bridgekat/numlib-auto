/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleEdgeBubbleBounds

/-!
# Physical rectangular edge residual moments

The midpoint residual moment is the same from the two incidences of an
interior side. The whole-side refinement supplies their partner relation.
-/

open Approximation EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => (SobolevEuclidean 2 1 2 T)
local notation "L²[" T "]" => (Lp ℝ 2 (volume.restrict (T : Set V)))

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M)

/-- The neighboring incidence of an interior side is interior as well. -/
theorem poissonRectanglePartner_not_boundary (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e) :
    ¬ poissonRectangleIsBoundarySide M R (poissonRectanglePartner M R e he) := by
  let s := (R.side e).val
  have h : (R.side (poissonRectanglePartner M R e he)).val =
      M.triangulation.partner s.1 s.2 he := by
    unfold poissonRectanglePartner
    exact congrArg Subtype.val (R.side.apply_symm_apply _)
  change ¬ M.triangulation.IsBoundaryEdge (R.side (poissonRectanglePartner M R e he)).val.1
    (R.side (poissonRectanglePartner M R e he)).val.2
  rw [h]
  exact (M.triangulation.isPartner_partner s.1 s.2 he).symm.not_isBoundaryEdge

/-- Applying the physical side partner twice recovers the original incidence. -/
theorem poissonRectanglePartner_partner (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e) :
    poissonRectanglePartner M R (poissonRectanglePartner M R e he)
      (poissonRectanglePartner_not_boundary M R e he) = e := by
  obtain ⟨hm, hn⟩ := poissonRectanglePartner_endpoints M R e he
  rcases poissonRectangleSide_eq_or_partner_of_endpoints M R
    (poissonRectanglePartner M R e he) e hm with h | ⟨_, h⟩
  · exact (hn (congrArg Prod.fst h.symm)).elim
  · exact h.symm

variable (D : Finset (I × Fin 4))

local notation "ΓD" => M.essentialSides D
local notation "ΓN" => (frontier (Ω : Set V) \ ΓD)
local notation "λ[" e "]" => poissonRectangleSideMeasure M e

/-- With a fitted split, each selected essential side lies on the domain boundary. -/
theorem poissonRectangleEssentialSides_subset_frontier
    (hD : PoissonRectangleEssentialBoundary M R D) : ΓD ⊆ frontier (Ω : Set V) := by
  intro x hx
  obtain ⟨e, hx⟩ := mem_iUnion.mp hx
  obtain ⟨he, hx⟩ := mem_iUnion.mp hx
  let s := (R.side e).val
  have hb : M.triangulation.IsBoundaryEdge s.1 s.2 := hD e he
  apply M.triangulation.segment_subset_frontier_of_isBoundaryEdge hb
  change x ∈ (M.cells e.1).edge e.2 at hx
  rw [PoissonRectangle.edge] at hx
  rcases R.endpoints e with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · change s.1.val s.2 = _ at h₀
    change s.1.val (s.2 + 1) = _ at h₁
    rwa [h₀, h₁]
  · change s.1.val s.2 = _ at h₀
    change s.1.val (s.2 + 1) = _ at h₁
    rwa [h₀, h₁, segment_symm]

/-- The residual moment used by the midpoint test in the local equation (1.94). -/
def poissonRectangleEdgeMoment [Fintype I]
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (e : I × Fin 4) : ℝ :=
  ∫ x, poissonRectangleEdgeResidual M R ΓD gN uh e x *
    poissonRectangleBubble (M.cells e.1) (some e.2) x ∂λ[e]

private theorem sideMeasure_eq_of_matching (e f : I × Fin 4)
    (h : poissonRectangleSideEndpoints M e = poissonRectangleSideEndpoints M f) :
    λ[e] = λ[f] := by
  change edgeMeasure (poissonRectangleSideEndpoints M e).1 (poissonRectangleSideEndpoints M e).2 =
    edgeMeasure (poissonRectangleSideEndpoints M f).1 (poissonRectangleSideEndpoints M f).2
  rw [h]

private theorem edgeBubble_eq_ae_of_matching (e f : I × Fin 4)
    (h : poissonRectangleSideEndpoints M e = poissonRectangleSideEndpoints M f) :
    poissonRectangleBubble (M.cells e.1) (some e.2) =ᵐ[λ[e]]
      poissonRectangleBubble (M.cells f.1) (some f.2) := by
  apply (ae_mem_segment (poissonRectangleSideEndpoints M e).1
    (poissonRectangleSideEndpoints M e).2).mono
  intro x hx
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  have he := poissonRectangleBubble_on_side (M.cells e.1) (some e.2) e.2 t
  have hf := poissonRectangleBubble_on_side (M.cells f.1) (some f.2) f.2 t
  rw [ite_eq_left rfl] at he hf
  change poissonRectangleBubble (M.cells e.1) (some e.2)
    (AffineMap.lineMap (poissonRectangleSideEndpoints M e).1
      (poissonRectangleSideEndpoints M e).2 t) = 4 * t * (1 - t) at he
  change poissonRectangleBubble (M.cells f.1) (some f.2)
    (AffineMap.lineMap (poissonRectangleSideEndpoints M f).1
      (poissonRectangleSideEndpoints M f).2 t) = 4 * t * (1 - t) at hf
  rw [he, h]
  exact hf.symm

variable [Fintype I]

/-- The same half-jump moment is seen from both rectangular incidences. -/
theorem poissonRectangleEdgeMoment_partner
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e) :
    poissonRectangleEdgeMoment M R D gN uh (poissonRectanglePartner M R e he) =
      poissonRectangleEdgeMoment M R D gN uh e := by
  let f := poissonRectanglePartner M R e he
  have hf : ¬ poissonRectangleIsBoundarySide M R f :=
    poissonRectanglePartner_not_boundary M R e he
  have hm : poissonRectangleSideEndpoints M f = poissonRectangleSideEndpoints M e :=
    (poissonRectanglePartner_endpoints M R e he).1
  have hr : poissonRectangleEdgeResidual M R ΓD gN uh f =
      poissonRectangleEdgeResidual M R ΓD gN uh e := by
    unfold poissonRectangleEdgeResidual
    simp only [dite_eq_right he, dite_eq_right hf]
    have hp : poissonRectanglePartner M R f hf = e := poissonRectanglePartner_partner M R e he
    funext x
    rw [hp, add_comm]
  change (∫ x, poissonRectangleEdgeResidual M R ΓD gN uh f x *
    poissonRectangleBubble (M.cells f.1) (some f.2) x ∂λ[f]) = _
  rw [hr, sideMeasure_eq_of_matching M f e hm]
  exact integral_congr_ae (Filter.EventuallyEq.rfl.mul (edgeBubble_eq_ae_of_matching M e f hm.symm).symm)

end
end ElmanSilvesterWathen.Chapter01
