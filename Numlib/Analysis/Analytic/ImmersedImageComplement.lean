/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.LocalHomeomorphismFibers
import Numlib.Analysis.Analytic.SubanalyticComplementTransport
import Numlib.Analysis.Analytic.SubanalyticFrontierCarrier

/-!
# Complements of immersed semianalytic images
-/

open Bornology Set Topology

namespace RealAnalyticGeometry

variable {E H U V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The image of a bounded semianalytic set by a continuous linear map is
subanalytic. -/
theorem IsSemianalytic.isSubanalytic_image_continuousLinearMap_of_isBounded
    {B : Set E} (hB : IsSemianalytic B) (hb : IsBounded B) (L : E →L[ℝ] H) :
    IsSubanalytic (L '' B) := by
  have hG := isSemianalytic_graphOn_analytic_of_isClosed isClosed_closure hB.closure
    (L.analyticOnNhd (_root_.closure B))
  have hC : IsCompact ((_root_.closure B).graphOn L) :=
    hb.isCompact_closure.image (continuous_id.prodMk L.continuous)
  have hC' : IsCompact (_root_.closure (B.graphOn L)) :=
    hC.of_isClosed_subset isClosed_closure (closure_minimal
      (image_mono subset_closure) hC.isClosed)
  have hBs := isSubanalytic_graphOn_restrict hB.isSubanalytic subset_closure hG.isSubanalytic
  simpa only [graphOn, image_image] using hBs.image_snd_of_isCompact_closure hC'

/-- A linear image has subanalytic complement if a smaller projection of the
source is a local homeomorphism with nowhere dense boundary image, and bounded
subanalytic complementation holds in the smaller space. -/
theorem IsSemianalytic.isSubanalytic_compl_image_of_isLocalHomeomorph
    {B : Set E} (hB : IsSemianalytic B) (hb : IsBounded B) (hBlc : IsLocallyClosed B)
    (L : E →L[ℝ] H) (e : H ≃L[ℝ] U × V)
    (hlocal : IsLocalHomeomorph (B.domRestrict
      (((ContinuousLinearMap.fst ℝ U V).comp e.toContinuousLinearMap).comp L)))
    (hthin : interior (((ContinuousLinearMap.fst ℝ U V).comp e.toContinuousLinearMap).comp L ''
      (_root_.closure B \ B)) = ∅)
    (hcomp : HasBoundedSubanalyticComplement U) :
    IsSubanalytic ((L '' B)ᶜ) := by
  let P := ((ContinuousLinearMap.fst ℝ U V).comp e.toContinuousLinearMap).comp L
  obtain ⟨n, hn⟩ := hB.exists_uniform_encard_fiber_bound_of_isLocalHomeomorph hb hBlc
    P hlocal hthin hcomp
  have hsub := hB.isSubanalytic_image_continuousLinearMap_of_isBounded hb L
  refine hsub.compl_of_bounded_finite_fibers_under_equiv
    (L.lipschitzWith.isBounded_image hb) e n ?_ hcomp
  intro u
  let f (x : E) := (e (L x)).2
  have he : {v : V | (u, v) ∈ e '' (L '' B)} = f '' (B ∩ P ⁻¹' {u}) := by
    ext v
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hp⟩
      exact ⟨x, ⟨hx, congrArg Prod.fst hp⟩, congrArg Prod.snd hp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨L x, mem_image_of_mem L hx.1, Prod.ext hx.2 rfl⟩
  rw [he]
  exact (encard_image_le _ _).trans (hn u)

omit [FiniteDimensional ℝ H] in
/-- For an open linear image of a bounded semianalytic source, its frontier
lies in the image of the source's closure minus the source. -/
theorem frontier_image_subset_image_closure_sdiff_of_isOpen
    {B : Set E} (hb : IsBounded B) (L : E →L[ℝ] H) (ho : IsOpen (L '' B)) :
    frontier (L '' B) ⊆ L '' (_root_.closure B \ B) := by
  have hClosed : IsClosed (L '' _root_.closure B) :=
    (hb.isCompact_closure.image L.continuous).isClosed
  rw [frontier, ho.interior_eq]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono subset_closure) hClosed hy.1
  exact ⟨x, ⟨hx, fun hxB => hy.2 (mem_image_of_mem L hxB)⟩, rfl⟩

/-- A subanalytic complement for the boundary carrier and for its trace in an
open linear image suffice to complement the image. -/
theorem IsSemianalytic.isSubanalytic_compl_open_image_of_boundary_complements
    {B : Set E} (hB : IsSemianalytic B) (hb : IsBounded B) (L : E →L[ℝ] H)
    (ho : IsOpen (L '' B))
    (hC : IsSubanalytic ((L '' (_root_.closure B \ B))ᶜ))
    (htrace : IsSubanalytic (((L '' B) ∩ (L '' (_root_.closure B \ B)))ᶜ)) :
    IsSubanalytic ((L '' B)ᶜ) := by
  let C := L '' (_root_.closure B \ B)
  have hD := hB.closure.sdiff hB
  have hCs : IsSubanalytic C := hD.isSubanalytic_image_continuousLinearMap_of_isBounded
    (hb.closure.subset sdiff_subset) L
  refine isSubanalytic_of_subanalytic_frontier_carrier hC ?_ ?_
  · convert htrace.inter hCs using 1
    ext x
    change (x ∉ L '' B ∧ x ∈ C) ↔ (¬(x ∈ L '' B ∧ x ∈ C) ∧ x ∈ C)
    tauto
  · rw [frontier_compl]
    exact frontier_image_subset_image_closure_sdiff_of_isOpen hb L ho

end RealAnalyticGeometry
