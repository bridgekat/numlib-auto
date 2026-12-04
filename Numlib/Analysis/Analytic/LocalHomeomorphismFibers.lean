/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.ArcFrontierComplement
import Numlib.Analysis.Analytic.EmbeddedAnalyticCharts
import Numlib.Analysis.Analytic.SemianalyticSetClosure
import Numlib.Analysis.Analytic.SubanalyticComponents
import Numlib.Analysis.Analytic.SubanalyticResidualBound
import Numlib.Topology.Covering.FiberCardinality

/-!
# Fiber bounds for semianalytic local homeomorphisms

Bounded subanalytic complementation gives a finite preconnected cover
of a bounded target region away from the image of the closure minus
the original set. A compact covering argument then bounds the fibers.
-/

open Bornology Filter Metric Set Topology

namespace RealAnalyticGeometry

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An embedded analytic set is locally closed. -/
theorem IsEmbeddedAnalytic.isLocallyClosed [CompleteSpace E]
    {B : Set E} (hB : IsEmbeddedAnalytic B) :
    IsLocallyClosed B := by
  refine isLocallyClosed_iff_isLocallyClosedAt.mpr fun x hx => ?_
  obtain ⟨n, π, g, hg, _, hgraph⟩ := hB x hx
  have ha : AnalyticAt ℝ (g ∘ π) x := hg.comp (π.analyticAt x)
  obtain ⟨U, hU, hUV⟩ := eventually_iff_exists_mem.mp (hgraph.and ha.eventually_analyticAt)
  refine isLocallyClosedAt_iff_exists_isClosed_preimage_val.mpr ⟨U, hU, ?_⟩
  have he : (Subtype.val : U → E) ⁻¹' B = {u : U | g (π u.val) = u.val} :=
    Set.ext fun u => (hUV u.val u.property).1
  rw [he]
  have hc : ContinuousOn (g ∘ π) U := fun u hu =>
    (hUV u hu).2.continuousAt.continuousWithinAt
  exact isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hc) continuous_subtype_val

variable [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The fiber cardinalities of a linear map that restricts to a local
homeomorphism on a bounded, locally closed semianalytic set are uniformly
bounded if the image of the closure minus the set is nowhere dense
and bounded subanalytic sets in the target admit subanalytic complements. -/
theorem IsSemianalytic.exists_uniform_encard_fiber_bound_of_isLocalHomeomorph
    {B : Set E} (hB : IsSemianalytic B) (hb : IsBounded B) (hBlc : IsLocallyClosed B)
    (π : E →L[ℝ] F) (hlocal : IsLocalHomeomorph (B.domRestrict π))
    (hCint : interior (π '' (_root_.closure B \ B)) = ∅)
    (hcomp : HasBoundedSubanalyticComplement F) :
    ∃ n : ℕ, ∀ y : F, (B ∩ π ⁻¹' {y}).encard ≤ n := by
  let D := _root_.closure B \ B
  let C := π '' D
  have hD : IsSemianalytic D := hB.closure.sdiff hB
  have hDc : IsCompact D := hb.isCompact_closure.of_isClosed_subset
    (by simpa only [coborder, compl_compl] using hBlc.isOpen_coborder.isClosed_compl)
    sdiff_subset
  have hG := isSemianalytic_graphOn_analytic_of_isClosed hDc.isClosed hD (π.analyticOnNhd D)
  have hCs : IsSubanalytic C :=
    isSubanalytic_image_of_compact_graph hDc π.continuous.continuousOn hG.isSubanalytic
  have hCb : IsBounded C := (hDc.image π.continuous).isBounded
  have hCd : Dense Cᶜ := interior_eq_empty_iff_dense_compl.mp hCint
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  let e : F ≃L[ℝ] H :=
    (LinearEquiv.ofFinrankEq F H (by simp [H])).toContinuousLinearEquiv
  have hb' := (e.toContinuousLinearMap.comp π).lipschitzWith.isBounded_image hb
  obtain ⟨r, hr⟩ := hb'.subset_ball (0 : H)
  let U := e ⁻¹' ball (0 : H) r
  have hU : π '' B ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hr ⟨x, hx, rfl⟩
  have hUs : IsSemianalytic U :=
    (isSemianalytic_ball _ _).preimage (e.toContinuousLinearMap.analyticOnNhd univ)
  have hUb : IsBounded U := e.antilipschitzWith.isBounded_preimage isBounded_ball
  have hCover : (U \ C).HasFinitePreconnectedCover :=
    (hUs.isSubanalytic.inter (hcomp C hCb hCs)).hasFinitePreconnectedCover_of_isBounded
      (hUb.subset inter_subset_left)
  exact exists_uniform_encard_fiber_bound_of_frontier hBlc hb.isCompact_closure
    π.continuous hlocal (Subset.rfl : π '' (_root_.closure B \ B) ⊆ C) hCd hU hCover

end RealAnalyticGeometry
