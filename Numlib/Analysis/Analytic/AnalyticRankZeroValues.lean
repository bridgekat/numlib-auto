/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.RankZeroAnalyticImages
import Numlib.Analysis.Analytic.SemianalyticCellDecomposition
import Numlib.Analysis.Analytic.SemianalyticClosure
import Numlib.Analysis.Analytic.SemianalyticLevelGerm

/-!
# Values on the zero-derivative locus of a real analytic map
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The image of a set with a finite embedded preconnected analytic cover is
finite if the map is differentiable with zero derivative at every point of the set. -/
theorem HasFiniteEmbeddedAnalyticCover.finite_image_of_fderiv_eq_zero
    [CompleteSpace E] {S : Set E} (hS : HasFiniteEmbeddedAnalyticCover S)
    {f : E → F} (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hz : ∀ x ∈ S, fderiv ℝ f x = 0) : (f '' S).Finite := by
  obtain ⟨D, hD, heq⟩ := hS
  have hpiece (V : Set E) (hV : V ∈ D) : (f '' V).Subsingleton := by
    have hVS : V ⊆ S := by
      rw [heq]
      exact subset_iUnion₂_of_subset V hV subset_rfl
    exact (hD V hV).2.2.image_subsingleton_of_fderiv_eq_zero (hD V hV).2.1
      (fun x hx => hf x (hVS hx)) (fun x hx => hz x (hVS hx))
  rw [heq, image_iUnion₂]
  exact D.finite_toSet.biUnion fun V hV => (hpiece V hV).finite

/-- The zero-derivative locus of a map analytic near a closed semianalytic set,
restricted to that set, is semianalytic. -/
theorem isSemianalytic_inter_fderiv_eq_zero
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {K : Set E} (hKc : IsClosed K) (hK : IsSemianalytic K)
    {f : E → F} (hf : AnalyticOnNhd ℝ f K) :
    IsSemianalytic (K ∩ {x | fderiv ℝ f x = 0}) := by
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ (E →L[ℝ] F)))
  let e : (E →L[ℝ] F) ≃L[ℝ] H :=
    (LinearEquiv.ofFinrankEq (E →L[ℝ] F) H (by simp [H])).toContinuousLinearEquiv
  have ha : AnalyticOnNhd ℝ (fun x => ‖e (fderiv ℝ f x)‖ ^ 2) K :=
    analyticOnNhd_norm_sq.comp
      ((e.toContinuousLinearMap.analyticOnNhd univ).comp hf.fderiv (mapsTo_univ _ _))
      (mapsTo_univ _ _)
  have h := isSemianalytic_closed_inter_setOf_eq hKc hK ha (analyticOnNhd_const (v := (0 : ℝ)))
  convert h using 1
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, pow_eq_zero_iff two_ne_zero, norm_eq_zero,
    ← e.map_zero, e.injective.eq_iff]

/-- A real analytic map on an open set has at most countably many values at
points where its derivative is zero. -/
theorem countable_image_of_fderiv_eq_zero
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : AnalyticOnNhd ℝ f U) :
    (f '' (U ∩ {x | fderiv ℝ f x = 0})).Countable := by
  classical
  have hPatch (x : U) : ∃ K ∈ 𝓝 x.val, IsCompact K ∧ IsSemianalytic K ∧ K ⊆ U := by
    obtain ⟨K, hKn, hKsub, hKclosed, hKsa⟩ :=
      exists_closed_semianalytic_nhds_subset
        (inter_mem (hU.mem_nhds x.property) (ball_mem_nhds x.val zero_lt_one))
    have hKcomp := (isCompact_closedBall x.val 1).of_isClosed_subset hKclosed
      (hKsub.trans (inter_subset_right.trans ball_subset_closedBall))
    exact ⟨K, hKn, hKcomp, hKsa, hKsub.trans inter_subset_left⟩
  choose K hKn hKcomp hKsa hKU using hPatch
  let V (x : U) : Set U := (Subtype.val : U → E) ⁻¹' K x
  have hV (x : U) : V x ∈ 𝓝 x :=
    preimage_coe_mem_nhds_subtype.mpr (mem_nhdsWithin_of_mem_nhds (hKn x))
  obtain ⟨I, hI, hcover⟩ := TopologicalSpace.countable_cover_nhds hV
  let Z (i : U) := K i ∩ {x | fderiv ℝ f x = 0}
  have hIm (i : U) : (f '' Z i).Finite := by
    have hZ := isSemianalytic_inter_fderiv_eq_zero (hKcomp i).isClosed (hKsa i) (hf.mono (hKU i))
    have hZcl : IsCompact (closure (Z i)) := (hKcomp i).of_isClosed_subset isClosed_closure
      (closure_minimal inter_subset_left (hKcomp i).isClosed)
    have hCover := hZ.hasFiniteEmbeddedAnalyticCover_of_isCompact_closure hZcl
    exact HasFiniteEmbeddedAnalyticCover.finite_image_of_fderiv_eq_zero hCover
      (fun x hx => (hf x (hKU i hx.1)).differentiableAt) fun _ hx => hx.2
  apply (hI.biUnion (fun i _ => (hIm i).countable)).mono
  rintro _ ⟨x, ⟨hxU, hxz⟩, rfl⟩
  have hxI : (⟨x, hxU⟩ : U) ∈ ⋃ i ∈ I, V i := by
    rw [hcover]
    trivial
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxI
  exact mem_iUnion₂.mpr ⟨i, hi, ⟨x, ⟨hxi, hxz⟩, rfl⟩⟩

end RealAnalyticGeometry
