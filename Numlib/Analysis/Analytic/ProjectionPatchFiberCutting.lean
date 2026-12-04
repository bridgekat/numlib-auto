/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.AnalyticPositivePatches
import Numlib.Analysis.Analytic.AnalyticFiberMaxima
import Numlib.Analysis.Analytic.FiberCriticalDimension
import Numlib.Analysis.Analytic.ImmersedImageCoverOperations
import Numlib.Analysis.Analytic.RegularImmersedImagePieces

/-!
# Cutting fibers on a regular coordinate patch
-/

open Bornology Filter Module Set Topology

namespace RealAnalyticGeometry

variable {E H F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem interior_relative_eq_empty_of_subset
    {T S B : Set E} (hTS : T ⊆ S) (hSB : S ⊆ B)
    (he : interior ((Subtype.val : S → E) ⁻¹' T) = ∅) :
    interior ((Subtype.val : B → E) ⁻¹' T) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  let i : S → B := Subtype.map id hSB
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hxT' : x ∈ (Subtype.val : B → E) ⁻¹' T := interior_subset hx
  have hxT : (x : E) ∈ T := hxT'
  have hxS : (x : E) ∈ S := hTS hxT
  have hxt : (⟨(x : E), hxS⟩ : S) ∈
        interior ((Subtype.val : S → E) ⁻¹' T) := by
    apply mem_interior_iff_mem_nhds.mpr
    have h : i ⁻¹' interior ((Subtype.val : B → E) ⁻¹' T) ∈ 𝓝 (⟨(x : E), hxS⟩ : S) :=
      (isOpen_interior.preimage hi).mem_nhds hx
    refine Filter.mem_of_superset h fun z hz => ?_
    have hz' : i z ∈ interior ((Subtype.val : B → E) ⁻¹' T) := hz
    exact (show i z ∈ (Subtype.val : B → E) ⁻¹' T from interior_subset hz')
  rw [he] at hxt
  exact hxt

/-- For a regular coordinate patch, zero-dimensional fibers give an immersed
piece. Positive-dimensional fibers can be cut to a smaller semianalytic
set by taking critical points of the boundary barrier. -/
theorem RegularAnalyticEquationsOn.immersedImageCover_of_coordinate_patch
    {S B : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    (hS : IsSemianalytic S) (hSB : S ⊆ B) (hb : IsBounded S)
    {k r : ℕ}
    (hchart : ∀ x ∈ S, HasEmbeddedAnalyticChartAtWithDimension S x k)
    (hfront : (closure S \ S).HasFiniteEmbeddedAnalyticCoverOfDimensionLE (k - 1))
    (hbar : HasAnalyticBoundaryBarrier S)
    (L : E →L[ℝ] H) (P : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (hP : Function.Surjective P)
    (Q : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ F - r)))
    (hD : ∀ x ∈ S, Function.Bijective (((fderiv ℝ G x).prod (P.comp L)).prod Q))
    (hr : ∀ x ∈ S, finrank ℝ (L.toLinearMap.domRestrict (fderiv ℝ G x).ker).range = r)
    (hsmall : ∀ {T : Set E}, IsSemianalytic T → T ⊆ B →
      interior ((Subtype.val : B → E) ⁻¹' T) = ∅ → HasFiniteImmersedSemianalyticImageCover L T) :
    HasFiniteImmersedSemianalyticImageCover L S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact HasFiniteImmersedSemianalyticImageCover.empty
  have hd := hG.chartDimension_add_finrank_eq hx (hchart x hx)
  have hkr : r ≤ k := by
    have hA : (fderiv ℝ G x).range = ⊤ := LinearMap.range_eq_top.mpr (hG.surjective_fderiv x hx)
    have hD := (fderiv ℝ G x).toLinearMap.finrank_range_add_finrank_ker
    rw [show (fderiv ℝ G x).toLinearMap.range = ⊤ from hA, finrank_top] at hD
    have hK : finrank ℝ (fderiv ℝ G x).ker = k := by omega
    rw [← hr x hx, ← hK]
    exact LinearMap.finrank_range_le _
  by_cases heq : r = k
  · subst r
    have hq : finrank ℝ E - finrank ℝ F - k = 0 := by omega
    let : Subsingleton (EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ F - k))) :=
      hq ▸ inferInstance
    have hs (y : E) (hy : y ∈ S) :
        Function.Bijective ((fderiv ℝ G y).prod (P.comp L)) :=
      (hD y hy).of_prodMk_subsingleton_right (g := Q)
    have hF' : ∃ D : Finset (Set E), closure S \ S ⊆ ⋃ T ∈ D, T ∧
        ∀ T ∈ D, ∃ d < k, ∀ y ∈ T, HasEmbeddedAnalyticChartAtWithDimension T y d := by
      by_cases hk : k = 0
      · have hf : S.Finite := hS.finite_of_isBounded_of_zero_chartDimension hb (hk ▸ hchart)
        exact ⟨∅, by simp [hf.isClosed.closure_eq], by simp⟩
      · obtain ⟨D, hD, he⟩ := hfront
        refine ⟨D, he.subset, fun T hT => ?_⟩
        obtain ⟨_, _, d, hdk, hc⟩ := hD T hT
        exact ⟨d, by omega, hc⟩
    exact HasFiniteImmersedSemianalyticImageCover.of_piece
      (hG.isImmersedSemianalyticImagePiece_of_bijective_stack hS hchart hF' L P hP hs)
  · have hm : 0 < finrank ℝ E - finrank ℝ F - r := by omega
    obtain ⟨g, hg, hpos, hzero⟩ := hbar
    let C := analyticFiberCriticalSet S G L g
    have hCs : IsSemianalytic C := hG.isSemianalytic_analyticFiberCriticalSet hS L hg
    have hCsub : C ⊆ S := fun _ hy => hy.1
    have hr' (y : E) (hy : y ∈ S) :
        finrank ℝ (L.toLinearMap.domRestrict (fderiv ℝ G y).ker).range =
          finrank ℝ (EuclideanSpace ℝ (Fin r)) := by simpa using hr y hy
    have hCempty := hG.interior_relative_analyticFiberCriticalSet_eq_empty hb L P hm Q hD hr'
      hg hpos hzero
    have hCcover := hsmall hCs (hCsub.trans hSB)
      (interior_relative_eq_empty_of_subset hCsub hSB hCempty)
    apply hCcover.of_image_eq_of_subset hCsub
    apply image_analyticFiberCriticalSet_eq_of_boundary_barrier hb L hg hpos hzero
    intro y hy v hGv hLv
    obtain ⟨γ, _, hγ0, hγ, hΓ⟩ := hG.exists_analytic_arc_in_fiber_of_mem_kernels
      hy L P Q (hD y hy) (Eventually.of_forall hr') hGv hLv
    exact ⟨γ, hγ0, hγ, hΓ⟩

end RealAnalyticGeometry
