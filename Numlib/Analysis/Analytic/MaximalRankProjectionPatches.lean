/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.AnalyticRankTests

/-!
# Positive analytic coordinate patches at maximal projection rank
-/

open Module Set

namespace RealAnalyticGeometry

variable {E F H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- The rank of a linear map on the kernel of an analytic equation's derivative. -/
noncomputable def restrictedProjectionRank (G : E → F) (L : E →L[ℝ] H) (x : E) : ℕ :=
  finrank ℝ (L.toLinearMap.domRestrict (fderiv ℝ G x).ker).range

/-- Selected coordinates on the target and on the kernel of the projection. -/
abbrev ProjectionCoordinateChoices (E F H : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (r : ℕ) :=
  (Fin r ↪ Fin (finrank ℝ H)) ×
    (Fin (finrank ℝ E - finrank ℝ F - r) ↪ Fin (finrank ℝ E))

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
private theorem restricted_rank_ge_of_stack_surjective
    (A : E →L[ℝ] F) (L : E →L[ℝ] H) {r d : ℕ}
    (P : H →L[ℝ] EuclideanSpace ℝ (Fin r)) (Q : E →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hs : Function.Surjective ((A.prod (P.comp L)).prod Q)) :
    r ≤ finrank ℝ (L.toLinearMap.domRestrict A.ker).range := by
  let Y := (L.toLinearMap.domRestrict A.ker).range
  let T := P.toLinearMap.domRestrict Y
  have hT : Function.Surjective T := by
    intro z
    obtain ⟨v, hv⟩ := hs ((0, z), 0)
    have hAv : v ∈ A.ker :=
      congrArg (fun p : (F × EuclideanSpace ℝ (Fin r)) × EuclideanSpace ℝ (Fin d) => p.1.1) hv
    have hLv : L v ∈ Y := ⟨⟨v, hAv⟩, rfl⟩
    exact ⟨⟨L v, hLv⟩, congrArg (fun p => p.1.2) hv⟩
  simpa only [finrank_euclideanSpace_fin] using
    LinearMap.finrank_le_finrank_of_surjective hT

/-- At the maximal restricted rank, the coordinate patches can be described
by positive analytic tests defined on a neighborhood of the closure. -/
theorem RegularAnalyticEquationsOn.exists_positive_coordinate_patches_at_max_rank
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    (L : E →L[ℝ] H) {r : ℕ}
    (hmax : ∀ x ∈ S, restrictedProjectionRank G L x ≤ r)
    (hat : ∃ x ∈ S, restrictedProjectionRank G L x = r) :
    ∃ g : ProjectionCoordinateChoices E F H r → E → ℝ,
      (∀ i, AnalyticOnNhd ℝ (g i) (closure S)) ∧
      {x ∈ S | restrictedProjectionRank G L x = r} =
        ⋃ i, {x ∈ S | 0 < g i x} ∧
      ∀ i x, x ∈ S → 0 < g i x →
        Function.Bijective
          (((fderiv ℝ G x).prod ((coordinateSelection H i.1).comp L)).prod
            (coordinateSelection E i.2)) := by
  classical
  let _ := FiniteDimensional.completeSpace ℝ F
  let I := ProjectionCoordinateChoices E F H r
  let U := EuclideanSpace ℝ (Fin r)
  let V := EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ F - r))
  let D (i : I) (x : E) : E →L[ℝ] (F × U) × V :=
    ((fderiv ℝ G x).prod ((coordinateSelection H i.1).comp L)).prod (coordinateSelection E i.2)
  obtain ⟨x, hx, hr⟩ := hat
  obtain ⟨p, q, _, hb⟩ := exists_coordinateSelections_bijective_stack
    (fderiv ℝ G x) L (hG.surjective_fderiv x hx) hr
  have hd : finrank ℝ E = finrank ℝ ((F × U) × V) :=
    (LinearEquiv.ofBijective (D (p, q) x).toLinearMap hb).finrank_eq
  have htest (i : I) := exists_analyticOnNhd_bijectivity_test
    (analyticOnNhd_stacked_linearMaps hG.analyticOnNhd_closure.fderiv
      ((coordinateSelection H i.1).comp L) (coordinateSelection E i.2)) hd
  choose g hg _ htest using htest
  refine ⟨g, hg, ?_, fun i z _ hz => (htest i z).mp hz⟩
  ext z
  constructor
  · rintro ⟨hz, hrz⟩
    obtain ⟨p', q', _, hb'⟩ := exists_coordinateSelections_bijective_stack
      (fderiv ℝ G z) L (hG.surjective_fderiv z hz) hrz
    exact mem_iUnion.mpr ⟨(p', q'), hz, (htest (p', q') z).mpr hb'⟩
  · intro hz
    obtain ⟨i, hz, hgz⟩ := mem_iUnion.mp hz
    exact ⟨hz, (hmax z hz).antisymm
      (restricted_rank_ge_of_stack_surjective (fderiv ℝ G z) L
        (coordinateSelection H i.1) (coordinateSelection E i.2) ((htest i z).mp hgz).2)⟩

end RealAnalyticGeometry
