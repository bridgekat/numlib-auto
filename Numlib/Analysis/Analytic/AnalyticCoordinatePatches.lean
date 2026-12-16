/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.FiniteCoordinateComplements

/-!
# Open coordinate patches on semianalytic rank strata
-/

open Module Set Topology

namespace RealAnalyticGeometry

variable {E F H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- Bijectivity is open among continuous linear maps between finite-dimensional spaces. -/
theorem isOpen_setOf_bijective_continuousLinearMap :
    IsOpen {A : E →L[ℝ] F | Function.Bijective A} := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let _ := FiniteDimensional.completeSpace ℝ F
  have h : {A : E →L[ℝ] F | Function.Bijective A} = {A : E →L[ℝ] F | A.IsInvertible} := by
    ext A
    constructor
    · intro hA
      let e := ContinuousLinearEquiv.ofBijective A
        (LinearMap.ker_eq_bot.mpr hA.1) (LinearMap.range_eq_top.mpr hA.2)
      exact ⟨e, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
    · rintro ⟨e, rfl⟩
      exact e.bijective
  rw [h]
  exact ContinuousLinearMap.isOpen_setOfPred_isInvertible

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Stacking an analytic family of linear maps with two fixed maps preserves analyticity. -/
theorem analyticOnNhd_stacked_linearMaps
    {X U V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : Set X} {A : X → E →L[ℝ] F} (hA : AnalyticOnNhd ℝ A T)
    (B : E →L[ℝ] U) (Q : E →L[ℝ] V) :
    AnalyticOnNhd ℝ (fun x => ((A x).prod B).prod Q) T := by
  let j : F →L[ℝ] (F × U) × V :=
    (ContinuousLinearMap.inl ℝ (F × U) V).comp (ContinuousLinearMap.inl ℝ F U)
  let C : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] (F × U) × V :=
    ContinuousLinearMap.compL ℝ E F _ j
  let D : E →L[ℝ] (F × U) × V := ((0 : E →L[ℝ] F).prod B).prod Q
  have h : AnalyticOnNhd ℝ (fun x => C (A x) + D) T :=
    ((C.analyticOnNhd univ).comp hA (mapsTo_univ _ _)).add analyticOnNhd_const
  have he : (fun x => C (A x) + D) = fun x => ((A x).prod B).prod Q := by
    funext x
    apply ContinuousLinearMap.ext
    intro z
    change ((A x z, 0), 0) + ((0, B z), Q z) = ((A x z, B z), Q z)
    simp
  rwa [he] at h

/-- A fixed restricted-rank stratum is covered by finitely many relatively
open semianalytic patches with fixed complementary coordinates. -/
theorem RegularAnalyticEquationsOn.exists_finite_open_coordinate_cover_restricted_rank
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    (hS : IsSemianalytic S) (L : E →L[ℝ] H) (r : ℕ) :
    let T := {x ∈ S | finrank ℝ (L.toLinearMap.domRestrict (fderiv ℝ G x).ker).range = r}
    ∃ U : ((Fin r ↪ Fin (finrank ℝ H)) ×
        (Fin (finrank ℝ E - finrank ℝ F - r) ↪ Fin (finrank ℝ E))) → Set E,
      T = ⋃ i, T ∩ U i ∧ ∀ i, IsOpen (U i) ∧ IsSemianalytic (T ∩ U i) ∧
        ∀ x ∈ T ∩ U i,
          Function.Bijective (((fderiv ℝ G x).prod ((coordinateSelection H i.1).comp L)).prod
            (coordinateSelection E i.2)) ∧
          InjOn (coordinateSelection H i.1)
            (L.toLinearMap.domRestrict (fderiv ℝ G x).ker).range := by
  classical
  let _ := FiniteDimensional.completeSpace ℝ F
  let T := {x ∈ S | finrank ℝ (L.toLinearMap.domRestrict (fderiv ℝ G x).ker).range = r}
  let d := finrank ℝ E - finrank ℝ F - r
  let V := (F × EuclideanSpace ℝ (Fin r)) × EuclideanSpace ℝ (Fin d)
  let I := (Fin r ↪ Fin (finrank ℝ H)) × (Fin d ↪ Fin (finrank ℝ E))
  let C (i : I) (x : E) : E →L[ℝ] V :=
    ((fderiv ℝ G x).prod ((coordinateSelection H i.1).comp L)).prod (coordinateSelection E i.2)
  let A (i : I) := {x | Function.Bijective (C i x)}
  let U (i : I) := interior (A i)
  have hT : IsSemianalytic T := hG.isSemianalytic_restricted_rank_eq hS L r
  have hC (i : I) : AnalyticOnNhd ℝ (C i) (closure S) :=
    analyticOnNhd_stacked_linearMaps hG.analyticOnNhd_closure.fderiv _ _
  have hA (i : I) {x : E} (hx : x ∈ S) (ha : x ∈ A i) : x ∈ U i := by
    have hOpen : IsOpen {D : E →L[ℝ] V | Function.Bijective D} :=
      isOpen_setOf_bijective_continuousLinearMap
    exact mem_interior_iff_mem_nhds.mpr
      ((hC i x (subset_closure hx)).continuousAt.preimage_mem_nhds (hOpen.mem_nhds ha))
  have hchoice {x : E} (hx : x ∈ T) : ∃ i : I, x ∈ A i := by
    obtain ⟨p, q, _, hb⟩ := exists_coordinateSelections_bijective_stack
      (fderiv ℝ G x) L (hG.surjective_fderiv x hx.1) hx.2
    exact ⟨(p, q), hb⟩
  have hcover : T = ⋃ i : I, T ∩ U i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hchoice hx
      exact mem_iUnion.mpr ⟨i, hx, hA i hx.1 hi⟩
    · intro hx
      obtain ⟨_, hx, _⟩ := mem_iUnion.mp hx
      exact hx
  refine ⟨U, hcover, fun i => ⟨isOpen_interior, ?_, ?_⟩⟩
  · change IsSemianalytic (T ∩ U i)
    rcases T.eq_empty_or_nonempty with hempty | ⟨y, hy⟩
    · rw [hempty, empty_inter]
      exact isSemianalytic_empty
    obtain ⟨j, hj⟩ := hchoice hy
    have hd : finrank ℝ E = finrank ℝ V :=
      (LinearEquiv.ofBijective (C j y).toLinearMap hj).finrank_eq
    let n := finrank ℝ V
    let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [n])
    let R (x : E) := e.toContinuousLinearMap.comp (C i x)
    have hR : AnalyticOnNhd ℝ R (closure S) :=
      ((ContinuousLinearMap.compL ℝ E V _ e.toContinuousLinearMap).analyticOnNhd univ).comp
        (hC i) (mapsTo_univ _ _)
    have hRank (x : E) : finrank ℝ (R x).range = finrank ℝ (C i x).range := by
      change finrank ℝ (e.toLinearEquiv.toLinearMap.comp (C i x).toLinearMap).range = _
      rw [LinearMap.range_comp, LinearEquiv.finrank_map_eq]
    have hb (x : E) : Function.Bijective (C i x) ↔ finrank ℝ (R x).range = n := by
      rw [hRank x]
      constructor
      · intro h
        rw [(LinearMap.range_eq_top.mpr h.2 : (C i x).range = ⊤), finrank_top]
      · intro h
        have hsurj : Function.Surjective (C i x) :=
          LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq h)
        exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hsurj, hsurj⟩
    have hRankSet := isSemianalytic_rank_eq_of_analyticOnNhd isClosed_closure hS.closure hR n
    convert hT.inter hRankSet using 1
    ext x
    constructor
    · rintro ⟨hx, hxU⟩
      exact ⟨hx, subset_closure hx.1, (hb x).mp (interior_subset hxU)⟩
    · rintro ⟨hx, _, hxr⟩
      exact ⟨hx, hA i hx.1 ((hb x).mpr hxr)⟩
  · intro x hx
    have hb : Function.Bijective (C i x) := interior_subset hx.2
    refine ⟨hb, injOn_restricted_range_of_surjective_stack (fderiv ℝ G x) L _ ?_ ?_⟩
    · intro z
      obtain ⟨w, hw⟩ := hb.2 (z, 0)
      exact ⟨w, congrArg Prod.fst hw⟩
    · simpa only [finrank_euclideanSpace_fin] using hx.1.2

end RealAnalyticGeometry
