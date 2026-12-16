/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.EmbeddedAnalyticLocalHomeomorph
import Numlib.Analysis.Analytic.FiniteCoordinateComplements
import Numlib.Analysis.Analytic.ImmersedSemianalyticImageCover
import Numlib.Analysis.Analytic.LocalHomeomorphismFibers
import Numlib.Analysis.Analytic.RegularAnalyticTangent
import Numlib.Analysis.Analytic.SubanalyticComponents

/-!
# Immersed image pieces from regular analytic equations
-/

open Bornology Filter Module Set Topology

namespace RealAnalyticGeometry

variable {E F H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- Distinct selected coordinates can be prescribed independently. -/
theorem coordinateSelection_surjective (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (i : Fin k ↪ Fin (finrank ℝ E)) :
    Function.Surjective (coordinateSelection E i) := by
  intro y
  let b := Module.finBasis ℝ E
  let w := Function.extend i (fun j => y j) (fun _ => 0)
  refine ⟨b.equivFun.symm w, PiLp.ext fun j => ?_⟩
  rw [coordinateSelection_apply, Basis.dualBasis_apply]
  change ((b.repr (b.equivFun.symm w)) (i j) : ℝ) = y j
  rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  exact i.injective.extend_apply _ _ j

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] in
/-- The derivative of an analytic section of a linear map is injective. -/
theorem injective_fderiv_of_analytic_section
    {π : E →L[ℝ] H} {g : H → E} {u : H} (hg : AnalyticAt ℝ g u)
    (hπ : ∀ᶠ v in 𝓝 u, π (g v) = v) : Function.Injective (fderiv ℝ g u) := by
  have hd : HasFDerivAt (π ∘ g) (π.comp (fderiv ℝ g u)) u :=
    π.hasFDerivAt.comp u hg.differentiableAt.hasFDerivAt
  have hs : (π ∘ g) =ᶠ[𝓝 u] id := hπ
  have he := (hd.congr_of_eventuallyEq hs.symm).unique (hasFDerivAt_id u)
  have hInverse : Function.LeftInverse π (fderiv ℝ g u) :=
    fun v => congrArg (fun M : H →L[ℝ] H => M v) he
  exact hInverse.injective

/-- The chart dimension of a regular analytic level plus the number of
independent equation coordinates equals the ambient dimension. -/
theorem RegularAnalyticEquationsOn.chartDimension_add_finrank_eq
    {B : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn B G)
    {x : E} (hx : x ∈ B) {k : ℕ} (hchart : HasEmbeddedAnalyticChartAtWithDimension B x k) :
    k + finrank ℝ F = finrank ℝ E := by
  obtain ⟨π, g, hg, hπ, hc⟩ := hchart
  let A := fderiv ℝ G x
  have hA : A.range = ⊤ := LinearMap.range_eq_top.mpr (hG.surjective_fderiv x hx)
  have hKer : finrank ℝ A.ker = k := by
    rw [← hG.range_chart_fderiv_eq_ker_fderiv hx hg hπ hc,
      LinearMap.finrank_range_of_inj (injective_fderiv_of_analytic_section hg hπ),
      finrank_euclideanSpace_fin]
  have hDim : finrank ℝ A.range + finrank ℝ A.ker = finrank ℝ E :=
    A.toLinearMap.finrank_range_add_finrank_ker
  rw [hA, finrank_top, hKer, add_comm] at hDim
  exact hDim

/-- A bounded semianalytic set with zero-dimensional charts is finite,
so its closure has empty difference from the set. -/
theorem IsSemianalytic.finite_of_isBounded_of_zero_chartDimension
    {B : Set E} (hB : IsSemianalytic B) (hb : IsBounded B)
    (hc : ∀ x ∈ B, HasEmbeddedAnalyticChartAtWithDimension B x 0) : B.Finite := by
  have hd : IsDiscrete B := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    obtain ⟨π, g, _, _, hgraph⟩ := hc x hx
    obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.mp hgraph
    refine ⟨U, hUo, ?_⟩
    ext y
    constructor
    · rintro ⟨hyU, hyB⟩
      have he : π y = π x := PiLp.ext fun i => Fin.elim0 i
      have hgy := (hU hyU).mp hyB
      have hgx := (hU hxU).mp hx
      exact mem_singleton_iff.mpr (hgy.symm.trans ((congrArg g he).trans hgx))
    · rintro rfl
      exact ⟨hxU, hx⟩
  obtain ⟨C, hC, hEq⟩ := hB.hasFinitePreconnectedCover_of_isBounded hb
  have hf (U : Set E) (hU : U ∈ C) : U.Finite := by
    have hsub : U ⊆ B := hEq.symm ▸ subset_iUnion₂_of_subset U hU subset_rfl
    exact ((hC U hU).isDiscrete_iff_subsingleton.mp (hd.mono hsub)).finite
  rw [hEq]
  exact C.finite_toSet.biUnion hf

/-- A bijective stack with a subsingleton last coordinate stays bijective
after dropping that coordinate. -/
theorem _root_.Function.Bijective.of_prodMk_subsingleton_right
    {X Y Z : Type*} [Subsingleton Z] [Nonempty Z] {f : X → Y} {g : X → Z}
    (hf : Function.Bijective (fun x => (f x, g x))) : Function.Bijective f := by
  refine ⟨fun _ _ he => hf.1 (Prod.ext he (Subsingleton.elim _ _)), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hf.2 (y, Classical.arbitrary Z)
  exact ⟨x, congrArg Prod.fst hx⟩

/-- A linear map completing the regular equations to an invertible
derivative is a local homeomorphism on the level. -/
theorem RegularAnalyticEquationsOn.isLocalHomeomorph_domRestrict_of_bijective_stack
    {B : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn B G)
    {k : ℕ} (hchart : ∀ x ∈ B, HasEmbeddedAnalyticChartAtWithDimension B x k)
    (M : E →L[ℝ] H) (hStack : ∀ x ∈ B, Function.Bijective ((fderiv ℝ G x).prod M)) :
    IsLocalHomeomorph (B.domRestrict M) := by
  let _ := FiniteDimensional.completeSpace ℝ H
  apply isLocalHomeomorph_domRestrict_of_bijective_chart_derivative M
  intro x hx
  obtain ⟨π, g, hg, hπ, hc⟩ := hchart x hx
  let A := fderiv ℝ G x
  let D := fderiv ℝ g (π x)
  have hRange : D.range = A.ker := hG.range_chart_fderiv_eq_ker_fderiv hx hg hπ hc
  have hiD : Function.Injective D := injective_fderiv_of_analytic_section hg hπ
  have hi : Function.Injective (M.comp D) :=
    (injective_iff_map_eq_zero (M.comp D)).mpr fun w hw => by
      have hker : D w ∈ A.ker := hRange ▸ (LinearMap.mem_range_self D.toLinearMap w)
      have hD : D w = 0 :=
        (injective_iff_map_eq_zero (A.prod M)).mp (hStack x hx).1 (D w) (Prod.ext hker hw)
      exact hiD (hD.trans D.map_zero.symm)
  have hs : Function.Surjective (M.comp D) := by
    intro y
    obtain ⟨z, hz⟩ := (hStack x hx).2 (0, y)
    have hker : z ∈ A.ker := congrArg Prod.fst hz
    have hrange : z ∈ D.range := hRange.symm ▸ hker
    obtain ⟨w, rfl⟩ := hrange
    exact ⟨w, congrArg Prod.snd hz⟩
  exact ⟨k, π, g, hg, hπ, hc, hi, hs⟩

/-- When the common projection coordinates complement the regular equations,
a semianalytic piece with lower-dimensional boundary has an immersed image. -/
theorem RegularAnalyticEquationsOn.isImmersedSemianalyticImagePiece_of_bijective_stack
    {B : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn B G)
    (hB : IsSemianalytic B)
    {k : ℕ} (hchart : ∀ x ∈ B, HasEmbeddedAnalyticChartAtWithDimension B x k)
    (hfront : ∃ D : Finset (Set E), closure B \ B ⊆ ⋃ V ∈ D, V ∧
      ∀ V ∈ D, ∃ d < k, ∀ x ∈ V, HasEmbeddedAnalyticChartAtWithDimension V x d)
    (L : E →L[ℝ] H) (P : H →L[ℝ] EuclideanSpace ℝ (Fin k)) (hP : Function.Surjective P)
    (hStack : ∀ x ∈ B, Function.Bijective ((fderiv ℝ G x).prod (P.comp L))) :
    IsImmersedSemianalyticImagePiece L B k := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hEmbedded : IsEmbeddedAnalytic B := fun x hx =>
    hasEmbeddedAnalyticChartAt_iff_exists_dimension.mpr ⟨k, hchart x hx⟩
  refine ⟨hB, hEmbedded.isLocallyClosed, hchart, hfront,
    ⟨P, hP, hG.isLocalHomeomorph_domRestrict_of_bijective_stack hchart (P.comp L) hStack⟩, ?_⟩
  intro hk
  have hDim : finrank ℝ H = finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    rw [finrank_euclideanSpace_fin, hk]
  have hiP : Function.Injective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mpr hP
  apply hG.isLocalHomeomorph_domRestrict_of_bijective_stack hchart L
  intro x hx
  constructor
  · intro y z he
    apply (hStack x hx).1
    exact Prod.ext (congrArg (fun p : F × H => p.1) he)
      (congrArg (fun p : F × H => P p.2) he)
  · rintro ⟨a, b⟩
    obtain ⟨z, hz⟩ := (hStack x hx).2 (a, P b)
    have hza : fderiv ℝ G x z = a :=
      congrArg (fun p : F × EuclideanSpace ℝ (Fin k) => p.1) hz
    have hzb : L z = b := hiP (congrArg (fun p : F × EuclideanSpace ℝ (Fin k) => p.2) hz)
    exact ⟨z, Prod.ext hza hzb⟩

end RealAnalyticGeometry
