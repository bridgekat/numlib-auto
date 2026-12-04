/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SemianalyticFiberCovers
import Numlib.Analysis.Analytic.SubanalyticClosure

/-!
# Uniform preconnected fiber covers from bounded projection witnesses
-/

open Bornology Set

namespace RealAnalyticGeometry

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A uniform preconnected cover bound for the fibers of the semianalytic
witness also bounds the fibers of the projected set. -/
theorem HasBoundedSemianalyticProjection.exists_uniform_preconnected_fiber_covers
    {S : Set (E × ℝ)} (hS : HasBoundedSemianalyticProjection S) :
    ∃ n, ∀ t : ℝ, ((fun x : E => (x, t)) ⁻¹' S).HasPreconnectedCoverOfCardLE n := by
  obtain ⟨m, _, A, hbA, hA, hEq⟩ := hS
  let F := EuclideanSpace ℝ (Fin m)
  let eₗ : ((E × F) × ℝ) ≃ₗ[ℝ] ((E × ℝ) × F) := (LinearEquiv.prodAssoc ℝ E F ℝ).trans
    (((LinearEquiv.refl ℝ E).prodCongr (LinearEquiv.prodComm ℝ F ℝ)).trans
      (LinearEquiv.prodAssoc ℝ E ℝ F).symm)
  let e := eₗ.toContinuousLinearEquiv
  let B : Set ((E × F) × ℝ) := (fun z => e z) ⁻¹' A
  have hB : IsSemianalytic B := hA.preimage (e.toContinuousLinearMap.analyticOnNhd univ)
  have hbB : IsBounded B := by
    have h := e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hbA
    convert h using 1
    ext z
    constructor
    · intro hz
      exact ⟨e z, hz, e.symm_apply_apply z⟩
    · rintro ⟨w, hw, rfl⟩
      change e (e.symm w) ∈ A
      rwa [e.apply_symm_apply w]
  obtain ⟨n, hN⟩ := hB.exists_uniform_preconnected_fiber_covers_of_isBounded hbB
  refine ⟨n, fun t => ?_⟩
  have he : Prod.fst '' ((fun z : E × F => (z, t)) ⁻¹' B) =
      (fun x : E => (x, t)) ⁻¹' S := by
    ext x
    rw [mem_preimage, hEq]
    constructor
    · rintro ⟨⟨_, y⟩, hz, rfl⟩
      exact ⟨((_, t), y), hz, rfl⟩
    · rintro ⟨⟨p, y⟩, hp, heq⟩
      change p = (x, t) at heq
      subst p
      exact ⟨(x, y), hp, rfl⟩
  exact he ▸ (hN t).image continuous_fst.continuousOn

/-- Bounded subanalytic sets have uniformly bounded preconnected fiber covers. -/
theorem IsSubanalytic.exists_uniform_preconnected_fiber_covers_of_isBounded
    {S : Set (E × ℝ)} (hS : IsSubanalytic S) (hb : IsBounded S) :
    ∃ n, ∀ t : ℝ, ((fun x : E => (x, t)) ⁻¹' S).HasPreconnectedCoverOfCardLE n :=
  (hS.hasBoundedSemianalyticProjection_of_isCompact_closure
    hb.isCompact_closure).exists_uniform_preconnected_fiber_covers


/-- For a bounded subanalytic set, scalar parameters in the first
coordinate also give uniformly bounded preconnected fiber covers. -/
theorem IsSubanalytic.exists_uniform_preconnected_vertical_fiber_covers_of_isBounded
    {S : Set (ℝ × E)} (hS : IsSubanalytic S) (hb : IsBounded S) :
    ∃ n, ∀ t : ℝ, ((fun x : E => (t, x)) ⁻¹' S).HasPreconnectedCoverOfCardLE n := by
  let e := ContinuousLinearEquiv.prodComm ℝ E ℝ
  have h := hS.preimage (e.toContinuousLinearMap.analyticOnNhd univ)
  have hb' : IsBounded (e ⁻¹' S) := by
    change IsBounded (Prod.swap ⁻¹' S)
    rw [← image_swap_eq_preimage_swap]
    exact e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hb
  exact h.exists_uniform_preconnected_fiber_covers_of_isBounded hb'

end RealAnalyticGeometry
