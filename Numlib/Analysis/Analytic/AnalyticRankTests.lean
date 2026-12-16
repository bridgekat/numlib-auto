/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.AnalyticCoordinatePatches

/-!
# Nonnegative analytic tests for restricted rank and bijectivity
-/

open Module Set

namespace RealAnalyticGeometry

variable {X E F H : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- The analytic test for rank is independent of the choice of norm on the
finite-dimensional target. -/
theorem exists_analyticOnNhd_rank_test_normed {T : Set X} {A : X → E →L[ℝ] F}
    (hA : AnalyticOnNhd ℝ A T) (r : ℕ) :
    ∃ g : X → ℝ, AnalyticOnNhd ℝ g T ∧ (∀ x, 0 ≤ g x) ∧
      ∀ x, 0 < g x ↔ r ≤ finrank ℝ (A x).range := by
  let d := finrank ℝ F
  let e : F ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  let B (x : X) := e.toContinuousLinearMap.comp (A x)
  have hB : AnalyticOnNhd ℝ B T :=
    ((ContinuousLinearMap.compL ℝ E F _ e.toContinuousLinearMap).analyticOnNhd univ).comp
      hA (mapsTo_univ _ _)
  obtain ⟨g, hg, hnonneg, hr⟩ := exists_analyticOnNhd_rank_test hB r
  refine ⟨g, hg, hnonneg, fun x => ?_⟩
  rw [hr x]
  change r ≤ finrank ℝ (e.toLinearEquiv.toLinearMap.comp (A x).toLinearMap).range ↔ _
  rw [LinearMap.range_comp, LinearEquiv.finrank_map_eq]

/-- In equal dimensions, an analytic nonnegative function can test whether a
linear operator in an analytic family is invertible. -/
theorem exists_analyticOnNhd_bijectivity_test {T : Set X} {A : X → E →L[ℝ] F}
    (hA : AnalyticOnNhd ℝ A T) (hd : finrank ℝ E = finrank ℝ F) :
    ∃ g : X → ℝ, AnalyticOnNhd ℝ g T ∧ (∀ x, 0 ≤ g x) ∧
      ∀ x, 0 < g x ↔ Function.Bijective (A x) := by
  obtain ⟨g, hg, hnonneg, htest⟩ := exists_analyticOnNhd_rank_test_normed hA (finrank ℝ F)
  refine ⟨g, hg, hnonneg, fun x => ?_⟩
  rw [htest x]
  constructor
  · intro hx
    have hs : Function.Surjective (A x) := LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hx))
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩
  · intro hx
    rw [show (A x).range = ⊤ from LinearMap.range_eq_top.mpr hx.2, finrank_top]

/-- On a regular analytic level, restricted rank at least a specified value
is detected by a nonnegative analytic function on the closure. -/
theorem RegularAnalyticEquationsOn.exists_analyticOnNhd_restricted_rank_test
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    (L : E →L[ℝ] H) (r : ℕ) :
    ∃ g : E → ℝ, AnalyticOnNhd ℝ g (closure S) ∧ (∀ x, 0 ≤ g x) ∧
      ∀ x ∈ S, 0 < g x ↔ r ≤ finrank ℝ (L.toLinearMap.domRestrict (fderiv ℝ G x).ker).range := by
  let _ := FiniteDimensional.completeSpace ℝ F
  let V := F × H
  let C : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] V :=
    (ContinuousLinearMap.compL ℝ E F V) (ContinuousLinearMap.inl ℝ F H)
  let B := (ContinuousLinearMap.inr ℝ F H).comp L
  have hA : AnalyticOnNhd ℝ (fun x => (fderiv ℝ G x).prod L) (closure S) := by
    have h := ((C.analyticOnNhd univ).comp hG.analyticOnNhd_closure.fderiv (mapsTo_univ _ _)).add
      (analyticOnNhd_const (v := B))
    convert h using 1
    funext x
    apply ContinuousLinearMap.ext
    intro y
    change (fderiv ℝ G x y, L y) = (fderiv ℝ G x y, (0 : H)) + (0, L y)
    simp
  obtain ⟨g, hg, hnonneg, htest⟩ :=
    exists_analyticOnNhd_rank_test_normed hA (finrank ℝ F + r)
  refine ⟨g, hg, hnonneg, fun x hx => ?_⟩
  rw [htest x]
  have hs : (fderiv ℝ G x).range = ⊤ := LinearMap.range_eq_top.mpr (hG.surjective_fderiv x hx)
  change finrank ℝ F + r ≤ finrank ℝ ((fderiv ℝ G x).toLinearMap.prod L.toLinearMap).range ↔ _
  rw [LinearMap.finrank_range_prod_eq_add_finrank_range_domRestrict_ker, hs, finrank_top]
  exact Nat.add_le_add_iff_left

end RealAnalyticGeometry
