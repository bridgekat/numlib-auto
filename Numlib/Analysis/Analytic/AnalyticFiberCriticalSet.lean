/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.RestrictedDerivativeRanks

/-!
# Critical points along fibers of regular analytic pieces
-/

open Module Set

namespace RealAnalyticGeometry

variable {E F H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- Points where the differential of a function vanishes on the tangent
kernel of a system of equations and a projection. -/
def analyticFiberCriticalSet (S : Set E) (G : E → F) (L : E →L[ℝ] H) (g : E → ℝ) : Set E :=
  {x ∈ S | ∀ v : E, fderiv ℝ G x v = 0 → L v = 0 → fderiv ℝ g x v = 0}

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
private theorem finrank_range_prod_domRestrict_eq_iff
    (D : E →L[ℝ] F) (A : E →L[ℝ] H) (B : E →L[ℝ] ℝ) :
    finrank ℝ ((A.prod B).toLinearMap.domRestrict D.ker).range =
      finrank ℝ (A.toLinearMap.domRestrict D.ker).range ↔
    ∀ v : E, D v = 0 → A v = 0 → B v = 0 := by
  let a := A.toLinearMap.domRestrict D.ker
  let b := B.toLinearMap.domRestrict D.ker
  change finrank ℝ (a.prod b).range = finrank ℝ a.range ↔ _
  rw [LinearMap.finrank_range_prod_eq_add_finrank_range_domRestrict_ker]
  simp only [Nat.add_eq_left, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro hz v hD hA
    exact congrArg (fun f : a.ker →ₗ[ℝ] ℝ => f ⟨⟨v, hD⟩, hA⟩) hz
  · intro hz
    ext v
    exact hz v.val.val v.val.property v.property

/-- Regular equations and analyticity on the closure make the critical points
of a scalar function along projection fibers semianalytic. -/
theorem RegularAnalyticEquationsOn.isSemianalytic_analyticFiberCriticalSet
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    (hS : IsSemianalytic S) (L : E →L[ℝ] H)
    {g : E → ℝ} (hg : AnalyticOnNhd ℝ g (closure S)) :
    IsSemianalytic (analyticFiberCriticalSet S G L g) := by
  let D (x : E) := L.prod (fderiv ℝ g x)
  let C : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] (H × ℝ) :=
    (ContinuousLinearMap.compL ℝ E ℝ (H × ℝ)) (ContinuousLinearMap.inr ℝ H ℝ)
  have hD : AnalyticOnNhd ℝ D (closure S) := by
    have he : D = fun x => (ContinuousLinearMap.inl ℝ H ℝ).comp L + C (fderiv ℝ g x) := by
      funext x
      apply ContinuousLinearMap.ext
      intro z
      change (L z, fderiv ℝ g x z) = (L z, (0 : ℝ)) + (0, fderiv ℝ g x z)
      simp
    rw [he]
    exact analyticOnNhd_const.add ((C.analyticOnNhd univ).comp hg.fderiv (mapsTo_univ _ _))
  let U (r : ℕ) :=
    {x ∈ S | finrank ℝ ((D x).toLinearMap.domRestrict (fderiv ℝ G x).ker).range = r} ∩
    {x ∈ S | finrank ℝ (L.toLinearMap.domRestrict (fderiv ℝ G x).ker).range = r}
  have he : analyticFiberCriticalSet S G L g =
      ⋃ r ∈ Finset.range (finrank ℝ E + 1), U r := by
    ext x
    constructor
    · rintro ⟨hx, hr⟩
      let r := finrank ℝ (L.toLinearMap.domRestrict (fderiv ℝ G x).ker).range
      have hb : r ≤ finrank ℝ E :=
        (LinearMap.finrank_range_le _).trans (Submodule.finrank_le _)
      exact mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hb),
        ⟨hx, (finrank_range_prod_domRestrict_eq_iff (fderiv ℝ G x) L (fderiv ℝ g x)).mpr hr⟩,
        ⟨hx, rfl⟩⟩
    · intro hx
      obtain ⟨r, _, ⟨hx, h₁⟩, _, h₂⟩ := mem_iUnion₂.mp hx
      exact ⟨hx, (finrank_range_prod_domRestrict_eq_iff (fderiv ℝ G x) L
        (fderiv ℝ g x)).mp (h₁.trans h₂.symm)⟩
  rw [he]
  exact IsSemianalytic.biUnion_finset fun r _ =>
    (hG.isSemianalytic_restricted_analytic_rank_eq hS hD r).inter
      (hG.isSemianalytic_restricted_rank_eq hS L r)

end RealAnalyticGeometry
