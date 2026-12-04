/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.AnalyticRankStrata
import Numlib.Analysis.Analytic.RegularAnalyticEquations
import Numlib.Analysis.Analytic.SemianalyticSetClosure

/-!
# Rank on the tangent kernel of a regular analytic equation
-/

open Module Set

namespace LinearMap

variable {E F H : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup H] [Module ℝ H]

/-- The rank of two stacked maps is the rank of the first map plus the rank
of the second restricted to the kernel of the first. -/
theorem finrank_range_prod_eq_add_finrank_range_domRestrict_ker
    (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] H) :
    finrank ℝ (A.prod B).range = finrank ℝ A.range + finrank ℝ (B.domRestrict A.ker).range := by
  let U := (B.domRestrict A.ker).ker
  let V := (A.prod B).ker
  let ι : U →ₗ[ℝ] V :=
    (A.ker.subtype.comp U.subtype).codRestrict V fun x => by
      change (A (x : A.ker), B (x : A.ker)) = (0, 0)
      exact Prod.ext x.val.property x.property
  have hi : Function.Bijective ι := by
    constructor
    · intro x y hxy
      exact Subtype.ext (Subtype.ext (congrArg (fun p : V => (p : E)) hxy))
    · intro x
      have hx : A (x : E) = 0 ∧ B (x : E) = 0 :=
        ⟨congrArg Prod.fst x.property, congrArg Prod.snd x.property⟩
      exact ⟨⟨⟨(x : E), hx.1⟩, hx.2⟩, Subtype.ext rfl⟩
  have he : finrank ℝ U = finrank ℝ V := (LinearEquiv.ofBijective ι hi).finrank_eq
  have ha := A.finrank_range_add_finrank_ker
  have hb := (B.domRestrict A.ker).finrank_range_add_finrank_ker
  have hp := (A.prod B).finrank_range_add_finrank_ker
  change finrank ℝ (B.domRestrict A.ker).ker = finrank ℝ (A.prod B).ker at he
  omega

end LinearMap

namespace RealAnalyticGeometry

variable {E F H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- The rank of an analytic family of linear maps on the kernel of regular
analytic equations has semianalytic strata on the piece. -/
theorem RegularAnalyticEquationsOn.isSemianalytic_restricted_analytic_rank_eq
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    (hS : IsSemianalytic S) {L : E → E →L[ℝ] H}
    (hL : AnalyticOnNhd ℝ L (closure S)) (r : ℕ) :
    IsSemianalytic {x ∈ S |
      finrank ℝ ((L x).toLinearMap.domRestrict (fderiv ℝ G x).ker).range = r} := by
  let d := finrank ℝ (F × H)
  let e : (F × H) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  let R (x : E) := e.toContinuousLinearMap.comp ((fderiv ℝ G x).prod (L x))
  have hR : AnalyticOnNhd ℝ R (closure S) := by
    let C : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] (F × H) :=
      ((ContinuousLinearMap.compL ℝ E F (F × H)) (ContinuousLinearMap.inl ℝ F H))
    let C' : (E →L[ℝ] H) →L[ℝ] E →L[ℝ] (F × H) :=
      (ContinuousLinearMap.compL ℝ E H (F × H)) (ContinuousLinearMap.inr ℝ F H)
    let k (x : E) := C' (L x)
    have hDL : AnalyticOnNhd ℝ (fun x => C (fderiv ℝ G x) + k x) (closure S) :=
      ((C.analyticOnNhd univ).comp hG.analyticOnNhd_closure.fderiv (mapsTo_univ _ _)).add
        ((C'.analyticOnNhd univ).comp hL (mapsTo_univ _ _))
    have heq : (fun x => C (fderiv ℝ G x) + k x) = fun x => (fderiv ℝ G x).prod (L x) := by
      funext x
      apply ContinuousLinearMap.ext
      intro z
      change ((fderiv ℝ G x z, 0) : F × H) + (0, L x z) = (fderiv ℝ G x z, L x z)
      simp
    rw [heq] at hDL
    exact (((ContinuousLinearMap.compL ℝ E (F × H) _ e.toContinuousLinearMap).analyticOnNhd
      univ).comp hDL (mapsTo_univ _ _))
  have ht := isSemianalytic_rank_eq_of_analyticOnNhd isClosed_closure hS.closure hR
    (finrank ℝ F + r)
  have hRank (x : E) (hx : x ∈ S) : finrank ℝ (R x).range =
      finrank ℝ F + finrank ℝ ((L x).toLinearMap.domRestrict (fderiv ℝ G x).ker).range := by
    have hsurj := (LinearMap.range_eq_top.mpr (hG.surjective_fderiv x hx) :
      (fderiv ℝ G x).range = ⊤)
    have hrank := (LinearMap.finrank_range_prod_eq_add_finrank_range_domRestrict_ker
      (fderiv ℝ G x).toLinearMap (L x).toLinearMap)
    rw [show (R x).range = Submodule.map e.toLinearEquiv.toLinearMap
      ((fderiv ℝ G x).prod (L x)).range from LinearMap.range_comp _ _,
      LinearEquiv.finrank_map_eq]
    change finrank ℝ ((fderiv ℝ G x).toLinearMap.prod (L x).toLinearMap).range = _
    rw [hrank, hsurj, finrank_top]
  convert hS.inter ht using 1
  ext x
  constructor
  · rintro ⟨hx, hr⟩
    exact ⟨hx, subset_closure hx, by rw [hRank x hx, hr]⟩
  · rintro ⟨hx, _, hr⟩
    rw [hRank x hx] at hr
    exact ⟨hx, Nat.add_left_cancel hr⟩

/-- The rank of a fixed linear map on the kernel of regular analytic equations
has semianalytic strata on the piece. -/
theorem RegularAnalyticEquationsOn.isSemianalytic_restricted_rank_eq
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    (hS : IsSemianalytic S) (L : E →L[ℝ] H) (r : ℕ) :
    IsSemianalytic {x ∈ S |
      finrank ℝ (L.toLinearMap.domRestrict (fderiv ℝ G x).ker).range = r} :=
  hG.isSemianalytic_restricted_analytic_rank_eq hS
    (analyticOnNhd_const (v := L)) r

end RealAnalyticGeometry
