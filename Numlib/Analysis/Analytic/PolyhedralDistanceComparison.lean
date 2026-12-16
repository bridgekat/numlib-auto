/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PolyhedralSemianalytic
import Numlib.Analysis.Analytic.SubanalyticClosure
import Numlib.Analysis.InnerProductSpace.Projection.Polyhedral

/-!
# A subanalytic squared distance profile for a polyhedral fiber
-/

open ConvexAnalysis Metric Set

namespace RealAnalyticGeometry

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]

private theorem semianalytic_univ_of_normedSpace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsSemianalytic (univ : Set X) := by
  simpa using isSemianalytic_setOf_eq
    (analyticOnNhd_const (v := (0 : ℝ)) (s := (univ : Set X)))
    (analyticOnNhd_const (v := (0 : ℝ)))

/-- On a compact semianalytic domain, the sum of the squared primal
distance and squared distance to a nonempty polyhedral fiber has a
subanalytic graph. The polyhedral projector supplies the distance
witness without a complementation assumption. -/
theorem isSubanalytic_graphOn_primalDistanceSq_add_infDistSq
    {T : Set (E × M)} (hT : IsCompact T) (hs : IsSemianalytic T)
    {A : Set M} (hA : Polyhedral A) (hne : A.Nonempty) (a : E) :
    IsSubanalytic (T.graphOn fun z => ‖z.1 - a‖ ^ 2 + infDist z.2 A ^ 2) := by
  let := FiniteDimensional.completeSpace ℝ M
  let p := bestApprox A
  let d (z : E × M) := ‖z.1 - a‖ ^ 2 + infDist z.2 A ^ 2
  let q (w : ((E × M) × ℝ) × M) := (w.1.1.2, w.2)
  let d' (w : ((E × M) × ℝ) × M) := ‖w.1.1.1 - a‖ ^ 2 + ‖w.1.1.2 - w.2‖ ^ 2
  let W := (T ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set M) ∩
    q ⁻¹' (range fun u => (u, p u)) ∩ {w | d' w = w.1.2}
  have hp := hA.isPiecewiseAffine_bestApprox hne
  have hq : AnalyticOnNhd ℝ q univ := by
    exact ((analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _)).comp
      analyticOnNhd_fst (mapsTo_univ _ _)).prod analyticOnNhd_snd
  have hx : AnalyticOnNhd ℝ (fun w : ((E × M) × ℝ) × M => w.1.1.1) univ :=
    (analyticOnNhd_fst.comp analyticOnNhd_fst (mapsTo_univ _ _)).comp
      analyticOnNhd_fst (mapsTo_univ _ _)
  have hu : AnalyticOnNhd ℝ (fun w : ((E × M) × ℝ) × M => w.1.1.2) univ :=
    (analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _)).comp
      analyticOnNhd_fst (mapsTo_univ _ _)
  have hh : AnalyticOnNhd ℝ d' univ :=
    (analyticOnNhd_norm_sq.comp (hx.sub analyticOnNhd_const) (mapsTo_univ _ _)).add
      (analyticOnNhd_norm_sq.comp (hu.sub analyticOnNhd_snd) (mapsTo_univ _ _))
  have ht : AnalyticOnNhd ℝ (fun w : ((E × M) × ℝ) × M => w.1.2) univ :=
    analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _)
  have hbase : IsSemianalytic ((T ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set M)) :=
    (hs.prod semianalytic_univ_of_normedSpace).prod semianalytic_univ_of_normedSpace
  have hWs : IsSemianalytic W :=
    (hbase.inter (hp.isSemianalytic_graph.preimage hq)).inter (isSemianalytic_setOf_eq hh ht)
  have hd (z : E × M) : d' ((z, d z), p z.2) = d z := by
    change ‖z.1 - a‖ ^ 2 + ‖z.2 - p z.2‖ ^ 2 = _
    rw [(isBestApprox_bestApprox_of_isClosed hne hA.isClosed hA.convex z.2).norm_sub_eq_infDist]
  have hW : W = (fun z => ((z, d z), p z.2)) '' T := by
    ext ⟨⟨z, t⟩, b⟩
    constructor
    · rintro ⟨⟨⟨⟨hz, _⟩, _⟩, ⟨v, hv⟩⟩, ht⟩
      change (v, p v) = (z.2, b) at hv
      have he : p z.2 = b := by
        have hv' : v = z.2 := congrArg Prod.fst hv
        rw [← hv']
        exact congrArg Prod.snd hv
      subst b
      have ht' : d z = t := (hd z).symm.trans ht
      refine ⟨z, hz, ?_⟩
      change ((z, d z), p z.2) = _
      rw [ht']
    · rintro ⟨z, hz, he⟩
      rw [← he]
      exact ⟨⟨⟨⟨hz, mem_univ _⟩, mem_univ _⟩, ⟨z.2, rfl⟩⟩, hd z⟩
  have hdC : Continuous d :=
    ((continuous_fst.sub continuous_const).norm.pow 2).add
      (((continuous_infDist_pt A).comp continuous_snd).pow 2)
  have hWc : IsCompact W := by
    rw [hW]
    exact hT.image ((continuous_id.prodMk hdC).prodMk (hp.1.comp continuous_snd))
  have hproj := hWs.isSubanalytic.image_fst_of_isCompact_closure
    (by rw [hWc.isClosed.closure_eq]; exact hWc)
  rw [hW, image_image] at hproj
  exact hproj

end RealAnalyticGeometry
