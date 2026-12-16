/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticGraphs
import Numlib.Analysis.InnerProductSpace.Projection.Convex

/-!
# Bounded subanalytic descriptions of projector graphs
-/

open Bornology Metric Set

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The projector onto a nonempty closed convex subanalytic set has a subanalytic
graph if bounded subanalytic subsets of the product admit subanalytic complements.
Near each candidate pair all strictly closer points lie in a bounded ball. -/
theorem isSubanalytic_graph_bestApprox_of_bounded_complement {S : Set E} (hne : S.Nonempty)
    (hcl : IsClosed S) (hcv : Convex ℝ S) (hs : IsSubanalytic S)
    (hcomp : ∀ Q : Set (E × E), IsBounded Q → IsSubanalytic Q → IsSubanalytic Qᶜ) :
    IsSubanalytic (range (fun x ↦ (x, bestApprox S x))) := by
  let := FiniteDimensional.completeSpace ℝ E
  let G := range (fun x ↦ (x, bestApprox S x))
  intro z
  obtain ⟨U, hU, hzU, -, hUb, hUs⟩ := exists_bounded_semianalytic_nhds_subset
    (isOpen_univ : IsOpen (univ : Set (E × E))) (mem_univ z)
  obtain ⟨R, hR⟩ := hUb.exists_norm_le
  let B := ball (0 : E) (3 * R + 1)
  let X (p : (E × E) × E) := p.1.1
  let Y (p : (E × E) × E) := p.1.2
  let C (p : (E × E) × E) := p.2
  let W := {p : (E × E) × E | ‖X p - C p‖ ^ 2 < ‖X p - Y p‖ ^ 2}
  let A := (U ×ˢ (S ∩ B)) ∩ W
  have hX : AnalyticOnNhd ℝ X univ :=
    analyticOnNhd_fst.comp analyticOnNhd_fst (mapsTo_univ _ _)
  have hY : AnalyticOnNhd ℝ Y univ :=
    analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _)
  have hC : AnalyticOnNhd ℝ C univ := analyticOnNhd_snd
  have hW : IsSubanalytic W := (isSemianalytic_setOf_lt
    (analyticOnNhd_norm_sq.comp (hX.sub hC) (mapsTo_univ _ _))
    (analyticOnNhd_norm_sq.comp (hX.sub hY) (mapsTo_univ _ _))).isSubanalytic
  have hA : IsSubanalytic A := (hUs.isSubanalytic.prod
    (hs.inter (isSemianalytic_ball _ _).isSubanalytic)).inter hW
  have hAb : IsBounded A := (hUb.prod (isBounded_ball (x := (0 : E)) (r := 3 * R + 1))).subset
    (fun _ hp ↦ ⟨hp.1.1, hp.1.2.2⟩)
  have hUniv : IsSemianalytic (univ : Set E) := by
    simpa using isSemianalytic_setOf_eq
      (analyticOnNhd_const (v := (0 : ℝ)) (s := (univ : Set E)))
      (analyticOnNhd_const (v := (0 : ℝ)))
  have hgraph := (hUniv.isSubanalytic.prod hs).inter_compl_projection_of_complement hA hAb hcomp
  refine (hgraph z).congr_on_open hU hzU ?_
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, hxU⟩
    have hp := isBestApprox_bestApprox_of_isClosed hne hcl hcv x
    refine ⟨⟨⟨mem_univ _, hp.1⟩, ?_⟩, hxU⟩
    rintro ⟨⟨q, w⟩, hqw, he⟩
    change q = (x, bestApprox S x) at he
    subst q
    exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) (hp.2 w hqw.1.2.1) 2)) hqw.2
  · rintro ⟨⟨hpS, hp⟩, hpU⟩
    have hbest : IsBestApprox S p.1 p.2 := by
      refine ⟨hpS.2, fun w hw ↦ ?_⟩
      by_contra! hlt
      have hb : max ‖p.1‖ ‖p.2‖ ≤ R := hR p hpU
      obtain ⟨hleft, hright⟩ := max_le_iff.mp hb
      have hwR : ‖w‖ ≤ ‖p.1 - w‖ + ‖p.1‖ := by
        simpa only [sub_sub_cancel, add_comm] using norm_sub_le p.1 (p.1 - w)
      have hwB : w ∈ B := by
        rw [show B = ball (0 : E) (3 * R + 1) from rfl, mem_ball, dist_zero_right]
        linarith only [hwR, hlt, norm_sub_le p.1 p.2, hleft, hright]
      exact hp ⟨(p, w), ⟨⟨hpU, hw, hwB⟩,
        (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hlt⟩, rfl⟩
    exact ⟨⟨p.1, Prod.ext rfl (hbest.bestApprox_eq hcv)⟩, hpU⟩


end RealAnalyticGeometry
