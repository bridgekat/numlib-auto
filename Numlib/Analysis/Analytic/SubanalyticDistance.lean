/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticGraphs

/-!
# Bounded subanalytic descriptions of distance graphs
-/

open Bornology Metric Set

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Distances to a nonempty closed subanalytic set have a subanalytic graph
if complements of bounded subanalytic sets are subanalytic. Convexity is
unnecessary because the distance is attained in finite dimensions. -/
theorem isSubanalytic_graph_infDist_of_bounded_complement {S : Set E}
    (hne : S.Nonempty) (hcl : IsClosed S) (hs : IsSubanalytic S)
    (hcomp : ∀ Q : Set (E × ℝ), IsBounded Q → IsSubanalytic Q → IsSubanalytic Qᶜ) :
    IsSubanalytic (range (fun x ↦ (x, infDist x S))) := by
  let G := range (fun x ↦ (x, infDist x S))
  intro z
  obtain ⟨U, hU, hzU, -, hUb, hUs⟩ := exists_bounded_semianalytic_nhds_subset
    (isOpen_univ : IsOpen (univ : Set (E × ℝ))) (mem_univ z)
  obtain ⟨R, hR⟩ := hUb.exists_norm_le
  let B := ball (0 : E) (2 * R + 1)
  let X (p : (E × ℝ) × E) := p.1.1
  let t (p : (E × ℝ) × E) := p.1.2
  let C (p : (E × ℝ) × E) := p.2
  let L := U ×ˢ (S ∩ B)
  let EqDist := L ∩ {p : (E × ℝ) × E | 0 ≤ t p} ∩
    {p : (E × ℝ) × E | ‖X p - C p‖ ^ 2 = (t p) ^ 2}
  let LtDist := L ∩ {p : (E × ℝ) × E | ‖X p - C p‖ ^ 2 < (t p) ^ 2}
  have hX : AnalyticOnNhd ℝ X univ :=
    analyticOnNhd_fst.comp analyticOnNhd_fst (mapsTo_univ _ _)
  have ht : AnalyticOnNhd ℝ t univ :=
    analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _)
  have hC : AnalyticOnNhd ℝ C univ := analyticOnNhd_snd
  have hdist := analyticOnNhd_norm_sq.comp (hX.sub hC) (mapsTo_univ _ _)
  have htSq : AnalyticOnNhd ℝ (fun p ↦ (t p) ^ 2) univ := ht.pow 2
  have hLs : IsSubanalytic L :=
    hUs.isSubanalytic.prod (hs.inter (isSemianalytic_ball _ _).isSubanalytic)
  have hLb : IsBounded L :=
    (hUb.prod (isBounded_ball (x := (0 : E)) (r := 2 * R + 1))).subset
      (fun _ hp ↦ ⟨hp.1, hp.2.2⟩)
  have hEq : IsSubanalytic EqDist :=
    (hLs.inter (isSemianalytic_setOf_le analyticOnNhd_const ht).isSubanalytic).inter
      (isSemianalytic_setOf_eq hdist htSq).isSubanalytic
  have hLt : IsSubanalytic LtDist :=
    hLs.inter (isSemianalytic_setOf_lt hdist htSq).isSubanalytic
  have hEqB := hLb.subset (show EqDist ⊆ L from fun _ hp ↦ hp.1.1)
  have hLtB := hLb.subset (show LtDist ⊆ L from inter_subset_left)
  have hfinite := hEq.image_fst_of_isCompact_closure hEqB.isCompact_closure
  have hgraph := hfinite.inter_compl_projection_of_complement hLt hLtB hcomp
  have hwB {p : E × ℝ} (hp : p ∈ U) {w : E} (hw : dist p.1 w ≤ p.2) : w ∈ B := by
    have hpR : max ‖p.1‖ ‖p.2‖ ≤ R := hR p hp
    obtain ⟨hx, ht⟩ := max_le_iff.mp hpR
    have hb : ‖w‖ ≤ ‖p.1 - w‖ + ‖p.1‖ := by
      simpa only [sub_sub_cancel, add_comm] using norm_sub_le p.1 (p.1 - w)
    have htR : p.2 ≤ R := (le_abs_self p.2).trans (by simpa only [Real.norm_eq_abs] using ht)
    rw [dist_eq_norm] at hw
    rw [show B = ball (0 : E) (2 * R + 1) from rfl, mem_ball, dist_zero_right]
    linarith only [hx, hw, hb, htR]
  refine (hgraph z).congr_on_open hU hzU ?_
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, hxU⟩
    obtain ⟨w, hw, hwEq⟩ := hcl.exists_infDist_eq_dist hne x
    have hwDist : ‖x - w‖ = infDist x S := by simpa only [dist_eq_norm] using hwEq.symm
    have hd2 : ‖x - w‖ ^ 2 = infDist x S ^ 2 := by rw [hwDist]
    refine ⟨⟨⟨((x, infDist x S), w),
      ⟨⟨⟨hxU, hw, hwB hxU hwEq.ge⟩, infDist_nonneg⟩, hd2⟩, rfl⟩,
      ?_⟩, hxU⟩
    rintro ⟨⟨p, y⟩, hpy, he⟩
    change p = (x, infDist x S) at he
    subst p
    have hle : infDist x S ≤ ‖x - y‖ := by
      simpa only [dist_eq_norm] using infDist_le_dist_of_mem hpy.1.2.1
    exact (not_lt_of_ge (pow_le_pow_left₀ infDist_nonneg hle 2)) hpy.2
  · rintro ⟨⟨⟨⟨q, w⟩, hw, he⟩, hn⟩, hpU⟩
    change q = p at he
    subst q
    have ht0 : 0 ≤ p.2 := hw.1.2
    have heq : dist p.1 w = p.2 := by
      rw [dist_eq_norm]
      exact (sq_eq_sq₀ (norm_nonneg _) ht0).mp hw.2
    have hle : p.2 ≤ infDist p.1 S := (le_infDist hne).mpr fun y hy ↦ by
      by_contra! hlt
      have hB := hwB hpU hlt.le
      have hlt' : ‖p.1 - y‖ < p.2 := by simpa only [dist_eq_norm] using hlt
      exact hn ⟨(p, y), ⟨⟨hpU, hy, hB⟩,
        (sq_lt_sq₀ (norm_nonneg _) ht0).mpr hlt'⟩, rfl⟩
    have hup : infDist p.1 S ≤ p.2 := heq ▸ infDist_le_dist_of_mem hw.1.1.2.1
    exact ⟨⟨p.1, Prod.ext rfl (le_antisymm hup hle)⟩, hpU⟩

end RealAnalyticGeometry
