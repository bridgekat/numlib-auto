/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PlanarCurveSelection
import Numlib.Analysis.Analytic.SubanalyticClosure

/-!
# Real images of bounded planar semianalytic sets
-/

open Bornology Filter Metric Set Topology

namespace RealAnalyticGeometry

private theorem real_image_right_interval
    {A : Set (ℝ × ℝ)} (hA : IsSemianalytic A) (hAc : IsCompact (closure A))
    {π : ℝ × ℝ → ℝ} (hπ : AnalyticOnNhd ℝ π univ) (x : ℝ) :
    ∃ b > x, Ioo x b ⊆ π '' A ∨ Ioo x b ⊆ (π '' A)ᶜ := by
  let B := A ∩ {p : ℝ × ℝ | x < π p}
  have hB : IsSemianalytic B := hA.inter (isSemianalytic_setOf_lt analyticOnNhd_const hπ)
  have hBc := hAc.of_isClosed_subset isClosed_closure (closure_mono (inter_subset_left : B ⊆ A))
  have hπc := continuousOn_univ.mp hπ.continuousOn
  by_cases hx : x ∈ closure (π '' B)
  · have hcl : closure (π '' B) ⊆ π '' closure B :=
      closure_minimal (image_mono subset_closure) (hBc.image hπc).isClosed
    obtain ⟨p, hp, hpx⟩ := hcl hx
    have hpn : p ∉ B := fun h => (show x < π p from h.2).ne' hpx
    obtain ⟨r, hr, γ, hγ, hγ₀, hmem⟩ := hB.hasAnalyticArcWithinAt hp hpn
    have hbase : (π ∘ γ) 0 = x := (congrArg π hγ₀).trans hpx
    have hb : x < π (γ r) := (hmem ⟨hr, le_rfl⟩).2
    refine ⟨π (γ r), hb, Or.inl ?_⟩
    intro y hy
    obtain ⟨t, ht, he⟩ := (intermediate_value_Icc hr.le
      (hπc.comp_continuousOn hγ.continuousOn)) ⟨hbase.symm ▸ hy.1.le, hy.2.le⟩
    have ht₀ : 0 < t := lt_of_le_of_ne ht.1 fun he₀ => hy.1.ne' (by
      rw [← he, ← he₀, hbase])
    exact ⟨γ t, (hmem ⟨ht₀, ht.2⟩).1, he⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hx)
    refine ⟨x + r, lt_add_of_pos_right _ hr, Or.inr ?_⟩
    rintro y hy ⟨p, hp, rfl⟩
    have hnear : π p ∈ ball x r := by
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      exact sub_lt_iff_lt_add.mpr (by simpa only [add_comm r x] using hy.2)
    exact hball hnear (subset_closure ⟨p, ⟨hp, hy.1⟩, rfl⟩)

private theorem semianalytic_of_sided_intervals {S : Set ℝ}
    (hR : ∀ x, ∃ r > x, Ioo x r ⊆ S ∨ Ioo x r ⊆ Sᶜ)
    (hL : ∀ x, ∃ l < x, Ioo l x ⊆ S ∨ Ioo l x ⊆ Sᶜ) :
    IsSemianalytic S := by
  classical
  intro x
  obtain ⟨r, hr, hright⟩ := hR x
  obtain ⟨l, hl, hleft⟩ := hL x
  let R := if Ioo x r ⊆ S then Ioi x else ∅
  let L := if Ioo l x ⊆ S then Iio x else ∅
  let C : Set ℝ := if x ∈ S then {x} else ∅
  have hsR : IsSemianalytic R := by
    dsimp only [R]
    split_ifs
    · exact isSemianalytic_setOf_lt analyticOnNhd_const analyticOnNhd_id
    · exact isSemianalytic_empty
  have hsL : IsSemianalytic L := by
    dsimp only [L]
    split_ifs
    · exact isSemianalytic_setOf_lt analyticOnNhd_id analyticOnNhd_const
    · exact isSemianalytic_empty
  have hsC : IsSemianalytic C := by
    dsimp only [C]
    split_ifs
    · simpa only [← ofPred_eq_eq_singleton] using
        isSemianalytic_setOf_eq (analyticOnNhd_id (s := (univ : Set ℝ))) analyticOnNhd_const
    · exact isSemianalytic_empty
  obtain ⟨V, hV, hxV, p, hp, he⟩ := ((hsR.union hsL).union hsC) x
  let U := V ∩ Ioo l r
  have hUV : U ⊆ V := inter_subset_left
  let q := p.image (fun D => D ∩ U)
  have hlocal : S ∩ U = (R ∪ L ∪ C) ∩ U := by
    ext y
    by_cases hy : y ∈ U
    · suffices y ∈ S ↔ y ∈ R ∪ L ∪ C from by simpa [hy] using this
      rcases lt_trichotomy y x with h | rfl | h
      · have hyL : y ∈ Ioo l x := ⟨hy.2.1, h⟩
        have hn : y ∈ S ↔ Ioo l x ⊆ S := by
          constructor
          · intro hyS
            exact hleft.elim id fun hs => False.elim (hs hyL hyS)
          · exact fun hsub => hsub hyL
        simp [R, L, C, h, h.not_gt, h.ne, hn]
      · simp [R, L, C]
      · have hyR : y ∈ Ioo x r := ⟨h, hy.2.2⟩
        have hn : y ∈ S ↔ Ioo x r ⊆ S := by
          constructor
          · intro hyS
            exact hright.elim id fun hs => False.elim (hs hyR hyS)
          · exact fun hsub => hsub hyR
        simp [R, L, C, h, h.not_gt, h.ne', hn]
    · simp [hy]
  refine ⟨U, hV.inter isOpen_Ioo, ⟨hxV, hl, hr⟩, q, ?_, ?_⟩
  · intro D hD
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨eqs, ineqs, heq, hineq, rfl⟩ := hp E hE
    refine ⟨eqs, ineqs, fun f hf => (heq f hf).mono hUV,
      fun f hf => (hineq f hf).mono hUV, ?_⟩
    ext z
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hUV h.1, h.2⟩, h.1⟩⟩
  · have hcut : (R ∪ L ∪ C) ∩ U = ((R ∪ L ∪ C) ∩ V) ∩ U := by
      rw [inter_assoc, inter_eq_right.mpr hUV]
    rw [hlocal, hcut, he]
    dsimp only [q]
    ext z
    simp only [mem_inter_iff, mem_iUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨D, hD, hz⟩, hzU⟩
      exact ⟨D ∩ U, ⟨D, hD, rfl⟩, hz, hzU⟩
    · rintro ⟨D, ⟨E, hE, rfl⟩, hz, hzU⟩
      exact ⟨⟨E, hE, hz⟩, hzU⟩

/-- The real analytic image of a bounded planar semianalytic set is semianalytic. -/
theorem IsSemianalytic.real_image_of_bounded_plane
    {A : Set (ℝ × ℝ)} (hA : IsSemianalytic A) (hAb : IsBounded A)
    {π : ℝ × ℝ → ℝ} (hπ : AnalyticOnNhd ℝ π univ) :
    IsSemianalytic (π '' A) := by
  apply semianalytic_of_sided_intervals
  · exact real_image_right_interval hA hAb.isCompact_closure hπ
  · intro x
    obtain ⟨b, hb, hside⟩ := real_image_right_interval hA
      hAb.isCompact_closure hπ.neg (-x)
    refine ⟨-b, neg_lt.mp hb, ?_⟩
    have hmem (y : ℝ) : -y ∈ (-π) '' A ↔ y ∈ π '' A := by
      simp only [mem_image, Pi.neg_apply, neg_inj]
    have hrefl (y : ℝ) (hy : y ∈ Ioo (-b) x) : -y ∈ Ioo (-x) b :=
      ⟨neg_lt_neg hy.2, (neg_lt_neg hy.1).trans_eq (neg_neg b)⟩
    rcases hside with hside | hside
    · exact Or.inl fun y hy => (hmem y).mp (hside (hrefl y hy))
    · exact Or.inr fun y hy hy' => hside (hrefl y hy) ((hmem y).mpr hy')


/-- A bounded semianalytic witness in the plane has a first projection with
a subanalytic complement in the real line. -/
theorem IsSemianalytic.isSubanalytic_compl_fst_image_plane
    {A : Set (ℝ × ℝ)} (hA : IsSemianalytic A) (hAb : IsBounded A) :
    IsSubanalytic (Prod.fst '' A)ᶜ :=
  (hA.real_image_of_bounded_plane hAb analyticOnNhd_fst).compl.isSubanalytic

set_option linter.unusedVariables false in
/-- The thin-image specialization retains its named empty-interior hypothesis. -/
theorem IsSemianalytic.real_image_of_emptyInterior
    {A : Set (ℝ × ℝ)} (hA : IsSemianalytic A) (hAb : IsBounded A)
    (hAint : interior A = ∅) {π : ℝ × ℝ → ℝ} (hπ : AnalyticOnNhd ℝ π univ) :
    IsSemianalytic (π '' A) :=
  hA.real_image_of_bounded_plane hAb hπ

/-- The first projection from a bounded thin planar semianalytic witness
has a subanalytic complement in the real line. -/
theorem IsSemianalytic.isSubanalytic_compl_fst_image_of_emptyInterior
    {A : Set (ℝ × ℝ)} (hA : IsSemianalytic A) (hAb : IsBounded A)
    (hAint : interior A = ∅) : IsSubanalytic (Prod.fst '' A)ᶜ :=
  (hA.real_image_of_emptyInterior hAb hAint analyticOnNhd_fst).compl.isSubanalytic

end RealAnalyticGeometry
