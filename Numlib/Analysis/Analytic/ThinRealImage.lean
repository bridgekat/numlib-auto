/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.FiniteDimensionalCurveSelection
import Numlib.Analysis.Analytic.SubanalyticClosure

/-!
# Real images of semianalytic sets
-/

open Bornology Filter Metric Set Topology

namespace RealAnalyticGeometry

private theorem real_image_right_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hA : IsSemianalytic A) (hAc : IsCompact (closure A))
    {π : E → ℝ} (hπ : AnalyticOnNhd ℝ π univ)
    (hselect : ∀ {B : Set E} {p : E}, IsSemianalytic B → p ∈ closure B → p ∉ B →
      HasAnalyticArcWithinAt B p) (x : ℝ) :
    ∃ b > x, Ioo x b ⊆ π '' A ∨ Ioo x b ⊆ (π '' A)ᶜ := by
  let B := A ∩ {p : E | x < π p}
  have hB : IsSemianalytic B := hA.inter (isSemianalytic_setOf_lt analyticOnNhd_const hπ)
  have hBc := hAc.of_isClosed_subset isClosed_closure (closure_mono (inter_subset_left : B ⊆ A))
  have hπc := continuousOn_univ.mp hπ.continuousOn
  by_cases hx : x ∈ closure (π '' B)
  · have hcl : closure (π '' B) ⊆ π '' closure B :=
      closure_minimal (image_mono subset_closure) (hBc.image hπc).isClosed
    obtain ⟨p, hp, hpx⟩ := hcl hx
    have hpn : p ∉ B := fun h => (show x < π p from h.2).ne' hpx
    obtain ⟨r, hr, γ, hγ, hγ₀, hmem⟩ := hselect hB hp hpn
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
  apply IsSemianalytic.of_locally_eq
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
  let U := Ioo l r
  have hlocal : S ∩ U = (R ∪ L ∪ C) ∩ U := by
    ext y
    by_cases hy : y ∈ U
    · suffices y ∈ S ↔ y ∈ R ∪ L ∪ C from by simpa [hy] using this
      rcases lt_trichotomy y x with h | rfl | h
      · have hyL : y ∈ Ioo l x := ⟨hy.1, h⟩
        have hn : y ∈ S ↔ Ioo l x ⊆ S := by
          constructor
          · intro hyS
            exact hleft.elim id fun hs => False.elim (hs hyL hyS)
          · exact fun hsub => hsub hyL
        simp [R, L, C, h, h.not_gt, h.ne, hn]
      · simp [R, L, C]
      · have hyR : y ∈ Ioo x r := ⟨h, hy.2⟩
        have hn : y ∈ S ↔ Ioo x r ⊆ S := by
          constructor
          · intro hyS
            exact hright.elim id fun hs => False.elim (hs hyR hyS)
          · exact fun hsub => hsub hyR
        simp [R, L, C, h, h.not_gt, h.ne', hn]
    · simp [hy]
  exact ⟨U, isOpen_Ioo, ⟨hl, hr⟩, R ∪ L ∪ C, (hsR.union hsL).union hsC, hlocal⟩

/-- In a space with semianalytic curve selection, the real analytic image of a
semianalytic set with compact closure is semianalytic. -/
theorem IsSemianalytic.real_image_of_compact_closure_of_curve_selection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hA : IsSemianalytic A) (hAc : IsCompact (closure A))
    {π : E → ℝ} (hπ : AnalyticOnNhd ℝ π univ)
    (hselect : ∀ {B : Set E} {p : E}, IsSemianalytic B → p ∈ closure B → p ∉ B →
      HasAnalyticArcWithinAt B p) :
    IsSemianalytic (π '' A) := by
  apply semianalytic_of_sided_intervals
  · exact real_image_right_interval hA hAc hπ hselect
  · intro x
    obtain ⟨b, hb, hside⟩ := real_image_right_interval hA hAc hπ.neg hselect (-x)
    refine ⟨-b, neg_lt.mp hb, ?_⟩
    have hmem (y : ℝ) : -y ∈ (-π) '' A ↔ y ∈ π '' A := by
      simp only [mem_image, Pi.neg_apply, neg_inj]
    have hrefl (y : ℝ) (hy : y ∈ Ioo (-b) x) : -y ∈ Ioo (-x) b :=
      ⟨neg_lt_neg hy.2, (neg_lt_neg hy.1).trans_eq (neg_neg b)⟩
    rcases hside with hside | hside
    · exact Or.inl fun y hy => (hmem y).mp (hside (hrefl y hy))
    · exact Or.inr fun y hy hy' => hside (hrefl y hy) ((hmem y).mpr hy')

/-- The real analytic image of a bounded semianalytic set in a finite-dimensional
real normed space is semianalytic. -/
theorem IsSemianalytic.real_image_of_bounded_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set E} (hA : IsSemianalytic A) (hAb : IsBounded A)
    {π : E → ℝ} (hπ : AnalyticOnNhd ℝ π univ) :
    IsSemianalytic (π '' A) :=
  hA.real_image_of_compact_closure_of_curve_selection hAb.isCompact_closure hπ
    (fun hB hcl hmiss ↦ hB.hasAnalyticArcWithinAt_finiteDimensional hcl hmiss)

/-- The real analytic image of a bounded planar semianalytic set is semianalytic. -/
theorem IsSemianalytic.real_image_of_bounded_plane
    {A : Set (ℝ × ℝ)} (hA : IsSemianalytic A) (hAb : IsBounded A)
    {π : ℝ × ℝ → ℝ} (hπ : AnalyticOnNhd ℝ π univ) :
    IsSemianalytic (π '' A) :=
  hA.real_image_of_bounded_finiteDimensional hAb hπ

/-- A bounded semianalytic witness in the plane has a first projection with
a subanalytic complement in the real line. -/
theorem IsSemianalytic.isSubanalytic_compl_fst_image_plane
    {A : Set (ℝ × ℝ)} (hA : IsSemianalytic A) (hAb : IsBounded A) :
    IsSubanalytic (Prod.fst '' A)ᶜ :=
  (hA.real_image_of_bounded_plane hAb analyticOnNhd_fst).compl.isSubanalytic

/-- A real set given locally by bounded semianalytic witnesses with one
real auxiliary coordinate is semianalytic. -/
theorem isSemianalytic_of_local_bounded_plane_projections {S : Set ℝ}
    (hS : ∀ x : ℝ, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      ∃ A : Set (ℝ × ℝ), IsBounded A ∧ IsSemianalytic A ∧ S ∩ U = Prod.fst '' A) :
    IsSemianalytic S := by
  apply IsSemianalytic.of_locally_eq
  intro x
  obtain ⟨U, hU, hxU, A, hAb, hA, he⟩ := hS x
  have hsub : Prod.fst '' A ⊆ U := fun y hy => (he.symm ▸ hy).2
  exact ⟨U, hU, hxU, Prod.fst '' A, hA.real_image_of_bounded_plane hAb analyticOnNhd_fst,
    he.trans (inter_eq_left.mpr hsub).symm⟩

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

/-- Every subanalytic subset of the real line is semianalytic. -/
theorem IsSubanalytic.isSemianalytic_real {S : Set ℝ} (hS : IsSubanalytic S) :
    IsSemianalytic S := by
  apply IsSemianalytic.of_locally_eq
  intro x
  obtain ⟨U, hU, hxU, _, _, A, hAb, hA, he⟩ := hS x
  have hsub : Prod.fst '' A ⊆ U := fun y hy ↦ (he.symm ▸ hy).2
  have hs : IsSemianalytic (Prod.fst '' A) :=
    hA.real_image_of_bounded_finiteDimensional hAb analyticOnNhd_fst
  exact ⟨U, hU, hxU, Prod.fst '' A, hs, he.trans (inter_eq_left.mpr hsub).symm⟩

/-- Subanalyticity and semianalyticity coincide on the real line. -/
theorem isSubanalytic_iff_isSemianalytic_real {S : Set ℝ} :
    IsSubanalytic S ↔ IsSemianalytic S :=
  ⟨IsSubanalytic.isSemianalytic_real, IsSemianalytic.isSubanalytic⟩

/-- The complement of any subanalytic subset of the real line is subanalytic. -/
theorem IsSubanalytic.compl_real {S : Set ℝ} (hS : IsSubanalytic S) : IsSubanalytic Sᶜ :=
  hS.isSemianalytic_real.compl.isSubanalytic

end RealAnalyticGeometry
