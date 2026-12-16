/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Data.Set.Card
import Numlib.Analysis.Analytic.CompactCurveImages
import Numlib.Analysis.Analytic.SubanalyticArcReduction
import Numlib.Analysis.Analytic.ThinRealImage

/-!
# Analytic arc traces from finite scalar fibers
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

/-- An analytic scalar function strictly greater than its value at zero on the right
is strictly increasing on a small right closed interval. -/
theorem exists_strictMonoOn_of_analyticAt_of_eventually_right_gt {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hgt : ∀ᶠ t in 𝓝[>] 0, f 0 < f t) :
    ∃ ε > (0 : ℝ), StrictMonoOn f (Icc 0 ε) := by
  have hgt' := eventually_nhdsWithin_iff.mp hgt
  obtain ⟨r, hr, hloc⟩ := Metric.eventually_nhds_iff.mp (hf.eventually_analyticAt.and hgt')
  let hAna (t : ℝ) (ht : t ∈ Icc 0 (r / 2)) : AnalyticAt ℝ f t :=
    (hloc (by simpa only [Real.dist_0_eq_abs, abs_of_nonneg ht.1] using
      ht.2.trans_lt (half_lt_self hr))).1
  have hM {t : ℝ} (ht : t ∈ Ioc 0 (r / 2)) : ∃ c ∈ Ioo 0 t, 0 < deriv f c := by
    have hfa : AnalyticOnNhd ℝ f (Icc 0 t) := fun u hu => hAna u ⟨hu.1, hu.2.trans ht.2⟩
    obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope f ht.1 hfa.continuousOn
      (hfa.differentiableOn.mono Ioo_subset_Icc_self)
    have hdist : dist t 0 < r := by
      rw [Real.dist_0_eq_abs, abs_of_pos ht.1]
      exact ht.2.trans_lt (half_lt_self hr)
    have hft : f 0 < f t := (hloc hdist).2 ht.1
    refine ⟨c, hc, ?_⟩
    rw [hd, sub_zero]
    exact div_pos (sub_pos.mpr hft) ht.1
  have hNZ : ∀ᶠ t in 𝓝[≠] (0 : ℝ), deriv f t ≠ 0 := by
    rcases hf.deriv.eventually_eq_zero_or_eventually_ne_zero with he | hne
    · obtain ⟨s, hs, hzero⟩ := Metric.eventually_nhds_iff.mp he
      let t := min (r / 2) (s / 2)
      obtain ⟨c, hc, hcp⟩ := hM (show t ∈ Ioc 0 (r / 2) from
        ⟨lt_min (half_pos hr) (half_pos hs), min_le_left _ _⟩)
      have hc' : dist c 0 < s := by
        rw [Real.dist_0_eq_abs, abs_of_pos hc.1]
        exact hc.2.trans ((min_le_right _ _).trans_lt (half_lt_self hs))
      exact False.elim (hcp.ne' (hzero hc'))
    · exact hne
  obtain ⟨s, hs, hne⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hNZ)
  let ε := min (r / 2) (s / 2)
  have hε : 0 < ε := lt_min (half_pos hr) (half_pos hs)
  have hA : AnalyticOnNhd ℝ f (Icc 0 ε) := fun t ht =>
    hAna t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hnonzero (t : ℝ) (ht : t ∈ Ioo 0 ε) : deriv f t ≠ 0 := by
    have hdist : dist t 0 < s := by
      rw [Real.dist_0_eq_abs, abs_of_pos ht.1]
      exact ht.2.trans ((min_le_right _ _).trans_lt (half_lt_self hs))
    exact hne hdist ht.1.ne'
  have hDA : AnalyticOnNhd ℝ (deriv f) (Icc 0 ε) := fun t ht => (hA t ht).deriv
  have hderiv : ContinuousOn (deriv f) (Ioo 0 ε) :=
    hDA.continuousOn.mono Ioo_subset_Icc_self
  obtain ⟨c, hc, hcp⟩ := hM (show ε ∈ Ioc 0 (r / 2) from ⟨hε, min_le_left _ _⟩)
  refine ⟨ε, hε, strictMonoOn_of_deriv_pos (convex_Icc _ _) hA.continuousOn ?_⟩
  rw [interior_Icc]
  exact fun _ ht => isPreconnected_Ioo.lt_of_ne hderiv hnonzero ⟨c, hc, hcp⟩ ht


private theorem isSemianalytic_right_halfPlane (a : ℝ) :
    IsSemianalytic {z : ℝ × ℝ | a < z.1} :=
  isSemianalytic_setOf_lt analyticOnNhd_const analyticOnNhd_fst

private theorem isSemianalytic_left_halfPlane (a : ℝ) :
    IsSemianalytic {z : ℝ × ℝ | z.1 < a} :=
  isSemianalytic_setOf_lt analyticOnNhd_fst analyticOnNhd_const

private theorem isSemianalytic_analytic_arc_Ioc {γ : ℝ → ℝ × ℝ} {ε : ℝ}
    (hγ : AnalyticOnNhd ℝ γ (Icc 0 ε)) : IsSemianalytic (γ '' Ioc 0 ε) := by
  have hI : IsSemianalytic (Ioc (0 : ℝ) ε) := by
    rw [← Ioi_inter_Iic]
    exact (isSemianalytic_setOf_lt analyticOnNhd_const analyticOnNhd_id).inter
      (isSemianalytic_setOf_le analyticOnNhd_id analyticOnNhd_const)
  exact hI.image_analytic_curve Ioc_subset_Icc_self isCompact_Icc
    (convex_Icc _ _).isPreconnected hγ

/-- A subanalytic planar set with at most `n` points on each vertical line
has, near any point, a finite cover of its right-hand part by positive traces
of analytic arcs issuing from that point. -/
theorem IsSubanalytic.exists_local_right_analytic_arc_cover_of_encard_le
    {S : Set (ℝ × ℝ)} (hS : IsSubanalytic S) (p : ℝ × ℝ) (n : ℕ)
    (hn : ∀ x : ℝ, ({y : ℝ | (x, y) ∈ S} : Set ℝ).encard ≤ n) :
    ∃ U : Set (ℝ × ℝ), U ∈ 𝓝 p ∧ ∃ A : Finset (Set (ℝ × ℝ)),
      (∀ C ∈ A, ∃ ε > (0 : ℝ), ∃ γ : ℝ → ℝ × ℝ,
        AnalyticOnNhd ℝ γ (Icc 0 ε) ∧ γ 0 = p ∧
          StrictMonoOn (fun t => (γ t).1) (Icc 0 ε) ∧ C = γ '' Ioc 0 ε) ∧
      (S ∩ {z : ℝ × ℝ | p.1 < z.1}) ∩ U = (⋃ C ∈ A, C) ∩ U := by
  classical
  induction n generalizing S with
  | zero =>
    have hSe : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨x, y⟩ hy
      have he : ({y : ℝ | (x, y) ∈ S} : Set ℝ).encard = 0 :=
        le_antisymm (by simpa only [Nat.cast_zero] using hn x) bot_le
      exact encard_ne_zero_of_mem (s := {y : ℝ | (x, y) ∈ S}) hy he
    refine ⟨univ, univ_mem, ∅, ?_, ?_⟩
    · simp
    · simp [hSe]
  | succ n ih =>
    let R : Set (ℝ × ℝ) := {z | p.1 < z.1}
    let B : Set (ℝ × ℝ) := S ∩ R
    by_cases hpcl : p ∈ closure B
    · have hB : IsSubanalytic B := hS.inter (isSemianalytic_right_halfPlane p.1).isSubanalytic
      have hpB : p ∉ B := fun hp => (lt_irrefl p.1) (show p.1 < p.1 from hp.2)
      obtain ⟨r, hr, γ, hγ, hγ₀, hmem⟩ := hB.hasAnalyticArcWithinAt hpcl hpB
      let f (t : ℝ) := (γ t).1
      have hf : AnalyticOnNhd ℝ f (Icc 0 r) :=
        analyticOnNhd_fst.comp hγ (mapsTo_univ _ _)
      have hf₀ : f 0 = p.1 := congrArg Prod.fst hγ₀
      have hfgt : ∀ᶠ t in 𝓝[>] 0, f 0 < f t := by
        apply mem_nhdsGT_iff_exists_Ioc_subset.mpr
        exact ⟨r, hr, fun t ht => hf₀.symm ▸ (hmem ht).2⟩
      obtain ⟨s, hs, hsm⟩ := exists_strictMonoOn_of_analyticAt_of_eventually_right_gt
        (hf 0 ⟨le_rfl, hr.le⟩) hfgt
      let ε := min r s
      have hε : 0 < ε := lt_min hr hs
      have hsm' : StrictMonoOn f (Icc 0 ε) :=
        hsm.mono fun _ ht => ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
      have hγ' : AnalyticOnNhd ℝ γ (Icc 0 ε) :=
        hγ.mono fun _ ht => ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
      let C := γ '' Ioc 0 ε
      have hCB : C ⊆ B := by
        rintro _ ⟨t, ht, rfl⟩
        exact hmem ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
      have hC : IsSemianalytic C := isSemianalytic_analytic_arc_Ioc hγ'
      let b := f ε
      have hb : p.1 < b := hf₀ ▸ hsm' ⟨le_rfl, hε.le⟩ ⟨hε.le, le_rfl⟩ hε
      let L : Set (ℝ × ℝ) := {z | z.1 < b}
      let T := (B ∩ Cᶜ) ∩ L
      have hT : IsSubanalytic T := (hB.inter hC.compl.isSubanalytic).inter
        (isSemianalytic_left_halfPlane b).isSubanalytic
      have hTcount (x : ℝ) : ({y : ℝ | (x, y) ∈ T} : Set ℝ).encard ≤ n := by
        by_cases hx : x ∈ Ioo p.1 b
        · have hfa : AnalyticOnNhd ℝ f (Icc 0 ε) :=
            analyticOnNhd_fst.comp hγ' (mapsTo_univ _ _)
          have hfc : ContinuousOn f (Icc 0 ε) := hfa.continuousOn
          obtain ⟨t, ht, htval⟩ := intermediate_value_Icc hε.le hfc
            ⟨hf₀.symm ▸ hx.1.le, hx.2.le⟩
          have htpos : 0 < t := by
            refine lt_of_le_of_ne ht.1 ?_
            intro ht₀
            exact hx.1.ne' (htval.symm.trans (ht₀.symm ▸ hf₀))
          let y := (γ t).2
          have hxy : (x, y) = γ t := Prod.ext htval.symm rfl
          have hyC : (x, y) ∈ C := hxy.symm ▸ mem_image_of_mem γ ⟨htpos, ht.2⟩
          have hyS : y ∈ {z : ℝ | (x, z) ∈ S} := (hCB hyC).1
          have hsub : {z : ℝ | (x, z) ∈ T} ⊆ {z : ℝ | (x, z) ∈ S} \ {y} := by
            intro z hz
            refine ⟨hz.1.1.1, ?_⟩
            intro hzy
            exact hz.1.2 ((mem_singleton_iff.mp hzy).symm ▸ hyC)
          refine (encard_le_encard hsub).trans ?_
          rw [encard_sdiff_singleton_of_mem hyS]
          calc
            _ ≤ ((n + 1 : ℕ) : ℕ∞) - 1 := tsub_le_tsub_right (hn x) _
            _ = n := by rw [← ENat.natCast_one, ← ENat.natCast_sub, Nat.add_sub_cancel]
        · have he : {y : ℝ | (x, y) ∈ T} = ∅ := by
            exact eq_empty_iff_forall_notMem.mpr fun y hy => hx ⟨hy.1.1.2, hy.2⟩
          simp [he]
      obtain ⟨U, hU, A, hA, hcover⟩ := ih hT hTcount
      have hL : L ∈ 𝓝 p := continuous_fst.continuousAt.eventually_mem (Iio_mem_nhds hb)
      have hTR : T ∩ R = T := inter_eq_left.mpr fun _ hz => hz.1.1.2
      change (T ∩ R) ∩ U = (⋃ D ∈ A, D) ∩ U at hcover
      rw [hTR] at hcover
      refine ⟨U ∩ L, inter_mem hU hL, insert C A, ?_, ?_⟩
      · intro D hD
        rcases Finset.mem_insert.mp hD with rfl | hDA
        · exact ⟨ε, hε, γ, hγ', hγ₀, hsm', rfl⟩
        · exact hA D hDA
      · change B ∩ (U ∩ L) = (⋃ D ∈ insert C A, D) ∩ (U ∩ L)
        rw [Finset.set_biUnion_insert]
        ext z
        constructor
        · rintro ⟨hzB, hzU, hzL⟩
          by_cases hzC : z ∈ C
          · exact ⟨Or.inl hzC, hzU, hzL⟩
          · have hzT : z ∈ T := ⟨⟨hzB, hzC⟩, hzL⟩
            exact ⟨Or.inr (show z ∈ (⋃ D ∈ A, D) ∩ U from hcover ▸ ⟨hzT, hzU⟩).1,
              hzU, hzL⟩
        · rintro ⟨hz | hz, hzU, hzL⟩
          · exact ⟨hCB hz, hzU, hzL⟩
          · have hzT : z ∈ T ∩ U := hcover.symm ▸ ⟨hz, hzU⟩
            exact ⟨hzT.1.1.1, hzU, hzL⟩
    · refine ⟨(closure B)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hpcl, ∅, by simp, ?_⟩
      change B ∩ (closure B)ᶜ = (⋃ C ∈ (∅ : Finset (Set (ℝ × ℝ))), C) ∩ (closure B)ᶜ
      have he : B ∩ (closure B)ᶜ = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ hz => hz.2 (subset_closure hz.1)
      simp [he]


/-- A bound on the number of points in vertical fibers near a given point,
for base coordinates to its right, gives a semianalytic right-hand germ. -/
theorem IsSubanalytic.exists_semianalytic_right_germ_of_local_encard_le
    {S U : Set (ℝ × ℝ)} (hS : IsSubanalytic S) (p : ℝ × ℝ) (hU : U ∈ 𝓝 p) (n : ℕ)
    (hn : ∀ x : ℝ, p.1 < x →
      ({y : ℝ | (x, y) ∈ S ∩ U} : Set ℝ).encard ≤ n) :
    ∃ V : Set (ℝ × ℝ), V ∈ 𝓝 p ∧ ∃ A : Set (ℝ × ℝ), IsSemianalytic A ∧
      (S ∩ {z : ℝ × ℝ | p.1 < z.1}) ∩ V = A ∩ V := by
  obtain ⟨U', hU'sub, hU'open, hpU'⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨W, hW, hpW, hWU', _, hWa⟩ := exists_bounded_semianalytic_nhds_subset hU'open hpU'
  let R : Set (ℝ × ℝ) := {z | p.1 < z.1}
  let T := (S ∩ R) ∩ W
  have hT : IsSubanalytic T :=
    (hS.inter (isSemianalytic_right_halfPlane p.1).isSubanalytic).inter hWa.isSubanalytic
  have hTcount (x : ℝ) : ({y : ℝ | (x, y) ∈ T} : Set ℝ).encard ≤ n := by
    by_cases hx : p.1 < x
    · have hsub : {y : ℝ | (x, y) ∈ T} ⊆ {y : ℝ | (x, y) ∈ S ∩ U} :=
        fun _ hy => ⟨hy.1.1, hU'sub (hWU' hy.2)⟩
      exact (encard_le_encard hsub).trans (hn x hx)
    · have he : {y : ℝ | (x, y) ∈ T} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ hy => hx hy.1.2
      simp [he]
  obtain ⟨Z, hZ, C, hC, he⟩ := hT.exists_local_right_analytic_arc_cover_of_encard_le p n hTcount
  have hA : IsSemianalytic (⋃ D ∈ C, D) := IsSemianalytic.biUnion_finset fun D hD => by
    obtain ⟨ε, _, γ, hγ, _, _, rfl⟩ := hC D hD
    exact isSemianalytic_analytic_arc_Ioc hγ
  refine ⟨Z ∩ W, inter_mem hZ (hW.mem_nhds hpW), ⋃ D ∈ C, D, hA, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hzZ, hzW⟩
    have hx : z ∈ (T ∩ R) ∩ Z := ⟨⟨⟨hz, hzW⟩, hz.2⟩, hzZ⟩
    exact ⟨(he ▸ hx).1, hzZ, hzW⟩
  · rintro ⟨hz, hzZ, hzW⟩
    have hx : z ∈ (T ∩ R) ∩ Z := he.symm ▸ ⟨hz, hzZ⟩
    exact ⟨hx.1.1.1, hzZ, hzW⟩

/-- A planar subanalytic set is semianalytic if its vertical fibers near
each point have a uniform finite cardinality bound away from the vertical
line through that point. The fiber on the line itself may contain intervals. -/
theorem IsSubanalytic.isSemianalytic_of_local_punctured_fiber_encard_le
    {S : Set (ℝ × ℝ)} (hS : IsSubanalytic S)
    (hN : ∀ p : ℝ × ℝ, ∃ U : Set (ℝ × ℝ), U ∈ 𝓝 p ∧ ∃ n : ℕ,
      ∀ x : ℝ, x ≠ p.1 → ({y : ℝ | (x, y) ∈ S ∩ U} : Set ℝ).encard ≤ n) :
    IsSemianalytic S := by
  apply IsSemianalytic.of_locally_eq
  intro p
  obtain ⟨U, hU, n, hn⟩ := hN p
  obtain ⟨V, hV, R, hR, hRe⟩ := hS.exists_semianalytic_right_germ_of_local_encard_le
    p hU n (fun x hx => hn x hx.ne')
  let τ (z : ℝ × ℝ) : ℝ × ℝ := (-z.1, z.2)
  have hτ : AnalyticOnNhd ℝ τ univ := analyticOnNhd_fst.neg.prod analyticOnNhd_snd
  have hτc : Continuous τ := continuousOn_univ.mp hτ.continuousOn
  have hinv (z : ℝ × ℝ) : τ (τ z) = z := by simp [τ]
  have hS' : IsSubanalytic (τ ⁻¹' S) := hS.preimage hτ
  have hU' : τ ⁻¹' U ∈ 𝓝 (τ p) := by
    apply (hτc.continuousAt : ContinuousAt τ (τ p)).preimage_mem_nhds
    rwa [hinv]
  have hn' (x : ℝ) (hx : (τ p).1 < x) :
      ({y : ℝ | (x, y) ∈ (τ ⁻¹' S) ∩ (τ ⁻¹' U)} : Set ℝ).encard ≤ n :=
    hn (-x) (by
      intro he
      have hxp : x = (τ p).1 := by simpa [τ] using congrArg Neg.neg he
      exact hx.ne' hxp)
  obtain ⟨V', hV', L', hL', hL'e⟩ :=
    hS'.exists_semianalytic_right_germ_of_local_encard_le (τ p) hU' n hn'
  let W := τ ⁻¹' V'
  let L := τ ⁻¹' L'
  have hW : W ∈ 𝓝 p := hτc.continuousAt.preimage_mem_nhds hV'
  have hL : IsSemianalytic L := hL'.preimage hτ
  have hLe : (S ∩ {z : ℝ × ℝ | z.1 < p.1}) ∩ W = L ∩ W := by
    ext z
    have he := Set.ext_iff.mp hL'e (τ z)
    simpa only [W, L, mem_preimage, mem_inter_iff, mem_ofPred_eq, hinv,
      show (τ p).1 < (τ z).1 ↔ z.1 < p.1 from neg_lt_neg_iff] using he
  let V₀ : Set ℝ := (fun y : ℝ => (p.1, y)) ⁻¹' S
  have hV₀ : IsSemianalytic V₀ :=
    (hS.preimage (analyticOnNhd_const.prod analyticOnNhd_id)).isSemianalytic_real
  let M := {z : ℝ × ℝ | z.1 = p.1} ∩ Prod.snd ⁻¹' V₀
  have hM : IsSemianalytic M := (isSemianalytic_setOf_eq analyticOnNhd_fst
    analyticOnNhd_const).inter (hV₀.preimage analyticOnNhd_snd)
  have hMemM (z : ℝ × ℝ) : z ∈ M ↔ z.1 = p.1 ∧ z ∈ S := by
    rcases z with ⟨x, y⟩
    change (x = p.1 ∧ (p.1, y) ∈ S) ↔ x = p.1 ∧ (x, y) ∈ S
    exact and_congr_right fun h => by rw [h]
  obtain ⟨Z, hZsub, hZo, hpZ⟩ := _root_.mem_nhds_iff.mp (inter_mem hV hW)
  refine ⟨Z, hZo, hpZ, R ∪ L ∪ M, (hR.union hL).union hM, ?_⟩
  ext z
  constructor
  · rintro ⟨hzS, hzZ⟩
    refine ⟨?_, hzZ⟩
    rcases lt_trichotomy z.1 p.1 with hlt | heq | hgt
    · have hx : z ∈ (S ∩ {z : ℝ × ℝ | z.1 < p.1}) ∩ W := ⟨⟨hzS, hlt⟩, (hZsub hzZ).2⟩
      exact Or.inl (Or.inr (hLe ▸ hx).1)
    · exact Or.inr ((hMemM z).mpr ⟨heq, hzS⟩)
    · have hx : z ∈ (S ∩ {z : ℝ × ℝ | p.1 < z.1}) ∩ V := ⟨⟨hzS, hgt⟩, (hZsub hzZ).1⟩
      exact Or.inl (Or.inl (hRe ▸ hx).1)
  · rintro ⟨(hzR | hzL) | hzM, hzZ⟩
    · have hx : z ∈ (S ∩ {z : ℝ × ℝ | p.1 < z.1}) ∩ V := hRe.symm ▸ ⟨hzR, (hZsub hzZ).1⟩
      exact ⟨hx.1.1, hzZ⟩
    · have hx : z ∈ (S ∩ {z : ℝ × ℝ | z.1 < p.1}) ∩ W := hLe.symm ▸ ⟨hzL, (hZsub hzZ).2⟩
      exact ⟨hx.1.1, hzZ⟩
    · exact ⟨((hMemM z).mp hzM).2, hzZ⟩

end RealAnalyticGeometry
