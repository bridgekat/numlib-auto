/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PolynomialSideSign
import Numlib.Analysis.Analytic.PreparedCurveSelection
import Numlib.Analysis.Analytic.VerticalPolynomialSigns
import Numlib.Analysis.Analytic.FiniteCurveWitness

/-!
# Curve selection from prepared strict inequalities
-/

open Filter Metric Set Topology Polynomial
open scoped BigOperators Polynomial

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem semianalytic_biInter {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Finset ι} {S : ι → Set F} (h : ∀ i ∈ I, IsSemianalytic (S i)) :
    IsSemianalytic (⋂ i ∈ I, S i) := by
  have he : (⋂ i ∈ I, S i) = (⋃ i ∈ I, (S i)ᶜ)ᶜ := by
    ext z
    simp
  rw [he]
  exact (IsSemianalytic.biUnion_finset (fun i hi ↦ (h i hi).compl)).compl

private theorem isSemianalytic_closed_positive {B : Set (E × ℝ)}
    (hB : IsSemianalytic B) (hclosed : IsClosed B) {f : E × ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f B) : IsSemianalytic (B ∩ {z | 0 < f z}) := by
  have hpos : IsSemianalytic (Ioi (0 : ℝ)) :=
    isSemianalytic_setOf_lt analyticOnNhd_const analyticOnNhd_id
  exact hpos.inter_preimage_of_isClosed hB hclosed hf

private theorem isSemianalytic_product_closedBall (r : ℝ) :
    IsSemianalytic (closedBall ((0, 0) : E × ℝ) r) := by
  rw [← closedBall_prod_same]
  exact (isSemianalytic_closedBall (0 : E) r).prod (isSemianalytic_closedBall (0 : ℝ) r)

omit [InnerProductSpace ℝ E] in
private theorem no_open_union_of_vertical_roots {ι : Type*} (I : Finset ι) (d : ι → ℕ)
    (a : ι → ℕ → E → ℝ) {D : Set (E × ℝ)}
    (hD : ∀ z ∈ D, ∃ i ∈ I, (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2 = 0) :
    interior D = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let R (i : ι) := {t : ℝ | (monicWithLowerCoefficients (d i) (a i · z.1)).IsRoot t}
  have hfinite : (⋃ i ∈ I, R i).Finite := by
    exact I.finite_toSet.biUnion (fun i _ ↦
      finite_setOfPred_isRoot (monic_monicWithLowerCoefficients (d i) (a i · z.1)).ne_zero)
  have hsub : ball z.2 r ⊆ ⋃ i ∈ I, R i := by
    intro t ht
    have hzt : (z.1, t) ∈ ball z r := by
      rw [mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨hr, ht⟩
    obtain ⟨i, hi, hroot⟩ := hD _ (hball hzt)
    exact mem_iUnion₂.mpr ⟨i, hi, hroot⟩
  exact (infinite_of_mem_nhds z.2 (ball_mem_nhds _ hr)) (hfinite.subset hsub)

omit [InnerProductSpace ℝ E] in
private theorem norm_on_vertical_segment_le (z : E × ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(z.1, t * z.2)‖ ≤ ‖z‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  apply max_le_max_left
  rw [norm_mul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- Curve selection in the horizontal base and on sets with empty interior gives
curve selection for germs determined by finitely many prepared strict inequalities. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_prepared_inequalities_of_curve_selection
    [CompleteSpace E]
    {S : Set (E × ℝ)} (hS : IsSemianalytic S) (hcl : (0, 0) ∈ closure S) (hmiss : (0, 0) ∉ S)
    {ι : Type*} (I : Finset ι) (d : ι → ℕ) (a : ι → ℕ → E → ℝ) (σ : ι → ℝ)
    (ha : ∀ i ∈ I, ∀ j < d i, AnalyticAt ℝ (a i j) 0) (hσ : ∀ i ∈ I, σ i ≠ 0)
    (hS_eq : ∀ᶠ z : E × ℝ in 𝓝 (0, 0), z ∈ S ↔ ∀ i ∈ I,
      0 < σ i * (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2)
    (hbase : ∀ {T : Set E}, IsSemianalytic T → 0 ∈ closure T → 0 ∉ T →
      HasAnalyticArcWithinAt T 0)
    (hthin : ∀ {T : Set (E × ℝ)}, IsSemianalytic T → interior T = ∅ →
      (0, 0) ∈ closure T → (0, 0) ∉ T → HasAnalyticArcWithinAt T (0, 0)) :
    HasAnalyticArcWithinAt S (0, 0) := by
  let F (i : ι) (z : E × ℝ) :=
    σ i * (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2
  have hCoeff : ∀ᶠ t : E in 𝓝 0, ∀ i ∈ I, ∀ j ∈ Finset.range (d i), AnalyticAt ℝ (a i j) t :=
    (eventually_all_finset I).mpr fun i hi ↦ (eventually_all_finset (Finset.range (d i))).mpr
      fun j hj ↦ (ha i hi j (Finset.mem_range.mp hj)).eventually_analyticAt
  have hFst : Tendsto (Prod.fst : E × ℝ → E) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_fst.continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hS_eq.and (hFst.eventually hCoeff))
  let B := closedBall ((0, 0) : E × ℝ) (r / 2)
  have hBs : IsSemianalytic B := isSemianalytic_product_closedBall _
  have hBn : ∀ᶠ z : E × ℝ in 𝓝 (0, 0), z ∈ B := closedBall_mem_nhds _ (half_pos hr)
  have hB₀ : (0, 0) ∈ B := hBn.self_of_nhds
  have hBsub : B ⊆ ball ((0, 0) : E × ℝ) r := closedBall_subset_ball (half_lt_self hr)
  have hRep (z : E × ℝ) (hz : z ∈ B) : z ∈ S ↔ ∀ i ∈ I, 0 < F i z := (hball (hBsub hz)).1
  have hAna (z : E × ℝ) (hz : z ∈ B) (i : ι) (hi : i ∈ I) (j : ℕ) (hj : j < d i) :
      AnalyticAt ℝ (a i j) z.1 := (hball (hBsub hz)).2 i hi j (Finset.mem_range.mpr hj)
  have hFa (i : ι) (hi : i ∈ I) : AnalyticOnNhd ℝ (F i) B := by
    intro z hz
    change AnalyticAt ℝ (fun w : E × ℝ ↦
      σ i * (monicWithLowerCoefficients (d i) (a i · w.1)).eval w.2) z
    simp only [eval_monicWithLowerCoefficients]
    have hsum : AnalyticAt ℝ
        (fun w : E × ℝ ↦ ∑ j ∈ Finset.range (d i), a i j w.1 * w.2 ^ j) z := by
      refine Finset.analyticAt_fun_sum _ (fun j hj ↦ ?_)
      exact ((hAna z hz i hi j (Finset.mem_range.mp hj)).fun_comp_of_eq analyticAt_fst rfl).mul
        (analyticAt_snd.pow _)
    exact analyticAt_const.mul ((analyticAt_snd.pow _).fun_add hsum)
  let T := S ∩ B
  have hT : IsSemianalytic T := hS.inter hBs
  have hclT : (0, 0) ∈ closure T := by
    change (0, 0) ∈ closure (S ∩ B)
    have hmemB : B ∈ 𝓝[S] ((0, 0) : E × ℝ) := mem_nhdsWithin_of_mem_nhds hBn
    rw [mem_closure_iff_nhdsWithin_neBot, nhdsWithin_inter_of_mem' hmemB]
    exact mem_closure_iff_nhdsWithin_neBot.mp hcl
  let axis (t : E) := (t, (0 : ℝ))
  have hAxis : AnalyticOnNhd ℝ axis univ := analyticOnNhd_id.prod analyticOnNhd_const
  by_cases haCl : (0 : E) ∈ closure (axis ⁻¹' T)
  · have hArc := hbase (hT.preimage hAxis) haCl (fun h ↦ hmiss h.1)
    exact hArc.mapsTo hAxis (fun _ h ↦ h.1 : MapsTo axis (axis ⁻¹' T) S)
  have haOut : ∀ᶠ t : E in 𝓝 0, axis t ∉ T := by
    have he : ∀ᶠ t : E in 𝓝 0, t ∉ closure (axis ⁻¹' T) :=
      isClosed_closure.isOpen_compl.mem_nhds haCl
    exact he.mono fun _ ht hm ↦ ht (subset_closure hm)
  let J (i : ι) := Finset.range (d i + 1)
  let C (ε : ℝ) (i : ι) := verticalTaylorCoefficient (d i) (a i) (σ i) ε
  let P (ε : ℝ) (i : ι) (j : ℕ) := B ∩ {z | 0 < C ε i j z}
  let Q (ε : ℝ) (i : ι) (j : ℕ) := B ∩ {z | C ε i j z = 0}
  let Z := ⋃ i ∈ I, B ∩ {z | F i z = 0}
  let D (ε : ℝ) := Z ∩ (⋂ i ∈ I, ⋃ j ∈ J i,
    P ε i j ∩ (⋂ k ∈ (J i).filter (· < j), Q ε i k))
  have hCa (ε : ℝ) (i : ι) (hi : i ∈ I) (j : ℕ) : AnalyticOnNhd ℝ (C ε i j) B :=
    fun z hz ↦ verticalTaylorCoefficient_analyticAt _ _ _ _ _ (fun k hk ↦ hAna z hz i hi k hk)
  have hDs (ε : ℝ) : IsSemianalytic (D ε) := by
    refine (IsSemianalytic.biUnion_finset (fun i hi ↦ ?_)).inter (semianalytic_biInter
      (fun i hi ↦ IsSemianalytic.biUnion_finset (fun j _ ↦ ?_)))
    · exact isSemianalytic_closed_inter_setOf_eq isClosed_closedBall hBs (hFa i hi)
        analyticOnNhd_const
    · exact (isSemianalytic_closed_positive hBs isClosed_closedBall (hCa ε i hi j)).inter
        (semianalytic_biInter (fun k _ ↦ isSemianalytic_closed_inter_setOf_eq
          isClosed_closedBall hBs (hCa ε i hi k) analyticOnNhd_const))
  have hDmem {ε : ℝ} {z : E × ℝ} :
      z ∈ D ε ↔ z ∈ B ∧ (∃ i ∈ I, F i z = 0) ∧
        ∀ i ∈ I, IsFirstCoefficientPositive (J i) (fun j ↦ C ε i j z) := by
    simp only [D, Z, P, Q, mem_inter_iff, mem_iUnion, mem_iInter, mem_ofPred_eq, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, hi, hz, hzero⟩, hall⟩
      refine ⟨hz, ⟨i, hi, hzero⟩, fun k hk ↦ ?_⟩
      obtain ⟨j, hj, ⟨_, hpos⟩, hlow⟩ := hall k hk
      exact ⟨j, hj, hpos, fun l hl hlj ↦ (hlow l ⟨hl, hlj⟩).2⟩
    · rintro ⟨hz, hzero, hall⟩
      obtain ⟨i, hi, hzi⟩ := hzero
      refine ⟨⟨i, hi, hz, hzi⟩, fun k hk ↦ ?_⟩
      obtain ⟨j, hj, hp, hl⟩ := hall k hk
      exact ⟨j, hj, ⟨hz, hp⟩, fun l hlj ↦ ⟨hz, hl l hlj.1 hlj.2⟩⟩
  have hThin (ε : ℝ) : interior (D ε) = ∅ := by
    apply no_open_union_of_vertical_roots I d a
    intro z hz
    obtain ⟨i, hi, hzero⟩ := (hDmem.mp hz).2.1
    exact ⟨i, hi, (mul_eq_zero.mp hzero).resolve_left (hσ i hi)⟩
  have hDz : (0, 0) ∈ closure (D 1 ∪ D (-1)) := by
    apply Metric.mem_closure_iff.mpr
    intro ρ hρ
    let : NeBot (𝓝[T] ((0, 0) : E × ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp hclT
    have hsmall : ∀ᶠ z : E × ℝ in 𝓝[T] (0, 0), ‖z‖ < ρ :=
      ((show ∀ᶠ z : E × ℝ in 𝓝 (0, 0), z ∈ ball 0 ρ from ball_mem_nhds _ hρ).mono
        (fun _ hz ↦ mem_ball_zero_iff.mp hz)).filter_mono nhdsWithin_le_nhds
    have hno : ∀ᶠ z : E × ℝ in 𝓝[T] (0, 0), axis z.1 ∉ T :=
      (hFst.eventually haOut).filter_mono nhdsWithin_le_nhds
    have hTm : ∀ᶠ z : E × ℝ in 𝓝[T] (0, 0), z ∈ T := self_mem_nhdsWithin
    obtain ⟨z, hzT, hzsmall, hzAxis⟩ := (hTm.and (hsmall.and hno)).exists
    have hzB : z ∈ B := hzT.2
    have hzAxisB : axis z.1 ∈ B := by
      change (z.1, (0 : ℝ)) ∈ B
      have hnorm := norm_on_vertical_segment_le z
        (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      rw [zero_mul] at hnorm
      exact mem_closedBall_zero_iff.mpr (hnorm.trans (mem_closedBall_zero_iff.mp hzB))
    let g (i : ι) (s : ℝ) := F i (z.1, s)
    have hg (i : ι) (_hi : i ∈ I) : Continuous (g i) := by
      change Continuous (fun s : ℝ ↦
        σ i * (monicWithLowerCoefficients (d i) (a i · z.1)).eval s)
      simp only [eval_monicWithLowerCoefficients]
      have hsum : Continuous (fun s : ℝ ↦ ∑ j ∈ Finset.range (d i), a i j z.1 * s ^ j) :=
        continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_id.pow j)
      exact continuous_const.mul ((continuous_id.pow _).fun_add hsum)
    have hgy : ∀ i ∈ I, 0 < g i z.2 := (hRep z hzB).mp hzT.1
    have hbad : ¬ ∀ i ∈ I, 0 < g i 0 := fun hn ↦
      hzAxis ⟨(hRep (axis z.1) hzAxisB).mpr hn, hzAxisB⟩
    obtain ⟨t, ε, ht, hε, hzero, hside⟩ := exists_sided_boundary_on_vertical_segment I g hg hgy hbad
    let w := (z.1, t * z.2)
    have hle : ‖w‖ ≤ ‖z‖ := norm_on_vertical_segment_le z ht
    have hwB : w ∈ B :=
      mem_closedBall_zero_iff.mpr (hle.trans (mem_closedBall_zero_iff.mp hzB))
    have hD : w ∈ D ε := by
      refine hDmem.mpr ⟨hwB, hzero, fun i hi ↦ ?_⟩
      apply (eventually_pos_finset_sum_pow_iff (J i) (fun j ↦ C ε i j w)).mp
      filter_upwards [hside] with s hs
      rw [← eval_monicWithLowerCoefficients_vertical_shift]
      exact hs i hi
    refine ⟨w, ?_, ?_⟩
    · rcases hε with rfl | rfl
      · exact Or.inl hD
      · exact Or.inr hD
    · rw [dist_comm]
      change dist w 0 < ρ
      rw [dist_zero_right]
      exact hle.trans_lt hzsmall
  have hChoice : ∃ ε : ℝ, HasAnalyticArcWithinAt (D ε) (0, 0) := by
    have hArc (ε : ℝ) (hcl : (0, 0) ∈ closure (D ε)) :
        HasAnalyticArcWithinAt (D ε) (0, 0) := by
      by_cases h0 : (0, 0) ∈ D ε
      · exact ⟨1, zero_lt_one, fun _ ↦ (0, 0), analyticOnNhd_const, rfl, fun _ _ ↦ h0⟩
      · exact hthin (hDs ε) (hThin ε) hcl h0
    rw [closure_union] at hDz
    exact hDz.elim (fun h ↦ ⟨1, hArc 1 h⟩) (fun h ↦ ⟨-1, hArc (-1) h⟩)
  obtain ⟨ε, δ, hδ, γ, hγ, hγ₀, hγD⟩ := hChoice
  have hγA : AnalyticAt ℝ γ 0 := hγ 0 ⟨le_rfl, hδ.le⟩
  have hγevent : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ D ε :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc 0 δ from Ioc_mem_nhdsGT hδ).mono
      (fun _ ht ↦ hγD ht)
  obtain ⟨N, hN, hPowers⟩ := exists_eventually_pos_analytic_finset_sum_pow_power I J
    (fun i j t ↦ C ε i j (γ t))
    (fun i hi j _ ↦ (hCa ε i hi j _ hB₀).fun_comp_of_eq hγA hγ₀)
    (hγevent.mono fun _ ht ↦ (hDmem.mp ht).2.2)
  let Γ (t : ℝ) := ((γ t).1, (γ t).2 + ε * t ^ N)
  have hΓ : AnalyticAt ℝ Γ 0 := by
    have hγ₁ : AnalyticAt ℝ (fun t ↦ (γ t).1) 0 := analyticAt_fst.fun_comp hγA
    have hγ₂ : AnalyticAt ℝ (fun t ↦ (γ t).2) 0 := analyticAt_snd.fun_comp hγA
    exact hγ₁.prod (hγ₂.add (analyticAt_const.mul (analyticAt_id.pow N)))
  have hΓ₀ : Γ 0 = (0, 0) := by simp [Γ, hγ₀, zero_pow hN.ne']
  have hΓt : Tendsto Γ (𝓝[>] (0 : ℝ)) (𝓝 (0, 0)) := by
    simpa only [hΓ₀] using hΓ.continuousAt.continuousWithinAt.tendsto (s := Ioi (0 : ℝ))
  apply HasAnalyticArcWithinAt.of_analyticAt_eventually_mem hΓ hΓ₀
  filter_upwards [hΓt.eventually hS_eq, hPowers] with t ht hpow
  apply ht.mpr
  intro i hi
  change 0 < σ i * (monicWithLowerCoefficients (d i) (a i · (γ t).1)).eval
    ((γ t).2 + ε * t ^ N)
  rw [eval_monicWithLowerCoefficients_vertical_shift]
  exact hpow i hi


/-- A punctured semianalytic plane germ whose membership is locally determined by finitely
many prepared strict inequalities admits an analytic arc. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_prepared_inequalities
    {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S) (hcl : (0, 0) ∈ closure S) (hmiss : (0, 0) ∉ S)
    {ι : Type*} (I : Finset ι) (d : ι → ℕ) (a : ι → ℕ → ℝ → ℝ) (σ : ι → ℝ)
    (ha : ∀ i ∈ I, ∀ j < d i, AnalyticAt ℝ (a i j) 0) (hσ : ∀ i ∈ I, σ i ≠ 0)
    (hS_eq : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), z ∈ S ↔ ∀ i ∈ I,
      0 < σ i * (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2) :
    HasAnalyticArcWithinAt S (0, 0) := by
  apply hS.hasAnalyticArcWithinAt_of_prepared_inequalities_of_curve_selection
    hcl hmiss I d a σ ha hσ hS_eq
  · intro T hT hc hn
    exact hT.hasAnalyticArcWithinAt_of_closure_preimage (γ := id) analyticAt_id hc hn
  · intro T hT hInt hc hn
    exact hT.hasAnalyticArcWithinAt_of_emptyInterior hInt hc hn

end RealAnalyticGeometry
