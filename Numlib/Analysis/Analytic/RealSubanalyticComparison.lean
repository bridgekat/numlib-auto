/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PowerComparison
import Numlib.Analysis.Analytic.SubanalyticArcReduction

/-!
# Compact power comparison of real subanalytic functions
-/

open Bornology Filter Metric Set Topology

namespace RealAnalyticGeometry

private theorem subanalytic_joint_graph_real {S : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsSubanalytic (S.graphOn f)) (hg : IsSubanalytic (S.graphOn g)) :
    IsSubanalytic ((fun x => (x, f x, g x)) '' S) := by
  let p (z : ℝ × ℝ × ℝ) := (z.1, z.2.1)
  let q (z : ℝ × ℝ × ℝ) := (z.1, z.2.2)
  have hp : AnalyticOnNhd ℝ p univ :=
    analyticOnNhd_fst.prod (analyticOnNhd_fst.comp analyticOnNhd_snd (mapsTo_univ _ _))
  have hq : AnalyticOnNhd ℝ q univ :=
    analyticOnNhd_fst.prod (analyticOnNhd_snd.comp analyticOnNhd_snd (mapsTo_univ _ _))
  have hEq : (fun x => (x, f x, g x)) '' S = p ⁻¹' S.graphOn f ∩ q ⁻¹' S.graphOn g := by
    ext ⟨x, y, z⟩
    constructor
    · rintro ⟨t, ht, he⟩
      have ht' : t = x := congrArg Prod.fst he
      subst t
      simp only [mem_inter_iff, mem_preimage, mem_graphOn, p, q]
      exact ⟨⟨ht, congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) he⟩,
        ⟨ht, congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) he⟩⟩
    · simp only [mem_inter_iff, mem_preimage, mem_graphOn, p, q]
      rintro ⟨⟨hx, hy⟩, _, hz⟩
      exact ⟨x, hx, Prod.ext rfl (Prod.ext hy hz)⟩
  rw [hEq]
  exact (hf.preimage hp).inter (hg.preimage hq)

private theorem real_power_comparison_on_side {S : Set ℝ} {f g : ℝ → ℝ}
    {x σ : ℝ} (hx : x ∈ S) (hσ : σ ≠ 0)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hGraph : IsSubanalytic ((fun t => (t, f t, g t)) '' S))
    (hZero : ∀ t ∈ S, f t = 0 → g t = 0) :
    ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ n : ℕ, 0 < n ∧
      ∀ y ∈ S, 0 < σ * (y - x) → σ * (y - x) < δ → c * |g y| ^ n ≤ |f y| := by
  let W := {y ∈ S | 0 < σ * (y - x)}
  by_cases hxW : x ∈ closure W
  · let A := (fun t => (t, f t, g t)) '' W
    have hpos : IsSemianalytic {z : ℝ × ℝ × ℝ | 0 < σ * (z.1 - x)} :=
      isSemianalytic_setOf_lt analyticOnNhd_const
        (analyticOnNhd_const.mul (analyticOnNhd_fst.sub analyticOnNhd_const))
    have hA : IsSubanalytic A := by
      have he : A = (fun t => (t, f t, g t)) '' S ∩
          {z : ℝ × ℝ × ℝ | 0 < σ * (z.1 - x)} := by
        ext z
        constructor
        · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
          exact ⟨mem_image_of_mem _ ht, ht'⟩
        · rintro ⟨⟨t, ht, rfl⟩, ht'⟩
          exact ⟨t, ⟨ht, ht'⟩, rfl⟩
      rw [he]
      exact hGraph.inter hpos.isSubanalytic
    have hA_cl : (x, f x, g x) ∈ closure A := by
      have hcont : ContinuousWithinAt (fun y => (y, f y, g y)) W x :=
        (continuous_id.continuousWithinAt.prodMk ((hf x hx).prodMk (hg x hx))).mono
          (fun _ hy => hy.1)
      exact hcont.mem_closure_image hxW
    have hA_miss : (x, f x, g x) ∉ A := by
      rintro ⟨t, ⟨_, ht⟩, he⟩
      have htx : t = x := congrArg Prod.fst he
      simp [htx] at ht
    obtain ⟨ε, hε, γ, hγ, hγ₀, hγA⟩ := hA.hasAnalyticArcWithinAt hA_cl hA_miss
    have hCoord {t : ℝ} (ht : t ∈ Ioc 0 ε) :
        (γ t).1 ∈ S ∧ (γ t).2.1 = f (γ t).1 ∧ (γ t).2.2 = g (γ t).1 ∧
        0 < σ * ((γ t).1 - x) := by
      obtain ⟨y, ⟨hy, hy'⟩, hEq⟩ := hγA ht
      rw [← hEq]
      exact ⟨hy, rfl, rfl, hy'⟩
    have hf' : AnalyticOnNhd ℝ (fun t => (γ t).2.1) (Icc 0 ε) :=
      analyticOnNhd_fst.comp (analyticOnNhd_snd.comp hγ (mapsTo_univ _ _)) (mapsTo_univ _ _)
    have hg' : AnalyticOnNhd ℝ (fun t => (γ t).2.2) (Icc 0 ε) :=
      analyticOnNhd_snd.comp (analyticOnNhd_snd.comp hγ (mapsTo_univ _ _)) (mapsTo_univ _ _)
    have hz {t : ℝ} (ht : t ∈ Icc 0 ε) : (γ t).2.1 = 0 → (γ t).2.2 = 0 := by
      rcases eq_or_lt_of_le ht.1 with ht₀ | htp
      · rw [← ht₀, hγ₀]
        exact hZero x hx
      · obtain ⟨hy, hfy, hgy, _⟩ := hCoord ⟨htp, ht.2⟩
        rw [hfy, hgy]
        exact hZero _ hy
    obtain ⟨c, hc, n, hn, hPow⟩ :=
      exists_compact_power_comparison_of_analyticOnNhd_real isCompact_Icc hf' hg' (fun _ => hz)
    let u (t : ℝ) := σ * ((γ t).1 - x)
    have hu : ContinuousOn u (Icc 0 ε) :=
      continuousOn_const.mul ((continuous_fst.comp_continuousOn hγ.continuousOn).sub
        continuousOn_const)
    have hu₀ : u 0 = 0 := by simp [u, hγ₀]
    have huε : 0 < u ε := (hCoord ⟨hε, le_rfl⟩).2.2.2
    refine ⟨u ε, huε, c, hc, n, hn, fun y _ hy hyε => ?_⟩
    have hyI : σ * (y - x) ∈ Icc (u 0) (u ε) := ⟨hu₀.symm ▸ hy.le, hyε.le⟩
    obtain ⟨t, ht, htEq⟩ := (intermediate_value_Icc hε.le hu) hyI
    have htp : 0 < t := lt_of_le_of_ne ht.1 fun he =>
      hy.ne' (by rw [← htEq, ← he, hu₀])
    have hdiff : (γ t).1 - x = y - x := mul_left_cancel₀ hσ htEq
    have hyt : (γ t).1 = y := by linarith only [hdiff]
    obtain ⟨_, hfy, hgy, _⟩ := hCoord ⟨htp, ht.2⟩
    simpa only [hfy, hgy, hyt] using hPow t ht
  · obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hxW)
    have hσa := abs_pos.mpr hσ
    refine ⟨|σ| * r, mul_pos hσa hr, 1, zero_lt_one, 1, Nat.one_pos,
      fun y hy hPos hsmall => ?_⟩
    have he : |σ| * |y - x| = σ * (y - x) := by rw [← abs_mul, abs_of_pos hPos]
    have hyBall : y ∈ ball x r := by
      rw [mem_ball, Real.dist_eq]
      exact lt_of_mul_lt_mul_left (he.symm ▸ hsmall) hσa.le
    exact (hBall hyBall (subset_closure (show y ∈ W from ⟨hy, hPos⟩))).elim

private theorem real_power_comparison_locally_of_abs_le_one
    {S : Set ℝ} {f g : ℝ → ℝ} {x : ℝ} (hx : x ∈ S)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hGraph : IsSubanalytic ((fun t => (t, f t, g t)) '' S))
    (hZero : ∀ t ∈ S, f t = 0 → g t = 0) (hb : ∀ y ∈ S, |g y| ≤ 1) :
    ∃ c > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ ∀ᶠ y in 𝓝[S] x, c * |g y| ^ n ≤ |f y| := by
  obtain ⟨r, hr, c, hc, n, hn, hright⟩ :=
    real_power_comparison_on_side hx one_ne_zero hf hg hGraph hZero
  obtain ⟨s, hs, C, hC, N, hN, hleft⟩ :=
    real_power_comparison_on_side hx (neg_ne_zero.mpr one_ne_zero) hf hg hGraph hZero
  let c₀ := if f x = 0 then 1 else |f x|
  have hc₀ : 0 < c₀ := by
    dsimp only [c₀]; split_ifs with h
    · exact zero_lt_one
    · exact abs_pos.mpr h
  refine ⟨min c₀ (min c C), lt_min hc₀ (lt_min hc hC), max n N,
    hn.trans_le (le_max_left _ _), ?_⟩
  have hBall : ∀ᶠ y in 𝓝[S] x, y ∈ ball x (min r s) :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (lt_min hr hs))
  filter_upwards [hBall, self_mem_nhdsWithin] with y hy hyS
  have hd : |y - x| < min r s := by simpa only [mem_ball, Real.dist_eq] using hy
  have hmin₀ := min_le_left c₀ (min c C)
  have hmin := min_le_right c₀ (min c C)
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hp : 0 < (-1 : ℝ) * (y - x) := by linarith
    have hsd : (-1 : ℝ) * (y - x) < s := by
      simpa only [neg_one_mul, abs_of_neg (sub_neg.mpr hlt)] using
        hd.trans_le (min_le_right r s)
    exact (mul_le_mul (hmin.trans (min_le_right c C))
      (pow_le_pow_of_le_one (abs_nonneg _) (hb y hyS) (le_max_right _ _))
      (pow_nonneg (abs_nonneg _) _) hC.le).trans (hleft y hyS hp hsd)
  · by_cases h : f y = 0
    · simp [h, hZero y hyS h, zero_pow (Nat.ne_of_gt (hn.trans_le (le_max_left n N)))]
    · have hpow : |g y| ^ max n N ≤ 1 := pow_le_one₀ (abs_nonneg _) (hb y hyS)
      have h0' : c₀ = |f y| := ite_eq_right h
      exact (mul_le_mul_of_nonneg_right hmin₀ (pow_nonneg (abs_nonneg _) _)).trans
        ((mul_le_of_le_one_right hc₀.le hpow).trans_eq h0')
  · have hp : (0 : ℝ) < 1 * (y - x) := by simpa using sub_pos.mpr hgt
    have hrd : (1 : ℝ) * (y - x) < r := by
      simpa only [one_mul, abs_of_pos (sub_pos.mpr hgt)] using hd.trans_le (min_le_left r s)
    exact (mul_le_mul (hmin.trans (min_le_left c C))
      (pow_le_pow_of_le_one (abs_nonneg _) (hb y hyS) (le_max_left _ _))
      (pow_nonneg (abs_nonneg _) _) hc.le).trans (hright y hyS hp hrd)

/-- The compact Łojasiewicz comparison on a real domain follows from
subanalyticity of the two actual graphs and inclusion of their zero sets. -/
theorem exists_compact_power_comparison_of_subanalytic_graphOn_real
    {S : Set ℝ} {f g : ℝ → ℝ} (hS : IsCompact S)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hfs : IsSubanalytic (S.graphOn f)) (hgs : IsSubanalytic (S.graphOn g))
    (hZero : ∀ t ∈ S, f t = 0 → g t = 0) :
    ∃ c > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ ∀ t ∈ S, c * |g t| ^ n ≤ |f t| := by
  obtain ⟨B, hB, hBound⟩ := (hS.image_of_continuousOn hg).isBounded.subset_ball_lt 0 (0 : ℝ)
  let G (y : ℝ) := g y / B
  have hG : ContinuousOn G S := hg.div_const _
  have hGb (y : ℝ) (hy : y ∈ S) : |G y| ≤ 1 := by
    have h := mem_ball_zero_iff.mp (hBound (mem_image_of_mem g hy))
    rw [Real.norm_eq_abs] at h
    exact (abs_div (g y) B).symm ▸ (div_le_one (by rwa [abs_of_pos hB])).mpr
      (by simpa only [abs_of_pos hB] using h.le)
  have hGs : IsSubanalytic (S.graphOn G) := by
    let φ (z : ℝ × ℝ) := (z.1, B * z.2)
    have hφ : AnalyticOnNhd ℝ φ univ :=
      analyticOnNhd_fst.prod (analyticOnNhd_const.mul analyticOnNhd_snd)
    have he : S.graphOn G = φ ⁻¹' S.graphOn g := by
      ext ⟨x, y⟩
      simp only [mem_graphOn, mem_preimage, φ, G]
      exact and_congr_right fun _ => by rw [div_eq_iff hB.ne', mul_comm]
    rw [he]
    exact hgs.preimage hφ
  have hGraph := subanalytic_joint_graph_real hfs hGs
  have hZero' (y : ℝ) (hy : y ∈ S) (h : f y = 0) : G y = 0 := by simp [G, hZero y hy h]
  let P (T : Set ℝ) : Prop :=
    ∃ c > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ ∀ y ∈ T ∩ S, c * |G y| ^ n ≤ |f y|
  have hP : P S := by
    apply hS.induction_on (p := P)
    · exact ⟨1, one_pos, 1, Nat.one_pos, fun _ h => h.1.elim⟩
    · intro A D hAD hD
      obtain ⟨c, hc, n, hn, hh⟩ := hD
      exact ⟨c, hc, n, hn, fun y hy => hh y ⟨hAD hy.1, hy.2⟩⟩
    · intro A D hA hD
      obtain ⟨c, hc, n, hn, hA⟩ := hA
      obtain ⟨d, hd, m, hm, hD⟩ := hD
      refine ⟨min c d, lt_min hc hd, max n m, hn.trans_le (le_max_left _ _), fun y hy => ?_⟩
      rcases hy.1 with hyA | hyD
      · exact (mul_le_mul (min_le_left _ _)
          (pow_le_pow_of_le_one (abs_nonneg _) (hGb y hy.2) (le_max_left n m))
          (pow_nonneg (abs_nonneg _) _) hc.le).trans (hA y ⟨hyA, hy.2⟩)
      · exact (mul_le_mul (min_le_right _ _)
          (pow_le_pow_of_le_one (abs_nonneg _) (hGb y hy.2) (le_max_right n m))
          (pow_nonneg (abs_nonneg _) _) hd.le).trans (hD y ⟨hyD, hy.2⟩)
    · intro x hx
      obtain ⟨c, hc, n, hn, hLoc⟩ :=
        real_power_comparison_locally_of_abs_le_one hx hf hG hGraph hZero' hGb
      exact ⟨{y | c * |G y| ^ n ≤ |f y|}, hLoc, c, hc, n, hn, fun _ hy => hy.1⟩
  obtain ⟨c, hc, n, hn, hh⟩ := hP
  refine ⟨c / B ^ n, div_pos hc (pow_pos hB _), n, hn, fun y hy => ?_⟩
  calc
    c / B ^ n * |g y| ^ n = c * |G y| ^ n := by
      simp only [G, abs_div, abs_of_pos hB, div_pow]
      ring
    _ ≤ |f y| := hh y ⟨hy, hy⟩

end RealAnalyticGeometry
