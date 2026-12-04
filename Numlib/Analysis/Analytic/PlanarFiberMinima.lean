/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PreparedParameterFamilies
import Numlib.Analysis.Analytic.ThinLowerEnvelope
import Numlib.Analysis.Analytic.UnivariateProjection

/-!
# Vertical minima of bounded semianalytic planar sets
-/

open Bornology Filter Metric Polynomial Set SignType Topology
open scoped BigOperators Polynomial

namespace RealAnalyticGeometry

private theorem exists_vertical_upper_chart {S : Set (ℝ × ℝ)}
    (hS : IsSemianalytic S) (z₀ : ℝ × ℝ) :
    ∃ W ∈ 𝓝 z₀, IsSemianalytic {z : ℝ × ℝ | ∃ y, (z.1, y) ∈ S ∩ W ∧ y < z.2} := by
  classical
  obtain ⟨A, P, hA, hRep⟩ := exists_analytic_sign_germs (fun _ : Unit => S) (fun _ => hS) z₀
  let f (i : A) (z : ℝ × ℝ) := i.val z.swap
  have hf (i : A) : AnalyticAt ℝ (f i) z₀.swap :=
    (hA i).fun_comp_of_eq (analyticAt_snd.prod analyticAt_fst) (Prod.swap_swap z₀)
  obtain ⟨e, d, k, a, σ, ha, hs⟩ :=
    exists_prepared_sign_family_preserving_scalar f z₀.2 z₀.1 hf
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ ℝ - 1))
  let v := e (0, 1)
  have hve : v ≠ 0 := fun h =>
    one_ne_zero (congrArg Prod.snd (e.injective (h.trans e.map_zero.symm)))
  have hline (s : ℝ) : e (0, s) = s * v := by
    have hscale : (0, s) = s • ((0, 1) : H × ℝ) := by
      ext <;> simp
    rw [hscale, map_smul]
    rfl
  let φ (t : ℝ × ℝ) := (z₀.1 + t.1, z₀.2 + t.2 * v)
  have hφ : Continuous φ := (continuous_const.add continuous_fst).prodMk
    (continuous_const.add (continuous_snd.mul continuous_const))
  have hφ₀ : φ 0 = z₀ := by
    change (z₀.1 + 0, z₀.2 + 0 * v) = z₀
    simp
  have hφt : Tendsto φ (𝓝 0) (𝓝 z₀) := hφ₀ ▸ hφ.continuousAt.tendsto
  let ψ (t : ℝ × ℝ) : (H × ℝ) × ℝ := ((0, t.1), t.2)
  have hψ : Continuous ψ := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have hψt : Tendsto ψ (𝓝 0) (𝓝 0) := hψ.continuousAt
  let Q (s : A → SignType) (w : SignType) : Prop := P () (fun i => w ^ k i * σ i * s i)
  have hsign : ∀ᶠ t : ℝ × ℝ in 𝓝 0, φ t ∈ S ↔
      Q (fun i => sign ((monicWithLowerCoefficients (d i) (a i · (0, t.1))).eval t.2))
        (sign t.1) := by
    filter_upwards [hφt.eventually hRep, hψt.eventually hs] with t ht hs'
    rw [ht ()]
    exact iff_of_eq (congrArg (P ()) (funext fun i => by
      simpa only [f, ψ, Prod.swap, hline, φ] using hs' i))
  have hcoeff : ∀ᶠ x : ℝ in 𝓝 z₀.1, ∀ i : A, ∀ j ∈ Finset.range (d i),
      AnalyticAt ℝ (fun y : ℝ => a i j (0, y - z₀.1)) x := by
    apply eventually_all.mpr
    intro i
    apply (eventually_all_finset (Finset.range (d i))).mpr
    intro j _
    exact ((ha i j).fun_comp_of_eq (analyticAt_const.prod (analyticAt_id.sub analyticAt_const))
      (Prod.ext rfl (sub_self _))).eventually_analyticAt
  obtain ⟨s₁, hs₁, hB₁⟩ := Metric.mem_nhds_iff.mp hsign
  obtain ⟨s₂, hs₂, hB₂⟩ := Metric.mem_nhds_iff.mp hcoeff
  let r := min (s₁ / 2) (s₂ / 2)
  have hr : 0 < r := lt_min (half_pos hs₁) (half_pos hs₂)
  have hr₁ : r < s₁ := (min_le_left _ _).trans_lt (half_lt_self hs₁)
  have hr₂ : r < s₂ := (min_le_right _ _).trans_lt (half_lt_self hs₂)
  let T₀ := closedBall z₀.1 r
  let J := Ioo (-r) r
  let W := T₀ ×ˢ ((fun s : ℝ => z₀.2 + s * v) '' J)
  have hW : W ∈ 𝓝 z₀ := by
    have inv : Tendsto (fun u : ℝ => (u - z₀.2) / v) (𝓝 z₀.2) (𝓝 0) := by
      have ht : Continuous (fun u : ℝ => (u - z₀.2) / v) :=
        (continuous_id.sub continuous_const).div_const _
      simpa only [sub_self, zero_div] using ht.continuousAt.tendsto (x := z₀.2)
    have hJ : J ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hr) hr
    have hvert : ((fun s : ℝ => z₀.2 + s * v) '' J) ∈ 𝓝 z₀.2 := by
      filter_upwards [inv.eventually hJ] with u hu
      refine ⟨(u - z₀.2) / v, hu, ?_⟩
      change z₀.2 + (u - z₀.2) / v * v = u
      rw [div_mul_cancel₀ _ hve]
      abel
    exact mem_nhds_prod_iff.mpr ⟨T₀, closedBall_mem_nhds _ hr, _, hvert, subset_rfl⟩
  let T := T₀ ×ˢ (univ : Set ℝ)
  have hTs : IsSemianalytic T := (isSemianalytic_closedBall _ _).prod (by
    simpa using isSemianalytic_setOf_eq (analyticOnNhd_const (v := (0 : ℝ)) (s := univ))
      (analyticOnNhd_const (v := (0 : ℝ))))
  have hTc : IsClosed T := isClosed_closedBall.prod isClosed_univ
  let R := analyticOnNhdSubring T
  have haq (i : A) (j : ℕ) (h : j < d i) :
      AnalyticOnNhd ℝ (fun y : ℝ => a i j (0, y - z₀.1)) T₀ :=
    fun x hx => hB₂ (closedBall_subset_ball hr₂ hx) i j (Finset.mem_range.mpr h)
  let a' (i : A) (j : ℕ) : R :=
    if h : j < d i then ⟨fun z => a i j (0, z.1 - z₀.1),
      (haq i j h).comp analyticOnNhd_fst (fun _ hz => hz.1)⟩ else 0
  let cParam : R := ⟨fun x => x.1 - z₀.1, analyticOnNhd_fst.sub analyticOnNhd_const⟩
  let cOrd : R := ⟨fun x => z₀.2 - x.2, analyticOnNhd_const.sub analyticOnNhd_snd⟩
  let cDir : R := ⟨fun _ => v, analyticOnNhd_const⟩
  let q : A ⊕ Bool → R[X] := Sum.elim (fun i => monicWithLowerCoefficients (d i) (a' i))
    (fun h => if h then C cOrd + C cDir * X else C cParam)
  let P' (s : A ⊕ Bool → SignType) : Prop :=
    s (.inr true) = -1 ∧ Q (fun i => s (.inl i)) (s (.inr false))
  let lo : R := ⟨fun _ => -r, analyticOnNhd_const⟩
  let hi : R := ⟨fun _ => r, analyticOnNhd_const⟩
  have hproj := isSemianalytic_bounded_polynomial_projection hTc hTs lo hi q P'
  have hq (i : A) (z : ℝ × ℝ) (s : ℝ) :
      (q (.inl i)).eval₂ (evalAnalyticOnNhdSubring T z) s =
        (monicWithLowerCoefficients (d i) (a i · (0, z.1 - z₀.1))).eval s := by
    rw [eval_monicWithLowerCoefficients]
    simp only [q, Sum.elim_inl, monicWithLowerCoefficients, eval₂_add, eval₂_pow, eval₂_X,
      eval₂_finsetSum, eval₂_monomial]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [a', dite_eq_left (Finset.mem_range.mp hj)]
    rfl
  have hs₀ (z : ℝ × ℝ) (s : ℝ) :
      (q (.inr false)).eval₂ (evalAnalyticOnNhdSubring T z) s = z.1 - z₀.1 := by
    simp only [q, Sum.elim_inr, Bool.false_eq_true, ite_false, eval₂_C]
    rfl
  have hs₁ (z : ℝ × ℝ) (s : ℝ) :
      (q (.inr true)).eval₂ (evalAnalyticOnNhdSubring T z) s = z₀.2 + s * v - z.2 := by
    simp only [q, Sum.elim_inr, ite_true, eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
    change (z₀.2 - z.2) + v * s = _
    ring
  have htest (x : ℝ) (hx : x ∈ T₀) (s : ℝ) (hs : s ∈ J) :
      (x, z₀.2 + s * v) ∈ S ↔
        Q (fun i => sign ((monicWithLowerCoefficients (d i) (a i · (0, x - z₀.1))).eval s))
          (sign (x - z₀.1)) := by
    have hnear : (x - z₀.1, s) ∈ ball 0 s₁ := by
      change (x - z₀.1, s) ∈ ball (0, 0) s₁
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_0_eq_abs, Real.dist_0_eq_abs]
      exact ⟨(show |x - z₀.1| ≤ r from hx).trans_lt hr₁, (abs_lt.mpr hs).trans hr₁⟩
    have h := hB₁ hnear
    change (z₀.1 + (x - z₀.1), z₀.2 + s * v) ∈ S ↔ _ at h
    rwa [show z₀.1 + (x - z₀.1) = x by abel] at h
  refine ⟨W, hW, ?_⟩
  convert hproj using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, T, mem_prod, mem_univ, and_true]
  change (∃ y, (z.1, y) ∈ S ∩ W ∧ y < z.2) ↔
    z.1 ∈ T₀ ∧ ∃ s ∈ J, P' (fun i => sign ((q i).eval₂ (evalAnalyticOnNhdSubring T z) s))
  simp only [P', hq, hs₀, hs₁, sign_eq_neg_one_iff, sub_neg]
  constructor
  · rintro ⟨y, ⟨hy, hx, s, hs, rfl⟩, hlt⟩
    exact ⟨hx, s, hs, hlt, (htest z.1 hx s hs).mp hy⟩
  · rintro ⟨hx, s, hs, hlt, hp⟩
    exact ⟨z₀.2 + s * v, ⟨(htest z.1 hx s hs).mpr hp, hx, s, hs, rfl⟩, hlt⟩

/-- For a bounded semianalytic planar set, the strict upper set of its
vertical fibers is semianalytic. -/
theorem IsSemianalytic.isSemianalytic_strict_vertical_upper_set {S : Set (ℝ × ℝ)}
    (hS : IsSemianalytic S) (hb : IsBounded S) :
    IsSemianalytic {z : ℝ × ℝ | ∃ y, (z.1, y) ∈ S ∧ y < z.2} := by
  classical
  choose W hW hsem using exists_vertical_upper_chart hS
  obtain ⟨F, hF⟩ := hb.isCompact_closure.elim_nhds_subcover' (fun z _ => W z) (fun z _ => hW z)
  have he : {z : ℝ × ℝ | ∃ y, (z.1, y) ∈ S ∧ y < z.2} =
      ⋃ w ∈ F, {z : ℝ × ℝ | ∃ y, (z.1, y) ∈ S ∩ W w ∧ y < z.2} := by
    ext z
    constructor
    · rintro ⟨y, hy, hlt⟩
      obtain ⟨w, hw, hyW⟩ := mem_iUnion₂.mp (hF (subset_closure hy))
      exact mem_iUnion₂.mpr ⟨w, hw, y, ⟨hy, hyW⟩, hlt⟩
    · intro hz
      obtain ⟨w, _, y, hy, hlt⟩ := mem_iUnion₂.mp hz
      exact ⟨y, hy.1, hlt⟩
  rw [he]
  exact IsSemianalytic.biUnion_finset fun w _ => hsem w

/-- The graph of the attained minima on the vertical fibers of a bounded
semianalytic planar set is semianalytic. -/
theorem IsSemianalytic.isSemianalytic_vertical_minima {S : Set (ℝ × ℝ)}
    (hS : IsSemianalytic S) (hb : IsBounded S) :
    IsSemianalytic {z : ℝ × ℝ | z ∈ S ∧ ∀ y, (z.1, y) ∈ S → z.2 ≤ y} := by
  convert hS.sdiff (hS.isSemianalytic_strict_vertical_upper_set hb) using 1
  ext z
  simp only [mem_ofPred_eq, Set.mem_sdiff, not_exists, not_and, not_lt]

/-- An attained vertical minimum of the planar joint image gives the
power comparison of two continuous functions on a compact set. -/
theorem exists_compact_power_comparison_of_semianalytic_joint_image {E : Type*}
    [TopologicalSpace E] [T2Space E] {S : Set E} {f g : E → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hz : ∀ x ∈ S, f x = 0 → g x = 0)
    (hImage : IsSemianalytic ((fun x => (|g x|, |f x|)) '' S)) :
    ∃ ρ > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ ∀ x ∈ S, ρ * |g x| ^ n ≤ |f x| := by
  apply exists_compact_power_comparison_of_semianalytic_lowerEnvelope hS hf hg hz
  have hc := hS.image_of_continuousOn (hg.abs.prodMk hf.abs)
  convert hImage.isSemianalytic_vertical_minima hc.isBounded using 1
  ext z
  constructor
  · rintro ⟨x, hx, hxg, hxf, hmin⟩
    exact ⟨⟨x, hx, Prod.ext hxg hxf⟩, fun y ⟨w, hw, he⟩ =>
      (hmin w hw (congrArg Prod.fst he)).trans_eq (congrArg Prod.snd he)⟩
  · rintro ⟨⟨x, hx, he⟩, hmin⟩
    refine ⟨x, hx, congrArg Prod.fst he, congrArg Prod.snd he, fun w hw hgw => ?_⟩
    exact hmin _ ⟨w, hw, Prod.ext hgw rfl⟩

end RealAnalyticGeometry
