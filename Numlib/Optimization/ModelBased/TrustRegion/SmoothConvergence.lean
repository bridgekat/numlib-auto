/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Numlib.Optimization.ModelBased.QuadraticModel

/-!
# Smooth trust-region runs with Cauchy decrease

Every cluster point with locally bounded quadratic models is stationary. The
radius floor after acceptance and halving after rejection ensure that a
nonstationary center cannot stay in the inner iteration indefinitely.
-/

open Filter InnerProductSpace Metric Set Topology

namespace Optimization

open Subproblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An infinite smooth trust-region run with Cauchy-ray decrease and a
positive lower bound on the radius immediately after any accepted step. -/
structure CauchyTrustRegionRun (f : E → ℝ) (γ ρ Δmin : ℝ) (H : ℕ → E →L[ℝ] E)
    (x d : ℕ → E) (Δ : ℕ → ℝ) : Prop where
  acceptance_parameter : γ ∈ Ioo 0 1
  fraction_pos : 0 < ρ
  radius_floor : 0 < Δmin
  radius_pos (k : ℕ) : 0 < Δ k
  direction_norm (k : ℕ) : ‖d k‖ ≤ Δ k
  ray_decrease (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (hΔ : t * ‖gradient f (x k)‖ ≤ Δ k) :
    ρ * (-quadModel (gradient f (x k)) (H k) (-(t • gradient f (x k)))) ≤
      -quadModel (gradient f (x k)) (H k) (d k)
  predicted_pos (k : ℕ) : 0 < -quadModel (gradient f (x k)) (H k) (d k)
  accept (k : ℕ) :
    f (x k + d k) ≤ f (x k) - γ * (-quadModel (gradient f (x k)) (H k) (d k)) →
      x (k + 1) = x k + d k ∧ Δmin ≤ Δ (k + 1)
  reject (k : ℕ) :
    ¬ f (x k + d k) ≤ f (x k) - γ * (-quadModel (gradient f (x k)) (H k) (d k)) →
      x (k + 1) = x k ∧ Δ (k + 1) = Δ k / 2

variable {f : E → ℝ} {γ ρ Δmin : ℝ} {H : ℕ → E →L[ℝ] E} {x d : ℕ → E} {Δ : ℕ → ℝ}

local notation "pred" => fun k ↦ -quadModel (gradient f (x k)) (H k) (d k)

/-- The objective values of a Cauchy-decrease trust-region run are nonincreasing. -/
theorem CauchyTrustRegionRun.antitone (h : CauchyTrustRegionRun f γ ρ Δmin H x d Δ) :
    Antitone (f ∘ x) := by
  apply antitone_nat_of_succ_le
  intro k
  change f (x (k + 1)) ≤ f (x k)
  by_cases hc : f (x k + d k) ≤ f (x k) - γ * pred k
  · rw [(h.accept k hc).1]
    exact hc.trans (sub_le_self _ (mul_nonneg h.acceptance_parameter.1.le (h.predicted_pos k).le))
  · rw [(h.reject k hc).1]

omit [CompleteSpace E] in
private theorem exists_local_fderiv_remainder {a : E} (hf : ContDiffAt ℝ 1 f a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ z ∈ ball a r, ∀ v : E, ‖v‖ ≤ r →
      |f (z + v) - f z - fderiv ℝ f z v| ≤ ε * ‖v‖ := by
  let L := fderiv ℝ f a
  have hlo := (hf.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.bound (half_pos hε)
  obtain ⟨r₁, hr₁, hrem⟩ := Metric.eventually_nhds_iff_ball.mp hlo
  have hc := ((hf.continuousAt_fderiv one_ne_zero).tendsto.sub_const L).norm
  have hc₀ : Tendsto (fun z ↦ ‖fderiv ℝ f z - L‖) (𝓝 a) (𝓝 0) := by
    simpa only [L, sub_self, norm_zero] using hc
  obtain ⟨r₂, hr₂, hdiff⟩ := Metric.eventually_nhds_iff_ball.mp
    (hc₀.eventually (gt_mem_nhds (half_pos hε)))
  let r := min r₁ r₂ / 3
  have hr : 0 < r := div_pos (lt_min hr₁ hr₂) (by norm_num)
  have hr₁' : 2 * r < r₁ := by
    have hh := min_le_left r₁ r₂
    dsimp [r]
    linarith
  have hr₂' : r ≤ r₂ := by
    have hh := min_le_right r₁ r₂
    dsimp [r]
    linarith
  refine ⟨r, hr, fun z hz v hv ↦ ?_⟩
  have hz' : dist z a < r := hz
  have hvz : dist (z + v) z = ‖v‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  have hza : dist (z + v) a < r₁ := by
    have ht := dist_triangle (z + v) z a
    rw [hvz] at ht
    linarith
  have hp : (z + v, z) ∈ ball (a, a) r₁ := by
    change dist (z + v, z) (a, a) < r₁
    rw [Prod.dist_eq, sup_lt_iff]
    exact ⟨hza, by linarith⟩
  have hh := hrem (z + v, z) hp
  dsimp at hh
  rw [add_sub_cancel_left] at hh
  have hfd := ((fderiv ℝ f z - L).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hdiff z (hz'.trans_le hr₂')).le (norm_nonneg v))
  rw [sub_apply, Real.norm_eq_abs] at hfd
  calc
    _ = |(f (z + v) - f z - L v) - (fderiv ℝ f z v - L v)| := by ring_nf
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := (add_le_add hh hfd).trans_eq (by ring)

private theorem CauchyTrustRegionRun.cauchy_bound
    (h : CauchyTrustRegionRun f γ ρ Δmin H x d Δ) {b B : ℝ} (hb : 0 < b) (hB : 0 < B)
    {k : ℕ} (hgrad : b ≤ ‖gradient f (x k)‖) (hH : ‖H k‖ ≤ B) :
    ρ * (b / 2) * min (b / (1 + B)) (Δ k) ≤ pred k := by
  obtain ⟨t, ht⟩ := exists_isCauchyStep (gradient f (x k)) (H k) (h.radius_pos k).le
  have hlow := neg_quadModel_cauchy_ge ht
  have hray := h.ray_decrease k t ht.1 ht.2.1
  have hratio : b / (1 + B) ≤ ‖gradient f (x k)‖ / (1 + ‖H k‖) :=
    (div_le_div_of_nonneg_left hb.le (by positivity) (by linarith)).trans
      (div_le_div_of_nonneg_right hgrad (by positivity))
  have hprod := mul_le_mul (div_le_div_of_nonneg_right hgrad zero_le_two)
    (min_le_min hratio le_rfl) (le_min (by positivity) (h.radius_pos k).le) (by positivity)
  calc
    _ = ρ * (b / 2 * min (b / (1 + B)) (Δ k)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hprod.trans hlow) h.fraction_pos.le).trans hray

/-- A smooth Cauchy-decrease trust-region run is stationary at any cluster
point with models bounded in a neighborhood of that point. -/
theorem CauchyTrustRegionRun.gradient_eq_zero_of_mapClusterPt
    (h : CauchyTrustRegionRun f γ ρ Δmin H x d Δ) (hbdd : BddBelow (range (f ∘ x)))
    {a : E} (ha : MapClusterPt a atTop x) (hf : ContDiffAt ℝ 1 f a)
    (hH : ∃ B > 0, ∃ r > 0, ∀ k, x k ∈ ball a r → ‖H k‖ ≤ B) :
    gradient f a = 0 := by
  by_contra hg
  let b := ‖gradient f a‖ / 2
  have hb : 0 < b := half_pos (norm_pos_iff.mpr hg)
  have hgc : ContinuousAt (gradient f) a :=
    (toDual ℝ E).symm.continuous.continuousAt.comp (hf.continuousAt_fderiv one_ne_zero)
  obtain ⟨r₁, hr₁, hg₁⟩ := Metric.eventually_nhds_iff_ball.mp
    (hgc.norm.tendsto.eventually (lt_mem_nhds (show b < ‖gradient f a‖ by
      dsimp [b]; linarith [norm_pos_iff.mpr hg])))
  obtain ⟨B, hB, r₂, hr₂, hB₂⟩ := hH
  let c := ρ * (b / 2)
  have hc : 0 < c := mul_pos h.fraction_pos (half_pos hb)
  have hγ := h.acceptance_parameter
  let ε := (1 - γ) * c / 2
  have hε : 0 < ε := half_pos (mul_pos (sub_pos.mpr hγ.2) hc)
  obtain ⟨r₃, hr₃, hrem⟩ := exists_local_fderiv_remainder hf hε
  let r := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have hrr₁ : r ≤ r₁ := min_le_left _ _
  have hrr₂ : r ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hrr₃ : r ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  let s := b / (1 + B)
  have hs : 0 < s := div_pos hb (by positivity)
  let t := min (min (r / 2) s) (min Δmin ((1 - γ) * c / (1 + B)))
  have ht : 0 < t := lt_min (lt_min (half_pos hr) hs)
    (lt_min h.radius_floor (div_pos (mul_pos (sub_pos.mpr hγ.2) hc) (by positivity)))
  have htr : t ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hts : t ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have htf : t ≤ Δmin := (min_le_right _ _).trans (min_le_left _ _)
  have htε : t ≤ (1 - γ) * c / (1 + B) := (min_le_right _ _).trans (min_le_right _ _)
  have hpred (k : ℕ) (hk : x k ∈ ball a r) : c * min s (Δ k) ≤ pred k :=
    h.cauchy_bound hb hB (hg₁ (x k) ((mem_ball.mp hk).trans_le hrr₁)).le
      (hB₂ k ((mem_ball.mp hk).trans_le hrr₂))
  have hsmall (k : ℕ) (hk : x k ∈ ball a r) (hkΔ : Δ k ≤ t) :
      f (x k + d k) ≤ f (x k) - γ * pred k := by
    have hdn := h.direction_norm k
    have hdn₃ : ‖d k‖ ≤ r₃ := hdn.trans (hkΔ.trans (htr.trans ((half_le_self hr.le).trans hrr₃)))
    have hrem₁ := (le_abs_self _).trans (hrem (x k) ((mem_ball.mp hk).trans_le hrr₃) (d k) hdn₃)
    have hi : -inner ℝ (d k) (H k (d k)) ≤ B * ‖d k‖ ^ 2 := by
      rw [real_inner_comm]
      have ha : |inner ℝ (H k (d k)) (d k)| ≤ ‖H k‖ * ‖d k‖ ^ 2 := by
        simpa using (H k).abs_re_inner_apply_self_le (d k)
      exact (neg_le_abs _).trans (ha.trans
        (mul_le_mul_of_nonneg_right (hB₂ k ((mem_ball.mp hk).trans_le hrr₂)) (sq_nonneg _)))
    have hbt : B * ‖d k‖ ≤ (1 - γ) * c := by
      have hprod := (le_div_iff₀ (show (0 : ℝ) < 1 + B by positivity)).mp htε
      have hmul := mul_le_mul_of_nonneg_right (hdn.trans hkΔ) hB.le
      nlinarith only [hprod, hmul, ht.le]
    have hq : B * ‖d k‖ ^ 2 / 2 ≤ ε * ‖d k‖ := by
      have hh := mul_le_mul_of_nonneg_right hbt (norm_nonneg (d k))
      dsimp only [ε]
      nlinarith only [hh]
    have hp := hpred k hk
    rw [min_eq_right (hkΔ.trans hts)] at hp
    have he₁ : 2 * ε * ‖d k‖ ≤ (1 - γ) * pred k := by
      have h₁ := mul_le_mul_of_nonneg_left hdn (mul_nonneg (sub_nonneg.mpr hγ.2.le) hc.le)
      have h₂ := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hγ.2.le)
      dsimp only [ε]
      nlinarith only [h₁, h₂]
    dsimp only at he₁ ⊢
    rw [quadModel_def, inner_gradient_left] at he₁ ⊢
    nlinarith only [he₁, hrem₁, hq, hi]
  have hlim := tendsto_atTop_ciInf h.antitone hbdd
  have hgap : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  have hgt : 0 < γ * (c * (t / 2)) := mul_pos hγ.1 (mul_pos hc (half_pos ht))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hgap.eventually (gt_mem_nhds hgt))
  have hfail (k : ℕ) (hk : N ≤ k) (hkx : x k ∈ ball a r) (hkΔ : t / 2 ≤ Δ k) :
      ¬ f (x k + d k) ≤ f (x k) - γ * pred k := by
    intro hac
    have hpred' : c * (t / 2) ≤ pred k := (mul_le_mul_of_nonneg_left
      (le_min ((half_le_self ht.le).trans hts) hkΔ) hc.le).trans (hpred k hkx)
    have hh := mul_le_mul_of_nonneg_left hpred' hγ.1.le
    have hlt := hN k hk
    rw [(h.accept k hac).1] at hlt
    linarith only [hh, hlt, hac]
  have hno_large (k : ℕ) (hk : N ≤ k) (hkx : x k ∈ ball a r) (hkΔ : t ≤ Δ k) : False := by
    have hstay (j : ℕ) : x (k + j) = x k ∧ Δ (k + j) = Δ k / (2 : ℝ) ^ j ∧
        t ≤ Δ (k + j) := by
      induction j with
      | zero => simpa using hkΔ
      | succ j ih =>
        obtain ⟨hxj, hΔj, hΔt⟩ := ih
        have hcenter : x (k + j) ∈ ball a r := hxj.symm ▸ hkx
        have hreject := h.reject (k + j)
          (hfail (k + j) (by omega) hcenter ((half_le_self ht.le).trans hΔt))
        have hnorm : Δ (k + j + 1) = Δ k / (2 : ℝ) ^ (j + 1) := by
          rw [hreject.2, hΔj, pow_succ, div_div]
        have hbound : t / 2 ≤ Δ (k + j + 1) := by
          rw [hreject.2]
          linarith only [hΔt]
        have hgood : t ≤ Δ (k + j + 1) := by
          by_contra! hh
          have hcenter' : x (k + j + 1) ∈ ball a r := hreject.1.symm ▸ hcenter
          exact hfail _ (by omega) hcenter' hbound (hsmall _ hcenter' hh.le)
        exact ⟨hreject.1.trans hxj, hnorm, hgood⟩
    have hzero : Tendsto (fun j : ℕ ↦ Δ k / (2 : ℝ) ^ j) atTop (𝓝 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)
      simpa only [div_eq_mul_inv, mul_zero, one_div, one_mul, inv_pow] using hp.const_mul (Δ k)
    have hcontra := ge_of_tendsto' hzero (fun j ↦ (hstay j).2.1 ▸ (hstay j).2.2)
    exact ht.not_ge hcontra
  obtain ⟨κ, hκ, hxa⟩ := ha.tendsto_subseq
  have hknear := hxa.eventually (ball_mem_nhds a (half_pos hr))
  have hklate : ∀ᶠ j : ℕ in atTop, N ≤ κ j := hκ.tendsto_atTop.eventually_ge_atTop N
  obtain ⟨j, hjr, hjn⟩ := (hknear.and hklate).exists
  let k := κ j
  change dist (x k) a < r / 2 at hjr
  have hkx : x k ∈ ball a r := (mem_ball.mp hjr).trans_le (half_le_self hr.le)
  have hkΔ : Δ k ≤ t := le_of_not_ge (hno_large k hjn hkx)
  obtain ⟨hn, hrn⟩ := h.accept k (hsmall k hkx hkΔ)
  have hxnext : x (k + 1) ∈ ball a r := by
    have hdi := dist_triangle (x k + d k) (x k) a
    have he : dist (x k + d k) (x k) = ‖d k‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    rw [mem_ball, hn]
    rw [he] at hdi
    have h₁ := (h.direction_norm k).trans (hkΔ.trans htr)
    exact lt_of_le_of_lt hdi (by linarith only [h₁, hjr])
  exact hno_large (k + 1) (by omega) hxnext (htf.trans hrn)

end Optimization
