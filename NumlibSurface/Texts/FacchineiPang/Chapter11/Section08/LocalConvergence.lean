/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Smoothing.Regularity
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section08.LocalNewton

/-!
# Local convergence with control of smoothed residual values
-/

open Set Filter Metric InnerProductSpace
open scoped Topology

namespace FacchineiPang.Chapter11

variable {P E : Type*} [NormedAddCommGroup P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1500000 in
-- Uniform invertibility and a small augmented model imply a contracting unit trial.
/-- Corrected Theorem 11.8.8(b) of [facchinei2003finite]. An
augmented first-order model for the actual smoothing values gives
convergence of the whole outer sequence with vanishing error ratios.
The augmented model holds under the printed Jacobian model and a
locally uniform first-order bound on smoothing value errors. -/
theorem theorem_11_8_8_b_corrected {s : SmoothingSearchParameters} {G : E → E}
    {S : P → E → E} {P₀ : Set P} {x : ℕ → E} {ε : ℕ → P} {q : E}
    (h : algorithm_11_8_6 s G S P₀ x ε) (hS : IsSmoothingOn S G P₀ univ)
    (hq₀ : G q = 0)
    (hJ : HasSmoothingJacobianLimitsIn S P₀ univ q (clarkeJacobianWithin G univ q))
    (hReg : ∀ A ∈ clarkeJacobianWithin G univ q, Function.Bijective A)
    {K R : ℝ} (hK : 0 < K) (hR : 0 < R)
    (hUpper : ∀ y ∈ ball q R, ‖G y‖ ≤ K * ‖y - q‖)
    (hModel : ∀ η > (0 : ℝ), ∀ᶠ y in 𝓝 q, G y ≠ 0 →
      ∀ p ∈ P₀, p ≠ 0 → ‖p‖ ≤ squaredResidualMerit G y →
        ‖S p y + fderiv ℝ (S p) y (q - y)‖ ≤ η * ‖y - q‖)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) (hq : Tendsto (x ∘ κ) atTop (𝓝 q)) :
    Tendsto x atTop (𝓝 q) ∧
      Tendsto (fun k => ‖x (k + 1) - q‖ / ‖x k - q‖) atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, S (ε k) (x k) +
        fderiv ℝ (S (ε k)) (x k) (x (k + 1) - x k) = 0 := by
  obtain ⟨c, hc, r, hr, hbound⟩ := hJ.exists_uniform_bounds hReg
  let M := 1 / c
  have hM : 0 < M := div_pos one_pos hc
  let e (y : E) := ‖y - q‖
  have he : Tendsto e (𝓝 q) (𝓝 0) := by
    have hE : Continuous e := by dsimp only [e]; fun_prop
    simpa only [e, sub_self, norm_zero] using hE.tendsto q
  have heb (v : ℝ) (hv : 0 < v) : ∀ᶠ y in 𝓝 q, e y < v := he.eventually (gt_mem_nhds hv)
  have hpar : ∀ᶠ y in 𝓝 q, squaredResidualMerit G y < r := by
    have hC : Tendsto (fun y => (1 / 2 : ℝ) * (K * e y) ^ 2) (𝓝 q) (𝓝 0) := by
      simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0)] using
        ((he.const_mul K).pow 2).const_mul (1 / 2)
    filter_upwards [ball_mem_nhds q hR, hC.eventually (gt_mem_nhds hr)] with y hy hc'
    have hu := pow_le_pow_left₀ (norm_nonneg _) (hUpper y hy) 2
    exact (mul_le_mul_of_nonneg_left hu (by norm_num)).trans_lt hc'
  have hJnear : ∀ᶠ y in 𝓝 q, ∀ p ∈ P₀, p ≠ 0 → ‖p‖ ≤ squaredResidualMerit G y →
      ‖fderiv ℝ (S p) y‖ ≤ M ∧ ∀ d, c * ‖d‖ ≤ ‖fderiv ℝ (S p) y d‖ := by
    filter_upwards [heb r hr, hpar] with y hy hp yε hmem hn hcap
    exact hbound y (mem_univ _) hy yε hmem hn (hcap.trans_lt hp)
  have hLower : ∀ᶠ y in 𝓝 q, G y ≠ 0 → (c / 2) * e y ≤ ‖G y‖ := by
    filter_upwards [hJnear, hModel (c / 2) (half_pos hc)] with y hy hm hy₀
    obtain ⟨p, hp, hplim⟩ := hS.exists_nonzero_sequence
    have ht : Tendsto (fun k => S (p k) y) atTop (𝓝 (G y)) :=
      hS.tendsto_value (mem_univ _) hplim tendsto_const_nhds
        (Eventually.of_forall fun k => (hp k).1) (Eventually.of_forall fun _ => mem_univ _)
    have hpos : 0 < squaredResidualMerit G y :=
      mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hy₀))
    have hn : Tendsto (fun k => ‖p k‖) atTop (𝓝 0) := by simpa only [norm_zero] using hplim.norm
    refine ge_of_tendsto ht.norm ?_
    filter_upwards [hn.eventually (ge_mem_nhds hpos)] with k hk
    let A := fderiv ℝ (S (p k)) y
    have heq : ‖q - y‖ = e y := norm_sub_rev q y
    have hL := (hy (p k) (hp k).1 (hp k).2 hk).2 (q - y)
    have hm' := hm hy₀ (p k) (hp k).1 (hp k).2 hk
    have htri : ‖A (q - y)‖ ≤ ‖S (p k) y + A (q - y)‖ + ‖S (p k) y‖ := by
      have hz := norm_sub_le (S (p k) y + A (q - y)) (S (p k) y)
      rwa [add_sub_cancel_left] at hz
    change c * ‖q - y‖ ≤ ‖A (q - y)‖ at hL
    rw [heq] at hL
    change (c / 2) * e y ≤ ‖S (p k) y‖
    linarith only [hL, htri, hm']
  have hguard₁ : ∀ᶠ y in 𝓝 q, s.ρ * (2 * e y) ^ (s.p - 2) ≤ c ^ 2 := by
    have hp : 0 < s.p - 2 := sub_pos.mpr s.p_gt
    have he₂ : Tendsto (fun y => 2 * e y) (𝓝 q) (𝓝 0) := by
      simpa only [mul_zero] using he.const_mul 2
    have ht := ((Real.continuous_rpow_const hp.le).tendsto (0 : ℝ)).comp he₂
    have hz : Tendsto (fun y => s.ρ * (2 * e y) ^ (s.p - 2)) (𝓝 q) (𝓝 0) := by
      simpa only [mul_zero, Real.zero_rpow hp.ne', Function.comp_apply] using ht.const_mul s.ρ
    exact hz.eventually (ge_mem_nhds (sq_pos_of_pos hc))
  have hguard₂ : ∀ᶠ y in 𝓝 q, s.ρ₁ * M ^ 4 * (2 * e y) ≤ 1 := by
    have hz : Tendsto (fun y => s.ρ₁ * M ^ 4 * (2 * e y)) (𝓝 q) (𝓝 0) := by
      simpa only [mul_zero] using (he.const_mul 2).const_mul (s.ρ₁ * M ^ 4)
    exact hz.eventually (ge_mem_nhds zero_lt_one)
  have hLocal (θ : ℝ) (hθ : 0 < θ) : ∀ᶠ y in 𝓝 q, G y ≠ 0 →
      ∀ p ∈ P₀, p ≠ 0 → ‖p‖ ≤ squaredResidualMerit G y →
        ∀ z, smoothingCycle s G (S p) p y z → e z ≤ θ * e y ∧
          S p y + fderiv ℝ (S p) y (z - y) = 0 := by
    let α := min θ (min (1 / 2) (c / (4 * K)))
    have hα : 0 < α := lt_min hθ (lt_min (by norm_num) (div_pos hc (by positivity)))
    have hα₂ : α ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hαK : K * α ≤ c / 4 := by
      have hu := (le_div_iff₀ (show 0 < 4 * K by positivity)).mp
        ((min_le_right θ _).trans (min_le_right (1 / 2 : ℝ) (c / (4 * K))))
      linarith only [hu]
    filter_upwards [hJnear, hLower, hModel (c * α) (mul_pos hc hα), heb R hR, hguard₁, hguard₂]
      with y hyJ hyL hyM hyR hg₁ hg₂ hy₀ p hp hp₀ hcap z hz
    let A := fderiv ℝ (S p) y
    have hJL := (hyJ p hp hp₀ hcap).2
    have hinj : Function.Injective A := by
      change Function.Injective A.toLinearMap
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      by_contra hv₀
      have hb := hJL v
      change c * ‖v‖ ≤ ‖A v‖ at hb
      change A v = 0 at hv
      rw [hv, norm_zero] at hb
      exact (mul_pos hc (norm_pos_iff.mpr hv₀)).not_ge hb
    let B := LinearEquiv.ofInjectiveEndo A.toLinearMap hinj
    let d := B.symm (-S p y)
    have hd : S p y + A d = 0 := by
      change S p y + B (B.symm (-S p y)) = 0
      rw [B.apply_symm_apply, add_neg_cancel]
    have hdneg : A d = -S p y := eq_neg_of_add_eq_zero_right hd
    have htrial : e (y + d) ≤ α * e y := by
      have hb := hJL (y + d - q)
      change c * e (y + d) ≤ ‖A (y + d - q)‖ at hb
      have ht : A (y + d - q) = -(S p y + A (q - y)) := by
        rw [map_sub, map_add, map_sub, hdneg]
        abel
      rw [ht, norm_neg] at hb
      apply le_of_mul_le_mul_left _ hc
      rw [← mul_assoc]
      exact hb.trans (hyM hy₀ p hp hp₀ hcap)
    have hdsmall : ‖d‖ ≤ 2 * e y := by
      have hu := norm_sub_le (y + d - q) (y - q)
      rw [show y + d - q - (y - q) = d by abel] at hu
      have ha := mul_le_mul_of_nonneg_right hα₂ (norm_nonneg (y - q))
      change α * e y ≤ (1 / 2) * e y at ha
      change ‖d‖ ≤ e (y + d) + e y at hu
      linarith only [hu, htrial, ha, show 0 ≤ e y from norm_nonneg _]
    have hF : DifferentiableAt ℝ (S p) y :=
      (contDiffOn_univ.mp (hS.contDiffOn hp hp₀)).differentiable one_ne_zero y
    have hgood := smoothingNewtonGuard_of_small hF hd hc hM.le (hJL d)
      (hyJ p hp hp₀ hcap).1
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdsmall
        (sub_nonneg.mpr s.p_gt.le)) s.ρ_pos.le).trans hg₁)
      ((mul_le_mul_of_nonneg_left hdsmall (mul_nonneg s.ρ₁_nonneg (by positivity))).trans hg₂)
    have htz : y + d ∈ ball q R := by
      rw [mem_ball, dist_eq_norm]
      change e (y + d) < R
      exact htrial.trans_lt ((mul_le_of_le_one_left (norm_nonneg (y - q))
        (hα₂.trans (by norm_num))).trans_lt hyR)
    have hhalf : smoothingHalves G y (y + d) := by
      have hu := hUpper (y + d) htz
      change ‖G (y + d)‖ ≤ K * e (y + d) at hu
      have hu' := hu.trans (mul_le_mul_of_nonneg_left htrial hK.le)
      have hh := mul_le_mul_of_nonneg_right hαK (norm_nonneg (y - q))
      have hl := hyL hy₀
      unfold smoothingHalves
      nlinarith only [hu', hh, hl]
    have hz' := smoothingCycle_eq_fullNewton_of_halves hz hinj hd hgood hhalf
    rw [hz']
    exact ⟨htrial.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)),
      by simpa only [add_sub_cancel_left] using hd⟩
  have hcap (k : ℕ) (hk : 0 < k) : ‖ε k‖ ≤ squaredResidualMerit G (x k) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact (h.2 k).2.trans (min_le_right _ _)
  have hAt (θ : ℝ) (hθ : 0 < θ) : ∀ᶠ y in 𝓝 q, ∀ k, 0 < k → x k = y →
      e (x (k + 1)) ≤ θ * e (x k) := by
    filter_upwards [hLocal θ hθ] with y hy k hk hky
    subst y
    exact (hy (h.1 k).2.2 (ε k) (h.1 k).1 (h.1 k).2.1 (hcap k hk) _ (h.2 k).1).1
  obtain ⟨b, hb, hnear⟩ := Metric.mem_nhds_iff.mp (hAt (1 / 2) (by norm_num))
  obtain ⟨j, hj, hj₀⟩ := ((hq.eventually (ball_mem_nhds q hb)).and
    (hκ.tendsto_atTop.eventually (eventually_ge_atTop 1))).exists
  let k₀ := κ j
  have hk₀ : 0 < k₀ := hj₀
  have hk : e (x k₀) < b := by
    change x k₀ ∈ ball q b at hj
    simpa only [mem_ball, dist_eq_norm] using hj
  have hgeom (n : ℕ) : e (x (n + k₀)) ≤ (1 / 2 : ℝ) ^ n * e (x k₀) := by
    induction n with
    | zero => simp only [zero_add, pow_zero, one_mul, le_refl]
    | succ n ih =>
      have hb' : x (n + k₀) ∈ ball q b := by
        rw [mem_ball, dist_eq_norm]
        exact ih.trans_lt ((mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt hk)
      have hh := hnear hb' (n + k₀) (by omega) rfl
      rw [show n + 1 + k₀ = n + k₀ + 1 by omega, pow_succ', mul_assoc]
      exact hh.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hlim : Tendsto x atTop (𝓝 q) := by
    apply (tendsto_add_atTop_iff_nat k₀).mp
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num)
    simp only [dist_eq_norm]
    exact squeeze_zero (fun _ => norm_nonneg _) hgeom (by
      simpa only [zero_mul] using hpow.mul_const (e (x k₀)))
  refine ⟨hlim, Metric.tendsto_nhds.mpr fun t ht => ?_, ?_⟩
  · filter_upwards [hlim.eventually (hAt (t / 2) (half_pos ht)), eventually_ge_atTop (1 : ℕ)]
      with k he' hk'
    have hepos : 0 < e (x k) := norm_pos_iff.mpr (sub_ne_zero.mpr
      (fun he => (h.1 k).2.2 (he.symm ▸ hq₀)))
    have hu := (div_le_iff₀ hepos).mpr (he' k hk' rfl)
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hepos.le)]
    exact hu.trans_lt (half_lt_self ht)
  · filter_upwards [hlim.eventually (hLocal 1 one_pos), eventually_ge_atTop (1 : ℕ)]
      with k he hk
    exact (he (h.1 k).2.2 (ε k) (h.1 k).1 (h.1 k).2.1 (hcap k hk) _ (h.2 k).1).2

end FacchineiPang.Chapter11
