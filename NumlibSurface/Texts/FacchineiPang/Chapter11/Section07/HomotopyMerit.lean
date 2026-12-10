/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Numlib.Analysis.Calculus.FDeriv.LocalRemainder
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.HomotopyAlgorithm

/-!
# Uniform Newton merit estimate for homotopy steps
-/

open Set Filter Metric
open scoped Topology InnerProductSpace

namespace FacchineiPang.Chapter11

/-- The squared smoothed scalar merit has a uniform first-order
remainder over all positive smoothing parameters. -/
theorem smoothedFischerBurmeister_sq_line_remainder {μ : ℝ} (hμ : 0 < μ)
    (a b u v : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let f (τ : ℝ) := smoothedFischerBurmeister μ (a + τ * u) (b + τ * v) ^ 2
    |f t - f 0 - t * deriv f 0| ≤
      (2 * (9 + Real.sqrt 2)) * (u ^ 2 + v ^ 2) * t ^ 2 := by
  let f (τ : ℝ) := smoothedFischerBurmeister μ (a + τ * u) (b + τ * v) ^ 2
  let C := (2 * (9 + Real.sqrt 2)) * (u ^ 2 + v ^ 2)
  have hX : ContDiff ℝ 2 (fun τ : ℝ => a + τ * u) := by fun_prop
  have hY : ContDiff ℝ 2 (fun τ : ℝ => b + τ * v) := by fun_prop
  have hP := ((hX.pow 2).add (hY.pow 2)).add (contDiff_const (c := 2 * μ))
  have hS := hP.sqrt (fun τ => (by positivity :
    0 < (a + τ * u) ^ 2 + (b + τ * v) ^ 2 + 2 * μ).ne')
  have hf : ContDiff ℝ 2 f := ((hS.sub hX).sub hY).pow 2
  have hf₁ : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfd : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (n := 1) hf
  have hf₂ : Differentiable ℝ (deriv f) := hfd.differentiable one_ne_zero
  have hc (τ : ℝ) : ‖deriv (deriv f) τ‖ ≤ C := by
    let g (s : ℝ) :=
      smoothedFischerBurmeister μ ((a + τ * u) + s * u) ((b + τ * v) + s * v) ^ 2
    have hg : g = fun s => f (τ + s) := by
      funext s
      unfold g f
      congr 2 <;> ring
    have hge : deriv g = fun s => deriv f (τ + s) := by
      rw [hg]
      exact funext (deriv_comp_const_add f τ)
    have hg₂ : deriv (deriv g) 0 = deriv (deriv f) τ := by
      rw [hge, deriv_comp_const_add, add_zero]
    rw [Real.norm_eq_abs, ← hg₂]
    exact abs_deriv_deriv_smoothedFischerBurmeister_sq_le hμ.le (by positivity)
  let g (τ : ℝ) := f τ - τ * deriv f 0
  have hgd (τ : ℝ) : HasDerivAt g (deriv f τ - deriv f 0) τ := by
    change HasDerivAt (f - fun s => s * deriv f 0) (deriv f τ - deriv f 0) τ
    simpa only [id_eq, one_mul] using
      ((hf₁ τ).hasDerivAt.sub ((hasDerivAt_id τ).mul_const (deriv f 0)))
  have hb (τ : ℝ) (hτ : τ ∈ Icc 0 t) : ‖deriv g τ‖ ≤ C * t := by
    rw [(hgd τ).deriv]
    have h := (convex_Icc 0 t).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hf₂ x) (fun x _ => hc x) (left_mem_Icc.mpr ht) hτ
    simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg hτ.1] at h
    rw [Real.norm_eq_abs]
    exact h.trans (mul_le_mul_of_nonneg_left hτ.2 (by dsimp only [C]; positivity))
  have hg := (convex_Icc 0 t).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hgd x).differentiableAt) hb (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht] at hg
  change |f t - f 0 - t * deriv f 0| ≤ C * t ^ 2
  simpa only [g, zero_mul, sub_zero, sub_right_comm (f t), mul_assoc, ← pow_two] using hg

variable {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "W" => WithLp 2 (V × Z)
local notation "P" => V × V × Z

set_option maxHeartbeats 950000 in
-- Combine the Newton derivative identity with the two merit remainder estimates.
/-- Near a point where the field is continuously differentiable,
bounded Newton directions with merit bounded away from zero admit a
uniform interval of accepted trials for every positive smoothing parameter. -/
theorem exists_homotopy_uniform_acceptance {H : P → W} {q : P}
    (hH : ContDiffAt ℝ 1 H q) {B m : ℝ} (hB : 0 < B) (hm : 0 < m) :
    ∃ r > 0, ∃ b > 0, ∀ p ∈ closedBall q r, ∀ d : P, ‖d‖ ≤ B → ∀ μ > 0,
      m ≤ ‖smoothedMixedResidual H μ p‖ ^ 2 →
      smoothedMixedResidual H μ p + fderiv ℝ (smoothedMixedResidual H μ) p d = 0 →
      ∀ t ∈ Icc (0 : ℝ) b, ‖smoothedMixedResidual H μ (p + t • d)‖ ^ 2 ≤
        (1 - t) * ‖smoothedMixedResidual H μ p‖ ^ 2 := by
  let C := 2 * (9 + Real.sqrt 2)
  let L := (Fintype.card ι : ℝ) * (C * (2 * B ^ 2))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let S (p : P) := ‖H p‖ ^ 2
  have hS : ContDiffAt ℝ 1 S q := by
    exact ((contDiff_norm_sq ℝ : ContDiff ℝ 1 (fun w : W => ‖w‖ ^ 2)).contDiffAt).comp q hH
  obtain ⟨r, hr, hrem⟩ := hS.exists_pos_uniform_fderiv_remainder
    (show 0 < m / (2 * B) from div_pos hm (mul_pos two_pos hB))
  have he : ∀ᶠ p in 𝓝 q, DifferentiableAt ℝ H p :=
    (hH.eventually (by norm_num)).mono (fun _ h => h.differentiableAt_one)
  obtain ⟨r', hr', hdif⟩ := Metric.mem_nhds_iff.mp he
  let r₀ := min (r / 2) (r' / 2)
  have hr₀ : 0 < r₀ := lt_min (half_pos hr) (half_pos hr')
  let b := min (r / (2 * B)) (m / (2 * (L + 1)))
  have hb : 0 < b := lt_min (div_pos hr (mul_pos two_pos hB))
    (div_pos hm (by positivity))
  refine ⟨r₀, hr₀, b, hb, fun p hp d hd μ hμ hMp hnew t ht => ?_⟩
  let F := smoothedMixedResidual H μ
  let f (i : ι) (t : ℝ) :=
    smoothedFischerBurmeister μ (p.1 i + t * d.1 i) (p.2.1 i + t * d.2.1 i) ^ 2
  let p' := p + t • d
  have hpS : p ∈ closedBall q r :=
    closedBall_subset_closedBall ((min_le_left _ _).trans (half_le_self hr.le)) hp
  have hpH : DifferentiableAt ℝ H p :=
    hdif (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr')) hp)
  have hδ : ‖p' - p‖ = t * ‖d‖ := by
    simp only [p', add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have htb : t * B ≤ r / 2 := by
    have he := (le_div_iff₀ (mul_pos two_pos hB)).mp (ht.2.trans (min_le_left _ _))
    linarith only [he]
  have hp'S : p' ∈ closedBall q r := by
    rw [mem_closedBall, dist_eq_norm]
    have hpq := mem_closedBall.mp hp
    rw [dist_eq_norm] at hpq
    have he : p' - q = (p' - p) + (p - q) := by abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [hδ]
    nlinarith only [mul_le_mul_of_nonneg_left hd ht.1, htb, hpq,
      min_le_left (r / 2) (r' / 2)]
  have Hrem : S p' - S p - t * fderiv ℝ S p d ≤ m / 2 * t := by
    have he := hrem p hpS p' hp'S
    rw [Real.norm_eq_abs] at he
    change |S p' - S p - fderiv ℝ S p (p' - p)| ≤ _ at he
    have he' := (le_abs_self _).trans he
    rw [hδ, show p' - p = t • d by simp [p'], map_smul, smul_eq_mul] at he'
    have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd ht.1)
      (div_nonneg hm.le (by positivity : 0 ≤ 2 * B))
    refine he'.trans (hle.trans_eq ?_)
    field_simp
  have hfbD (i : ι) : DifferentiableAt ℝ (f i) 0 := by
    have ha : DifferentiableAt ℝ (fun t : ℝ => p.1 i + t * d.1 i) 0 := by fun_prop
    have hb : DifferentiableAt ℝ (fun t : ℝ => p.2.1 i + t * d.2.1 i) 0 := by fun_prop
    have hd := (((ha.pow 2).add (hb.pow 2)).add_const (2 * μ))
    have hrs : 0 < (p.1 i + 0 * d.1 i) ^ 2 + (p.2.1 i + 0 * d.2.1 i) ^ 2 + 2 * μ := by
      positivity
    exact ((((hd.hasDerivAt.sqrt hrs.ne').differentiableAt).sub ha).sub hb).pow 2
  have hline : HasDerivAt (fun t : ℝ => p + t • d) d 0 := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p)
  have hHp : HasFDerivAt S (fderiv ℝ S p) (p + (0 : ℝ) • d) := by
    have h := hpH.hasFDerivAt.norm_sq.differentiableAt.hasFDerivAt
    simpa only [S, zero_smul, add_zero] using h
  have hsum : HasDerivAt (fun t : ℝ => ‖F (p + t • d)‖ ^ 2)
      (fderiv ℝ S p d + ∑ i, deriv (f i) 0) 0 := by
    have h₁ := hHp.comp_hasDerivAt 0 hline
    have h₂ := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hfbD i).hasDerivAt)
    convert h₁.add h₂ using 1
    funext t
    rw [smoothedMixedResidual_sq]
    rfl
  have hFd : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • d) := by
    have h := (hasFDerivAt_smoothedMixedResidual hμ hpH.hasFDerivAt).differentiableAt
    simpa only [F, zero_smul, add_zero] using h.hasFDerivAt
  have hdF : fderiv ℝ F p d = -F p := eq_neg_of_add_eq_zero_right hnew
  have hnewD : HasDerivAt (fun t : ℝ => ‖F (p + t • d)‖ ^ 2) (-2 * ‖F p‖ ^ 2) 0 := by
    simpa only [Function.comp_def, hdF, zero_smul, add_zero, inner_neg_right,
      real_inner_self_eq_norm_sq, mul_neg, neg_mul] using (hFd.comp_hasDerivAt 0 hline).norm_sq
  have heq : fderiv ℝ S p d + ∑ i, deriv (f i) 0 = -2 * ‖F p‖ ^ 2 :=
    hsum.unique hnewD
  have hcoord (i : ι) : d.1 i ^ 2 + d.2.1 i ^ 2 ≤ 2 * B ^ 2 := by
    have hx : |d.1 i| ≤ B := (PiLp.norm_apply_le d.1 i).trans ((le_max_left _ _).trans hd)
    have hy : |d.2.1 i| ≤ B := (PiLp.norm_apply_le d.2.1 i).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans hd))
    have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
    simp only [sq_abs] at hx' hy'
    linarith only [hx', hy']
  have hfbR (i : ι) : f i t - f i 0 - t * deriv (f i) 0 ≤ C * (2 * B ^ 2) * t ^ 2 := by
    have h := (le_abs_self _).trans (smoothedFischerBurmeister_sq_line_remainder hμ
      (p.1 i) (p.2.1 i) (d.1 i) (d.2.1 i) ht.1)
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcoord i) hC) (sq_nonneg t))
  have hfb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hfbR i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hfb
  have hlt : L * t ≤ m / 2 := by
    have hl := (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp
      (ht.2.trans (min_le_right _ _))
    nlinarith only [hl, ht.1]
  have hfb' : (∑ i, f i t) - (∑ i, f i 0) - t * (∑ i, deriv (f i) 0) ≤ m / 2 * t := by
    have hela := mul_le_mul_of_nonneg_right hlt ht.1
    dsimp only [L] at hela
    nlinarith only [hfb, hela]
  have heqₜ := congrArg (fun u : ℝ => t * u) heq
  have hp₀ : ‖F p‖ ^ 2 = S p + ∑ i, f i 0 := by
    rw [smoothedMixedResidual_sq]
    simp only [S, f, zero_mul, add_zero]
  have hp'₀ : ‖F p'‖ ^ 2 = S p' + ∑ i, f i t := by
    rw [smoothedMixedResidual_sq]
    rfl
  change ‖F p'‖ ^ 2 ≤ (1 - t) * ‖F p‖ ^ 2
  have hmt := mul_le_mul_of_nonneg_left hMp ht.1
  change t * m ≤ t * ‖F p‖ ^ 2 at hmt
  nlinarith only [Hrem, hfb', heqₜ, hp₀, hp'₀, hmt]

end FacchineiPang.Chapter11
