/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Continuity
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Regularity
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.ModelBound
import Numlib.Analysis.Variational.Inequality.Complementarity.MinSelection
import Numlib.Nonlinear.Newton.LinearRegularity
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section02.PrintedMinFB

/-!
# Local full steps and rates of the min–Fischer–Burmeister line search
-/

open Complementarity Filter LineSearch Metric Newton Numlib.Optimization Set Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Rm" => minResidual id
local notation "Rf" => fischerBurmeisterResidual
local notation "θ" => fischerBurmeisterMerit

private theorem minFBResidual_bounds (F : E → E) (x : E) :
    let c := (2 : ℝ) / (2 + √(2 : ℝ))
    let C := 2 + √(2 : ℝ)
    c * ‖Rm F x‖ ≤ ‖Rf F x‖ ∧ ‖Rf F x‖ ≤ C * ‖Rm F x‖ := by
  let c := (2 : ℝ) / (2 + √(2 : ℝ))
  let C := 2 + √(2 : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change c * ‖Rm F x‖ ≤ ‖Rf F x‖ ∧ ‖Rf F x‖ ≤ C * ‖Rm F x‖
  constructor
  · apply (sq_le_sq₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hb := pow_le_pow_left₀ (mul_nonneg hc (abs_nonneg _))
      (abs_fischerBurmeister_bounds_min (x i) (F x i)).1 2
    rw [mul_pow, sq_abs, sq_abs] at hb
    exact hb
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hb := pow_le_pow_left₀ (abs_nonneg _)
      (abs_fischerBurmeister_bounds_min (x i) (F x i)).2 2
    rw [mul_pow, sq_abs, sq_abs] at hb
    exact hb

private theorem norm_step_of_minFBTrial {F : E → E} {a y v : E} {A : E →L[ℝ] E}
    {C : ℝ} (he : ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = A ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ C)
    (hNewt : Rm F y + A v = 0) :
    ‖y + v - a‖ ≤ C * ‖Rm F y + A (a - y)‖ := by
  obtain ⟨e, he, hi⟩ := he
  have hstep : Rm F y + A (y + v - y) = 0 := by rwa [add_sub_cancel_left]
  have hb := norm_next_sub_le_of_linearModelStep (a := a) e he hstep
  exact hb.trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))

private theorem eventually_minFB_full_trial {F : E → E} {T : E → Set (E →L[ℝ] E)}
    {a : E} {γ : ℝ} (hγ : 0 < γ)
    (hT : IsLinearApproximationAt (Rm F) T a) (hzero : Rm F a = 0)
    (hinj : ∀ A ∈ T a, Function.Injective A) :
    ∀ᶠ y in 𝓝 a, ∀ A ∈ T y, Function.Injective A ∧
      ∃ v, Rm F y + A v = 0 ∧
        ‖Rf F (y + v)‖ ≤ γ * ‖Rf F y‖ ∧ ‖y + v - a‖ ≤ 1 / 2 * ‖y - a‖ := by
  obtain ⟨C, hC, hInv, hErr⟩ := hT.exists_inverse_and_residual_bounds hzero hinj
  obtain ⟨L, U, hU, hLip⟩ := hT.locallyLipschitz
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  let c : ℝ := 2 / (2 + √(2 : ℝ))
  let B : ℝ := (2 + √(2 : ℝ)) * (L + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hnear : ∀ z ∈ ball a r, ‖Rf F z‖ ≤ B * ‖z - a‖ := by
    intro z hz
    have h := hLip.norm_sub_le (hrU hz) (mem_of_mem_nhds hU)
    rw [hzero, sub_zero] at h
    calc
      ‖Rf F z‖ ≤ (2 + √(2 : ℝ)) * ‖Rm F z‖ := (minFBResidual_bounds F z).2
      _ ≤ (2 + √(2 : ℝ)) * ((L : ℝ) * ‖z - a‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ B * ‖z - a‖ := by
        rw [← mul_assoc]
        have hL : (L : ℝ) ≤ (L : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL (by positivity)) (norm_nonneg _)
  let ε := min (1 / 2) (γ * c / (B * (2 * C)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε₁ : ε ≤ 1 / 2 := min_le_left _ _
  have hε₂ : B * ε * (2 * C) ≤ γ * c := by
    have h := (le_div_iff₀ (mul_pos hB (by positivity))).mp (min_le_right (1 / 2 : ℝ)
      (γ * c / (B * (2 * C))))
    linarith only [show B * ε * (2 * C) = ε * (B * (2 * C)) by ring, h]
  have hRem := hT.approximation.eventually_norm_remainder_le (div_pos hε hC)
  filter_upwards [hInv, hErr, hRem, ball_mem_nhds a hr] with y hy hE hrem hyB
  intro A hA
  obtain ⟨e, he, hi⟩ := hy A hA
  let v := e.symm (-Rm F y)
  have hN : Rm F y + A v = 0 := by rw [← he]; simp [v]
  have hbound := norm_step_of_minFBTrial (a := a) ⟨e, he, hi⟩ hN
  have hh := hrem A (mem_image_of_mem _ hA)
  rw [hzero, sub_zero] at hh
  have hs : ‖y + v - a‖ ≤ ε * ‖y - a‖ := by
    refine hbound.trans (mul_le_mul_of_nonneg_left hh hC.le) |>.trans_eq ?_
    have hScale : C * (ε / C) = ε := by field_simp
    rw [← mul_assoc, hScale]
  have hhalf := hs.trans (mul_le_mul_of_nonneg_right hε₁ (norm_nonneg _))
  have hvB : y + v ∈ ball a r := by
    rw [mem_ball, dist_eq_norm] at hyB ⊢
    linarith [norm_nonneg (y - a)]
  refine ⟨he ▸ e.injective, v, hN, ?_, hhalf⟩
  calc
      ‖Rf F (y + v)‖ ≤ B * ‖y + v - a‖ := hnear _ hvB
      _ ≤ B * (ε * ‖y - a‖) := mul_le_mul_of_nonneg_left hs hB.le
      _ ≤ B * (ε * ((2 * C) * ‖Rm F y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hε.le) hB.le
      _ = (B * ε * (2 * C)) * ‖Rm F y‖ := by ring
      _ ≤ (γ * c) * ‖Rm F y‖ := mul_le_mul_of_nonneg_right hε₂ (norm_nonneg _)
      _ ≤ γ * ‖Rf F y‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (minFBResidual_bounds F y).1 hγ.le

set_option maxHeartbeats 700000 in
-- Once a trial passes the full-step test, all local estimates use the min residual model.
/-- **Theorem 9.2.4(c)** of [facchinei2003finite]. A nonsingular
min-residual model at a solution cluster point forces eventual full
steps and convergence. This part is independent of the Armijo sign
because the first trial is eventually accepted. -/
theorem theorem_9_2_4_c {F : E → E} {T : E → Set (E →L[ℝ] E)}
    {ρ p γ σ : ℝ} {x d : ℕ → E} {H : ℕ → E →L[ℝ] E} {i : ℕ → ℕ}
    (hF : ContDiff ℝ 1 F) (hγ : 0 < γ)
    (h : IsMinFBLineSearchRun (Rm F) (Rf F) (θ F) T ρ p γ σ x d H i)
    {a : E} (ha : MapClusterPt a atTop x) (hsol : IsNonlinearSolution F a)
    (hT : IsLinearApproximationAt (Rm F) T a) (hinj : ∀ A ∈ T a, Function.Injective A) :
    Tendsto x atTop (𝓝 a) ∧
      (∀ᶠ k in atTop, Rm F (x k) + H k (d k) = 0 ∧ i k = 0) ∧
      ConvergesSuperlinearly x a ∧
      (StrongApproximationAt (Rm F) (fun y => (fun A : E →L[ℝ] E => (A : E → E)) '' T y) a →
        ConvergesWithOrder x a 2) := by
  have hzero : Rm F a = 0 := minResidual_eq_zero_iff.mpr (isNonlinearSolution_iff.mp hsol)
  have hzeroFb := (isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero F a).mp hsol
  have hxne (k : ℕ) : x k ≠ a := fun he => h.nonstationary k
    (he.symm ▸ gradient_fischerBurmeisterMerit_eq_zero_of_residual_eq_zero
      (hF.differentiable one_ne_zero _) hzeroFb)
  have hnear := eventually_minFB_full_trial hγ hT hzero hinj
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  have hStep (k : ℕ) (hk : x k ∈ ball a r) :
      (Rm F (x k) + H k (d k) = 0 ∧ i k = 0) ∧
        ‖x (k + 1) - a‖ ≤ 1 / 2 * ‖x k - a‖ := by
    obtain ⟨hin, v, hv, hvaccept, hvsmall⟩ := hball _ hk _ (h.model k)
    have hV := h.trial k
    rcases hV with ⟨hFull, hi⟩ | ⟨hFall, _⟩
    · have hNewt : Rm F (x k) + H k (d k) = 0 := by
        have hh : Rm F (x k) + H k (d k) = 0 ∧
            ‖Rf F (x k + d k)‖ ≤ γ * ‖Rf F (x k)‖ := by
          simpa only [IsMinFBLineSearchTrial, true_and, not_true, false_and, or_false] using hFull
        exact hh.1
      have hvd : d k = v := hin (add_left_cancel (hNewt.trans hv.symm))
      refine ⟨⟨hNewt, hi⟩, ?_⟩
      rw [h.next, hi, show dyadicStep 0 = 1 by norm_num [dyadicStep], one_smul, hvd]
      exact hvsmall
    · unfold IsMinFBLineSearchTrial at hFall
      rcases hFall with ⟨hFalse, _⟩ | ⟨_, hf⟩
      · exact False.elim hFalse
      · rcases hf with ⟨hn, _⟩ | ⟨w, hw, hnfull, _⟩
        · exact (hn ⟨v, hv⟩).elim
        · have hwv : w = v := hin (add_left_cancel (hw.trans hv.symm))
          exact (hnfull (hwv.symm ▸ hvaccept)).elim
  obtain ⟨κ, _, hκ⟩ := ha.tendsto_subseq
  obtain ⟨j, hj⟩ := (hκ.eventually (ball_mem_nhds a hr)).exists
  have hstay : ∀ k, κ j ≤ k → x k ∈ ball a r := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hj
    | succ k _ ih =>
      have hbound := (hStep k ih).2
      rw [mem_ball, dist_eq_norm] at ih ⊢
      linarith [norm_nonneg (x k - a)]
  have hall : ∀ᶠ k in atTop, x k ∈ ball a r := eventually_atTop.mpr ⟨κ j, hstay⟩
  have hlim := tendsto_of_eventually_norm_sub_succ_le (C := 1 / 2) (by norm_num)
    (hall.mono fun k hk => (hStep k hk).2)
  have hFull := hall.mono fun k hk => (hStep k hk).1
  obtain ⟨C, hC, hInv, _⟩ := hT.exists_inverse_and_residual_bounds hzero hinj
  have hInvSeq := hlim.eventually hInv
  have hRate (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ k in atTop, ‖x (k + 1) - a‖ ≤ ε * ‖x k - a‖ := by
    have hRem := hlim.eventually (hT.approximation.eventually_norm_remainder_le (div_pos hε hC))
    filter_upwards [hFull, hInvSeq, hRem] with k hF' hi hrem
    have hbound := norm_step_of_minFBTrial (a := a) (hi _ (h.model k)) hF'.1
    have hres := hrem (H k) (mem_image_of_mem _ (h.model k))
    rw [hzero, sub_zero] at hres
    rw [h.next, hF'.2, show dyadicStep 0 = 1 by norm_num [dyadicStep], one_smul]
    have hScale : C * (ε / C) = ε := by field_simp
    exact (hbound.trans (mul_le_mul_of_nonneg_left hres hC.le)).trans_eq
      (by rw [← mul_assoc, hScale])
  refine ⟨hlim, hFull, (convergesSuperlinearly_iff_tendsto_ratio hxne).mpr ?_, ?_⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hRate (ε / 2) (half_pos hε)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact ((div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hxne k)))).mpr hk).trans_lt
      (half_lt_self hε)
  · rintro ⟨C', hC', hRem⟩
    refine ⟨hlim, C * C', mul_pos hC hC', ?_⟩
    filter_upwards [hFull, hInvSeq, hlim.eventually hRem] with k hF' hi hrem
    have hbound := norm_step_of_minFBTrial (a := a) (hi _ (h.model k)) hF'.1
    have hres := (hrem.2 (H k) (mem_image_of_mem _ (h.model k))).2
    rw [hzero, sub_zero] at hres
    rw [h.next, hF'.2, show dyadicStep 0 = 1 by norm_num [dyadicStep], one_smul,
      Real.rpow_two, mul_assoc]
    exact hbound.trans (mul_le_mul_of_nonneg_left hres hC.le)

end FacchineiPang.Chapter09
