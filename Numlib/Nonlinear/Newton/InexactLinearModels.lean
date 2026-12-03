/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.LinearModels

/-!
# Inexact Newton trajectories with linear models

A uniform bound on the model inverses converts the solve residual and
the model error into a common error estimate for the next iterate.
-/

open Filter Metric Set Topology
open scoped NNReal

namespace Newton

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : E → F} {T : E → Set (E →L[ℝ] F)} {a : E}

/-- The linear-model residual is bounded relative to the current residual. -/
def IsInexactLinearModelTrajectory (G : E → F) (T : E → Set (E →L[ℝ] F))
    (η : ℕ → ℝ) (x₀ : E) (x : ℕ → E) : Prop :=
  x 0 = x₀ ∧ ∀ k, ∃ A ∈ T (x k),
    ‖G (x k) + A (x (k + 1) - x k)‖ ≤ η k * ‖G (x k)‖

/-- An exact run satisfies the inexact test for every nonnegative tolerance. -/
theorem IsLinearModelTrajectory.inexact {x₀ : E} {x : ℕ → E} {η : ℕ → ℝ}
    (h : IsLinearModelTrajectory G T x₀ x) (hη : ∀ k, 0 ≤ η k) :
    IsInexactLinearModelTrajectory G T η x₀ x := by
  refine ⟨h.1, fun k => ?_⟩
  obtain ⟨A, hA, he⟩ := h.2 k
  exact ⟨A, hA, by rw [he, norm_zero]; exact mul_nonneg (hη k) (norm_nonneg _)⟩

/-- Bound the error of an inexact step using the model error at the target
and the absolute solve residual. -/
theorem norm_next_sub_le_of_inexactLinearModelStep {x y : E} {A : E →L[ℝ] F}
    (e : E ≃L[ℝ] F) (he : (e : E →L[ℝ] F) = A)
    {η : ℝ} (hstep : ‖G x + A (y - x)‖ ≤ η * ‖G x‖) :
    ‖y - a‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ * (‖G x + A (a - x)‖ + η * ‖G x‖) := by
  have hsplit : A (y - a) = (G x + A (y - x)) - (G x + A (a - x)) := by
    rw [show y - a = (y - x) - (a - x) by abel, map_sub]
    abel
  have hA : ‖A (y - a)‖ ≤ ‖G x + A (a - x)‖ + η * ‖G x‖ := by
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by linarith only [hstep])
  have hE : ‖y - a‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖A (y - a)‖ := by
    rw [← he]
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
      (e.symm : F →L[ℝ] E).le_opNorm (e (y - a))
  exact hE.trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _))

/-- Small uniformly bounded inexactness gives a local contraction. Vanishing
relative tolerances give Q-superlinear convergence. Quadratic model errors
and tolerances proportional to the residual give Q-quadratic convergence. -/
theorem exists_inexactLinearModelTrajectory_and_convergence
    (ha : G a = 0) {V U : Set E} (hV : V ∈ 𝓝 a) (hU : U ∈ 𝓝 a)
    {L : NNReal} (hLip : LipschitzOnWith L G U)
    (hA : ApproximationAt G (fun x => (fun A : E →L[ℝ] F => (A : E → F)) '' T x) a)
    {K : ℝ} (hK : 0 < K)
    (hreg : ∀ᶠ x in 𝓝 a, ∀ A ∈ T x, ∃ e : E ≃L[ℝ] F,
      (e : E →L[ℝ] F) = A ∧ ‖(e.symm : F →L[ℝ] E)‖ ≤ K) :
    ∃ ηbar > (0 : ℝ), ∃ δ > (0 : ℝ), ball a δ ⊆ V ∧
      ∀ η : ℕ → ℝ, (∀ k, η k ∈ Icc 0 ηbar) →
        ∀ x₀ ∈ ball a δ, (∃ x, IsInexactLinearModelTrajectory G T η x₀ x) ∧
          ∀ x, IsInexactLinearModelTrajectory G T η x₀ x →
            (∀ k, x k ∈ ball a δ) ∧ Tendsto x atTop (𝓝 a) ∧
            (∀ k, ‖x (k + 1) - a‖ ≤ (1 / 2) * ‖x k - a‖) ∧
            (Tendsto η atTop (𝓝 0) → ConvergesSuperlinearly x a) ∧
            (StrongApproximationAt G (fun x => (fun A : E →L[ℝ] F => (A : E → F)) '' T x) a →
              (∃ Cη > (0 : ℝ), ∀ k, η k ≤ Cη * ‖G (x k)‖) → ConvergesWithOrder x a 2) := by
  have hGa : ContinuousAt G a := hLip.continuousOn.continuousAt hU
  obtain ⟨r, hr, _, hrun, _⟩ :=
    exists_linearModelTrajectory_and_convergence ha hA hV hK hreg
  obtain ⟨μ, hμ, hμ0, hμnon, hrem⟩ := hA
  have hμlim : Tendsto (fun x => μ ‖x - a‖) (𝓝 a) (𝓝 0) := by
    have hcont : Continuous (fun x : E => ‖x - a‖) :=
      (continuous_id.sub continuous_const).norm
    have hc : Tendsto (fun x : E => ‖x - a‖) (𝓝 a) (𝓝 (0 : ℝ)) := by
      simpa only [sub_self, norm_zero] using hcont.tendsto a
    have he := hμ.tendsto.comp hc
    rw [hμ0] at he
    exact he
  have hnorm (x : E) (hx : x ∈ U) : ‖G x‖ ≤ (L : ℝ) * ‖x - a‖ := by
    simpa only [ha, sub_zero] using hLip.norm_sub_le hx (mem_of_mem_nhds hU)
  let ηbar := 1 / (4 * K * ((L : ℝ) + 1))
  have hηbar : 0 < ηbar := by dsimp only [ηbar]; positivity
  have hηscale : K * (ηbar * ((L : ℝ) + 1)) = 1 / 4 := by
    dsimp only [ηbar]
    field_simp [hK.ne', show (L : ℝ) + 1 ≠ 0 by positivity]
  have hV' : ∀ᶠ x in 𝓝 a, x ∈ V := hV
  have hr' : ∀ᶠ x in 𝓝 a, x ∈ ball a r := ball_mem_nhds a hr
  have hU' : ∀ᶠ x in 𝓝 a, x ∈ U := hU
  have hμK : Tendsto (fun x => K * μ ‖x - a‖) (𝓝 a) (𝓝 0) := by
    simpa only [mul_zero] using hμlim.const_mul K
  have hsmallEv := hμK.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff_ball.mp
    (hV'.and (hr'.and (hU'.and (hrem.and (hreg.and hsmallEv)))))
  refine ⟨ηbar, hηbar, δ, hδ, fun x hx => (hlocal x hx).1, fun η hη x₀ hx₀ => ?_⟩
  obtain ⟨x, hx⟩ := (hrun x₀ (hlocal x₀ hx₀).2.1).1
  refine ⟨⟨x, hx.inexact (fun k => (hη k).1)⟩, fun u hu => ?_⟩
  have hrate (k : ℕ) (hk : u k ∈ ball a δ) :
      ‖u (k + 1) - a‖ ≤ (K * (μ ‖u k - a‖ + η k * (L : ℝ))) * ‖u k - a‖ := by
    obtain ⟨_, _, hkU, hb, hsys, _⟩ := hlocal (u k) hk
    obtain ⟨A, hA, hstep⟩ := hu.2 k
    obtain ⟨e, he, hnorme⟩ := hsys A hA
    have hAerr := (hb.2 _ (mem_image_of_mem _ hA)).2
    rw [ha, sub_zero] at hAerr
    calc
      _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * (‖G (u k) + A (a - u k)‖ + η k * ‖G (u k)‖) :=
        norm_next_sub_le_of_inexactLinearModelStep e he hstep
      _ ≤ K * (μ ‖u k - a‖ * ‖u k - a‖ + η k * ((L : ℝ) * ‖u k - a‖)) :=
        mul_le_mul hnorme (add_le_add hAerr (mul_le_mul_of_nonneg_left (hnorm _ hkU) (hη k).1))
          (add_nonneg (norm_nonneg _) (mul_nonneg (hη k).1 (norm_nonneg _))) hK.le
      _ = _ := by ring
  have hhalf (k : ℕ) (hk : u k ∈ ball a δ) :
      ‖u (k + 1) - a‖ ≤ (1 / 2) * ‖u k - a‖ := by
    refine (hrate k hk).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have he : K * (η k * (L : ℝ)) ≤ 1 / 4 := by
      rw [← hηscale]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hη k).2 (le_add_of_nonneg_right zero_le_one) L.coe_nonneg hηbar.le) hK.le
    have hsmall : K * μ ‖u k - a‖ < 1 / 4 := (hlocal (u k) hk).2.2.2.2.2
    nlinarith only [he, hsmall]
  have hball (k : ℕ) : u k ∈ ball a δ := by
    induction k with
    | zero => simpa only [hu.1] using hx₀
    | succ k ih =>
        rw [mem_ball, dist_eq_norm] at ih ⊢
        exact ((hhalf k (mem_ball.mpr (by simpa only [dist_eq_norm] using ih))).trans
          (mul_le_of_le_one_left (norm_nonneg _) (by norm_num))).trans_lt ih
  have hlim := tendsto_of_eventually_norm_sub_succ_le (C := 1 / 2) (by norm_num)
    (Eventually.of_forall fun k => hhalf k (hball k))
  refine ⟨hball, hlim, fun k => hhalf k (hball k), ?_, ?_⟩
  · intro htend
    refine ⟨fun k => K * (μ ‖u k - a‖ + η k * (L : ℝ)), ?_, fun k => hrate k (hball k)⟩
    simpa only [zero_mul, add_zero, mul_zero, Function.comp_apply] using
      (((hμlim.comp hlim).add (htend.mul_const (L : ℝ))).const_mul K)
  · rintro ⟨C, hC, hquad⟩ ⟨Cη, hCη, htol⟩
    refine ⟨hlim, K * (C + Cη * (L : ℝ) ^ 2), by positivity, ?_⟩
    filter_upwards [hlim.eventually hquad] with k hk
    obtain ⟨A, hA, hstep⟩ := hu.2 k
    obtain ⟨_, _, hkU, _, hsys, _⟩ := hlocal (u k) (hball k)
    obtain ⟨e, he, hnorme⟩ := hsys A hA
    have hq := (hk.2 _ (mem_image_of_mem _ hA)).2
    rw [ha, sub_zero] at hq
    have hnG := hnorm _ hkU
    have hηG : η k * ‖G (u k)‖ ≤ Cη * ((L : ℝ) * ‖u k - a‖) ^ 2 := by
      calc
        _ ≤ (Cη * ‖G (u k)‖) * ‖G (u k)‖ := mul_le_mul_of_nonneg_right (htol k) (norm_nonneg _)
        _ = Cη * ‖G (u k)‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnG 2) hCη.le
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hsum := add_nonneg (norm_nonneg (G (u k) + A (a - u k)))
      (mul_nonneg (hη k).1 (norm_nonneg (G (u k))))
    have hbound := mul_le_mul hnorme (add_le_add hq hηG) hsum hK.le
    exact (norm_next_sub_le_of_inexactLinearModelStep e he hstep).trans
      (hbound.trans_eq (by ring))

end Newton
