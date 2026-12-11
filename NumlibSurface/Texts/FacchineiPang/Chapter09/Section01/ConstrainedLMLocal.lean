/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.LinearRegularity
import Numlib.Topology.MetricSpace.SequenceCluster
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.ConstrainedLM

/-!
# Local convergence of the constrained FB Levenberg–Marquardt method

Source: [facchinei2003finite], Volume II, Theorem 9.1.43(b), pp. 850–852.
The rate proof uses the identity between the merit derivative and the selected
model applied to the residual. This compatibility is made explicit.
-/

open Asymptotics Complementarity Filter InnerProductSpace Metric Newton Optimization LineSearch
  Set Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "K" => nonnegOrthant (Fin n)
local notation "θ" => fischerBurmeisterMerit
local notation "R" => fischerBurmeisterResidual

private theorem lm_quadratic_inner (H : E →L[ℝ] E) (r : ℝ) (v : E) :
    inner ℝ (quadratic_9_1_60 H r v) v = ‖H v‖ ^ 2 + r * ‖v‖ ^ 2 := by
  simp only [quadratic_9_1_60, add_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self,
    inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]

private theorem lm_inverse_norm_bound {H : E →L[ℝ] E} {C : ℝ} (e : E ≃L[ℝ] E)
    (he : (e : E →L[ℝ] E) = H) (hC : ‖(e.symm : E →L[ℝ] E)‖ ≤ C) (v : E) :
    ‖v‖ ≤ C * ‖H v‖ := by
  have hh := (e.symm : E →L[ℝ] E).le_opNorm (e v)
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hh
  rw [← he]
  exact hh.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

private theorem lm_minimizer_slopes {F : E → E} {H : E →L[ℝ] E} {r : ℝ} {x d : E}
    (hx : x ∈ K) (hr : 0 ≤ r)
    (h : DirectionalQuadraticMinimizer (fderiv ℝ (θ F) x) (quadratic_9_1_60 H r) K x d) :
    fderiv ℝ (θ F) x d + ‖H d‖ ^ 2 / 2 ≤ 0 := by
  have hv := isMinOn_iff.mp h.2 0 (by simpa only [mem_feasibleSteps, add_zero] using hx)
  rw [directionalQuadratic, directionalQuadratic, map_zero, map_zero, inner_zero_left,
    zero_div, add_zero, lm_quadratic_inner] at hv
  exact (add_le_add_right (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hr (sq_nonneg ‖d‖))) zero_le_two) _).trans hv

private theorem lm_nonneg_regularization {F : E → E} {ρ : ℝ → ℝ}
    (hρ0 : ρ 0 = 0) (hρ : ∀ t > 0, 0 < ρ t) (z : E) : 0 ≤ ρ (θ F z) := by
  have hθ : 0 ≤ θ F z := by unfold fischerBurmeisterMerit; positivity
  rcases hθ.eq_or_lt with he | ht
  · rw [← he, hρ0]
  · exact (hρ _ ht).le

/-- Theorem 9.1.43(b)(i). Nonsingularity suffices for full-sequence convergence
to a solution cluster point. This conclusion needs no model compatibility. -/
theorem theorem_9_1_43_b_convergence
    {Ω : Set E} {F : E → E} {T : E → Set (E →L[ℝ] E)} {ρ : ℝ → ℝ} {γ : ℝ}
    {x d : ℕ → E} {H : ℕ → E →L[ℝ] E} {i : ℕ → ℕ}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hρ0 : ρ 0 = 0) (hρ : ∀ t > 0, 0 < ρ t) (hγ : γ ∈ Ioo 0 1)
    (h : algorithm_9_1_42 F T ρ γ x d H i)
    {a : E} (ha : MapClusterPt a atTop x) (hsol : IsNonlinearSolution F a)
    (hT : IsLinearApproximationAt (R F) T a) (hinj : ∀ A ∈ T a, Function.Injective A) :
    Tendsto x atTop (𝓝 a) := by
  have hRa := (isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero F a).mp hsol
  have haK : a ∈ K := fun j ↦ (isNonlinearSolution_iff.mp hsol j).1
  have hθ (z : E) (hz : z ∈ K) : ContDiffAt ℝ 1 (θ F) z :=
    contDiffAt_fischerBurmeisterMerit (hF.contDiffAt (hΩ.mem_nhds (hKΩ hz)))
  have hθn (z : E) : 0 ≤ θ F z := by unfold fischerBurmeisterMerit; positivity
  have hθa : θ F a = 0 := by simp [fischerBurmeisterMerit, hRa]
  have hS (k : ℕ) := lm_minimizer_slopes (h.feasible k)
    (lm_nonneg_regularization (F := F) hρ0 hρ (x k)) (h.direction k)
  have hAnti : Antitone (θ F ∘ x) := antitone_nat_of_succ_le fun k ↦ by
    change θ F (x (k + 1)) ≤ θ F (x k)
    have hk := h.step k
    rw [h.next]
    split at hk
    · rename_i ht
      rw [hk, dyadicStep, pow_zero, one_smul]
      exact ht.trans (mul_le_of_le_one_left (hθn _) hγ.2.le)
    · have hneg : 0 ≤ -fderiv ℝ (θ F) (x k) (d k) := by
        linarith only [hS k, sq_nonneg ‖H k (d k)‖]
      exact hk.1.trans (sub_le_self _ (mul_nonneg
        (mul_nonneg hγ.1.le (dyadicStep_pos _).le) hneg))
  let l := ⨅ k, θ F (x k)
  have hlim : Tendsto (θ F ∘ x) atTop (𝓝 l) := tendsto_atTop_ciInf hAnti ⟨0, by
    rintro _ ⟨k, rfl⟩
    exact hθn _⟩
  have hcl (b : E) (hb : MapClusterPt b atTop x) : θ F b = l := by
    obtain ⟨κ, hκ, hκx⟩ := hb.tendsto_subseq
    have hbK : b ∈ K := Complementarity.InteriorPoint.isClosed_nonnegOrthant.mem_of_tendsto
      hκx (Eventually.of_forall fun k ↦ h.feasible (κ k))
    exact tendsto_nhds_unique ((hθ b hbK).continuousAt.tendsto.comp hκx)
      (hlim.comp hκ.tendsto_atTop)
  have hl : l = 0 := (hcl a ha).symm.trans hθa
  obtain ⟨C, hC, hInv, hErr⟩ := hT.exists_inverse_and_residual_bounds hRa hinj
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hErr
  have hIso : ∃ s > 0, ∀ b, dist b a < s → MapClusterPt b atTop x → b = a := by
    refine ⟨δ, hδ, fun b hb hc ↦ ?_⟩
    have hθb := (hcl b hc).trans hl
    have hRb : R F b = 0 := norm_eq_zero.mp (by
      unfold fischerBurmeisterMerit at hθb
      nlinarith only [hθb])
    have hh := hBall b hb
    rw [hRb, norm_zero, mul_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  let g := gradient (θ F)
  have hgc : ContinuousAt g a :=
    (toDual ℝ E).symm.continuous.continuousAt.comp ((hθ a haK).continuousAt_fderiv one_ne_zero)
  have hga : g a = 0 := gradient_fischerBurmeisterMerit_eq_zero_of_residual_eq_zero
    ((hF.contDiffAt (hΩ.mem_nhds (hKΩ haK))).differentiableAt one_ne_zero) hRa
  apply tendsto_of_isolated_mapClusterPt_of_subseq_steps ha hIso
  intro κ _ hxκ
  have hgl := (hgc.tendsto.comp hxκ).norm.const_mul (2 * C ^ 2)
  rw [hga, norm_zero, mul_zero] at hgl
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    ((hxκ.eventually hInv).mono fun k hk ↦ ?_) hgl
  obtain ⟨e, he, heI⟩ := hk _ (h.model (κ k))
  have hn := lm_inverse_norm_bound e he heI (d (κ k))
  have hp := hS (κ k)
  rw [← inner_gradient_left] at hp
  have hib := (neg_le_abs _).trans (norm_inner_le_norm (𝕜 := ℝ) (g (x (κ k))) (d (κ k)))
  have hp' : ‖H (κ k) (d (κ k))‖ ^ 2 ≤ 2 * ‖g (x (κ k))‖ * ‖d (κ k)‖ := by
    change inner ℝ (g (x (κ k))) (d (κ k)) + _ ≤ 0 at hp
    linarith only [hp, hib]
  have hmul := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow] at hmul
  have hq := hmul.trans (mul_le_mul_of_nonneg_left hp' (sq_nonneg C))
  have hbd : ‖d (κ k)‖ ≤ 2 * C ^ 2 * ‖g (x (κ k))‖ := by
    by_cases hd : d (κ k) = 0
    · rw [hd, norm_zero]
      positivity
    · exact le_of_mul_le_mul_right (by nlinarith only [hq]) (norm_pos_iff.mpr hd)
  rw [h.next, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (dyadicStep_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (dyadicStep_le_one _)).trans hbd

private theorem lm_trial_error {F : E → E} {H : E →L[ℝ] E} {r B C : ℝ} {x d a : E}
    (ha : a ∈ K) (hr : 0 ≤ r) (hH : ‖H‖ ≤ B)
    (hInv : ∀ v, ‖v‖ ≤ C * ‖H v‖)
    (hD : ∀ v, fderiv ℝ (θ F) x v = inner ℝ (R F x) (H v))
    (hMin : DirectionalQuadraticMinimizer (fderiv ℝ (θ F) x) (quadratic_9_1_60 H r) K x d) :
    ‖x + d - a‖ ≤ 2 * C ^ 2 * (B * ‖R F x + H (a - x)‖ + r * ‖x - a‖) := by
  let y := a - x
  let z := d - y
  let q := directionalQuadratic (fderiv ℝ (θ F) x) (quadratic_9_1_60 H r)
  have hy : y ∈ feasibleSteps K x := by
    simpa only [mem_feasibleSteps, y, add_sub_cancel] using ha
  have hd : d = y + z := by dsimp [z]; abel
  have hmin : q (y + z) - q y ≤ 0 := sub_nonpos.mpr (hd ▸ isMinOn_iff.mp hMin.2 y hy)
  have hq : q (y + z) - q y =
      inner ℝ (R F x + H y) (H z) + r * inner ℝ y z +
        (‖H z‖ ^ 2 + r * ‖z‖ ^ 2) / 2 := by
    have hQ (v : E) : q v = inner ℝ (R F x) (H v) +
        (‖H v‖ ^ 2 + r * ‖v‖ ^ 2) / 2 := by
      dsimp only [q]
      rw [directionalQuadratic, hD, lm_quadratic_inner]
    simp only [hQ, map_add, norm_add_sq_real, inner_add_left, inner_add_right]
    ring
  rw [hq] at hmin
  have hCS₁ : -inner ℝ (R F x + H y) (H z) ≤ ‖R F x + H y‖ * (B * ‖z‖) :=
    (neg_le_abs _).trans ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul_of_nonneg_left ((H.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hH (norm_nonneg _))) (norm_nonneg _)))
  have hCS₂ : -inner ℝ y z ≤ ‖y‖ * ‖z‖ :=
    (neg_le_abs _).trans (norm_inner_le_norm (𝕜 := ℝ) _ _)
  have hCS₂' := mul_le_mul_of_nonneg_left hCS₂ hr
  have hpos := mul_nonneg hr (sq_nonneg ‖z‖)
  have hLower : ‖H z‖ ^ 2 ≤ (2 * (B * ‖R F x + H y‖ + r * ‖y‖)) * ‖z‖ := by
    nlinarith only [hmin, hCS₁, hCS₂', hpos]
  have hb := pow_le_pow_left₀ (norm_nonneg _) (hInv z) 2
  rw [mul_pow] at hb
  have hbound := hb.trans (mul_le_mul_of_nonneg_left hLower (sq_nonneg C))
  have heq : x + d - a = z := by dsimp [z, y]; abel
  rw [heq, ← norm_neg (x - a), neg_sub]
  change ‖z‖ ≤ 2 * C ^ 2 * (B * ‖R F x + H y‖ + r * ‖y‖)
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    have hB := (norm_nonneg H).trans hH
    positivity
  · exact le_of_mul_le_mul_right (by nlinarith only [hbound]) (norm_pos_iff.mpr hz)

/-- Theorem 9.1.43(b)(ii)–(iii), with the selected-model compatibility identity
used in the printed proof. The full step satisfies the algorithm's unit test
eventually, with superlinear convergence and the stated quadratic criterion. -/
theorem theorem_9_1_43_b_of_compatible_models
    {Ω : Set E} {F : E → E} {T : E → Set (E →L[ℝ] E)} {ρ : ℝ → ℝ} {γ : ℝ}
    {x d : ℕ → E} {H : ℕ → E →L[ℝ] E} {i : ℕ → ℕ}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hρc : ContinuousOn ρ (Ici 0)) (hρ0 : ρ 0 = 0) (hρ : ∀ t > 0, 0 < ρ t)
    (hγ : γ ∈ Ioo 0 1) (h : algorithm_9_1_42 F T ρ γ x d H i)
    {a : E} (ha : MapClusterPt a atTop x) (hsol : IsNonlinearSolution F a)
    (hT : IsLinearApproximationAt (R F) T a) (hinj : ∀ A ∈ T a, Function.Injective A)
    (hCompat : ∀ᶠ k in atTop, ∀ v, fderiv ℝ (θ F) (x k) v = inner ℝ (R F (x k)) (H k v)) :
    Tendsto x atTop (𝓝 a) ∧ (∀ᶠ k in atTop, i k = 0) ∧ ConvergesSuperlinearly x a ∧
      (StrongApproximationAt (R F) (fun y ↦ (fun A : E →L[ℝ] E ↦ (A : E → E)) '' T y) a →
        (fun y ↦ ρ (θ F y)) =O[𝓝 a] θ F → ConvergesWithOrder x a 2) := by
  have hx := theorem_9_1_43_b_convergence hΩ hKΩ hF hρ0 hρ hγ h ha hsol hT hinj
  have hRa := (isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero F a).mp hsol
  have haK : a ∈ K := fun j ↦ (isNonlinearSolution_iff.mp hsol j).1
  have hθ (y : E) : 0 ≤ θ F y := by unfold fischerBurmeisterMerit; positivity
  have hθa : θ F a = 0 := by simp [fischerBurmeisterMerit, hRa]
  have hρn (y : E) : 0 ≤ ρ (θ F y) := lm_nonneg_regularization hρ0 hρ y
  have hθc : ContinuousAt (θ F) a :=
    (contDiffAt_fischerBurmeisterMerit (hF.contDiffAt (hΩ.mem_nhds (hKΩ haK)))).continuousAt
  have hθlim : Tendsto (θ F ∘ x) atTop (𝓝 0) := by
    simpa only [hθa] using hθc.tendsto.comp hx
  have hρlim : Tendsto (fun k ↦ ρ (θ F (x k))) atTop (𝓝 0) := by
    have hTend := (hρc 0 (by simp)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθlim
        (Eventually.of_forall fun k ↦ hθ (x k)))
    rw [hρ0] at hTend
    exact hTend
  obtain ⟨B, hB, hBnd⟩ := hT.eventually_norm_le_models
  obtain ⟨C, hC, hInv, hErr⟩ := hT.exists_inverse_and_residual_bounds hRa hinj
  have hBound : ∀ᶠ k in atTop, ‖x k + d k - a‖ ≤
      2 * C ^ 2 * (B * ‖R F (x k) + H k (a - x k)‖ + ρ (θ F (x k)) * ‖x k - a‖) := by
    filter_upwards [hCompat, hx.eventually hInv, hx.eventually hBnd] with k hk hi hBk
    obtain ⟨e, he, heI⟩ := hi _ (h.model k)
    exact lm_trial_error haK (hρn _) (hBk _ (h.model k)) (lm_inverse_norm_bound e he heI)
      hk (h.direction k)
  have hTrial {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ k in atTop, ‖x k + d k - a‖ ≤ ε * ‖x k - a‖ := by
    let t := ε / (2 * C ^ 2 * (B + 1))
    have ht : 0 < t := div_pos hε (by positivity)
    filter_upwards [hBound, hx.eventually (hT.approximation.eventually_norm_remainder_le ht),
      hρlim.eventually (gt_mem_nhds ht)] with k hk hr hp
    have hm : ‖R F (x k) + H k (a - x k)‖ ≤ t * ‖x k - a‖ := by
      simpa only [hRa, sub_zero] using hr _ (mem_image_of_mem _ (h.model k))
    calc
      _ ≤ 2 * C ^ 2 * (B * (t * ‖x k - a‖) + t * ‖x k - a‖) := hk.trans
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hm hB.le)
          (mul_le_mul_of_nonneg_right hp.le (norm_nonneg _))) (by positivity))
      _ = ε * ‖x k - a‖ := by dsimp [t]; field_simp
  have htrialTend : Tendsto (fun k ↦ x k + d k) atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hxn := (tendsto_iff_norm_sub_tendsto_zero.mp hx)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hTrial one_pos).mono fun _ hk ↦ by simpa only [one_mul] using hk) hxn
  obtain ⟨L, U, hU, hLip⟩ := hT.locallyLipschitz
  have haU := mem_of_mem_nhds hU
  let D := (L : ℝ) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hUpper {y : E} (hy : y ∈ U) : ‖R F y‖ ≤ D * ‖y - a‖ := by
    have hl := hLip.norm_sub_le hy haU
    rw [hRa, sub_zero] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (norm_nonneg _))
  have hUnit : ∀ᶠ k in atTop, i k = 0 := by
    let t := Real.sqrt γ / (D * (2 * C))
    have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hγ.1) (by positivity)
    filter_upwards [hTrial ht, htrialTend.eventually hU, hx.eventually hErr] with k hk hu he
    have hres : ‖R F (x k + d k)‖ ≤ Real.sqrt γ * ‖R F (x k)‖ := by
      calc
        _ ≤ D * ‖x k + d k - a‖ := hUpper hu
        _ ≤ D * (t * ((2 * C) * ‖R F (x k)‖)) := mul_le_mul_of_nonneg_left
          (hk.trans (mul_le_mul_of_nonneg_left he ht.le)) hD.le
        _ = _ := by dsimp [t]; field_simp
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hres 2
    rw [mul_pow, Real.sq_sqrt hγ.1.le] at hsq
    have htest : θ F (x k + d k) ≤ γ * θ F (x k) := by
      unfold fischerBurmeisterMerit
      nlinarith only [hsq]
    have hs := h.step k
    rwa [ite_eq_left htest] at hs
  have hNext : ∀ᶠ k in atTop, x (k + 1) = x k + d k := by
    filter_upwards [hUnit] with k hk
    simpa only [hk, dyadicStep, pow_zero, one_smul] using h.next k
  have hne (k : ℕ) : x k ≠ a := by
    intro hk
    have hg := gradient_fischerBurmeisterMerit_eq_zero_of_residual_eq_zero
      ((hF.contDiffAt (hΩ.mem_nhds (hKΩ haK))).differentiableAt one_ne_zero) hRa
    apply h.nonstationary k
    rw [hk]
    exact isNonlinearSolution_iff.mpr fun j ↦ ⟨haK j, by simp [hg], by simp [hg]⟩
  refine ⟨hx, hUnit, ?_, ?_⟩
  · let q k := ‖x (k + 1) - a‖ / ‖x k - a‖
    refine ⟨q, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, fun k ↦ ?_⟩
    · filter_upwards [hTrial (half_pos hε), hNext] with k hk hn
      rw [Real.dist_0_eq_abs, abs_of_nonneg (by dsimp [q]; positivity)]
      have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (hne k))
      have hf : ‖x (k + 1) - a‖ ≤ (ε / 2) * ‖x k - a‖ := by rw [hn]; exact hk
      exact ((div_le_iff₀ hp).mpr hf).trans_lt (by linarith)
    · change _ ≤ ‖x (k + 1) - a‖ / ‖x k - a‖ * ‖x k - a‖
      rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne k)))]
  · intro hStrong hρO
    obtain ⟨M, hM, hMb⟩ := hStrong
    obtain ⟨S, hS, hSb⟩ := hρO.exists_pos
    refine ⟨hx, 2 * C ^ 2 * (B * M + S * D ^ 2 / 2), by positivity, ?_⟩
    filter_upwards [hBound, hNext, hx.eventually hMb, hx.eventually hSb.bound,
      hx.eventually hU, (tendsto_iff_norm_sub_tendsto_zero.mp hx).eventually
        (gt_mem_nhds zero_lt_one)] with k hk hn hm hs hu hsmall
    have hRem : ‖R F (x k) + H k (a - x k)‖ ≤ M * ‖x k - a‖ ^ 2 := by
      simpa only [hRa, sub_zero] using (hm.2 _ (mem_image_of_mem _ (h.model k))).2
    have hρb : ρ (θ F (x k)) ≤ S * θ F (x k) := by
      simpa only [Real.norm_of_nonneg (hρn _), Real.norm_of_nonneg (hθ _)] using hs
    have hθb : θ F (x k) ≤ D ^ 2 / 2 * ‖x k - a‖ := by
      have hh := pow_le_pow_left₀ (norm_nonneg _) (hUpper hu) 2
      rw [mul_pow] at hh
      have hsq : ‖x k - a‖ ^ 2 ≤ ‖x k - a‖ := by
        nlinarith only [mul_nonneg (norm_nonneg (x k - a)) (sub_nonneg.mpr hsmall.le)]
      have hb := mul_le_mul_of_nonneg_left hsq (sq_nonneg D)
      unfold fischerBurmeisterMerit
      linarith only [hh, hb]
    have hρb' := hρb.trans (mul_le_mul_of_nonneg_left hθb hS.le)
    rw [hn, Real.rpow_two]
    calc
      _ ≤ 2 * C ^ 2 * (B * (M * ‖x k - a‖ ^ 2) +
        (S * (D ^ 2 / 2 * ‖x k - a‖)) * ‖x k - a‖) := hk.trans
          (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hRem hB.le)
            (mul_le_mul_of_nonneg_right hρb' (norm_nonneg _))) (by positivity))
      _ = _ := by ring

end FacchineiPang.Chapter09
