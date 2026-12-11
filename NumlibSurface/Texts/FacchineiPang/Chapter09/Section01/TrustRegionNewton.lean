/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.ModelBound
import Numlib.Nonlinear.Newton.LinearRegularity
import Numlib.Topology.MetricSpace.SequenceCluster
import NumlibSurface.Texts.FacchineiPang.Chapter08.Section03.ResidualRates
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.Differential
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.TrustRegionConvergence

/-!
# Fast local convergence of Fischer–Burmeister trust-region runs

Source: [facchinei2003finite], Volume II, §9.1.7, pp. 841–843.
-/

open Complementarity Filter InnerProductSpace Metric Newton Optimization Subproblem
  Set Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "θ" => fischerBurmeisterMerit
local notation "R" => fischerBurmeisterResidual

private theorem quadModel_gram (g : E) (H : E →L[ℝ] E) (v : E) :
    quadModel g (H.adjoint * H) v = inner ℝ g v + ‖H v‖ ^ 2 / 2 := by
  rw [quadModel_def]
  change _ + (1 / 2) * inner ℝ v (H.adjoint (H v)) = _
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  ring

private theorem quadModel_gram_of_clarke {F : E → E} (hF : ContDiff ℝ 1 F)
    {y : E} {H : E →L[ℝ] E} (hH : H ∈ clarkeJacobianWithin (R F) univ y) (v : E) :
    quadModel (gradient (θ F) y) (H.adjoint * H) v =
      ‖R F y + H v‖ ^ 2 / 2 - θ F y := by
  have hg := (proposition_9_1_4_c isOpen_univ hF.contDiffOn).2 y (mem_univ _) H hH
  rw [quadModel_gram, hg, ContinuousLinearMap.adjoint_inner_left, norm_add_sq_real]
  unfold fischerBurmeisterMerit
  ring

variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {T : EuclideanSpace ℝ (Fin n) →
    Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))} {γ₁ γ₂ Δmin : ℝ}
  {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {x d : ℕ → EuclideanSpace ℝ (Fin n)} {Δ : ℕ → ℝ} {a : EuclideanSpace ℝ (Fin n)}

private theorem trust_region_newton {P : ℕ → E → Prop}
    (hF : ContDiff ℝ 1 F) (hT : ∀ b, IsLinearApproximationAt (R F) T b)
    (h : CauchyTrustRegionRun (θ F) γ₁ 1 Δmin (fun k ↦ (H k).adjoint * H k) x d Δ)
    (hModel : ∀ k, H k ∈ T (x k)) (ha : MapClusterPt a atTop x)
    (hsol : IsNonlinearSolution F a)
    (hJ : ∀ᶠ y in 𝓝 a, T y ⊆ clarkeJacobianWithin (R F) univ y)
    (hinj : ∀ A ∈ T a, Function.Injective A)
    (hOpt : ∀ k v, P k v → ‖v‖ ≤ Δ k →
      quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) (d k) ≤
        quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) v)
    (hP : ∀ᶠ k in atTop, ∀ v, R F (x k) + H k v = 0 → P k v) :
    Tendsto x atTop (𝓝 a) ∧
      (∀ᶠ k in atTop,
        IsMinOn (quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k)) univ (d k) ∧
        (∀ w, quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) w =
          quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) (d k) → w = d k) ∧
        θ F (x k + d k) ≤ θ F (x k) -
          γ₁ * (-quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) (d k))) ∧
      ConvergesSuperlinearly x a ∧
      ((StrongApproximationAt (R F) (fun y ↦ (fun A : E →L[ℝ] E ↦ (A : E → E)) '' T y) a) →
        ConvergesWithOrder x a 2) := by
  let g := gradient (θ F)
  let q k := quadModel (g (x k)) ((H k).adjoint * H k)
  have hzero := (isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero F a).mp hsol
  have hga : g a = 0 := gradient_fischerBurmeisterMerit_eq_zero_of_residual_eq_zero
    (hF.differentiable one_ne_zero _) hzero
  have hθ : ContDiff ℝ 1 (θ F) := contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_fischerBurmeisterMerit hF.contDiffAt
  have hgc : Continuous g := (toDual ℝ E).symm.continuous.comp
    (hθ.continuous_fderiv one_ne_zero)
  have hRl : LocallyLipschitz (R F) := fun y ↦ (hT y).locallyLipschitz
  obtain ⟨C, hC, hInv, hLower⟩ := (hT a).exists_inverse_and_residual_bounds hzero hinj
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hLower
  have hθn (z : E) : 0 ≤ θ F z := by unfold fischerBurmeisterMerit; positivity
  have hθa : θ F a = 0 := by simp [fischerBurmeisterMerit, hzero]
  let l := ⨅ k, θ F (x k)
  have hθlim : Tendsto (θ F ∘ x) atTop (𝓝 l) :=
    tendsto_atTop_ciInf h.antitone ⟨0, by rintro _ ⟨k, rfl⟩; exact hθn _⟩
  have hCluster (b : E) (hb : MapClusterPt b atTop x) : θ F b = l := by
    obtain ⟨κ, hκ, hxκ⟩ := hb.tendsto_subseq
    exact tendsto_nhds_unique (hθ.continuous.continuousAt.tendsto.comp hxκ)
      (hθlim.comp hκ.tendsto_atTop)
  have hl : l = 0 := (hCluster a ha).symm.trans hθa
  have hIso : ∃ s > 0, ∀ b, dist b a < s → MapClusterPt b atTop x → b = a := by
    refine ⟨r, hr, fun b hb hc ↦ ?_⟩
    have hθb := (hCluster b hc).trans hl
    have hRb : R F b = 0 := norm_eq_zero.mp (by
      unfold fischerBurmeisterMerit at hθb
      nlinarith only [hθb])
    have hh := hBall b hb
    rw [hRb, norm_zero, mul_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  have hRadiusBound {k : ℕ} (e : E ≃L[ℝ] E)
      (he : (e : E →L[ℝ] E) = H k) (heI : ‖(e.symm : E →L[ℝ] E)‖ ≤ C) :
      ‖d k‖ ≤ 2 * C ^ 2 * ‖g (x k)‖ := by
    have hn : ‖d k‖ ≤ C * ‖H k (d k)‖ := by
      have hh := (e.symm : E →L[ℝ] E).le_opNorm (e (d k))
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hh
      rw [← he]
      exact hh.trans (mul_le_mul_of_nonneg_right heI (norm_nonneg _))
    have hp := h.predicted_pos k
    rw [quadModel_gram] at hp
    have hib := (neg_le_abs _).trans (norm_inner_le_norm (𝕜 := ℝ) (g (x k)) (d k))
    have hp' : ‖H k (d k)‖ ^ 2 ≤ 2 * ‖g (x k)‖ * ‖d k‖ := by
      change 0 < -(inner ℝ (g (x k)) (d k) + ‖H k (d k)‖ ^ 2 / 2) at hp
      linarith only [hp, hib]
    have hmul := (pow_le_pow_left₀ (norm_nonneg _) hn 2)
    rw [mul_pow] at hmul
    have hq := hmul.trans (mul_le_mul_of_nonneg_left hp' (sq_nonneg C))
    by_cases hd : d k = 0
    · rw [hd, norm_zero]
      positivity
    · exact le_of_mul_le_mul_right (by nlinarith only [hq]) (norm_pos_iff.mpr hd)
  have hx : Tendsto x atTop (𝓝 a) := by
    apply tendsto_of_isolated_mapClusterPt_of_subseq_steps ha hIso
    intro κ _ hxκ
    have hgl := (hgc.continuousAt.tendsto.comp hxκ).norm.const_mul (2 * C ^ 2)
    rw [hga, norm_zero, mul_zero] at hgl
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      ((hxκ.eventually hInv).mono fun k hk ↦ ?_) hgl
    obtain ⟨e, he, heI⟩ := hk _ (hModel (κ k))
    have hbd := hRadiusBound e he heI
    by_cases hsuccess : θ F (x (κ k) + d (κ k)) ≤ θ F (x (κ k)) - γ₁ * (-q (κ k) (d (κ k)))
    · rw [(h.accept _ hsuccess).1, dist_eq_norm, add_sub_cancel_left]
      exact hbd
    · rw [(h.reject _ hsuccess).1, dist_self]
      positivity
  have hRne (k : ℕ) : R F (x k) ≠ 0 := by
    intro hz
    have hg := gradient_fischerBurmeisterMerit_eq_zero_of_residual_eq_zero
      (hF.differentiable one_ne_zero _) hz
    have hp := h.predicted_pos k
    rw [quadModel_gram, hg, inner_zero_left, zero_add, neg_pos] at hp
    exact (div_nonneg (sq_nonneg _) zero_le_two).not_gt hp
  have hxne (k : ℕ) : x k ≠ a := fun he ↦ hRne k (he.symm ▸ hzero)
  obtain ⟨v, hv, hTrial⟩ := (hT a).exists_superlinear_trials hzero hx hModel hC hInv
  have hSuper : SuperlinearDirections x v a := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hTrial _ (half_pos hε)] with k hk
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)]
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (hxne k))
    exact ((div_le_iff₀ hn).mpr hk).trans_lt (by linarith)
  have hRD := (Chapter08.proposition_8_3_16 hRl hzero hx hRne hSuper).2
    ⟨(2 * C)⁻¹, by positivity, r, hr, fun y hy ↦ by
      have hh := hBall y hy
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hh)⟩
    (Real.sqrt (1 - γ₁)) (Real.sqrt_pos.mpr (sub_pos.mpr h.acceptance_parameter.2))
  have hRlim : Tendsto (fun k ↦ ‖(R F ∘ x) k‖) atTop (𝓝 0) := by
    obtain ⟨K, U, hU, hLip⟩ := (hT a).locallyLipschitz
    simpa only [hzero, norm_zero] using (hLip.continuousOn.continuousAt hU).tendsto.comp hx |>.norm
  have hsmall : ∀ᶠ k in atTop, C * ‖R F (x k)‖ ≤ Δmin := by
    have ht := hRlim.const_mul C
    rw [mul_zero] at ht
    exact (ht.eventually (gt_mem_nhds h.radius_floor)).mono fun _ hk ↦ hk.le
  have hgood : ∀ᶠ k in atTop, Δmin ≤ Δ k →
      d k = v k ∧
      θ F (x k + d k) ≤ θ F (x k) - γ₁ * (-q k (d k)) := by
    filter_upwards [hv, hx.eventually hJ, hx.eventually hInv, hP, hsmall, hRD]
      with k hvk hj hi hp hs hr hΔ
    have hquad (w : E) := quadModel_gram_of_clarke hF (hj (hModel k)) w
    have hopt := hOpt k (v k) (hp _ hvk.1) (hvk.2.trans (hs.trans hΔ))
    change q k (d k) ≤ q k (v k) at hopt
    have hqv : q k (v k) = -θ F (x k) := by
      change quadModel _ _ _ = _
      rw [hquad, hvk.1, norm_zero]
      ring
    have hR : R F (x k) + H k (d k) = 0 := norm_eq_zero.mp (by
      rw [hqv] at hopt
      change quadModel _ _ _ ≤ _ at hopt
      rw [hquad] at hopt
      nlinarith only [hopt])
    obtain ⟨e, he, _⟩ := hi _ (hModel k)
    have hdd : d k = v k := by
      apply e.injective
      have hh := add_left_cancel (hR.trans hvk.1.symm)
      rwa [← he] at hh
    refine ⟨hdd, ?_⟩
    rw [hdd, hqv, neg_neg]
    have hh := pow_le_pow_left₀ (norm_nonneg _) hr 2
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr h.acceptance_parameter.2.le)] at hh
    unfold fischerBurmeisterMerit
    nlinarith only [hh]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hgood
  have hex : ∃ k ≥ N, θ F (x k + d k) ≤ θ F (x k) - γ₁ * (-q k (d k)) := by
    by_contra! hn
    have hconst (j : ℕ) : x (j + N) = x N := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show j + 1 + N = j + N + 1 by omega,
          (h.reject (j + N) (hn (j + N) (by omega)).not_ge).1]
        exact ih
    have ht := hx.comp (tendsto_add_atTop_nat N)
    have hlim : Tendsto (fun _ : ℕ ↦ x N) atTop (𝓝 a) := ht.congr (fun j ↦ hconst j)
    exact hxne N (tendsto_nhds_unique hlim tendsto_const_nhds).symm
  obtain ⟨k₀, hk₀, hacc₀⟩ := hex
  have hfloors (j : ℕ) : Δmin ≤ Δ (k₀ + 1 + j) := by
    induction j with
    | zero => simpa only [add_zero] using (h.accept k₀ hacc₀).2
    | succ j ih =>
      exact (h.accept _ ((hN _ (by omega) ih).2)).2
  have hFull : ∀ᶠ k in atTop, d k = v k ∧ x (k + 1) = x k + d k ∧
      θ F (x k + d k) ≤ θ F (x k) - γ₁ * (-q k (d k)) := by
    filter_upwards [eventually_ge_atTop (k₀ + 1)] with k hk
    have hΔ : Δmin ≤ Δ k := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact hfloors j
    have hloc := hN k (hk₀.trans (by omega)) hΔ
    exact ⟨hloc.1, (h.accept _ hloc.2).1, hloc.2⟩
  refine ⟨hx, ?_, ?_, ?_⟩
  · filter_upwards [hFull, hv, hx.eventually hJ, hx.eventually hInv] with k hk hvk hj hi
    have hquad (w : E) := quadModel_gram_of_clarke hF (hj (hModel k)) w
    have hR : R F (x k) + H k (d k) = 0 := by rw [hk.1]; exact hvk.1
    have hqd : q k (d k) = -θ F (x k) := by
      change quadModel _ _ _ = _
      rw [hquad, hR, norm_zero]
      ring
    refine ⟨?_, fun w hw ↦ ?_, hk.2.2⟩
    · intro w _
      change q k (d k) ≤ quadModel _ _ w
      rw [hqd, hquad]
      nlinarith only [sq_nonneg ‖R F (x k) + H k w‖]
    · have hRw : R F (x k) + H k w = 0 := norm_eq_zero.mp (by
        change quadModel _ _ w = q k (d k) at hw
        rw [hquad, hqd] at hw
        nlinarith only [hw])
      obtain ⟨e, he, _⟩ := hi _ (hModel k)
      apply e.injective
      have hh := add_left_cancel (hRw.trans hR.symm)
      rwa [← he] at hh
  · refine ⟨fun k ↦ ‖x (k + 1) - a‖ / ‖x k - a‖, hSuper.congr' ?_, fun k ↦ ?_⟩
    · filter_upwards [hFull] with k hk
      rw [hk.2.1, hk.1]
    · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hxne k)))]
  · rintro ⟨D, hD, hDb⟩
    refine ⟨hx, C * D, by positivity, ?_⟩
    filter_upwards [hFull, hv, hx.eventually hInv, hx.eventually hDb] with k hk hvk hi hb
    obtain ⟨e, he, heI⟩ := hi _ (hModel k)
    have hstep : R F (x k) + H k (x (k + 1) - x k) = 0 := by
      rw [hk.2.1, add_sub_cancel_left, hk.1]
      exact hvk.1
    have heB : ‖R F (x k) + H k (a - x k)‖ ≤ D * ‖x k - a‖ ^ 2 := by
      simpa only [hzero, sub_zero] using (hb.2 _ (mem_image_of_mem _ (hModel k))).2
    rw [Real.rpow_two]
    exact (norm_next_sub_le_of_linearModelStep e he hstep).trans
      ((mul_le_mul heI heB (norm_nonneg _) hC.le).trans_eq (by ring))

/-- Theorem 9.1.36(b). An invertible solution cluster point attracts the
whole FB trust-region run. Eventually the unconstrained minimizer is
taken and accepted, with the stated fast local convergence rates. -/
theorem theorem_9_1_36_b
    (hF : ContDiff ℝ 1 F) (hT : ∀ b, IsLinearApproximationAt (R F) T b)
    (h : algorithm_9_1_35 F T γ₁ γ₂ Δmin 1 H x d Δ)
    (ha : MapClusterPt a atTop x) (hsol : IsNonlinearSolution F a)
    (hJ : ∀ᶠ y in 𝓝 a, T y ⊆ clarkeJacobianWithin (R F) univ y)
    (hinj : ∀ A ∈ T a, Function.Injective A) :
    Tendsto x atTop (𝓝 a) ∧
      (∀ᶠ k in atTop,
        IsMinOn (quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k)) univ (d k) ∧
        (∀ w, quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) w =
          quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) (d k) → w = d k) ∧
        θ F (x k + d k) ≤ θ F (x k) -
          γ₁ * (-quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) (d k))) ∧
      ConvergesSuperlinearly x a ∧
      ((StrongApproximationAt (R F) (fun y ↦ (fun A : E →L[ℝ] E ↦ (A : E → E)) '' T y) a) →
        ConvergesWithOrder x a 2) :=
  trust_region_newton (P := fun _ _ ↦ True) hF hT (algorithm_9_1_35_cauchy h) h.1 ha hsol hJ hinj
    (fun k w _ hw ↦ neg_le_neg_iff.mp (by
      simpa only [one_mul] using algorithm_9_1_35_compare h k w hw))
    (Eventually.of_forall fun _ _ _ ↦ trivial)

/-- Theorem 9.1.37(b). The same eventual acceptance and convergence rates
hold in subspaces that eventually contain the Newton displacement. -/
theorem theorem_9_1_37_b {V : ℕ → Submodule ℝ E}
    (hF : ContDiff ℝ 1 F) (hT : ∀ b, IsLinearApproximationAt (R F) T b)
    (h : SubspaceFischerBurmeisterTrustRegionRun F T γ₁ γ₂ Δmin H x d Δ V)
    (ha : MapClusterPt a atTop x) (hsol : IsNonlinearSolution F a)
    (hJ : ∀ᶠ y in 𝓝 a, T y ⊆ clarkeJacobianWithin (R F) univ y)
    (hinj : ∀ A ∈ T a, Function.Injective A)
    (hV : ∀ᶠ k in atTop, ∀ w : E, R F (x k) + H k w = 0 → w ∈ V k) :
    Tendsto x atTop (𝓝 a) ∧
      (∀ᶠ k in atTop,
        IsMinOn (quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k)) univ (d k) ∧
        (∀ w, quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) w =
          quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) (d k) → w = d k) ∧
        θ F (x k + d k) ≤ θ F (x k) -
          γ₁ * (-quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) (d k))) ∧
      ConvergesSuperlinearly x a ∧
      ((StrongApproximationAt (R F) (fun y ↦ (fun A : E →L[ℝ] E ↦ (A : E → E)) '' T y) a) →
        ConvergesWithOrder x a 2) :=
  trust_region_newton hF hT h.cauchy h.model ha hsol hJ hinj
    (fun k ↦ (h.direction k).2.2) hV

end FacchineiPang.Chapter09
