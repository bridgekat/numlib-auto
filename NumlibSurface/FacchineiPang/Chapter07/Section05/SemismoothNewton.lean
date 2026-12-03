/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Instances.EReal.Lemmas
import Numlib.Nonlinear.Newton.InexactLinearModels
import Numlib.Nonlinear.Newton.ResidualRates
import Numlib.Nonlinear.Newton.SemismoothModels
import NumlibSurface.FacchineiPang.Chapter07.Section05.LinearApproximation

/-!
# Section 7.5. Semismooth Newton steps
-/

open Filter Metric Newton Set Topology

namespace FacchineiPang.Chapter07

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- **Proposition 7.5.16** of [facchinei2003finite]. Near the point of
semismoothness, the Bouligand subdifferential is a linear Newton
approximation and is strong if the function is strongly semismooth. -/
theorem proposition_7_5_16 {U : Set E} {G : E → F} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hG : IsSemismoothAt G a) :
    ∃ V ∈ 𝓝 a, V ⊆ U ∧ ∃ T : E → Set (E →L[ℝ] F),
      (∀ x ∈ V, T x = limitingJacobianWithin G U x) ∧ definition_7_5_13 G T a ∧
        (IsStronglySemismoothAt G a → definition_7_5_13_strong G T a) := by
  classical
  obtain ⟨K, W, hW, hK⟩ := hG.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (hU.mem_nhds ha))
  have hV := hball.trans inter_subset_right
  have hs := isLinearApproximationAt_localizedJacobian hU isOpen_ball hV
    (mem_ball_self hr) (hK.mono (hball.trans inter_subset_left)) hG false
  refine ⟨ball a r, ball_mem_nhds a hr, hV, localizedJacobian G U (ball a r) false,
    fun x hx => by simp [localizedJacobian, hx], hs.1, fun h => ⟨hs.1, hs.2 h⟩⟩

/-- Algorithm 7.5.1 with terminal zeros continued by the same point. -/
abbrev algorithm_7_5_1 (G : E → E) (U : Set E) (x₀ : E) (x : ℕ → E) :=
  IsLinearModelTrajectory G (clarkeJacobianWithin G U) x₀ x

private theorem semismoothClarke_model_data {U : Set E} {G : E → E} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hG : IsSemismoothAt G a)
    (hreg : ∀ A ∈ clarkeJacobianWithin G U a, Function.Injective A) :
    let J := clarkeJacobianWithin G U
    let M x := (fun H : E →L[ℝ] E => (H : E → E)) '' J x
    ApproximationAt G M a ∧ (IsStronglySemismoothAt G a → StrongApproximationAt G M a) ∧
      ∃ C > (0 : ℝ), ∀ᶠ x in 𝓝 a, ∀ A ∈ J x, ∃ e : E ≃L[ℝ] E,
        (e : E →L[ℝ] E) = A ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ C := by
  classical
  obtain ⟨K, W, hW, hK⟩ := hG.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (hU.mem_nhds ha))
  have hV := hball.trans inter_subset_right
  let J := clarkeJacobianWithin G U
  let T := localizedJacobian G U (ball a r) true
  let M (S : E → Set (E →L[ℝ] E)) (x : E) := (fun H : E →L[ℝ] E => (H : E → E)) '' S x
  have hT : IsLinearApproximationAt G T a ∧
      (IsStronglySemismoothAt G a → StrongApproximationAt G (M T) a) :=
    isLinearApproximationAt_localizedJacobian hU isOpen_ball hV
      (mem_ball_self hr) (hK.mono (hball.trans inter_subset_left)) hG true
  have heq (x : E) (hx : x ∈ ball a r) : T x = J x := by
    simp [T, J, localizedJacobian, hx]
  have hmodel : ApproximationAt G (M J) a := by
    obtain ⟨μ, hμ, hμ0, hμpos, hbound⟩ := hT.1.approximation
    refine ⟨μ, hμ, hμ0, hμpos, ?_⟩
    filter_upwards [hbound, ball_mem_nhds a hr] with x hx hxB
    simpa only [M, heq x hxB] using hx
  have hstrong (h : IsStronglySemismoothAt G a) : StrongApproximationAt G (M J) a := by
    obtain ⟨C, hC, hbound⟩ := hT.2 h
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound, ball_mem_nhds a hr] with x hx hxB
    simpa only [M, heq x hxB] using hx
  obtain ⟨C, hC, hreg'⟩ := exists_eventually_uniformly_invertible_linearModels
    (hT.1.compact a) hT.1.upperHemicontinuousAt
    (by rw [heq a (mem_ball_self hr)]; exact hreg)
  have hinv : ∀ᶠ x in 𝓝 a, ∀ A ∈ J x, ∃ e : E ≃L[ℝ] E,
      (e : E →L[ℝ] E) = A ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ C := by
    filter_upwards [hreg', ball_mem_nhds a hr] with x hx hxB
    intro A hA
    obtain ⟨e, he, _, hi⟩ := hx A ((heq x hxB).symm ▸ hA)
    exact ⟨e, he, hi⟩
  exact ⟨hmodel, hstrong, C, hC, hinv⟩

/-- **Theorem 7.5.3** of [facchinei2003finite]. Nonsingularity of the Clarke
Jacobians at a semismooth zero guarantees local Newton convergence and the
superlinear or quadratic rate for the corresponding remainder order. -/
theorem theorem_7_5_3 {U : Set E} {G : E → E} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hG : IsSemismoothAt G a) (hroot : G a = 0)
    (hreg : ∀ A ∈ clarkeJacobianWithin G U a, Function.Injective A) :
    ∃ δ > (0 : ℝ), ball a δ ⊆ U ∧
      ∀ x₀ ∈ ball a δ, (∃ x, algorithm_7_5_1 G U x₀ x) ∧
        ∀ x, algorithm_7_5_1 G U x₀ x → (∀ k, x k ∈ ball a δ) ∧
          ConvergesSuperlinearly x a ∧
          (IsStronglySemismoothAt G a → ConvergesWithOrder x a 2) := by
  obtain ⟨hmodel, hstrong, C, hC, hinv⟩ := semismoothClarke_model_data hU ha hG hreg
  obtain ⟨δ, hδ, hb, hrun, _⟩ :=
    exists_linearModelTrajectory_and_convergence hroot hmodel (hU.mem_nhds ha) hC hinv
  refine ⟨δ, hδ, hb, fun x₀ hx₀ => ⟨(hrun x₀ hx₀).1, fun x hx => ?_⟩⟩
  obtain ⟨hb', hrate, hquad⟩ := (hrun x₀ hx₀).2 x hx
  exact ⟨hb', hrate, fun hS => hquad (hstrong hS)⟩


/-- Algorithm 7.5.4 with a relative residual test on the linear system. -/
abbrev algorithm_7_5_4 (G : E → E) (U : Set E) (η : ℕ → ℝ) (x₀ : E) (x : ℕ → E) :=
  IsInexactLinearModelTrajectory G (clarkeJacobianWithin G U) η x₀ x

/-- **Theorem 7.5.5** of [facchinei2003finite]. The inexact semismooth Newton
iterates have Q-linear convergence for sufficiently small tolerances.
Vanishing tolerances give the superlinear rate. Strong semismoothness
and tolerances proportional to the residual give the quadratic rate. -/
theorem theorem_7_5_5 {U : Set E} {G : E → E} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hG : IsSemismoothAt G a) (hroot : G a = 0)
    (hreg : ∀ A ∈ clarkeJacobianWithin G U a, Function.Injective A) :
    ∃ ηbar > (0 : ℝ), ∃ δ > (0 : ℝ), ball a δ ⊆ U ∧
      ∀ η : ℕ → ℝ, (∀ k, η k ∈ Icc 0 ηbar) →
        ∀ x₀ ∈ ball a δ, (∃ x, algorithm_7_5_4 G U η x₀ x) ∧
          ∀ x, algorithm_7_5_4 G U η x₀ x →
            (∀ k, x k ∈ ball a δ) ∧ Tendsto x atTop (𝓝 a) ∧
            (∀ k, ‖x (k + 1) - a‖ ≤ (1 / 2) * ‖x k - a‖) ∧
            (Tendsto η atTop (𝓝 0) → ConvergesSuperlinearly x a) ∧
            (IsStronglySemismoothAt G a →
              (∃ Cη > (0 : ℝ), ∀ k, η k ≤ Cη * ‖G (x k)‖) → ConvergesWithOrder x a 2) := by
  obtain ⟨hmodel, hstrong, C, hC, hinv⟩ := semismoothClarke_model_data hU ha hG hreg
  obtain ⟨L, W, hW, hL⟩ := hG.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨ηbar, hηbar, δ, hδ, hδU, hrun⟩ :=
    exists_inexactLinearModelTrajectory_and_convergence hroot (hU.mem_nhds ha) hW hL
      hmodel hC hinv
  refine ⟨ηbar, hηbar, δ, hδ, hδU, fun η hη x₀ hx₀ => ⟨(hrun η hη x₀ hx₀).1, fun x hx => ?_⟩⟩
  obtain ⟨hb, hlim, hlin, hs, hq⟩ := (hrun η hη x₀ hx₀).2 x hx
  exact ⟨hb, hlim, hlin, hs, fun h => hq (hstrong h)⟩

private theorem exists_clarkeJacobian_selection {U : Set E} {G : E → E} {u : ℕ → E}
    (hU : IsOpen U) (hG : LocallyLipschitzOn U G) (hu : ∀ k, u k ∈ U) :
    ∃ A : ℕ → E →L[ℝ] E, ∀ k, A k ∈ clarkeJacobianWithin G U (u k) := by
  have hne (k : ℕ) : (clarkeJacobianWithin G U (u k)).Nonempty := by
    obtain ⟨K, W, hW, hLip⟩ := hG (hu k)
    rw [hU.nhdsWithin_eq (hu k)] at hW
    exact (limitingJacobianWithin_nonempty_of_lipschitzOnWith hU (hu k) hW hLip).mono
      limitingJacobianWithin_subset_clarkeJacobianWithin
  choose A hA using hne
  exact ⟨A, hA⟩

private theorem limsup_norm_ratio_sq_lt_top_iff {r d : ℕ → E} (hd : ∀ᶠ k in atTop, d k ≠ 0) :
    limsup (fun k => (↑(‖r k‖ / ‖d k‖ ^ 2) : EReal)) atTop < ⊤ ↔
      ∃ M > (0 : ℝ), ∀ᶠ k in atTop, ‖r k‖ ≤ M * ‖d k‖ ^ 2 := by
  constructor
  · intro hb
    obtain ⟨M, hM, _⟩ := EReal.exists_between_coe_real hb
    refine ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hM, hd] with k hk hdk
    have h := (div_lt_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdk))).mp
      (EReal.coe_lt_coe_iff.mp hk)
    exact h.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · rintro ⟨M, _, hM⟩
    refine lt_of_le_of_lt (limsup_le_of_le (a := (M : EReal)) (h := ?_)) (EReal.coe_lt_top M)
    filter_upwards [hM, hd] with k hk hdk
    exact EReal.coe_le_coe_iff.mpr
      ((div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdk))).mpr hk)

private theorem clarke_fullStep_rates_for_selection {U : Set E} {G : E → E}
    {u : ℕ → E} {a : E} {H : ℕ → E →L[ℝ] E}
    (hU : IsOpen U) (ha : a ∈ U) (hG : IsSemismoothAt G a)
    (hu : Tendsto u atTop (𝓝 a)) (hne : ∀ k, u k ≠ a)
    (hd : ∀ᶠ k in atTop, u (k + 1) ≠ u k)
    (hInv : ∀ A ∈ clarkeJacobianWithin G U a, Function.Injective A)
    (hH : ∀ k, H k ∈ clarkeJacobianWithin G U (u k)) :
    let d k := u (k + 1) - u k
    let R k := G (u k) + H k (d k)
    ((G a = 0 ∧ ConvergesSuperlinearly u a) ↔
      Tendsto (fun k => ‖R k‖ / ‖d k‖) atTop (𝓝 0)) ∧
    (IsStronglySemismoothAt G a →
      ((G a = 0 ∧ ConvergesWithOrder u a 2) ↔
        limsup (fun k => (↑(‖R k‖ / ‖d k‖ ^ 2) : EReal)) atTop < ⊤)) := by
  obtain ⟨hmodel, hstrong, _, _, _⟩ := semismoothClarke_model_data hU ha hG hInv
  obtain ⟨K, W, hW, hLip⟩ := hG.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨C, hC, hnear⟩ := exists_eventually_uniformly_invertible_linearModels
    (isCompact_clarkeJacobianWithin_of_lipschitzOnWith (U := U) hW hLip)
    (upperHemicontinuousAt_clarkeJacobianWithin_of_lipschitzOnWith hW hLip) hInv
  have hAb : ∀ᶠ k in atTop, ‖H k‖ ≤ C ∧ ∀ v, ‖v‖ ≤ C * ‖H k v‖ := by
    filter_upwards [hu.eventually hnear] with k hk
    obtain ⟨e, he, hn, he'⟩ := hk _ (hH k)
    refine ⟨hn, fun v => ?_⟩
    rw [← he]
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
      ((e.symm : E →L[ℝ] E).le_opNorm (e v)).trans
        (mul_le_mul_of_nonneg_right he' (norm_nonneg _))
  have hLb : ∀ᶠ k in atTop, ‖G (u k) - G a‖ ≤ ((K : ℝ) + 1) * ‖u k - a‖ := by
    filter_upwards [hu.eventually hW] with k hk
    exact (hLip.norm_sub_le hk (mem_of_mem_nhds hW)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hBl : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
      ‖G (u k) + H k (a - u k) - G a‖ ≤ ε * ‖u k - a‖ := by
    intro ε hε
    filter_upwards [hu.eventually (hmodel.eventually_norm_remainder_le hε)] with k hk
    exact hk (H k) (mem_image_of_mem _ (hH k))
  obtain ⟨hs, hq⟩ := fullStep_residual_rates hu hne hd (hLip.continuousOn.continuousAt hW)
    hC (by positivity : 0 < (K : ℝ) + 1) hAb hLb hBl
  refine ⟨hs, fun hS => ?_⟩
  obtain ⟨D, hD, hDR⟩ := hstrong hS
  have hqb : ∃ D > (0 : ℝ), ∀ᶠ k in atTop,
      ‖G (u k) + H k (a - u k) - G a‖ ≤ D * ‖u k - a‖ ^ 2 := by
    refine ⟨D, hD, ?_⟩
    filter_upwards [hu.eventually hDR] with k hk
    exact (hk.2 _ (mem_image_of_mem _ (hH k))).2
  exact (hq hqb).trans (limsup_norm_ratio_sq_lt_top_iff
    (hd.mono fun _ hk => sub_ne_zero.mpr hk)).symm

/-- **Theorem 7.5.8(a)** of [facchinei2003finite]. A vanishing relative
linear solve residual is equivalent to superlinear convergence to a zero.
Successive iterates are eventually distinct so the displayed ratios are defined. -/
theorem theorem_7_5_8_a {U : Set E} {G : E → E} {u : ℕ → E} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hG : LocallyLipschitzOn U G)
    (hS : IsSemismoothAt G a) (huU : ∀ k, u k ∈ U)
    (hu : Tendsto u atTop (𝓝 a)) (hne : ∀ k, u k ≠ a)
    (hd : ∀ᶠ k in atTop, u (k + 1) ≠ u k)
    (hInv : ∀ A ∈ clarkeJacobianWithin G U a, Function.Injective A) :
    (G a = 0 ∧ ConvergesSuperlinearly u a) ↔
      ∃ H : ℕ → E →L[ℝ] E, (∀ k, H k ∈ clarkeJacobianWithin G U (u k)) ∧
        Tendsto (fun k => ‖G (u k) + H k (u (k + 1) - u k)‖ /
          ‖u (k + 1) - u k‖) atTop (𝓝 0) := by
  constructor
  · intro h
    obtain ⟨H, hH⟩ := exists_clarkeJacobian_selection hU hG huU
    exact ⟨H, hH, (clarke_fullStep_rates_for_selection hU ha hS hu hne hd hInv hH).1.mp h⟩
  · rintro ⟨H, hH, h⟩
    exact (clarke_fullStep_rates_for_selection hU ha hS hu hne hd hInv hH).1.mpr h

/-- **Theorem 7.5.8(b)** of [facchinei2003finite]. A bounded ratio of linear
solve residual to squared step length is equivalent to quadratic convergence
to a zero. Successive iterates are eventually distinct. -/
theorem theorem_7_5_8_b {U : Set E} {G : E → E} {u : ℕ → E} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hG : LocallyLipschitzOn U G)
    (hS : IsStronglySemismoothAt G a) (huU : ∀ k, u k ∈ U)
    (hu : Tendsto u atTop (𝓝 a)) (hne : ∀ k, u k ≠ a)
    (hd : ∀ᶠ k in atTop, u (k + 1) ≠ u k)
    (hInv : ∀ A ∈ clarkeJacobianWithin G U a, Function.Injective A) :
    (G a = 0 ∧ ConvergesWithOrder u a 2) ↔
      ∃ H : ℕ → E →L[ℝ] E, (∀ k, H k ∈ clarkeJacobianWithin G U (u k)) ∧
        limsup (fun k => (↑(‖G (u k) + H k (u (k + 1) - u k)‖ /
          ‖u (k + 1) - u k‖ ^ 2) : EReal)) atTop < ⊤ := by
  constructor
  · intro h
    obtain ⟨H, hH⟩ := exists_clarkeJacobian_selection hU hG huU
    have hrate :=
      (clarke_fullStep_rates_for_selection hU ha hS.isSemismoothAt hu hne hd hInv hH).2 hS
    exact ⟨H, hH, hrate.mp h⟩
  · rintro ⟨H, hH, h⟩
    have hrate :=
      (clarke_fullStep_rates_for_selection hU ha hS.isSemismoothAt hu hne hd hInv hH).2 hS
    exact hrate.mpr h

end FacchineiPang.Chapter07
