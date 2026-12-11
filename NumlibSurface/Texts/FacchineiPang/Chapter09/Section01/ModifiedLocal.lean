/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.ModelBound
import Numlib.Nonlinear.Newton.LinearRegularity
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.Differential
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.FullNewtonSteps
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.ModifiedLineSearch

/-!
# Local rates of the modified Fischer–Burmeister line search

Source: [facchinei2003finite], Volume II, Theorem 9.1.33(d), p. 837.
-/

open Complementarity Filter InnerProductSpace Metric Newton Optimization LineSearch Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "θ" => fischerBurmeisterMerit
local notation "R" => fischerBurmeisterResidual

/-- Theorem 9.1.33(d). Near a nonsingular solution cluster point, both modified
descent tests accept the unshifted Newton direction. The modified method then
takes unit steps and has the rates of the ordinary FB line search with exponent three. -/
theorem theorem_9_1_33_d {F : E → E} {T : E → Set (E →L[ℝ] E)}
    {lam c₁ c₂ γ : ℝ} {x d : ℕ → E} {H : ℕ → E →L[ℝ] E} {m i : ℕ → ℕ}
    (hF : ContDiff ℝ 1 F) (hT : ∀ y, IsLinearApproximationAt (R F) T y)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ : γ ∈ Ioo 0 1)
    (h : ModifiedFischerBurmeisterRun F T lam c₁ c₂ γ x d H m i)
    {a : E} (ha : MapClusterPt a atTop x) (hsol : IsNonlinearSolution F a)
    (hJ : ∀ᶠ y in 𝓝 a, T y ⊆ clarkeJacobianWithin (R F) univ y)
    (hinj : ∀ A ∈ T a, Function.Injective A) :
    Tendsto x atTop (𝓝 a) ∧
      (∀ᶠ k in atTop, m k = 0 ∧ R F (x k) + H k (d k) = 0) ∧
      (γ < 1 / 2 →
        (∀ᶠ k in atTop, i k = 0) ∧ ConvergesSuperlinearly x a ∧
        ((∃ L : ℝ≥0, ∃ U ∈ 𝓝 a, LipschitzOnWith L (fderiv ℝ F) U) →
          ConvergesWithOrder x a 2)) := by
  have hRa := (isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero F a).mp hsol
  have hθa : θ F a = 0 := by simp [fischerBurmeisterMerit, hRa]
  have hθ : ContDiff ℝ 1 (θ F) := contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_fischerBurmeisterMerit hF.contDiffAt
  have hAnti : Antitone (θ F ∘ x) := antitone_nat_of_succ_le fun k ↦ by
    change θ F (x (k + 1)) ≤ θ F (x k)
    rw [h.next]
    have hDesc : fderiv ℝ (θ F) (x k) (d k) ≤ 0 := by
      rw [← inner_gradient_left]
      have hb := (h.direction k).2.1
      exact hb.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₁.le)
        (le_min (sq_nonneg _) (by positivity)))
    exact (h.leastIndex k).1.trans (sub_le_self _ (mul_nonneg
      (mul_nonneg hγ.1.le (dyadicStep_pos _).le) (neg_nonneg.mpr hDesc)))
  let l := ⨅ k, θ F (x k)
  have hlim : Tendsto (θ F ∘ x) atTop (𝓝 l) := tendsto_atTop_ciInf hAnti ⟨0, by
    rintro _ ⟨k, rfl⟩
    change 0 ≤ ‖R F (x k)‖ ^ 2 / 2
    positivity⟩
  have hcl (b : E) (hb : MapClusterPt b atTop x) : θ F b = l := by
    obtain ⟨κ, hκ, hκx⟩ := hb.tendsto_subseq
    exact tendsto_nhds_unique (hθ.continuous.continuousAt.tendsto.comp hκx)
      (hlim.comp hκ.tendsto_atTop)
  have hl : l = 0 := (hcl a ha).symm.trans hθa
  obtain ⟨C, hC, hInv, hErr⟩ := (hT a).exists_inverse_and_residual_bounds hRa hinj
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
  have hx := (theorem_9_1_33_abc hF hc₁ hc₂ hγ h ha).2.2 hIso
  obtain ⟨B, hB, hBnd⟩ := (hT a).eventually_norm_le_models
  obtain ⟨v, hv, _⟩ := (hT a).exists_superlinear_trials hRa hx h.model hC hInv
  have hRlim : Tendsto (fun k ↦ ‖(R F ∘ x) k‖) atTop (𝓝 0) := by
    obtain ⟨L, U, hU, hLip⟩ := (hT a).locallyLipschitz
    simpa only [hRa, norm_zero] using (hLip.continuousOn.continuousAt hU).tendsto.comp hx |>.norm
  have hsmall₁ : ∀ᶠ k in atTop, c₁ * B ^ 3 * ‖R F (x k)‖ ≤ 1 := by
    have ht := hRlim.const_mul (c₁ * B ^ 3)
    rw [mul_zero] at ht
    exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hk ↦ hk.le
  have hsmall₂ : ∀ᶠ k in atTop, c₂ * C ^ 3 * ‖R F (x k)‖ ≤ 1 := by
    have ht := hRlim.const_mul (c₂ * C ^ 3)
    rw [mul_zero] at ht
    exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hk ↦ hk.le
  have hzeroShift : ∀ᶠ k in atTop, m k = 0 ∧ R F (x k) + H k (d k) = 0 ∧
      fderiv ℝ (θ F) (x k) (d k) ≤ -c₂ * ‖d k‖ ^ (3 : ℝ) := by
    filter_upwards [hv, hx.eventually hJ, hx.eventually hBnd, hx.eventually hInv,
      hsmall₁, hsmall₂] with k hvk hj hBk hi h₁ h₂
    let g := gradient (θ F) (x k)
    let res := ‖R F (x k)‖
    have hg := (proposition_9_1_4_c isOpen_univ hF.contDiffOn).2
      (x k) (mem_univ _) (H k) (hj (h.model k))
    have hGrad : ‖g‖ ≤ B * res := by
      change ‖gradient (θ F) (x k)‖ ≤ _
      rw [hg]
      exact ((H k).adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (by rw [ContinuousLinearMap.adjoint.norm_map]; exact hBk _ (h.model k)) (norm_nonneg _))
    have hInner : inner ℝ g (v k) = -res ^ 2 := by
      change inner ℝ (gradient (θ F) (x k)) (v k) = _
      rw [hg, ContinuousLinearMap.adjoint_inner_left, eq_neg_of_add_eq_zero_right hvk.1,
        inner_neg_right, real_inner_self_eq_norm_sq]
    have hcubic (u A c : ℝ) (hu : 0 ≤ u) (hc : 0 ≤ c)
        (hU : u ≤ A * res) (hR : c * A ^ 3 * res ≤ 1) : c * u ^ 3 ≤ res ^ 2 := by
      calc
        _ ≤ c * (A * res) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hU 3) hc
        _ = (c * A ^ 3 * res) * res ^ 2 := by ring
        _ ≤ res ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hR
    have h₁' := hcubic ‖g‖ B c₁ (norm_nonneg _) hc₁.le hGrad h₁
    have h₂' := hcubic ‖v k‖ C c₂ (norm_nonneg _) hc₂.le hvk.2 h₂
    have htest : IsModifiedFischerBurmeisterDirection F lam c₁ c₂ (x k) (H k) 0 (v k) := by
      simp only [IsModifiedFischerBurmeisterDirection, Nat.cast_zero, zero_mul, zero_smul, zero_add]
      refine ⟨hvk.1, ?_, ?_⟩
      · rw [hInner, neg_mul]
        exact neg_le_neg ((mul_le_mul_of_nonneg_left (min_le_right _ _) hc₁.le).trans h₁')
      · rw [hInner, neg_mul]
        exact neg_le_neg ((mul_le_mul_of_nonneg_left (min_le_right _ _) hc₂.le).trans h₂')
    have hm : m k = 0 := Nat.le_zero.mp (h.leastShift k 0 (v k) htest)
    have hEq : R F (x k) + H k (d k) = 0 := by
      have hmd := (h.direction k).1
      simpa only [hm, Nat.cast_zero, zero_mul, zero_smul, zero_add] using hmd
    obtain ⟨e, he, _⟩ := hi _ (h.model k)
    have hdv : d k = v k := by
      apply e.injective
      have hh := add_left_cancel (hEq.trans hvk.1.symm)
      rwa [← he] at hh
    refine ⟨hm, hEq, ?_⟩
    rw [← inner_gradient_left, hdv, hInner, neg_mul]
    have hpow : ‖v k‖ ^ (3 : ℝ) = ‖v k‖ ^ (3 : ℕ) := Real.rpow_natCast _ 3
    rw [hpow]
    exact neg_le_neg h₂'
  refine ⟨hx, hzeroShift.mono fun _ hk ↦ ⟨hk.1, hk.2.1⟩, fun hhalf ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hzeroShift
  let u k := x (k + N)
  let w k := d (k + N)
  let A k := H (k + N)
  let j k := i (k + N)
  have hrun : algorithm_9_1_10 F T c₂ 3 γ u w A j := by
    refine ⟨fun k ↦ h.nonstationary _, fun k ↦ h.model _, ?_, fun k ↦ h.leastIndex _, ?_⟩
    · intro k
      exact Or.inl (hN (k + N) (by omega)).2
    · intro k
      simpa only [u, w, j, show ∀ k : ℕ, k + 1 + N = k + N + 1 by omega] using h.next (k + N)
  have hu : Tendsto u atTop (𝓝 a) := hx.comp (tendsto_add_atTop_nat N)
  have hFast := (theorem_9_1_29_d hF hT hc₂ (by norm_num) hγ hrun
    hu.mapClusterPt hsol hJ hinj).2 (by norm_num) hhalf
  have hne (k : ℕ) : x k ≠ a := by
    intro he
    have hg := gradient_fischerBurmeisterMerit_eq_zero_of_residual_eq_zero
      (hF.differentiable one_ne_zero a) hRa
    exact h.nonstationary k (he.symm ▸ hg)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := eventually_atTop.mp hFast.1
    refine eventually_atTop.mpr ⟨M + N, fun k hk ↦ ?_⟩
    have hr := (hM (k - N) (by omega)).2
    simpa only [j, Nat.sub_add_cancel (show N ≤ k by omega)] using hr
  · let f k := ‖x (k + 1) - a‖ / ‖x k - a‖
    obtain ⟨c, hc, hb⟩ := hFast.2.1
    have hRatio : Tendsto (fun k ↦ ‖u (k + 1) - a‖ / ‖u k - a‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ by positivity) (fun k ↦
        (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hne (k + N))))).mpr (hb k)) hc
    have ht : Tendsto f atTop (𝓝 0) := (tendsto_add_atTop_iff_nat N).mp (by
      simpa only [u, f, show ∀ k : ℕ, k + 1 + N = k + N + 1 by omega] using hRatio)
    refine ⟨f, ht, fun k ↦ ?_⟩
    change _ ≤ ‖x (k + 1) - a‖ / ‖x k - a‖ * ‖x k - a‖
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne k)))]
  · intro hLip
    obtain ⟨_, D, hD, hDbd⟩ := hFast.2.2 hLip
    obtain ⟨M, hM⟩ := eventually_atTop.mp hDbd
    refine ⟨hx, D, hD, eventually_atTop.mpr ⟨M + N, fun k hk ↦ ?_⟩⟩
    simpa only [u, show ∀ j : ℕ, j + 1 + N = j + N + 1 by omega,
      Nat.sub_add_cancel (show N ≤ k by omega)] using hM (k - N) (by omega)

end FacchineiPang.Chapter09
