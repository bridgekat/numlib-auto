/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Clarke
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Semismooth
import Numlib.Nonlinear.Newton.LinearInverseBounds
import Numlib.Nonlinear.Newton.LinearModels
import Numlib.Nonlinear.Newton.UniformModelRemainder
import NumlibSurface.Texts.FacchineiPang.Chapter08.Section03.ResidualRates
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.GlobalConvergence

/-!
# Full Newton steps in the Fischer–Burmeister line search

Source: [facchinei2003finite], Volume II, Theorem 9.1.29(d), pp. 830–832.
-/

open Complementarity Filter InnerProductSpace Metric Newton Optimization LineSearch Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "θ" => fischerBurmeisterMerit
local notation "R" => fischerBurmeisterResidual

/-- Theorem 9.1.29(d). Nonsingular Clarke models at a solution cluster point
give full-sequence convergence, eventual exact Newton directions and unit steps,
and the local superlinear or quadratic rate. -/
theorem theorem_9_1_29_d {F : E → E} {T : E → Set (E →L[ℝ] E)}
    {ρ p γ : ℝ} {x d : ℕ → E} {H : ℕ → E →L[ℝ] E} {i : ℕ → ℕ}
    (hF : ContDiff ℝ 1 F) (hT : ∀ y, IsLinearApproximationAt (R F) T y)
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo 0 1)
    (h : algorithm_9_1_10 F T ρ p γ x d H i)
    {a : E} (ha : MapClusterPt a atTop x) (hsol : IsNonlinearSolution F a)
    (hJ : ∀ᶠ y in 𝓝 a, T y ⊆ clarkeJacobianWithin (R F) univ y)
    (hinj : ∀ A ∈ T a, Function.Injective A) :
    Tendsto x atTop (𝓝 a) ∧
      (2 < p → γ < 1 / 2 →
        (∀ᶠ k in atTop, R F (x k) + H k (d k) = 0 ∧ i k = 0) ∧
        ConvergesSuperlinearly x a ∧
        ((∃ K : ℝ≥0, ∃ U ∈ 𝓝 a, LipschitzOnWith K (fderiv ℝ F) U) →
          ConvergesWithOrder x a 2)) := by
  have hzero := (isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero F a).mp hsol
  have hθa : θ F a = 0 := by simp [fischerBurmeisterMerit, hzero]
  have hθ : ContDiff ℝ 1 (θ F) := contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_fischerBurmeisterMerit hF.contDiffAt
  have hRl : LocallyLipschitz (R F) := fun y ↦ (hT y).locallyLipschitz
  obtain ⟨C, hC, hInv⟩ := exists_eventually_uniformly_invertible_linearModels
    ((hT a).compact a) (hT a).upperHemicontinuousAt hinj
  have hRem {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ y in 𝓝 a, ∀ B ∈ T y, ‖R F y + B (a - y)‖ ≤ ε * ‖y - a‖ := by
    filter_upwards [(hT a).approximation.eventually_norm_remainder_le hε] with y hy B hB
    simpa only [hzero, sub_zero] using hy B (mem_image_of_mem _ hB)
  have hLower : ∀ᶠ y in 𝓝 a, ‖y - a‖ ≤ (2 * C) * ‖R F y‖ := by
    filter_upwards [hInv, hRem (show 0 < 1 / (2 * C) by positivity)] with y hy hrem
    obtain ⟨B, hB⟩ := (hT a).nonempty y
    obtain ⟨e, he, _, heI⟩ := hy B hB
    have hu : ‖y - a‖ ≤ C * ‖B (y - a)‖ := by
      have hv := (e.symm : E →L[ℝ] E).le_opNorm (e (y - a))
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hv
      rw [← he]
      exact hv.trans (mul_le_mul_of_nonneg_right heI (norm_nonneg _))
    have hBnd : ‖B (y - a)‖ ≤ ‖R F y‖ + (1 / (2 * C)) * ‖y - a‖ := by
      have heq : B (y - a) = R F y - (R F y + B (a - y)) := by
        rw [show a - y = -(y - a) by abel, map_neg]
        abel
      rw [heq]
      exact (norm_sub_le _ _).trans (add_le_add_right (hrem B hB) _)
    have hh := hu.trans (mul_le_mul_of_nonneg_left hBnd hC.le)
    have hc' : C * (1 / (2 * C)) = 1 / 2 := by field_simp
    rw [mul_add, ← mul_assoc C, hc'] at hh
    linarith only [hh]
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hLower
  have hAnti := h.antitone_merit hF hρ hγ.1.le
  let L := ⨅ k, θ F (x k)
  have hθlim : Tendsto (θ F ∘ x) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hAnti ⟨0, by rintro _ ⟨k, rfl⟩; change 0 ≤ ‖R F (x k)‖ ^ 2 / 2; positivity⟩
  have hCluster (b : E) (hb : MapClusterPt b atTop x) : θ F b = L := by
    obtain ⟨κ, hκ, hxa⟩ := hb.tendsto_subseq
    exact tendsto_nhds_unique (hθ.continuous.continuousAt.tendsto.comp hxa)
      (hθlim.comp hκ.tendsto_atTop)
  have hL : L = 0 := (hCluster a ha).symm.trans hθa
  have hIso : ∃ s > 0, ∀ b, dist b a < s → MapClusterPt b atTop x → b = a := by
    refine ⟨δ, hδ, fun b hb hc ↦ ?_⟩
    have hθb := (hCluster b hc).trans hL
    have hRb : R F b = 0 := norm_eq_zero.mp (by
      unfold fischerBurmeisterMerit at hθb
      nlinarith only [hθb])
    have hh := hBall b hb
    rw [hRb, norm_zero, mul_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  have hx := (theorem_9_1_29_abc hF hT hρ hp hγ h).2.2 a ha hIso
  refine ⟨hx, fun hp₂ hγhalf ↦ ?_⟩
  have hrne (k : ℕ) : R F (x k) ≠ 0 := fun he ↦ h.nonstationary k
    (gradient_fischerBurmeisterMerit_eq_zero_of_residual_eq_zero
      (hF.differentiable one_ne_zero _) he)
  have hxne (k : ℕ) : x k ≠ a := fun he ↦ hrne k (he.symm ▸ hzero)
  classical
  let P (k : ℕ) (e : E ≃L[ℝ] E) :=
    (e : E →L[ℝ] E) = H k ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ C
  let e k := if he : ∃ j, P k j then he.choose else ContinuousLinearEquiv.refl ℝ E
  have he : ∀ᶠ k in atTop, P k (e k) := by
    filter_upwards [hx.eventually hInv] with k hk
    obtain ⟨j, hj, _, hjI⟩ := hk _ (h.model k)
    have hp' : ∃ j, P k j := ⟨j, hj, hjI⟩
    simpa only [e, dite_eq_left hp'] using hp'.choose_spec
  let v k := (e k).symm (-R F (x k))
  have hv (k : ℕ) (hk : P k (e k)) :
      R F (x k) + H k (v k) = 0 ∧ ‖v k‖ ≤ C * ‖R F (x k)‖ := by
    constructor
    · rw [← hk.1]
      change R F (x k) + e k ((e k).symm (-R F (x k))) = 0
      simp
    · exact ((e k).symm : E →L[ℝ] E).le_opNorm (-R F (x k)) |>.trans
        (by rw [norm_neg]; exact mul_le_mul_of_nonneg_right hk.2 (norm_nonneg _))
  have hunique (k : ℕ) (hk : P k (e k)) (w : E) (hw : R F (x k) + H k w = 0) :
      w = v k := by
    apply (e k).injective
    have hh := add_left_cancel (hw.trans (hv k hk).1.symm)
    rwa [← hk.1] at hh
  have hTrial {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ k in atTop, ‖x k + v k - a‖ ≤ ε * ‖x k - a‖ := by
    filter_upwards [he, hx.eventually (hRem (div_pos hε hC))] with k hk hrem
    have hstep : R F (x k) + H k (x k + v k - x k) = 0 := by
      rw [add_sub_cancel_left]; exact (hv k hk).1
    calc
      _ ≤ ‖((e k).symm : E →L[ℝ] E)‖ * ‖R F (x k) + H k (a - x k)‖ :=
        norm_next_sub_le_of_linearModelStep (e k) hk.1 hstep
      _ ≤ C * ((ε / C) * ‖x k - a‖) :=
        mul_le_mul hk.2 (hrem _ (h.model k)) (norm_nonneg _) hC.le
      _ = _ := by field_simp
  have hSuper : SuperlinearDirections x v a := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hTrial (half_pos hε)] with k hk
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)]
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (hxne k))
    exact ((div_le_iff₀ hn).mpr hk).trans_lt (by linarith)
  have hResidDecrease := (Chapter08.proposition_8_3_16 hRl hzero hx hrne hSuper).2
    ⟨(2 * C)⁻¹, by positivity, δ, hδ, fun y hy ↦ by
      have hh := hBall y hy
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hh)⟩
  have hθγ : 0 < 1 - 2 * γ := by linarith
  have hRD := hResidDecrease (Real.sqrt (1 - 2 * γ)) (Real.sqrt_pos.2 hθγ)
  have hRlim : Tendsto (fun k ↦ ‖R F (x k)‖) atTop (𝓝 0) := by
    obtain ⟨K, U, hU, hLip⟩ := (hT a).locallyLipschitz
    change Tendsto (fun k ↦ ‖(R F ∘ x) k‖) atTop (𝓝 0)
    simpa only [hzero, norm_zero] using (hLip.continuousOn.continuousAt hU).tendsto.comp hx |>.norm
  have hsmall : ∀ᶠ k in atTop, ρ * (C * ‖R F (x k)‖) ^ (p - 2) < (C ^ 2)⁻¹ := by
    have hlim := (hRlim.const_mul C)
    rw [mul_zero] at hlim
    have hlim' := (hlim.rpow_const_nhds_zero (sub_pos.mpr hp₂)).const_mul ρ
    rw [mul_zero] at hlim'
    exact hlim'.eventually (gt_mem_nhds (by positivity))
  have hAccepted : ∀ᶠ k in atTop, d k = v k ∧ R F (x k) + H k (d k) = 0 ∧ i k = 0 := by
    filter_upwards [he, hx.eventually hJ, hsmall, hRD] with k hk hj hs hr
    have hInner : fderiv ℝ (θ F) (x k) (v k) = -‖R F (x k)‖ ^ 2 := by
      rw [fischerBurmeisterMerit_fderiv_eq_inner_clarke isOpen_univ (mem_univ _)
        hF.contDiffOn (hj (h.model k)), eq_neg_of_add_eq_zero_right (hv k hk).1,
        inner_neg_right, real_inner_self_eq_norm_sq]
    have hForce : fderiv ℝ (θ F) (x k) (v k) ≤ -ρ * ‖v k‖ ^ p := by
      have hvpos := norm_nonneg (v k)
      have hp : p = (p - 2) + 2 := by ring
      have h₁ : ρ * ‖v k‖ ^ (p - 2) ≤ (C ^ 2)⁻¹ :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hvpos (hv k hk).2
          (sub_nonneg.mpr hp₂.le)) hρ.le).trans hs.le
      have h₂ := pow_le_pow_left₀ hvpos (hv k hk).2 2
      rw [mul_pow] at h₂
      rw [hInner]
      have hh : ρ * ‖v k‖ ^ p ≤ ‖R F (x k)‖ ^ 2 := by
        calc
          _ = (ρ * ‖v k‖ ^ (p - 2)) * ‖v k‖ ^ 2 := by
            nth_rw 1 [hp]
            rw [Real.rpow_add_of_nonneg hvpos (sub_nonneg.mpr hp₂.le) (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_two, mul_assoc]
          _ ≤ (C ^ 2)⁻¹ * (C ^ 2 * ‖R F (x k)‖ ^ 2) :=
            mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)
          _ = _ := by field_simp
      linarith only [hh]
    have hd : d k = v k := by
      rcases h.direction k with hn | ⟨_, hbad⟩
      · exact hunique k hk _ hn.1
      · rcases hbad with hno | ⟨w, hw, hb⟩
        · exact (hno ⟨_, (hv k hk).1⟩).elim
        · rw [hunique k hk _ hw] at hb
          exact (hb.not_ge hForce).elim
    refine ⟨hd, by rw [hd]; exact (hv k hk).1, Nat.le_zero.mp ((h.leastIndex k).2 ?_)⟩
    change DiniArmijo (θ F) γ _ _ _ (dyadicStep 0)
    rw [hd, hInner, dyadicStep, pow_zero]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hr 2
    rw [mul_pow, Real.sq_sqrt hθγ.le] at hsq
    unfold DiniArmijo fischerBurmeisterMerit
    simp only [one_smul, mul_one, neg_neg]
    nlinarith only [hsq]
  refine ⟨hAccepted.mono fun k hk ↦ hk.2, ?_, ?_⟩
  · refine ⟨fun k ↦ ‖x (k + 1) - a‖ / ‖x k - a‖, hSuper.congr' ?_, fun k ↦ ?_⟩
    · filter_upwards [hAccepted] with k hk
      rw [h.next, hk.2.2, dyadicStep, pow_zero, one_smul, hk.1]
    · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hxne k)))]
  · rintro ⟨K, U, hU, hLip⟩
    have hS := isStronglySemismoothAt_fischerBurmeisterResidual hF.contDiffAt hU hLip
    obtain ⟨D, hD, hd⟩ := hS.2
    obtain ⟨B, hB, hb⟩ := hS.isBigO_radialFunctionError.exists_pos
    have hmodel := eventually_norm_sub_clarke_apply_le (k := 1) (U := univ) hS.1.self_of_nhds hd
    refine ⟨hx, C * (B + D), by positivity, ?_⟩
    filter_upwards [hAccepted, he, hx.eventually hmodel, hx.eventually hb.bound, hx.eventually hJ]
      with k hk hke hmod hb' hj
    have hstep : R F (x k) + H k (x (k + 1) - x k) = 0 := by
      rw [h.next, hk.2.2, dyadicStep, pow_zero, one_smul, add_sub_cancel_left]
      exact hk.2.1
    have hre : ‖R F (x k) + H k (a - x k)‖ ≤ (B + D) * ‖x k - a‖ ^ 2 := by
      have hb'' : ‖radialFunctionError (R F) a (x k)‖ ≤ B * ‖x k - a‖ ^ 2 := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x k - a‖)] using hb'
      have hEq : R F (x k) + H k (a - x k) =
          radialFunctionError (R F) a (x k) -
            (H k (x k - a) - bouligandDerivative (R F) a (x k - a)) := by
        rw [radialFunctionError, hzero, sub_zero, show a - x k = -(x k - a) by abel, map_neg]
        abel
      rw [hEq]
      exact (norm_sub_le _ _).trans ((add_le_add hb'' (hmod _ (hj (h.model k)))).trans_eq
        (by ring))
    rw [Real.rpow_two]
    exact (norm_next_sub_le_of_linearModelStep (e k) hke.1 hstep).trans
      ((mul_le_mul hke.2 hre (norm_nonneg _) hC.le).trans_eq (by ring))

end FacchineiPang.Chapter09
