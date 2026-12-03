/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.UniformRemainder
import Numlib.Nonlinear.Newton.ModelCharts

/-!
# Newton models for composite maps

For a smooth outer map composed with a Lipschitz inner map, linearize the
outer map and retain the exact differences of the inner map. Taylor's
remainder controls approximation accuracy, and continuity of the outer
Jacobian controls the translated perturbation of the model at the solution.
-/

open Set Filter Metric Topology
open scoped NNReal

namespace Newton

variable {E H F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : H → F} {N : E → H} {J : H → H →L[ℝ] F} {a : E} {U : Set E} {Ω : Set H} {L : ℝ≥0}

/-- The partially linearized model of $S\circ N$ at $x$ acts on the exact increment of $N$. -/
def compositeModel (N : E → H) (J : H → H →L[ℝ] F) (x d : E) : F :=
  J (N x) (N (x + d) - N x)

/-- A composite model vanishes at the zero increment. -/
@[simp] theorem compositeModel_zero (N : E → H) (J : H → H →L[ℝ] F) (x : E) :
    compositeModel N J x 0 = 0 := by simp [compositeModel]

private theorem norm_compositeModel_remainder (x a : E) :
    ‖(S ∘ N) x + compositeModel N J x (a - x) - (S ∘ N) a‖ =
      ‖S (N a) - S (N x) - J (N x) (N a - N x)‖ := by
  have he : (S ∘ N) x + compositeModel N J x (a - x) - (S ∘ N) a =
      -(S (N a) - S (N x) - J (N x) (N a - N x)) := by
    simp only [Function.comp_apply, compositeModel, show x + (a - x) = a by abel]
    abel
  rw [he, norm_neg]

/-- Smooth outer Taylor remainders and a local Lipschitz inner map give a Newton
approximation and a local Lipschitz bound on the composition. -/
theorem approximationAt_compositeModel [ProperSpace H]
    (hU : U ∈ 𝓝 a) (hN : LipschitzOnWith L N U)
    (hΩ : Ω ∈ 𝓝 (N a)) (hS : ∀ y ∈ Ω, HasFDerivAt S (J y) y)
    (hJ : ContinuousOn J Ω) :
    ApproximationAt (S ∘ N) (fun x ↦ {compositeModel N J x}) a ∧
      ∃ W ∈ 𝓝 a, ∃ K : ℝ≥0, LipschitzOnWith K (S ∘ N) W := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hΩ
  let B := closedBall (N a) (r / 2)
  have hBA : B ⊆ Ω := (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hnA : N a ∈ B := mem_closedBall_self (half_pos hr).le
  have hB : IsCompact B := isCompact_closedBall _ _
  have hcv : Convex ℝ B := convex_closedBall _ _
  have hcont : ContinuousAt N a := hN.continuousOn.continuousAt hU
  have hNB : N ⁻¹' B ∈ 𝓝 a := hcont.tendsto (closedBall_mem_nhds _ (half_pos hr))
  let W := U ∩ N ⁻¹' B
  have hW : W ∈ 𝓝 a := inter_mem hU hNB
  have hderiv (z : H) (hz : z ∈ B) := hS z (hBA hz)
  have hJ' : ContinuousOn J B := hJ.mono hBA
  obtain ⟨Δ, hmono, hpos, hz, hΔ, hbound⟩ :=
    hcv.exists_modulus_norm_image_sub_sub_le hB ⟨N a, hnA⟩ hderiv hJ'
  have hcontΔ : ContinuousAt (fun t : ℝ ↦ Δ ((L : ℝ) * t)) 0 := by
    have hcont' : ContinuousAt (fun t : ℝ ↦ (L : ℝ) * t) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    exact ContinuousAt.comp (by simpa only [mul_zero] using hΔ) hcont'
  constructor
  · refine ⟨fun t ↦ (L : ℝ) * Δ ((L : ℝ) * t), continuousAt_const.mul hcontΔ,
      by simp [hz], fun t ↦ mul_nonneg L.2 (hpos _), ?_⟩
    filter_upwards [(show ∀ᶠ x in 𝓝 a, x ∈ W from hW)] with x hx
    refine ⟨⟨_, mem_singleton _⟩, fun M hM ↦ ?_⟩
    rw [mem_singleton_iff] at hM
    subst M
    refine ⟨compositeModel_zero _ _ _, ?_⟩
    have hdist : ‖N a - N x‖ ≤ (L : ℝ) * ‖x - a‖ := by
      rw [norm_sub_rev (N a)]
      simpa only [dist_eq_norm] using hN.dist_le_mul x hx.1 a (mem_of_mem_nhds hU)
    rw [norm_compositeModel_remainder]
    calc
      _ ≤ ‖N a - N x‖ * Δ ‖N a - N x‖ := hbound (N x) hx.2 (N a) hnA
      _ ≤ ((L : ℝ) * ‖x - a‖) * Δ ((L : ℝ) * ‖x - a‖) :=
        mul_le_mul hdist (hmono hdist) (hpos _) (mul_nonneg L.2 (norm_nonneg _))
      _ = _ := by ring
  · obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn hJ'
    let C' : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
    have hLip : LipschitzOnWith C' S B :=
      hcv.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
        (fun z hz ↦ (hderiv z hz).hasFDerivWithinAt) fun z hz ↦
          NNReal.coe_le_coe.mp ((hC z hz).trans (le_max_left _ _))
    exact ⟨W, hW, C' * L, hLip.comp (hN.mono inter_subset_left) (fun _ hx ↦ hx.2)⟩

/-- A locally Lipschitz outer derivative gives a strong composite approximation. -/
theorem strongApproximationAt_compositeModel
    (hU : U ∈ 𝓝 a) (hN : LipschitzOnWith L N U)
    (hΩ : Ω ∈ 𝓝 (N a)) (hS : ∀ y ∈ Ω, HasFDerivAt S (J y) y)
    {V : Set H} {K : ℝ≥0} (hV : V ∈ 𝓝 (N a)) (hJ : LipschitzOnWith K J V) :
    StrongApproximationAt (S ∘ N) (fun x ↦ {compositeModel N J x}) a := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hΩ hV)
  have hΩ' : ball (N a) r ⊆ Ω := hball.trans inter_subset_left
  have hV' : ball (N a) r ⊆ V := hball.trans inter_subset_right
  have hNa : N a ∈ ball (N a) r := mem_ball_self hr
  have hcont : ContinuousAt N a := hN.continuousOn.continuousAt hU
  have hNB : ∀ᶠ x in 𝓝 a, N x ∈ ball (N a) r := hcont.tendsto (ball_mem_nhds _ hr)
  refine ⟨(K : ℝ) / 2 * (L : ℝ) ^ 2 + 1, by positivity, ?_⟩
  filter_upwards [(show ∀ᶠ x in 𝓝 a, x ∈ U from hU), hNB] with x hx hxN
  refine ⟨⟨_, mem_singleton _⟩, fun M hM ↦ ?_⟩
  rw [mem_singleton_iff] at hM
  subst M
  refine ⟨compositeModel_zero _ _ _, ?_⟩
  rw [norm_compositeModel_remainder]
  have hderiv (z : H) (hz : z ∈ ball (N a) r) := hS z (hΩ' hz)
  have hTaylor := (convex_ball (N a) r).norm_image_sub_sub_le_of_norm_hasFDerivAt_sub_le
    hderiv hxN hNa (C := (K : ℝ)) (fun y hy ↦ by
      simpa only [dist_eq_norm] using hJ.dist_le_mul y (hV' hy) (N x) (hV' hxN))
  have hdist : ‖N a - N x‖ ≤ (L : ℝ) * ‖x - a‖ := by
    rw [norm_sub_rev (N a)]
    simpa only [dist_eq_norm] using hN.dist_le_mul x hx a (mem_of_mem_nhds hU)
  calc
    _ ≤ (K : ℝ) / 2 * ‖N a - N x‖ ^ 2 := hTaylor
    _ ≤ (K : ℝ) / 2 * ((L : ℝ) * ‖x - a‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist _) (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg ‖x - a‖]

variable [CompleteSpace E]

/-- A base inverse with inner balls yields uniformly nonsingular composite models.
Only local Lipschitz control of the inner map and continuity of the outer derivative
are needed for this perturbation. -/
theorem nonsingularAt_compositeModel
    (hU : U ∈ 𝓝 a) (hN : LipschitzOnWith L N U)
    (hΩ : Ω ∈ 𝓝 (N a)) (hJ : ContinuousOn J Ω)
    (hA : ApproximationAt (S ∘ N) (fun x ↦ {compositeModel N J x}) a)
    (hG : ContinuousAt (S ∘ N) a)
    {r s : ℝ} {K : ℝ≥0} (hr : 0 < r) (hs : 0 < s) (hK : 0 < K)
    {U₀ : Set E} {V₀ : Set F}
    (hbase : ModelInverseOn (compositeModel N J a) U₀ V₀ r s K) :
    ∃ ρ > 0, NonsingularAt (fun x ↦ {compositeModel N J x}) a ρ (K + K) := by
  let M₀ := compositeModel N J a
  have hN0 : ContinuousAt N a := hN.continuousOn.continuousAt hU
  have hJ0 : ContinuousAt (J ∘ N) a := (hJ.continuousAt hΩ).comp hN0
  let W := U₀ ∩ (fun d : E ↦ a + d) ⁻¹' U
  have hU₀ : U₀ ∈ 𝓝 (0 : E) := mem_of_superset (ball_mem_nhds _ hr) hbase.domain_ball
  have hadd : ContinuousAt (fun d : E ↦ a + d) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hW : W ∈ 𝓝 (0 : E) := inter_mem hU₀ (hadd.tendsto (by simpa using hU))
  obtain ⟨r', hr', hWball⟩ := Metric.mem_nhds_iff.mp hW
  let s' := min s (r' / ((K : ℝ) + 1))
  have hs' : 0 < s' := lt_min hs (by positivity)
  have hrest : ModelInverseOn M₀ W (M₀ '' W) r' s' K :=
    hbase.restrict inter_subset_left hr' hWball (compositeModel_zero _ _ _)
  let k (x : E) : ℝ≥0 := L * ‖J (N x) - J (N a)‖₊
  have hk : Tendsto k (𝓝 a) (𝓝 0) := by
    have h : ContinuousAt (fun x : E ↦ ‖J (N x) - J (N a)‖₊) a :=
      (hJ0.sub (continuousAt_const (y := J (N a)))).nnnorm
    have hc : ContinuousAt k a := continuousAt_const.mul h
    have h0 : k a = 0 := by simp [k]
    rw [← h0]
    exact hc.tendsto
  refine nonsingularAt_of_translated_perturbation hA hG hr' hs' hK (mem_singleton M₀)
    hrest hk (Eventually.of_forall fun x M hM ↦ ?_)
  rw [mem_singleton_iff] at hM
  subst M
  refine LipschitzOnWith.of_dist_le_mul fun d hd e he ↦ ?_
  have heq :
      (compositeModel N J x (a - x + d) - M₀ d) -
        (compositeModel N J x (a - x + e) - M₀ e) =
          (J (N x) - J (N a)) (N (a + d) - N (a + e)) := by
    simp only [M₀, compositeModel, show x + (a - x + d) = a + d by abel,
      show x + (a - x + e) = a + e by abel, sub_apply, map_sub]
    abel
  have hNde : ‖N (a + d) - N (a + e)‖ ≤ (L : ℝ) * dist d e := by
    have hh := hN.dist_le_mul (a + d) hd.2 (a + e) he.2
    rwa [dist_eq_norm (N (a + d)), dist_add_left] at hh
  rw [dist_eq_norm, heq]
  calc
    _ ≤ ‖J (N x) - J (N a)‖ * ‖N (a + d) - N (a + e)‖ :=
      (J (N x) - J (N a)).le_opNorm _
    _ ≤ ‖J (N x) - J (N a)‖ * ((L : ℝ) * dist d e) :=
      mul_le_mul_of_nonneg_left hNde (norm_nonneg _)
    _ = (k x : ℝ) * dist d e := by
      rw [show (k x : ℝ) = (L : ℝ) * ‖J (N x) - J (N a)‖ by rfl]
      ring

end Newton
