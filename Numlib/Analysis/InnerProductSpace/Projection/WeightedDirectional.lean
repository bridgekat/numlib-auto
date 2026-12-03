/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.DirectionalCriticalCone

/-!
# Weighted directional projection from converging relaxed multipliers
-/

open ConvexAnalysis Filter InnerProductSpace Optimization Set Topology

namespace Constrained

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype κ] {g : κ → E → ℝ} {x d v : E}

omit [CompleteSpace E] [Fintype κ] in
private theorem tendsto_rightSlope_of_hasDerivWithinAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {b : F} (h : HasDerivWithinAt f b (Ici 0) 0) :
    Tendsto (fun t ↦ t⁻¹ • (f t - f 0)) (𝓝[>] (0 : ℝ)) (𝓝 b) := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici,
    hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)] at h
  have hslope : slope f 0 = fun t ↦ t⁻¹ • (f t - f 0) := by
    funext t
    rw [slope_def_module, sub_zero]
  simpa only [hslope] using h

/-- A directional derivative of a convex projector solves the weighted
projection VI when relaxed projection multipliers converge to the chosen
base multiplier along the direction. -/
theorem isVariationalInequalitySolution_weightedProjection_of_tendsto_multipliers
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hne : (inequalityFeasible g).Nonempty)
    (hD : HasRightLineDerivAt (bestApprox (inequalityFeasible g)) v x d)
    {l : κ → ℝ} (hl : l ∈ projectionMultiplierSet g x) {w : ℝ → κ → ℝ}
    (hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ relaxedProjectionMultiplierSet g x (x + t • d))
    (hwl : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 l)) :
    IsVariationalInequalitySolution
      (fun u ↦ projectionNewtonMetric g Finset.univ (bestApprox (inequalityFeasible g) x)
        (WithLp.toLp 2 fun j ↦ l j) u - d)
      0 0 (projectionCriticalCone (inequalityFeasible g) x) v := by
  classical
  let K := inequalityFeasible g
  let P := bestApprox K
  let p := P x
  let y (t : ℝ) := x + t • d
  let q (t : ℝ) := P (y t)
  let u (t : ℝ) := rightLineSlope P x t d
  let C := projectionCriticalCone K x
  have hK : K = ⋂ j, {q | g j q ≤ 0} := by ext q; simp [K, inequalityFeasible]
  have hKcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun j ↦ isClosed_le (hg j).continuous continuous_const
  have hKcv : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j ↦ by simpa using (hcv j).convex_le 0
  have hP := (lipschitzWith_bestApprox hne hKcl hKcv).continuous
  have hp : p ∈ K := bestApprox_mem hne hKcl hKcv x
  have hq₀ : q 0 = p := by simp [q, y, p]
  have hq : Continuous q := hP.comp (by fun_prop : Continuous y)
  have hq' : HasDerivWithinAt q v (Ici 0) 0 := hD
  have hcv' (j : κ) : DifferentiableAt ℝ (g j) p := (hg j).differentiable (by decide) p
  have hvC : v ∈ C := hD.mem_projectionCriticalCone hne hKcl hKcv
  have hscale {t : ℝ} (ht : 0 < t) : t • u t = q t - p :=
    smul_inv_smul₀ ht.ne' (q t - p)
  let G (i : κ) (t : ℝ) := t⁻¹ • (gradient (g i) (q t) - gradient (g i) p)
  have hG (j : κ) :
      Tendsto (G j) (𝓝[>] (0 : ℝ)) (𝓝 (hessianOperator (g j) p v)) := by
    have h := HasFDerivAt.comp_hasDerivWithinAt_of_eq 0
      (hasFDerivAt_gradient_hessianOperator (x := p) (hg j).contDiffAt) hq' hq₀.symm
    simpa only [G, Function.comp_apply, hq₀] using tendsto_rightSlope_of_hasDerivWithinAt h
  let V (t : ℝ) := u t + (∑ j, w t j • G j t) - d
  let S (t : ℝ) := ∑ j, (w t j - l j) • gradient (g j) p
  let M := projectionNewtonMetric g Finset.univ p (WithLp.toLp 2 fun j ↦ l j)
  have hM : M v = v + ∑ j, l j • hessianOperator (g j) p v := by
    simp only [M, projectionNewtonMetric, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe]
    congr 1
    exact Finset.sum_coe_sort Finset.univ (fun j ↦ l j • hessianOperator (g j) p v)
  have hV : Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 (M v - d)) := by
    rw [hM]
    have hvol : Tendsto (fun t ↦ ∑ j, w t j • G j t) (𝓝[>] (0 : ℝ))
        (𝓝 (∑ j, l j • hessianOperator (g j) p v)) :=
      tendsto_finsetSum _ fun j _ ↦
        ((continuous_apply j).continuousAt.tendsto.comp hwl).smul (hG j)
    exact ((hasRightLineDerivAt_iff_tendsto.mp hD).add hvol).sub tendsto_const_nhds
  have hbalance : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • V t + S t = 0 := by
    filter_upwards [self_mem_nhdsWithin, hw] with t ht htW
    have htp : 0 < t := ht
    have he (j : κ) : t • (w t j • G j t) =
        w t j • (gradient (g j) (q t) - gradient (g j) p) := by
      rw [smul_comm]
      exact congrArg (fun z : E ↦ w t j • z) (smul_inv_smul₀ htp.ne' _)
    calc
      _ = (q t - p) + ((∑ j, w t j • gradient (g j) (q t)) -
          (∑ j, l j • gradient (g j) p)) - t • d := by
        simp only [V, S, smul_sub, smul_add, Finset.smul_sum, hscale htp, he, sub_smul,
          Finset.sum_sub_distrib]
        abel
      _ = 0 := by
        rw [show (∑ j, w t j • gradient (g j) (q t)) = y t - q t from htW.2.2,
          show (∑ j, l j • gradient (g j) p) = x - p from hl.2.2]
        dsimp only [y]
        abel
  have hstrong {j : κ} (hj : j ∈ stronglyActiveProjectionConstraints g x)
      {a : E} (ha : a ∈ C) :
      inner ℝ (gradient (g j) p) a = 0 :=
    inner_gradient_eq_zero_of_mem_projectionCriticalCone_of_strong hcv' hcv hj ha
  have hbasezero {j : κ} (hj : j ∉ stronglyActiveProjectionConstraints g x) : l j = 0 :=
    le_antisymm (le_of_not_gt fun hn ↦ hj ⟨l, hl, hn⟩) (hl.1 j)
  have hnear (j : κ) (hj : j ∉ activeSet g p)
      (hs : j ∉ stronglyActiveProjectionConstraints g x) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), w t j = 0 := by
    have hneg : g j p < 0 := lt_of_le_of_ne (hp j) hj
    have hneg' : ∀ᶠ t in 𝓝 (0 : ℝ), g j (q t) < 0 :=
      ((hg j).continuous.comp hq).continuousAt.eventually_lt continuousAt_const
        (by change g j (q 0) < 0; rwa [hq₀])
    filter_upwards [hw, hneg'.filter_mono nhdsWithin_le_nhds] with t ht hneg''
    exact ht.2.1 j (by
      rintro (h | h)
      · exact hneg''.ne (mem_activeSet.mp h)
      · exact hs h)
  have hweakneg (j : κ) (hj : j ∈ activeSet g p)
      (hs : j ∉ stronglyActiveProjectionConstraints g x) (hneg : inner ℝ (gradient (g j) p) v < 0) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), w t j = 0 := by
    have hφ := (hcv' j).hasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hq' hq₀.symm
    have hsl := tendsto_rightSlope_of_hasDerivWithinAt hφ
    rw [inner_gradient_left] at hneg
    have hstrict := hsl.eventually_lt_const hneg
    filter_upwards [hw, hstrict] with t ht hst
    have hne' : g j (q t) ≠ 0 := by
      intro he
      change t⁻¹ • (g j (q t) - g j (q 0)) < 0 at hst
      rw [hq₀, he, mem_activeSet.mp hj, sub_self, smul_zero] at hst
      exact (lt_irrefl _ hst)
    exact ht.2.1 j (by
      rintro (h | h)
      · exact hne' (mem_activeSet.mp h)
      · exact hs h)
  have hineq (a : E) (ha : a ∈ C) : 0 ≤ inner ℝ (M v - d) a := by
    have hterm (j : κ) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (w t j - l j) * inner ℝ (gradient (g j) p) a ≤ 0 := by
      by_cases hs : j ∈ stronglyActiveProjectionConstraints g x
      · exact Eventually.of_forall fun t ↦ by rw [hstrong hs ha, mul_zero]
      · by_cases hj : j ∈ activeSet g p
        · filter_upwards [hw] with t ht
          rw [hbasezero hs, sub_zero]
          exact mul_nonpos_of_nonneg_of_nonpos (ht.1 j)
            (inner_gradient_nonpos_of_mem_projTangentCone (hcv' j) (hcv j) hj ha.1)
        · filter_upwards [hnear j hj hs] with t ht
          rw [ht, hbasezero hs, sub_self, zero_mul]
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (hV.inner tendsto_const_nhds)
    filter_upwards [hbalance, self_mem_nhdsWithin, eventually_all.mpr hterm] with t ht htp hall
    have htp' : 0 < t := htp
    have he := congrArg (fun z : E ↦ inner ℝ z a) ht
    simp only [inner_add_left, real_inner_smul_left, S, sum_inner, inner_zero_left] at he
    have hsum := Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) ↦ hall j
    exact nonneg_of_mul_nonneg_right (by linarith only [he, hsum]) htp'
  have hzero : inner ℝ (M v - d) v = 0 := by
    have hterm (j : κ) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (w t j - l j) * inner ℝ (gradient (g j) p) v = 0 := by
      by_cases hs : j ∈ stronglyActiveProjectionConstraints g x
      · exact Eventually.of_forall fun t ↦ by rw [hstrong hs hvC, mul_zero]
      · by_cases hj : j ∈ activeSet g p
        · have hle := inner_gradient_nonpos_of_mem_projTangentCone (hcv' j) (hcv j) hj hvC.1
          rcases hle.lt_or_eq with hn | hn
          · filter_upwards [hweakneg j hj hs hn] with t ht
            rw [ht, hbasezero hs, sub_self, zero_mul]
          · exact Eventually.of_forall fun t ↦ by rw [hn, mul_zero]
        · filter_upwards [hnear j hj hs] with t ht
          rw [ht, hbasezero hs, sub_self, zero_mul]
    apply tendsto_nhds_unique (hV.inner tendsto_const_nhds)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hbalance, self_mem_nhdsWithin, eventually_all.mpr hterm] with t ht htp hall
    have htp' : 0 < t := htp
    have he := congrArg (fun z : E ↦ inner ℝ z v) ht
    simp only [inner_add_left, real_inner_smul_left, S, sum_inner, inner_zero_left] at he
    rw [Finset.sum_eq_zero (fun j _ ↦ hall j), add_zero] at he
    exact ((mul_eq_zero.mp he).resolve_left htp'.ne').symm
  exact isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hvC, fun a ha ↦ by
    rw [inner_sub_right, hzero, sub_zero]
    exact hineq a ha⟩

end Constrained
