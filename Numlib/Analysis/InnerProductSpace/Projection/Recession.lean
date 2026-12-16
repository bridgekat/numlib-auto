/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Recession.Cone
import Numlib.Analysis.InnerProductSpace.Projection.Convex

/-!
# Recession limit of a projection

Scaling the projection along a ray gives the projection of the ray's direction
onto the recession cone. The finite-dimensional proof takes a convergent
subsequence of scaled projections and passes to the limit in the minimization
inequality.
-/

open Filter Metric Set
open scoped Topology

namespace ConvexAnalysis

/-- Dividing an affine ray by its parameter recovers its direction in the limit. -/
theorem tendsto_inv_smul_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x d : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (x + t • d)) atTop (𝓝 d) := by
  have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const x).add
    (tendsto_const_nhds (x := d))
  rw [zero_smul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a nonempty closed convex set in finite dimensions, the scaled
projection of (x+td) tends to the projection of (d) on the recession cone. -/
theorem tendsto_inv_smul_bestApprox_ray {K : Set E} (hne : K.Nonempty)
    (hcl : IsClosed K) (hK : Convex ℝ K) (x d : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • bestApprox K (x + t • d)) atTop
      (𝓝 (bestApprox (recessionCone K) d)) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  rw [tendsto_iff_seq_tendsto]
  intro t ht
  let s (k : ℕ) : ℝ := max 1 (t k)
  have hs₁ (k : ℕ) : 1 ≤ s k := le_max_left _ _
  have hspos (k : ℕ) : 0 < s k := zero_lt_one.trans_le (hs₁ k)
  have hts : t =ᶠ[atTop] s := by
    filter_upwards [ht.eventually_ge_atTop (1 : ℝ)] with k hk
    exact (max_eq_right hk).symm
  have hs := ht.congr' hts
  let p (k : ℕ) := bestApprox K (x + s k • d)
  let v (k : ℕ) := (s k)⁻¹ • p k
  have hb (k : ℕ) : v k ∈ closedBall (0 : E) (‖d‖ + ‖x‖ + ‖bestApprox K 0‖) := by
    have hp := norm_bestApprox_sub_bestApprox_le hne hcl hK (x + s k • d) 0
    rw [sub_zero] at hp
    have hpt : ‖p k‖ ≤ ‖x‖ + s k * ‖d‖ + ‖bestApprox K 0‖ := by
      change ‖p k - bestApprox K 0‖ ≤ ‖x + s k • d‖ at hp
      have hxd := norm_add_le x (s k • d)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hspos k)] at hxd
      have htri := norm_add_le (p k - bestApprox K 0) (bestApprox K 0)
      rw [sub_add_cancel] at htri
      linarith only [hp, hxd, htri]
    rw [mem_closedBall, dist_zero_right, show ‖v k‖ = (s k)⁻¹ * ‖p k‖ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hspos k))],
      ← div_eq_inv_mul]
    apply (div_le_iff₀ (hspos k)).mpr
    have hmul := mul_le_mul_of_nonneg_left (hs₁ k) (show 0 ≤ ‖x‖ + ‖bestApprox K 0‖ by positivity)
    nlinarith only [hpt, hmul]
  have hv : Tendsto v atTop (𝓝 (bestApprox (recessionCone K) d)) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨z, -, σ, hσ, hz⟩ := (isCompact_closedBall (0 : E)
      (‖d‖ + ‖x‖ + ‖bestApprox K 0‖)).tendsto_subseq (fun k ↦ hb (ns k))
    let k : ℕ → ℕ := ns ∘ σ
    have hk : Tendsto k atTop atTop := hns.comp hσ.tendsto_atTop
    change Tendsto (v ∘ k) atTop (𝓝 z) at hz
    have hinv := tendsto_inv_atTop_zero.comp (hs.comp hk)
    have hzK : z ∈ recessionCone K := mem_recessionCone_of_tendsto hK hcl
      (u := p ∘ k) (l := fun j ↦ (s (k j))⁻¹)
      (fun j ↦ bestApprox_mem hne hcl hK _) (fun j ↦ inv_pos.mpr (hspos (k j))) hinv hz
    have hzbest : IsBestApprox (recessionCone K) d z := by
      refine ⟨hzK, fun w hw ↦ ?_⟩
      obtain ⟨y, hy⟩ := hne
      have hlimitx := (tendsto_inv_smul_add_smul x d).comp (hs.comp hk)
      have hlimitw := (tendsto_inv_smul_add_smul y w).comp (hs.comp hk)
      have hcompare (j : ℕ) :
          ‖(s (k j))⁻¹ • (x + s (k j) • d) - v (k j)‖ ≤
            ‖(s (k j))⁻¹ • (x + s (k j) • d) - (s (k j))⁻¹ • (y + s (k j) • w)‖ := by
        change ‖_ - (s (k j))⁻¹ • p (k j)‖ ≤ ‖_‖
        rw [← smul_sub, ← smul_sub, norm_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left
          ((isBestApprox_bestApprox_of_isClosed ⟨y, hy⟩ hcl hK _).2 _
            (add_smul_mem_of_mem_recessionCone hw hy (hspos (k j)).le)) (norm_nonneg _)
      exact le_of_tendsto_of_tendsto (hlimitx.sub hz).norm (hlimitx.sub hlimitw).norm
        (Eventually.of_forall hcompare)
    exact ⟨σ, (hzbest.bestApprox_eq (convex_recessionCone K)).symm ▸ hz⟩
  exact hv.congr' (hts.symm.mono fun j hj ↦ by simp only [Function.comp_apply, v, p, hj])

end ConvexAnalysis
