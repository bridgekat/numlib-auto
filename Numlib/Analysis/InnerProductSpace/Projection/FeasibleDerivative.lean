/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand
import Numlib.Analysis.Variational.Inequality.CriticalCone
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# Directional derivative of the metric projector at a feasible point
-/

open ConvexAnalysis Filter InnerProductSpace Metric Set Topology
open scoped NNReal Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : Set E} {x : E}

omit [CompleteSpace E] in
private theorem posTangentConeAt_eq_closure_radial (hK : Convex ℝ K) (hx : x ∈ K) :
    posTangentConeAt K x = closure ((univ : Set ℝ≥0) • ((x + ·) ⁻¹' K)) := by
  obtain ⟨C, hC, hT⟩ := exists_isClosed_pointedCone_eq_posTangentConeAt hK hx
  have hcl : IsClosed (posTangentConeAt K x) := by simpa only [hT] using hC
  refine subset_antisymm (fun d hd ↦ ?_) (closure_minimal ?_ hcl)
  · have hset :
        posTangentConeAt K x =
          ⋂ U ∈ 𝓝 (0 : E), closure ((univ : Set ℝ≥0) • (U ∩ ((x + ·) ⁻¹' K))) :=
      tangentConeAt_eq_biInter_closure
    rw [hset] at hd
    simpa only [univ_inter] using mem_iInter₂.mp hd univ univ_mem
  · rintro _ ⟨a, _, u, hu, rfl⟩
    have huv : (x + u) - x ∈ posTangentConeAt K x :=
      sub_mem_posTangentConeAt_of_segment_subset (hK.segment_subset hx hu)
    rw [add_sub_cancel_left, hT] at huv
    rw [hT]
    exact C.smul_mem a.coe_nonneg huv

omit [CompleteSpace E] in
private theorem eventually_feasible_radial (hK : Convex ℝ K) (hx : x ∈ K)
    {w : E} (hw : w ∈ (univ : Set ℝ≥0) • ((x + ·) ⁻¹' K)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • w ∈ K := by
  obtain ⟨a, _, u, hu, rfl⟩ := hw
  have hcont : ContinuousAt (fun t : ℝ ↦ t * (a : ℝ)) 0 :=
    (continuous_id.mul continuous_const).continuousAt
  have hnear : ∀ᶠ t in 𝓝 0, t * (a : ℝ) < 1 :=
    hcont.eventually_lt continuousAt_const (by simp)
  filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with t ht ht'
  have htpos : 0 < t := ht
  change x + t • ((a : ℝ) • u) ∈ K
  rw [smul_smul]
  exact hK.add_smul_mem hx hu ⟨mul_nonneg htpos.le a.coe_nonneg, ht'.le⟩

/-- At a point of a nonempty closed convex set, the Bouligand derivative of
the projector is the projector onto its positive tangent cone. -/
theorem hasBouligandDerivativeAt_bestApprox_of_mem (hcl : IsClosed K) (hK : Convex ℝ K)
    (hx : x ∈ K) :
    HasBouligandDerivativeAt (bestApprox K) (bestApprox (posTangentConeAt K x)) x := by
  let P := bestApprox K
  let C := posTangentConeAt K x
  let R : Set E := (univ : Set ℝ≥0) • ((x + ·) ⁻¹' K)
  have hR : C = closure R := posTangentConeAt_eq_closure_radial hK hx
  obtain ⟨D, hDcl, hD⟩ := exists_isClosed_pointedCone_eq_posTangentConeAt hK hx
  have hCcl : IsClosed C := by simpa only [C, hD] using hDcl
  have hCcv : Convex ℝ C := by simpa only [C, hD] using D.convex
  have hCne : C.Nonempty := ⟨0, by rw [show C = (D : Set E) from hD]; exact D.zero_mem⟩
  have hp0 : P x = x := bestApprox_eq_self_of_mem hK hx
  refine ⟨⟨1, univ, univ_mem, (lipschitzWith_bestApprox ⟨x, hx⟩ hcl hK).lipschitzOnWith⟩,
    fun d ↦ ?_⟩
  apply hasRightLineDerivAt_iff_tendsto.mpr
  let p := bestApprox C d
  let A (t : ℝ) := P (x + t • d)
  let v (t : ℝ) := t⁻¹ • (A t - x)
  have hv_eq : (fun t ↦ rightLineSlope (bestApprox K) x t d) = v := by
    funext t
    change t⁻¹ • (A t - P x) = t⁻¹ • (A t - x)
    rw [hp0]
  rw [hv_eq]
  change Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 p)
  have hpC : p ∈ C := bestApprox_mem hCne hCcl hCcv d
  have hpR : p ∈ closure R := hR ▸ hpC
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε ^ 2 / (‖d‖ + 1)
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hε) (by positivity)
  obtain ⟨w, hw, hwp⟩ := (Metric.mem_closure_iff.mp hpR) δ hδ
  have hwnear := eventually_feasible_radial hK hx hw
  filter_upwards [self_mem_nhdsWithin, hwnear] with t ht hwK
  have ht' : 0 < t := ht
  have ht₀ : t ≠ 0 := ht'.ne'
  have hA : A t ∈ K := bestApprox_mem ⟨x, hx⟩ hcl hK _
  have hv₀ : t • v t = A t - x := smul_inv_smul₀ ht₀ (A t - x)
  have hvC : v t ∈ C := by
    rw [hR]
    apply subset_closure
    exact ⟨⟨t⁻¹, inv_nonneg.mpr ht'.le⟩, mem_univ _, A t - x,
      by simpa only [mem_preimage, add_sub_cancel] using hA, rfl⟩
  have hshift : x + t • v t = A t := by rw [hv₀, add_sub_cancel]
  have h₁ : inner ℝ (d - p) (v t - p) ≤ 0 :=
    inner_sub_bestApprox_le_zero hCne hCcl hCcv d (v t) hvC
  have h₂ : inner ℝ (d - v t) (w - v t) ≤ 0 := by
    have h := inner_sub_bestApprox_le_zero ⟨x, hx⟩ hcl hK (x + t • d) (x + t • w) hwK
    change inner ℝ (x + t • d - A t) (x + t • w - A t) ≤ 0 at h
    rw [← hshift, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← smul_sub, ← smul_sub,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at h
    exact nonpos_of_mul_nonpos_right h (mul_pos ht' ht')
  have h₃ : ‖d - v t‖ ≤ ‖d‖ := by
    have h := (isBestApprox_bestApprox_of_isClosed ⟨x, hx⟩ hcl hK (x + t • d)).2 x hx
    change ‖x + t • d - A t‖ ≤ ‖x + t • d - x‖ at h
    rw [← hshift, add_sub_add_left_eq_sub, ← smul_sub, add_sub_cancel_left,
      norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht'] at h
    exact (mul_le_mul_iff_right₀ ht').mp h
  have he : ‖v t - p‖ ^ 2 =
      inner ℝ (d - p) (v t - p) + inner ℝ (d - v t) (w - v t) +
        inner ℝ (d - v t) (p - w) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hle : ‖v t - p‖ ^ 2 ≤ ‖d‖ * dist p w := by
    rw [he]
    have h₄ := real_inner_le_norm (d - v t) (p - w)
    rw [← dist_eq_norm p w] at h₄
    have h₅ := mul_le_mul_of_nonneg_right h₃ (dist_nonneg (x := p) (y := w))
    linarith only [h₁, h₂, h₄, h₅]
  have hlt : dist p w < δ := hwp
  have hεδ : δ * (‖d‖ + 1) = ε ^ 2 := by
    dsimp [δ]
    field_simp
  rw [dist_eq_norm]
  by_contra! hn
  have hsq := pow_le_pow_left₀ hε.le hn 2
  have hsmall := mul_lt_mul_of_pos_right hlt (show 0 < ‖d‖ + 1 by positivity)
  have hbound : ‖d‖ * dist p w ≤ dist p w * (‖d‖ + 1) := by
    rw [mul_comm (dist p w)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
  exact (not_lt_of_ge hsq) (hle.trans_lt (hbound.trans_lt (hsmall.trans_eq hεδ)))

/-- At a feasible point, the projector is Fréchet differentiable if and only if
the positive tangent cone is a linear subspace. -/
theorem differentiableAt_bestApprox_iff_posTangentConeAt_submodule_of_mem
    [FiniteDimensional ℝ E] (hcl : IsClosed K) (hK : Convex ℝ K) (hx : x ∈ K) :
    DifferentiableAt ℝ (bestApprox K) x ↔
      ∃ S : Submodule ℝ E, posTangentConeAt K x = (S : Set E) := by
  obtain ⟨C, hC, he⟩ := exists_isClosed_pointedCone_eq_posTangentConeAt hK hx
  have hB := hasBouligandDerivativeAt_bestApprox_of_mem hcl hK hx
  rw [he] at hB ⊢
  constructor
  · rintro ⟨L, hL⟩
    have hLB := hL.hasBouligandDerivativeAt_of_lipschitzOnWith univ_mem
      (lipschitzWith_bestApprox ⟨x, hx⟩ hcl hK).lipschitzOnWith
    have hP : bestApprox (C : Set E) = L :=
      hB.bouligandDerivative_eq.symm.trans hLB.bouligandDerivative_eq
    refine ⟨LinearMap.range L.toLinearMap, ?_⟩
    ext v
    change v ∈ C ↔ ∃ u, L u = v
    constructor
    · intro hv
      exact ⟨v, by rw [← congrFun hP v]; exact bestApprox_eq_self_of_mem C.convex hv⟩
    · rintro ⟨u, rfl⟩
      rw [← congrFun hP u]
      exact bestApprox_mem ⟨0, C.zero_mem⟩ hC C.convex u
  · rintro ⟨S, hS⟩
    let : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
    have hP : bestApprox (C : Set E) = S.starProjection := by
      rw [hS]
      exact funext (bestApprox_eq_starProjection S)
    rw [hP] at hB
    exact hB.hasFDerivAt.differentiableAt

omit [CompleteSpace E] in
/-- If a differentiable map vanishes on a convex set, its derivative vanishes on
the positive tangent cone at any point of that set. -/
theorem HasFDerivAt.apply_eq_zero_of_eqOn_zero_of_mem_posTangentConeAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {L : E →L[ℝ] F}
    (hG : HasFDerivAt G L x) (hK : Convex ℝ K) (hx : x ∈ K)
    (hzero : EqOn G (fun _ ↦ 0) K) {w : E} (hw : w ∈ posTangentConeAt K x) : L w = 0 := by
  rw [posTangentConeAt_eq_closure_radial hK hx] at hw
  refine closure_minimal ?_ (isClosed_eq L.continuous continuous_const) hw
  intro u hu
  change L u = 0
  have h₁ : HasRightLineDerivAt G (L u) x u := (hG.hasLineDerivAt u).hasDerivWithinAt
  have h₂ : HasRightLineDerivAt G 0 x u := by
    apply hasRightLineDerivAt_iff_tendsto.mpr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_feasible_radial hK hx hu] with t ht
    simp only [rightLineSlope, hzero ht, hzero hx, sub_self, smul_zero]
  exact h₁.bouligandDerivative_eq.symm.trans h₂.bouligandDerivative_eq
