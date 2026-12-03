/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Numlib.Analysis.Calculus.FDeriv.Bouligand

/-!
# Feasible descent from a Bouligand derivative

A negative directional derivative along a unit positive tangent
direction produces actual feasible descent at every strictly smaller rate.
-/

open Filter Set
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bound strictly above the Bouligand derivative along a unit positive
tangent direction transfers to a feasible normalized difference quotient. -/
theorem HasBouligandDerivativeAt.exists_descent_of_unit_posTangent {f : E → ℝ}
    {D : E → ℝ} {S : Set E} {x d : E} (hD : HasBouligandDerivativeAt f D x)
    (hd : d ∈ posTangentConeAt S x) (hunit : ‖d‖ = 1) {c : ℝ} (hc : D d < -c) :
    ∃ y ∈ S, y ≠ x ∧ f y + c * ‖x - y‖ < f x := by
  obtain ⟨a, v, hv, hvS, hvd⟩ :=
    (mem_tangentConeAt_iff_exists_seq (R := ℝ≥0)).mp hd
  simp only [NNReal.smul_def] at hvd
  have ha₁ : Tendsto (fun k ↦ ‖(a k : ℝ) • v k‖) atTop (𝓝 1) := by
    simpa only [hunit] using hvd.norm
  have hpos : ∀ᶠ k in atTop, 0 < ‖(a k : ℝ) • v k‖ :=
    ha₁.eventually (lt_mem_nhds zero_lt_one)
  have hz : ∀ᶠ k in atTop, 0 < ‖v k‖ := hpos.mono fun k hk ↦
    norm_pos_iff.mpr (fun he ↦ by simp [he] at hk)
  have hstep : Tendsto (fun k ↦ ‖v k‖) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [norm_zero] using hv.norm, hz⟩
  have hdir : Tendsto (fun k ↦ ‖v k‖⁻¹ • v k) atTop (𝓝 d) := by
    have h := (ha₁.inv₀ one_ne_zero).smul hvd
    rw [inv_one, one_smul] at h
    refine h.congr' ?_
    filter_upwards [hpos] with k hk
    have ha : (a k : ℝ) ≠ 0 := fun he ↦ by simp [he] at hk
    rw [norm_smul, Real.norm_of_nonneg (a k).coe_nonneg, smul_smul, mul_inv_rev,
      mul_assoc, inv_mul_cancel₀ ha, mul_one]
  have hlim := (hD.tendsto_rightLineSlope_prod d).comp (hstep.prodMk hdir)
  obtain ⟨k, hkS, hkz, hkl⟩ := (hvS.and (hz.and (hlim.eventually (gt_mem_nhds hc)))).exists
  have hkl' : (f (x + v k) - f x) / ‖v k‖ < -c := by
    simpa only [Function.comp_apply, rightLineSlope, smul_inv_smul₀ hkz.ne',
      smul_eq_mul, ← div_eq_inv_mul] using hkl
  refine ⟨x + v k, hkS, ?_, ?_⟩
  · intro he
    exact (norm_pos_iff.mp hkz) (by simpa using he)
  · have h := (div_lt_iff₀ hkz).mp hkl'
    rw [norm_sub_rev, add_sub_cancel_left]
    linarith only [h]
