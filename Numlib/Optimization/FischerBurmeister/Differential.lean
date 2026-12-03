/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Norm
import Numlib.Optimization.FischerBurmeister.Estimates

/-!
# The Fischer–Burmeister derivative and scalar merit
-/

open Filter Set Topology
open scoped NNReal

namespace Numlib.Optimization

/-- The linear functional with the two specified coefficients. -/
noncomputable def fischerBurmeisterLinear (c : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  c.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + c.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp]
theorem fischerBurmeisterLinear_apply (c d : ℝ × ℝ) :
    fischerBurmeisterLinear c d = c.1 * d.1 + c.2 * d.2 := rfl

/-- Away from zero the scalar residual has its ordinary normalized derivative. -/
theorem hasFDerivAt_fischerBurmeister {p : ℝ × ℝ} (hp : p ≠ 0) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ fischerBurmeister q.1 q.2)
      (fischerBurmeisterLinear (fischerBurmeisterWeights p)) p := by
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hr := (fischerBurmeisterRadius_pos hp).ne'
  have hsq : p.1 ^ 2 + p.2 ^ 2 ≠ 0 :=
    fischerBurmeisterRadius_sq p ▸ pow_ne_zero 2 hr
  have hs := ((h₁.pow 2).add (h₂.pow 2)).sqrt hsq
  have hd := (hs.sub h₁).sub h₂
  convert hd using 1
  · funext q
    rfl
  · apply ContinuousLinearMap.ext
    intro d
    simp only [fischerBurmeisterLinear_apply, fischerBurmeisterWeights,
      fischerBurmeisterRadius, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Pi.add_apply, smul_eq_mul, Nat.reduceSub, pow_one]
    field_simp
    ring

/-- Any admissible coefficients give the same derivative after multiplication
by the Fischer–Burmeister residual. -/
theorem IsFischerBurmeisterWeights.hasFDerivAt_halfSq {p c : ℝ × ℝ}
    (h : IsFischerBurmeisterWeights p c) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ fischerBurmeister q.1 q.2 ^ 2 / 2)
      (fischerBurmeister p.1 p.2 • fischerBurmeisterLinear c) p := by
  by_cases hp : p = 0
  · subst p
    let g (q : ℝ × ℝ) := fischerBurmeister q.1 q.2 ^ 2 / 2
    have hg : DifferentiableAt ℝ g (0 : ℝ × ℝ) :=
      ((contDiff_fischerBurmeister_sq.contDiffAt).div_const 2).differentiableAt one_ne_zero
    have hmin : IsLocalMin g (0 : ℝ × ℝ) := by
      refine Filter.Eventually.of_forall fun q ↦ ?_
      have hq : 0 ≤ g q := by dsimp [g]; positivity
      simpa [g, fischerBurmeister] using hq
    have hd := hg.hasFDerivAt
    rw [hmin.fderiv_eq_zero] at hd
    simpa [g, fischerBurmeister] using hd
  · rw [h.2 hp]
    have hd := ((hasFDerivAt_fischerBurmeister hp).pow 2).const_mul (1 / 2 : ℝ)
    convert hd using 1
    · funext q
      ring
    · apply ContinuousLinearMap.ext
      intro d
      simp [smul_eq_mul]
      ring

private theorem fischerBurmeister_eq_zero_of_weight_fst_eq_zero {p c : ℝ × ℝ}
    (h : IsFischerBurmeisterWeights p c) (hc : c.1 = 0) :
    fischerBurmeister p.1 p.2 = 0 := by
  have hd := h.1
  rw [hc, zero_add, one_pow] at hd
  have hcz : c.2 + 1 = 0 := by nlinarith
  have he₁ := congrArg Prod.fst h.radius_smul
  have he₂ := congrArg Prod.snd h.radius_smul
  change fischerBurmeisterRadius p * (c.1 + 1) = p.1 at he₁
  change fischerBurmeisterRadius p * (c.2 + 1) = p.2 at he₂
  rw [hc, zero_add, mul_one] at he₁
  rw [hcz, mul_zero] at he₂
  exact fischerBurmeister_eq_zero_iff.mpr
    ⟨he₁ ▸ fischerBurmeisterRadius_nonneg _, he₂ ▸ le_rfl, by rw [← he₂, mul_zero]⟩

private theorem fischerBurmeister_eq_zero_of_weight_snd_eq_zero {p c : ℝ × ℝ}
    (h : IsFischerBurmeisterWeights p c) (hc : c.2 = 0) :
    fischerBurmeister p.1 p.2 = 0 := by
  have hd := h.1
  rw [hc, zero_add, one_pow] at hd
  have hcz : c.1 + 1 = 0 := by nlinarith
  have he₁ := congrArg Prod.fst h.radius_smul
  have he₂ := congrArg Prod.snd h.radius_smul
  change fischerBurmeisterRadius p * (c.1 + 1) = p.1 at he₁
  change fischerBurmeisterRadius p * (c.2 + 1) = p.2 at he₂
  rw [hcz, mul_zero] at he₁
  rw [hc, zero_add, mul_one] at he₂
  exact fischerBurmeister_eq_zero_iff.mpr
    ⟨he₁ ▸ le_rfl, he₂ ▸ fischerBurmeisterRadius_nonneg _, by rw [← he₁, zero_mul]⟩

private theorem weight_sign {b s : ℝ} (hb : b ≤ 0) (hz : b = 0 → s = 0) :
    (0 < b * s ↔ s < 0) ∧ (b * s = 0 ↔ s = 0) ∧ (b * s < 0 ↔ 0 < s) := by
  obtain rfl | hs := eq_or_ne s 0
  · simp
  have hb' : b < 0 := lt_of_le_of_ne hb (hs ∘ hz)
  rw [mul_pos_iff, mul_neg_iff, mul_eq_zero]
  exact ⟨⟨fun h ↦ h.elim (fun h ↦ (hb.not_gt h.1).elim) And.right,
    fun h ↦ Or.inr ⟨hb', h⟩⟩, ⟨fun h ↦ h.elim hz id, Or.inr⟩,
    ⟨fun h ↦ h.elim (fun h ↦ (hb.not_gt h.1).elim) And.right,
      fun h ↦ Or.inr ⟨hb', h⟩⟩⟩

/-- Both weighted coefficients have the sign opposite to the nonzero residual
and vanish exactly when the residual vanishes. -/
theorem IsFischerBurmeisterWeights.weighted_sign {p c : ℝ × ℝ}
    (h : IsFischerBurmeisterWeights p c) {w : ℝ}
    (hw : w = c.1 ∨ w = c.2) :
    let v := fischerBurmeister p.1 p.2
    (0 < w * v ↔ v < 0) ∧ (w * v = 0 ↔ v = 0) ∧ (w * v < 0 ↔ 0 < v) := by
  rcases hw with rfl | rfl
  · exact weight_sign h.bounds.1 (fischerBurmeister_eq_zero_of_weight_fst_eq_zero h)
  · exact weight_sign h.bounds.2.1 (fischerBurmeister_eq_zero_of_weight_snd_eq_zero h)

theorem fischerBurmeister_posHomogeneous (t : ℝ) (ht : 0 ≤ t) (p : ℝ × ℝ) :
    fischerBurmeister (t • p).1 (t • p).2 = t • fischerBurmeister p.1 p.2 := by
  have he : (t * p.1) ^ 2 + (t * p.2) ^ 2 = t ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by ring
  simp only [fischerBurmeister, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, he,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  ring

/-- The scalar Fischer–Burmeister residual is strongly semismooth on the plane. -/
theorem isStronglySemismoothAt_fischerBurmeister (p : ℝ × ℝ) :
    IsStronglySemismoothAt (fun q : ℝ × ℝ ↦ fischerBurmeister q.1 q.2) p := by
  by_cases hp : p = 0
  · subst p
    obtain ⟨K, hK⟩ := exists_lipschitzWith_fischerBurmeister
    refine hK.isStronglySemismoothAt_zero_of_posHomogeneous fischerBurmeister_posHomogeneous
      (Eventually.of_forall fun q ↦ ?_)
    by_cases hq : q = 0
    · subst q
      exact ⟨_, hK.hasBouligandDerivativeAt_zero_of_posHomogeneous fischerBurmeister_posHomogeneous⟩
    · exact (contDiffAt_fischerBurmeister (n := 1) hq).bouligandDifferentiableAt one_ne_zero
  · have h₁ := contDiffAt_fischerBurmeister (n := 1) hp
    have h₂ := contDiffAt_fischerBurmeister (n := 2) hp
    have hd : ContDiffAt ℝ 1 (fderiv ℝ (fun q : ℝ × ℝ ↦ fischerBurmeister q.1 q.2)) p :=
      h₂.fderiv_right (by norm_num)
    obtain ⟨K, U, hU, hK⟩ := hd.exists_lipschitzOnWith
    exact h₁.isStronglySemismoothAt_of_lipschitzOnWith_fderiv hU hK

end Numlib.Optimization
