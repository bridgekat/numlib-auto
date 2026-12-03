/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Shifted linear systems for computing descent directions
-/

open Bornology Filter InnerProductSpace Metric Set
open scoped Topology

namespace Optimization.LineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For operators in a bounded set, a sufficiently large identity shift gives directions
uniformly close to the negative gradient. Both squared descent bounds follow. -/
theorem eventually_exists_shiftedLinearDirection {T : Set (E →L[ℝ] E)} (hT : IsBounded T)
    {g r : E} (hg : g ≠ 0) {c₁ c₂ lam : ℝ} (hlam : 0 < lam)
    (hc₁ : c₁ < 1) (hc₂ : c₂ < 1) :
    ∃ M : ℕ, 0 < M ∧ ∀ m ≥ M, ∀ H ∈ T, ∃ d : E,
      ((m : ℝ) * lam) • g + r + (((m : ℝ) * lam) • d + H d) = 0 ∧
      inner ℝ g d ≤ -c₁ * ‖g‖ ^ 2 ∧ inner ℝ g d ≤ -c₂ * ‖d‖ ^ 2 := by
  let V := E →L[ℝ] E
  let D (p : V × ℝ) := Ring.inverse (1 + p.1) (-g - p.2 • r)
  have hD0 : D (0, 0) = -g := by
    simp [D, Ring.inverse_one]
  have hD : ContinuousAt D (0, 0) := by
    have hinv : ContinuousAt (Ring.inverse : V → V) 1 := by
      simpa using NormedRing.inverse_continuousAt (1 : Vˣ)
    have hop : ContinuousAt (fun p : V × ℝ ↦ Ring.inverse (1 + p.1)) (0, 0) := by
      refine hinv.comp_of_eq (continuousAt_const.add continuousAt_fst) ?_
      simp
    exact hop.clm_apply (continuousAt_const.sub (continuousAt_snd.smul continuousAt_const))
  have hinner : ContinuousAt (fun p ↦ inner ℝ g (D p)) (0, 0) :=
    ContinuousAt.inner continuousAt_const hD
  have h₁ : ∀ᶠ p : V × ℝ in 𝓝 (0, 0), inner ℝ g (D p) < -c₁ * ‖g‖ ^ 2 := by
    apply hinner.eventually_lt continuousAt_const
    rw [hD0, inner_neg_right, real_inner_self_eq_norm_sq]
    nlinarith [mul_pos (sub_pos.mpr hc₁) (sq_pos_of_pos (norm_pos_iff.mpr hg))]
  have h₂ : ∀ᶠ p : V × ℝ in 𝓝 (0, 0), inner ℝ g (D p) < -c₂ * ‖D p‖ ^ 2 := by
    apply hinner.eventually_lt ((hD.norm.pow 2).const_mul _)
    change inner ℝ g (D (0, 0)) < -c₂ * ‖D (0, 0)‖ ^ 2
    rw [hD0, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]
    nlinarith [mul_pos (sub_pos.mpr hc₂) (sq_pos_of_pos (norm_pos_iff.mpr hg))]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h₁.and h₂)
  obtain ⟨C, hC, hbound⟩ := hT.exists_pos_norm_le
  let s (m : ℕ) := (((m : ℝ) * lam))⁻¹
  have hs : Tendsto s atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_mul_const_atTop_of_pos hlam).mpr tendsto_natCast_atTop_atTop)
  have hsm : ∀ᶠ m in atTop, s m < min δ (min δ 1 / C) :=
    hs.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsm
  refine ⟨max 1 N, by omega, ?_⟩
  intro m hm H hH
  have hm₀ : 0 < m := by omega
  let a := (m : ℝ) * lam
  have ha : 0 < a := mul_pos (Nat.cast_pos.mpr hm₀) hlam
  have hspos : 0 < s m := inv_pos.mpr ha
  let A : V := s m • H
  have hsc := hN m ((le_max_right 1 N).trans hm)
  have hnormA : ‖A‖ ≤ s m * C := by
    simpa only [A, norm_smul, Real.norm_eq_abs, abs_of_pos hspos] using
      mul_le_mul_of_nonneg_left (hbound H hH) hspos.le
  have haδ : ‖A‖ < δ := hnormA.trans_lt
    (((lt_div_iff₀ hC).mp (lt_of_lt_of_le hsc (min_le_right _ _))).trans_le (min_le_left _ _))
  have hA1 : ‖A‖ < 1 := hnormA.trans_lt
    (((lt_div_iff₀ hC).mp (lt_of_lt_of_le hsc (min_le_right _ _))).trans_le (min_le_right _ _))
  have hsδ : ‖s m‖ < δ := by
    rw [Real.norm_eq_abs, abs_of_pos hspos]
    exact lt_of_lt_of_le hsc (min_le_left _ _)
  have hp : dist (A, s m) (0, 0) < δ := by
    simpa only [Prod.dist_eq, dist_zero_right, sup_lt_iff] using And.intro haδ hsδ
  obtain ⟨hd₁, hd₂⟩ := hball hp
  let d := D (A, s m)
  have hu : IsUnit (1 + A) := by
    simpa only [sub_neg_eq_add, norm_neg] using
      (isUnit_one_sub_of_norm_lt_one (x := -A) (by rwa [norm_neg]))
  have hd : (1 + A) d = -g - s m • r := by
    change (1 + A) (Ring.inverse (1 + A) (-g - s m • r)) = _
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu,
      one_apply_eq_self]
  have heq := congrArg (fun v : E ↦ a • v) hd
  have has : a * s m = 1 := mul_inv_cancel₀ ha.ne'
  simp only [add_apply, one_apply_eq_self, A,
    smul_apply, smul_add, smul_sub, smul_neg, smul_smul, has, one_smul] at heq
  refine ⟨d, ?_, hd₁.le, hd₂.le⟩
  change a • g + r + (a • d + H d) = 0
  rw [heq]
  abel

end Optimization.LineSearch
