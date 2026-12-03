/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Numlib.Analysis.Calculus.FDeriv.Smoothing.Basic

/-!
# Uniform bounds for regular smoothing Jacobians
-/

open Filter Metric Set
open scoped Topology

variable {P E : Type*} [NormedAddCommGroup P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 950000 in
-- Any alleged violations accumulate at an invertible limiting operator.
/-- If all limiting smoothing Jacobians are invertible, the nearby
nonzero-parameter derivatives have common upper and strictly positive
lower operator norm bounds. -/
theorem HasSmoothingJacobianLimitsIn.exists_uniform_bounds
    {S : P → E → E} {P₀ : Set P} {D : Set E} {a : E} {J : Set (E →L[ℝ] E)}
    (h : HasSmoothingJacobianLimitsIn S P₀ D a J)
    (hreg : ∀ A ∈ J, Function.Bijective A) :
    ∃ c > 0, ∃ r > 0, ∀ x ∈ D, ‖x - a‖ < r → ∀ p ∈ P₀, p ≠ 0 → ‖p‖ < r →
      ‖fderiv ℝ (S p) x‖ ≤ 1 / c ∧ ∀ d, c * ‖d‖ ≤ ‖fderiv ℝ (S p) x d‖ := by
  classical
  by_contra! hn
  let b (k : ℕ) := (1 / 2 : ℝ) ^ k
  have hb (k : ℕ) : 0 < b k := pow_pos (by norm_num) _
  have hbt : Tendsto b atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose x hx hxnear p hp hp₀ hpnear hbad using fun k => hn (b k) (hb k) (b k) (hb k)
  have hxlim : Tendsto x atTop (𝓝 a) := by
    have he : Tendsto (fun k => dist (x k) a) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun k => by rw [dist_eq_norm]; exact (hxnear k).le) hbt
    exact tendsto_iff_dist_tendsto_zero.mpr he
  have hplim : Tendsto p atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => (hpnear k).le) hbt)
  obtain ⟨⟨A, φ, hφ, hA⟩, hall⟩ :=
    h p x (fun k => ⟨hp k, hp₀ k, hx k⟩) hplim hxlim
  let B := (LinearEquiv.ofBijective A.toLinearMap (hreg A (hall A φ hφ hA))).toContinuousLinearEquiv
  have hBA : B.toContinuousLinearMap = A := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  let R := ‖B.symm.toContinuousLinearMap‖ + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hAinv (d : E) : ‖d‖ ≤ R * ‖A d‖ := by
    have hu := B.symm.toContinuousLinearMap.le_opNorm (B d)
    change ‖B.symm (B d)‖ ≤ _ at hu
    rw [B.symm_apply_apply] at hu
    rw [← hBA, ContinuousLinearEquiv.coe_coe]
    exact hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  let c := min (1 / (2 * R)) 1
  have hc : 0 < c := lt_min (div_pos one_pos (mul_pos two_pos hR)) zero_lt_one
  let L (k : ℕ) := fderiv ℝ (S (p (φ k))) (x (φ k))
  have hDiff : Tendsto (fun k => ‖L k - A‖) atTop (𝓝 0) := by
    have hcon : Continuous (fun A : E →L[ℝ] E => ‖A‖) := @continuous_norm (E →L[ℝ] E) _
    have ht := (hcon.tendsto (A - A)).comp (hA.sub (tendsto_const_nhds (x := A)))
    simpa only [Function.comp_def, sub_self, ContinuousLinearMap.opNorm_zero] using ht
  let U := ‖A‖ + 1
  have hU : 0 < U := by dsimp only [U]; positivity
  have hbsmall := (hbt.comp hφ.tendsto_atTop).eventually
    (ge_mem_nhds (lt_min hc (div_pos one_pos hU)))
  obtain ⟨k, hk, hk'⟩ := ((hDiff.eventually (ge_mem_nhds hc)).and hbsmall).exists
  have hk₀ : ‖L k - A‖ ≤ c := hk
  have hk₁ : b (φ k) ≤ c := hk'.trans (min_le_left _ _)
  have hk₂ : b (φ k) ≤ 1 / U := hk'.trans (min_le_right _ _)
  have hupper : ‖L k‖ ≤ 1 / b (φ k) := by
    have hu : ‖L k‖ ≤ U := by
      rw [show L k = (L k - A) + A from (sub_add_cancel (L k) A).symm]
      have hc' : c ≤ 1 := min_le_right _ _
      have ha := norm_add_le (L k - A) A
      linarith only [ha, hk₀, hc', show U = ‖A‖ + 1 by rfl]
    exact hu.trans ((le_div_iff₀ (hb _)).mpr (by
      have haux := (le_div_iff₀ hU).mp hk₂
      linarith only [haux]))
  have hlower (d : E) : b (φ k) * ‖d‖ ≤ ‖L k d‖ := by
    have hOp := ((L k - A).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right (hk₀.trans (min_le_left _ _)) (norm_nonneg _))
    have htri : ‖A d‖ ≤ ‖L k d‖ + ‖(L k - A) d‖ := by
      simpa only [sub_apply, sub_sub_cancel] using
        norm_sub_le (L k d) ((L k - A) d)
    have hA' := (hAinv d).trans (mul_le_mul_of_nonneg_left
      (htri.trans (add_le_add_right hOp _)) hR.le)
    have he : R * (‖L k d‖ + (1 / (2 * R)) * ‖d‖) = R * ‖L k d‖ + ‖d‖ / 2 := by
      field_simp [hR.ne']
    rw [he] at hA'
    have hc'' : c * ‖d‖ ≤ (1 / (2 * R)) * ‖d‖ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right hk₁ (norm_nonneg _)).trans (hc''.trans ?_)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (mul_pos two_pos hR)]
    linarith only [hA']
  obtain ⟨d, hd⟩ := hbad (φ k) hupper
  exact (not_lt_of_ge (hlower d)) hd
