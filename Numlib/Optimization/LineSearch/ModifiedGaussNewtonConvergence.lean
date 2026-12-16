/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Ring.Units
import Numlib.Optimization.LineSearch.ModifiedGaussNewton
import Numlib.Topology.MetricSpace.SequenceCluster

/-!
# Convergence of the modified Gauss–Newton line search
-/

open Filter Metric Set Topology Constrained
open scoped InnerProductSpace

namespace LineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G : E → E} {a : E}

omit [CompleteSpace E] in
/-- A stationary least-squares point with an invertible field Jacobian
is a zero of the field. -/
theorem eq_zero_of_fderiv_halfSqNorm_eq_zero (hG : DifferentiableAt ℝ G a)
    (hJ : IsUnit (fderiv ℝ G a)) (hd : fderiv ℝ (halfSqNorm G) a = 0) : G a = 0 := by
  obtain ⟨J, hJ⟩ := hJ
  let A := ContinuousLinearEquiv.ofUnit J
  have hA : (A : E →L[ℝ] E) = fderiv ℝ G a := hJ
  have hh := fderiv_halfSqNorm_apply hG (A.symm (G a))
  rw [hd, zero_apply, ← hA, ContinuousLinearEquiv.coe_coe, A.apply_symm_apply] at hh
  exact inner_self_eq_zero.mp hh.symm

omit [CompleteSpace E] in
private theorem eventually_norm_le_fderiv_apply (hG : ContDiff ℝ 1 G)
    (hJ : IsUnit (fderiv ℝ G a)) :
    ∃ C > (0 : ℝ), ∀ᶠ z in 𝓝 a, ∀ w : E, ‖w‖ ≤ C * ‖fderiv ℝ G z w‖ := by
  obtain ⟨J, hJ⟩ := hJ
  let A := ContinuousLinearEquiv.ofUnit J
  have hA : (A : E →L[ℝ] E) = fderiv ℝ G a := hJ
  let B := max 1 ‖(A.symm : E →L[ℝ] E)‖
  have hB : 0 < B := one_pos.trans_le (le_max_left _ _)
  have hδ : 0 < (2 * B)⁻¹ := inv_pos.mpr (mul_pos two_pos hB)
  have hc := (hG.continuous_fderiv one_ne_zero).continuousAt (x := a)
  refine ⟨2 * B, mul_pos two_pos hB, ?_⟩
  filter_upwards [hc.tendsto (ball_mem_nhds _ hδ)] with z hz w
  have hza : ‖fderiv ℝ G z - fderiv ℝ G a‖ < (2 * B)⁻¹ := by
    have hz' : fderiv ℝ G z ∈ ball (fderiv ℝ G a) (2 * B)⁻¹ := hz
    simpa only [mem_ball, dist_eq_norm] using hz'
  have hBw : ‖w‖ ≤ B * ‖A w‖ := by
    have hh := (A.symm : E →L[ℝ] E).le_opNorm (A w)
    rw [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have herror : ‖(fderiv ℝ G z - fderiv ℝ G a) w‖ ≤ (2 * B)⁻¹ * ‖w‖ :=
    ((fderiv ℝ G z - fderiv ℝ G a).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hza.le (norm_nonneg _))
  have htri : ‖A w‖ ≤ ‖fderiv ℝ G z w‖ + ‖(fderiv ℝ G z - fderiv ℝ G a) w‖ := by
    have he : A w = fderiv ℝ G z w - (fderiv ℝ G z - fderiv ℝ G a) w := by
      rw [sub_apply, sub_sub_cancel, ← hA]
      rfl
    rw [he]
    exact norm_sub_le _ _
  have he := hBw.trans (mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl herror)) hB.le)
  have hscale : B * (2 * B)⁻¹ = 1 / 2 := by field_simp
  rw [mul_add, ← mul_assoc, hscale] at he
  linarith only [he]

variable [FiniteDimensional ℝ E]
variable {u v : ℕ → E} {i κ : ℕ → ℕ} {γ : ℝ}

/-- Directions vanish along subsequences whose limit has invertible field
Jacobian. -/
theorem ModifiedGaussNewtonRun.tendsto_direction_of_invertible_limit
    (h : ModifiedGaussNewtonRun G γ u v i) (hG : ContDiff ℝ 1 G)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hκ : StrictMono κ) (hu : Tendsto (u ∘ κ) atTop (𝓝 a))
    (hJ : IsUnit (fderiv ℝ G a)) : Tendsto (v ∘ κ) atTop (𝓝 0) := by
  have hσ := h.tendsto_forcing_of_tendsto_subseq hG hγ hκ hu
  have hsq : Tendsto (fun k ↦ ‖fderiv ℝ G (u (κ k)) (v (κ k))‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hσ
    rw [(h.direction (κ k)).forcing_eq (hG.differentiable one_ne_zero _)]
    exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (sq_nonneg _))
  have hJn : Tendsto (fun k ↦ ‖fderiv ℝ G (u (κ k)) (v (κ k))‖) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    change Tendsto (fun k ↦ √(‖fderiv ℝ G (u (κ k)) (v (κ k))‖ ^ 2))
      atTop (𝓝 (√(0 : ℝ))) at hh
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hh
  obtain ⟨C, _, hC⟩ := eventually_norm_le_fderiv_apply hG hJ
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using hJn.const_mul C)
  filter_upwards [hu.eventually hC] with k hk
  exact hk (v (κ k))

/-- A subsequential limit of the modified Gauss–Newton iteration with
invertible field Jacobian is a root and attracts the full iteration. -/
theorem ModifiedGaussNewtonRun.tendsto_of_invertible_limit
    (h : ModifiedGaussNewtonRun G γ u v i) (hG : ContDiff ℝ 1 G)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hκ : StrictMono κ) (hu : Tendsto (u ∘ κ) atTop (𝓝 a))
    (hJ : IsUnit (fderiv ℝ G a)) : G a = 0 ∧ Tendsto u atTop (𝓝 a) := by
  have hdiff := hG.differentiable one_ne_zero
  have hzero := eq_zero_of_fderiv_halfSqNorm_eq_zero (hdiff a) hJ
    (h.fderiv_eq_zero_of_tendsto_subseq hG hγ hκ hu)
  refine ⟨hzero, tendsto_of_isolated_mapClusterPt_of_subseq_steps
    (MapClusterPt.of_comp hκ.tendsto_atTop hu.mapClusterPt) ?_ ?_⟩
  · obtain ⟨J, hJ'⟩ := hJ
    let A := ContinuousLinearEquiv.ofUnit J
    have hA : (A : E →L[ℝ] E) = fderiv ℝ G a := hJ'
    have hstrict : HasStrictFDerivAt G (A : E →L[ℝ] E) a :=
      hA.symm ▸ hG.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
    let e := hstrict.toOpenPartialHomeomorph G
    have hae : a ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
    have he : (e : E → E) = G := hstrict.toOpenPartialHomeomorph_coe
    have hcontinuity := (hG.continuous_fderiv one_ne_zero).continuousAt (x := a)
    have hinv : ∀ᶠ x in 𝓝 a, IsUnit (fderiv ℝ G x) :=
      hcontinuity (Units.isOpen.mem_nhds (show IsUnit (fderiv ℝ G a) from ⟨J, hJ'⟩))
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds hae) hinv)
    refine ⟨r, hr, fun z hz hzcl ↦ ?_⟩
    obtain ⟨φ, hφ, hlim⟩ := hzcl.tendsto_subseq
    have hz' := hsub (mem_ball.mpr hz)
    have hGz := eq_zero_of_fderiv_halfSqNorm_eq_zero (hdiff z) hz'.2
      (h.fderiv_eq_zero_of_tendsto_subseq hG hγ hφ hlim)
    exact e.injOn hz'.1 hae (by rw [he, hGz, hzero])
  · intro φ hφ hlim
    have hd := h.tendsto_direction_of_invertible_limit hG hγ hφ hlim hJ
    refine squeeze_zero (g := fun k ↦ ‖v (φ k)‖) (fun _ ↦ dist_nonneg) (fun k ↦ ?_) ?_
    · rw [dist_eq_norm, h.next, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (dyadicStep_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (dyadicStep_le_one _)
    · simpa only [Function.comp_apply, norm_zero] using hd.norm

end LineSearch
