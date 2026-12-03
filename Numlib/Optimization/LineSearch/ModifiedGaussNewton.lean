/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Numlib.Optimization.Constrained.TargetMeritTaylor
import Numlib.Optimization.LineSearch.SmoothArmijo

/-!
# The regularized Gauss–Newton line search
-/

open Bornology Filter Metric Set Topology
open scoped InnerProductSpace

namespace LineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G : E → E} {x d : E}

open Constrained

omit [CompleteSpace E] in
/-- The derivative of the least-squares objective is the residual paired
with the image of the direction under the field Jacobian. -/
theorem fderiv_halfSqNorm_apply (hG : DifferentiableAt ℝ G x) (d : E) :
    fderiv ℝ (halfSqNorm G) x d = ⟪G x, fderiv ℝ G x d⟫_ℝ := by
  have hd := (hG.hasFDerivAt.norm_sq.const_smul (2 : ℝ)⁻¹).fderiv
  have hfun : halfSqNorm G = (2 : ℝ)⁻¹ • (fun y : E ↦ ‖G y‖ ^ 2) := by
    funext y
    simp only [halfSqNorm_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hfun, hd]
  simp [smul_eq_mul]

/-- The regularized normal-equation operator uses the norm of the residual
as the coefficient of the identity. -/
noncomputable def modifiedGaussNewtonOperator (G : E → E) (x : E) : E →L[ℝ] E :=
  (fderiv ℝ G x).adjoint ∘L fderiv ℝ G x + ‖G x‖ • ContinuousLinearMap.id ℝ E

/-- The regularized normal equation defining a modified Gauss–Newton direction. -/
def IsModifiedGaussNewtonDirection (G : E → E) (x d : E) : Prop :=
  modifiedGaussNewtonOperator G x d = -(fderiv ℝ G x).adjoint (G x)

/-- The squared Jacobian response and the regularizer account for the
negative directional derivative of the least-squares objective. -/
theorem IsModifiedGaussNewtonDirection.forcing_eq
    (h : IsModifiedGaussNewtonDirection G x d) (hG : DifferentiableAt ℝ G x) :
    -fderiv ℝ (halfSqNorm G) x d = ‖fderiv ℝ G x d‖ ^ 2 + ‖G x‖ * ‖d‖ ^ 2 := by
  have he := congrArg (fun v : E ↦ ⟪v, d⟫_ℝ) (show _ = _ from h)
  simp only [modifiedGaussNewtonOperator, add_apply,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_left, ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, inner_neg_left] at he
  rw [fderiv_halfSqNorm_apply hG]
  exact he.symm

/-- At a nonzero residual, the regularized normal equation bounds the
direction norm by the operator norm of the field Jacobian. -/
theorem IsModifiedGaussNewtonDirection.norm_le (h : IsModifiedGaussNewtonDirection G x d)
    (hG : DifferentiableAt ℝ G x) (hn : G x ≠ 0) :
    ‖d‖ ≤ ‖fderiv ℝ G x‖ := by
  by_cases hd : d = 0
  · simp [hd]
  have hρ := norm_pos_iff.mpr hn
  have hdn := norm_pos_iff.mpr hd
  have hupper : -fderiv ℝ (halfSqNorm G) x d ≤ ‖G x‖ * (‖fderiv ℝ G x‖ * ‖d‖) := by
    rw [fderiv_halfSqNorm_apply hG, ← inner_neg_left]
    exact (real_inner_le_norm _ _).trans (by
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_left ((fderiv ℝ G x).le_opNorm d) hρ.le)
  have hh : ‖G x‖ * ‖d‖ ^ 2 ≤ -fderiv ℝ (halfSqNorm G) x d := by
    rw [h.forcing_eq hG]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hp : (‖G x‖ * ‖d‖) * ‖d‖ ≤ (‖G x‖ * ‖d‖) * ‖fderiv ℝ G x‖ := by
    nlinarith only [hh.trans hupper]
  exact le_of_mul_le_mul_left hp (mul_pos hρ hdn)

/-- An infinite modified Gauss–Newton run uses the regularized normal
equation and the first dyadic step satisfying Armijo. -/
structure ModifiedGaussNewtonRun (G : E → E) (γ : ℝ) (x d : ℕ → E) (i : ℕ → ℕ) : Prop where
  nonstationary : ∀ k, fderiv ℝ (halfSqNorm G) (x k) ≠ 0
  direction : ∀ k, IsModifiedGaussNewtonDirection G (x k) (d k)
  leastIndex : ∀ k, IsDiniArmijoIndex (halfSqNorm G) γ
    (-fderiv ℝ (halfSqNorm G) (x k) (d k)) (x k) (d k) (i k)
  next : ∀ k, x (k + 1) = x k + dyadicStep (i k) • d k

variable [FiniteDimensional ℝ E]
variable {u v : ℕ → E} {i κ : ℕ → ℕ} {γ : ℝ} {a : E}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem tendsto_apply {A : ℕ → E →L[ℝ] E} {w : ℕ → E} {A₀ : E →L[ℝ] E} {w₀ : E}
    (hA : Tendsto A atTop (𝓝 A₀)) (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun k ↦ A k (w k)) atTop (𝓝 (A₀ w₀)) := by
  have hc : Continuous (fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.continuousAt.tendsto.comp (hA.prodMk_nhds hw)

/-- The Armijo forcing values vanish along every convergent subsequence of
a continuously differentiable modified Gauss–Newton run. -/
theorem ModifiedGaussNewtonRun.tendsto_forcing_of_tendsto_subseq
    (h : ModifiedGaussNewtonRun G γ u v i) (hG : ContDiff ℝ 1 G)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hκ : StrictMono κ) (hu : Tendsto (u ∘ κ) atTop (𝓝 a)) :
    Tendsto (fun k ↦ -fderiv ℝ (halfSqNorm G) (u (κ k)) (v (κ k))) atTop (𝓝 0) := by
  have hf : ContDiff ℝ 1 (halfSqNorm G) := ((contDiff_norm_sq ℝ).comp hG).div_const 2
  have hD (k : ℕ) := hG.differentiable one_ne_zero (u k)
  have hGne (k : ℕ) : G (u k) ≠ 0 := by
    intro hk
    apply h.nonstationary k
    ext w
    rw [fderiv_halfSqNorm_apply (hD k), hk, inner_zero_left, zero_apply]
  have hstep (k : ℕ) : v k ≠ 0 := by
    intro hk
    have he : modifiedGaussNewtonOperator G (u k) (v k) =
        -(fderiv ℝ G (u k)).adjoint (G (u k)) := h.direction k
    rw [hk, map_zero, eq_neg_iff_add_eq_zero, zero_add] at he
    apply h.nonstationary k
    ext w
    rw [fderiv_halfSqNorm_apply (hD k), ← ContinuousLinearMap.adjoint_inner_left, he,
      inner_zero_left, zero_apply]
  have hs (k : ℕ) : fderiv ℝ (halfSqNorm G) (u k) (v k) < 0 := by
    apply neg_pos.mp
    rw [(h.direction k).forcing_eq (hD k)]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (norm_pos_iff.mpr (hGne k))
      (sq_pos_of_pos (norm_pos_iff.mpr (hstep k))))
  have hJ := hG.continuous_fderiv one_ne_zero
  obtain ⟨B, hB⟩ :=
    (isBounded_range_of_tendsto _ (hJ.continuousAt.tendsto.comp hu)).exists_norm_le
  have hv : IsBounded (range (v ∘ κ)) :=
    isBounded_iff_forall_norm_le.mpr ⟨B, by
      rintro _ ⟨k, rfl⟩
      exact ((h.direction (κ k)).norm_le (hD _) (hGne _)).trans (hB _ (mem_range_self k))⟩
  have hb : BddBelow (range (halfSqNorm G ∘ (u ∘ κ))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact halfSqNorm_nonneg _ _⟩
  have hU := (hf.continuous_fderiv one_ne_zero).uniformlyContinuousNearSet_of_isBounded
    (isBounded_range_of_tendsto _ hu)
  exact tendsto_forcing_of_smoothArmijo (hf.differentiable one_ne_zero) hγ hκ hs
    h.leastIndex h.next hb hU hv

/-- Every subsequential limit of the modified Gauss–Newton line search
is stationary for the least-squares objective. -/
theorem ModifiedGaussNewtonRun.fderiv_eq_zero_of_tendsto_subseq
    (h : ModifiedGaussNewtonRun G γ u v i) (hG : ContDiff ℝ 1 G)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hκ : StrictMono κ) (hu : Tendsto (u ∘ κ) atTop (𝓝 a)) :
    fderiv ℝ (halfSqNorm G) a = 0 := by
  have hdiff := hG.differentiable one_ne_zero
  by_cases hGa : G a = 0
  · ext w
    rw [fderiv_halfSqNorm_apply (hdiff a), hGa, inner_zero_left, zero_apply]
  have hf : ContDiff ℝ 1 (halfSqNorm G) := ((contDiff_norm_sq ℝ).comp hG).div_const 2
  have hσ := h.tendsto_forcing_of_tendsto_subseq hG hγ hκ hu
  have hGlim : Tendsto (G ∘ (u ∘ κ)) atTop (𝓝 (G a)) := hG.continuous.continuousAt.tendsto.comp hu
  let c := ‖G a‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr hGa)
  have hcl : c < ‖G a‖ := half_lt_self (norm_pos_iff.mpr hGa)
  have hsq : Tendsto (fun k ↦ ‖v (κ k)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦ sq_nonneg _) ?_
      (by simpa only [zero_div] using hσ.div_const c)
    filter_upwards [hGlim.norm.eventually (lt_mem_nhds hcl)] with k hk
    apply (le_div_iff₀ hc).mpr
    rw [(h.direction (κ k)).forcing_eq (hdiff _)]
    have hk' : c ≤ ‖G (u (κ k))‖ := hk.le
    have hle := mul_le_mul_of_nonneg_right hk' (sq_nonneg ‖v (κ k)‖)
    nlinarith only [hle, sq_nonneg ‖fderiv ℝ G (u (κ k)) (v (κ k))‖]
  have hv : Tendsto (v ∘ κ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hsm := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    change Tendsto (fun k ↦ √(‖v (κ k)‖ ^ 2)) atTop (𝓝 (√(0 : ℝ))) at hsm
    simpa only [Function.comp_apply, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsm
  let J := fderiv ℝ G
  have hJ : Continuous J := hG.continuous_fderiv one_ne_zero
  have hA : Continuous (fun y ↦ (J y).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp hJ
  have hg : Tendsto (fun k ↦ (J (u (κ k))).adjoint (G (u (κ k)))) atTop
      (𝓝 ((J a).adjoint (G a))) :=
    tendsto_apply (hA.continuousAt.tendsto.comp hu) hGlim
  have hJy : Tendsto (fun k ↦ J (u (κ k)) (v (κ k))) atTop (𝓝 ((J a) 0)) :=
    tendsto_apply (hJ.continuousAt.tendsto.comp hu) hv
  have hHy := tendsto_apply (hA.continuousAt.tendsto.comp hu) hJy
  have hreg := hGlim.norm.smul hv
  have hsum := hHy.add hreg
  have hh : Tendsto (fun k ↦ modifiedGaussNewtonOperator G (u (κ k)) (v (κ k))) atTop (𝓝 0) := by
    simpa only [modifiedGaussNewtonOperator, add_apply,
      ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      Function.comp_apply, map_zero, smul_zero, add_zero] using hsum
  have hzero : (J a).adjoint (G a) = 0 := by
    apply tendsto_nhds_unique hg
    have hn := hh.neg
    rw [neg_zero] at hn
    exact hn.congr fun k ↦ by
      rw [show modifiedGaussNewtonOperator G (u (κ k)) (v (κ k)) =
        -(J (u (κ k))).adjoint (G (u (κ k))) from h.direction (κ k), neg_neg]
  ext w
  rw [fderiv_halfSqNorm_apply (hdiff a), ← ContinuousLinearMap.adjoint_inner_left, hzero,
    inner_zero_left, zero_apply]

end LineSearch
