/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Numlib.Optimization.LineSearch.BouligandQuadratic

/-!
# Error bounds for regularized quadratic directions
-/

open Filter Set Topology
open scoped InnerProductSpace

namespace Optimization
namespace LineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X : Set E} {x d a : E} {H : E →L[ℝ] E}

/-- The first-order inequality at a minimizing direction of the
quadratic subproblem with a continuous linear directional term. -/
theorem DirectionalQuadraticMinimizer.first_order {L : E →L[ℝ] ℝ}
    (h : DirectionalQuadraticMinimizer L H X x d) (hX : Convex ℝ X)
    (hH : ∀ v w, ⟪H v, w⟫_ℝ = ⟪H w, v⟫_ℝ)
    {z : E} (hz : z ∈ feasibleSteps X x) :
    0 ≤ L (z - d) + ⟪H d, z - d⟫_ℝ := by
  let w := z - d
  let F (t : ℝ) := L w + ⟪H d, w⟫_ℝ + t * ⟪H w, w⟫_ℝ / 2
  have hc : Continuous F := by unfold F; fun_prop
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (L w + ⟪H d, w⟫_ℝ)) := by
    have hh := (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi (0 : ℝ))
    simpa only [F, zero_mul, zero_div, add_zero] using hh.tendsto
  apply ge_of_tendsto hlim
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hfeas : d + t • w ∈ feasibleSteps X x :=
    (convex_feasibleSteps hX x).add_smul_sub_mem h.1 hz ⟨ht.1.le, ht.2⟩
  have hm := isMinOn_iff.mp h.2 _ hfeas
  simp only [directionalQuadratic, map_add, map_smul, smul_eq_mul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hH w d] at hm
  exact nonneg_of_mul_nonneg_right (by dsimp only [F]; nlinarith only [hm]) ht.1

variable [CompleteSpace E] {f : E → ℝ}

/-- At an optimal quadratic direction, the full trial point satisfies a
linear error bound relative to a stationary point of the original objective. -/
theorem DirectionalQuadraticMinimizer.full_trial_error_le
    (hX : Convex ℝ X) (ha : IsDiniStationary f X a) (hfa : BouligandDifferentiableAt f a)
    (ha' : DifferentiableAt ℝ f a)
    (hd : DirectionalQuadraticMinimizer (fderiv ℝ f x) H X x d)
    (hH : ∀ v w, ⟪H v, w⟫_ℝ = ⟪H w, v⟫_ℝ)
    {c : ℝ} (hc : 0 < c) (hlo : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) :
    ‖x + d - a‖ ≤ c⁻¹ * ‖gradient f x - gradient f a - H (x - a)‖ := by
  let e := x + d - a
  let R := gradient f x - gradient f a - H (x - a)
  have he : e ∈ feasibleSteps X a := by
    change a + (x + d - a) ∈ X
    have hxD : x + d ∈ X := hd.1
    simpa only [add_sub_cancel] using hxD
  obtain ⟨K, U, hU, hK⟩ := hfa.hasBouligandDerivativeAt.1
  have hDa := ha'.hasFDerivAt.hasBouligandDerivativeAt_of_lipschitzOnWith hU hK
  have haVI : 0 ≤ ⟪gradient f a, e⟫_ℝ := by
    rw [inner_gradient_left]
    exact (isDiniStationary_iff_bouligand_nonneg hX ha.1 hDa).mp ha e he
  have hz : a - x ∈ feasibleSteps X x := by
    change x + (a - x) ∈ X
    simpa only [add_sub_cancel] using ha.1
  have hopt := hd.first_order hX hH hz
  have heq : a - x - d = -e := by dsimp only [e]; abel
  rw [heq, ← inner_gradient_left, ← inner_add_left, inner_neg_right] at hopt
  have hupper : ⟪H e, e⟫_ℝ ≤ ⟪-R, e⟫_ℝ := by
    have hsplit : H e + R = gradient f x + H d - gradient f a := by
      simp only [e, R, map_sub, map_add]
      abel
    have hs := congrArg (fun z : E ↦ ⟪z, e⟫_ℝ) hsplit
    simp only [inner_add_left, inner_sub_left] at hs
    simp only [inner_add_left] at hopt
    rw [inner_neg_left]
    linarith only [hs, hopt, haVI]
  have hle : c * ‖e‖ ^ 2 ≤ ‖R‖ * ‖e‖ := (hlo e).trans
    (hupper.trans (by simpa only [norm_neg] using real_inner_le_norm (-R) e))
  by_cases he₀ : e = 0
  · change ‖e‖ ≤ c⁻¹ * ‖R‖
    rw [he₀, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _)
  have hpos := norm_pos_iff.mpr he₀
  have hle' : c * ‖e‖ * ‖e‖ ≤ ‖R‖ * ‖e‖ := by nlinarith only [hle]
  change ‖e‖ ≤ c⁻¹ * ‖R‖
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hc).mpr (by
    simpa only [mul_comm c] using le_of_mul_le_mul_right hle' hpos)

end LineSearch
end Optimization
