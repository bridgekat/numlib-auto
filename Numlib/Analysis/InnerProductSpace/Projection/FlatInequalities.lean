/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Mul
import Numlib.Analysis.Calculus.ContDiff.Operations
import Numlib.Analysis.InnerProductSpace.Projection.MultiplierStability

/-!
# Flat representations of convex inequality sets
-/

open Filter Set Topology
open scoped ContDiff

namespace Constrained

private theorem hasDerivAt_sq_posPart (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ 2) (2 * max 0 r) r := by
  by_cases h : 0 < r
  · have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    rw [max_eq_right h.le]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with y hy
    simp [max_eq_right hy.le]
  · have hz : max 0 r = 0 := max_eq_left (not_lt.mp h)
    have hL : LipschitzWith 1 (fun s : ℝ ↦ max 0 s) := LipschitzWith.id.const_max 0
    rw [hz, mul_zero]
    simpa using (hL.locallyLipschitz.hasFDerivAt_sq_of_eq_zero hz).hasDerivAt

private theorem contDiff_one_sq_posPart : ContDiff ℝ 1 (fun r : ℝ ↦ (max 0 r) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_sq_posPart r).differentiableAt, ?_⟩
  have h : deriv (fun r : ℝ ↦ (max 0 r) ^ 2) = fun r ↦ 2 * max 0 r :=
    funext fun r ↦ (hasDerivAt_sq_posPart r).deriv
  rw [h]
  fun_prop

private theorem hasDerivAt_fourth_posPart (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((max 0 s) ^ 2) ^ 2) (4 * r * (max 0 r) ^ 2) r := by
  convert ((hasDerivAt_sq_posPart r).pow 2) using 1
  by_cases h : 0 ≤ r
  · simp only [max_eq_right h, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
    ring
  · simp [max_eq_left (le_of_not_ge h)]

private theorem contDiff_two_fourth_posPart :
    ContDiff ℝ 2 (fun r : ℝ ↦ ((max 0 r) ^ 2) ^ 2) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_fourth_posPart r).differentiableAt, by simp, ?_⟩
  have h : deriv (fun r : ℝ ↦ ((max 0 r) ^ 2) ^ 2) = fun r ↦ 4 * r * (max 0 r) ^ 2 :=
    funext fun r ↦ (hasDerivAt_fourth_posPart r).deriv
  rw [h]
  exact (contDiff_const.mul contDiff_id).mul contDiff_one_sq_posPart

/-- A convex twice continuously differentiable system of inequalities admits
an equivalent representation whose gradients all vanish on the feasible set.
Consequently, feasible-neighborhood CRCQ holds at every feasible point for
that representation. -/
theorem exists_equivalent_convex_inequalities_with_feasible_crcq
    {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (g : κ → E → ℝ) (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) :
    ∃ g' : κ → E → ℝ, inequalityFeasible g' = inequalityFeasible g ∧
      (∀ j, ContDiff ℝ 2 (g' j)) ∧ (∀ j, ConvexOn ℝ univ (g' j)) ∧
      ∀ p ∈ inequalityFeasible g', IsInequalityCRCQPoint g' p := by
  let g' : κ → E → ℝ := fun j p ↦ ((max 0 (g j p)) ^ 2) ^ 2
  have hK : inequalityFeasible g' = inequalityFeasible g := by
    ext p
    constructor
    · intro hp j
      by_contra! hj
      have he : ((max 0 (g j p)) ^ 2) ^ 2 ≤ 0 := hp j
      rw [max_eq_right hj.le] at he
      exact (not_lt_of_ge he) (sq_pos_of_pos (sq_pos_of_pos hj))
    · intro hp j
      change ((max 0 (g j p)) ^ 2) ^ 2 ≤ 0
      rw [max_eq_left (hp j)]
      norm_num
  have hcv' (j : κ) : ConvexOn ℝ univ (g' j) := by
    have h := (convexOn_const 0 (convex_univ : Convex ℝ (univ : Set E))).sup (hcv j)
    exact (h.pow (fun _ _ ↦ le_max_left 0 _) 2).pow (fun _ _ ↦ sq_nonneg _) 2
  have hgrad (p : E) (hp : p ∈ inequalityFeasible g') (j : κ) : gradient (g' j) p = 0 := by
    rw [hK] at hp
    have hR : HasDerivAt (fun s : ℝ ↦ ((max 0 s) ^ 2) ^ 2) 0 (g j p) := by
      simpa only [max_eq_left (hp j), zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
        using hasDerivAt_fourth_posPart (g j p)
    have hR' : HasFDerivAt (fun s : ℝ ↦ ((max 0 s) ^ 2) ^ 2) (0 : ℝ →L[ℝ] ℝ) (g j p) := by
      simpa using hR.hasFDerivAt
    have hzero : HasFDerivAt (g' j) (0 : E →L[ℝ] ℝ) p := by
      simpa only [ContinuousLinearMap.zero_comp, Function.comp_def, g'] using
        hR'.comp p (((hg j).differentiable (by decide) p).hasFDerivAt)
    rw [gradient, hzero.fderiv, map_zero]
  refine ⟨g', hK, fun j ↦ contDiff_two_fourth_posPart.comp (hg j), hcv', fun p hp ↦ ?_⟩
  refine ⟨hp, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin (s := inequalityFeasible g') (a := p)] with q hq
  intro J _
  have he : (fun j : J ↦ gradient (g' j) q) = fun j : J ↦ gradient (g' j) p :=
    funext fun j ↦ (hgrad q hq j).trans (hgrad p hp j).symm
  rw [he]

end Constrained
