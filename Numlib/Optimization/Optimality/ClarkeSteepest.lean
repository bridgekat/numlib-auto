/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Convex
import Numlib.Optimization.Optimality.Clarke

/-!
# Steepest descent for the Clarke directional derivative

The normalized negative of the least-norm Clarke subgradient minimizes the
Clarke directional derivative on the unit ball. If the least norm is
positive, equality in the unit-ball bound determines a unique direction.
-/

open ConvexAnalysis Filter Metric Set
open scoped RealInnerProductSpace Topology NNReal

namespace Optimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized negative of the nearest Clarke subgradient to zero.
At a stationary point the inverse of a zero norm gives the zero direction. -/
noncomputable def clarkeSteepestDirection (f : E → ℝ) (x : E) : E :=
  let ξ := bestApprox (clarkeSubgradient f x) (0 : E)
  ‖ξ‖⁻¹ • (-ξ)

/-- The normalized Clarke descent direction attains the negative of the distance to the
subdifferential and is the unique minimizer on the unit ball when nonzero. -/
theorem HasClarkeSupport.steepestDirection {f : E → ℝ} {x : E} [CompleteSpace E]
    (hs : HasClarkeSupport f x) :
    let ξ := bestApprox (clarkeSubgradient f x) (0 : E)
    let d := clarkeSteepestDirection f x
    IsMinOn (clarkeDerivative f x) (closedBall (0 : E) 1) d ∧
      d ∈ closedBall (0 : E) 1 ∧
      clarkeDerivative f x d = -‖ξ‖ ∧
      (d = 0 ↔ ∀ v, 0 ≤ clarkeDerivative f x v) ∧
      (d ≠ 0 → ∀ v ∈ closedBall (0 : E) 1, clarkeDerivative f x v ≤ clarkeDerivative f x d →
        v = d) := by
  let K := clarkeSubgradient f x
  let ξ := bestApprox K (0 : E)
  let d := clarkeSteepestDirection f x
  change IsMinOn (clarkeDerivative f x) (closedBall (0 : E) 1) d ∧
    d ∈ closedBall (0 : E) 1 ∧ clarkeDerivative f x d = -‖ξ‖ ∧
    (d = 0 ↔ ∀ v, 0 ≤ clarkeDerivative f x v) ∧ _
  have hcl := isClosed_clarkeSubgradient f x
  have hconv := convex_clarkeSubgradient f x
  have hξ : ξ ∈ K := bestApprox_mem hs.nonempty hcl hconv _
  have hproj (g : E) (hg : g ∈ K) : ‖ξ‖ ^ 2 ≤ ⟪g, ξ⟫ := by
    have h := inner_sub_bestApprox_le_zero hs.nonempty hcl hconv (0 : E) g hg
    change ⟪0 - ξ, g - ξ⟫ ≤ 0 at h
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm g ξ] at h
    linarith
  have hd : d = ‖ξ‖⁻¹ • (-ξ) := rfl
  have hball_bound (v : E) (hv : ‖v‖ ≤ 1) : -‖ξ‖ ≤ clarkeDerivative f x v := by
    have hvξ := (abs_le.mp (abs_real_inner_le_norm ξ v)).1
    have hnorm := mul_le_mul_of_nonneg_left hv (norm_nonneg ξ)
    rw [mul_one] at hnorm
    exact (show -‖ξ‖ ≤ ⟪ξ, v⟫ by linarith).trans (hξ v)
  have hzero_dir : clarkeDerivative f x (0 : E) = 0 := by
    have hu : supportFn (innerₗ E) K (0 : E) ≤ ((0 : ℝ) : EReal) :=
      supportFn_le_coe_iff.mpr fun g _ => by simp [innerₗ_apply_apply]
    rw [hs 0] at hu
    exact le_antisymm (EReal.coe_le_coe_iff.mp hu) (by simpa using hξ (0 : E))
  by_cases hz : ξ = 0
  · have hd0 : d = 0 := by simp [hd, hz]
    have hnonneg (v : E) : 0 ≤ clarkeDerivative f x v := by simpa [hz] using hξ v
    refine ⟨?_, by simp [hd0], by simp [hd0, hz, hzero_dir], ⟨fun _ => hnonneg, fun _ => hd0⟩,
      fun h => (h hd0).elim⟩
    intro v _
    simpa [hd0, hzero_dir] using hnonneg v
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hz
  have hdn : ‖d‖ = 1 := by
    rw [hd, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_cancel₀ hr.ne']
  have hupper : clarkeDerivative f x d ≤ -‖ξ‖ := by
    apply EReal.coe_le_coe_iff.mp
    rw [← hs d]
    apply supportFn_le_coe_iff.mpr
    intro g hg
    rw [innerₗ_apply_apply, hd, real_inner_smul_right, inner_neg_right]
    have h := mul_le_mul_of_nonneg_left (neg_le_neg (hproj g hg)) (inv_nonneg.mpr hr.le)
    have heq : ‖ξ‖⁻¹ * -(‖ξ‖ ^ 2) = -‖ξ‖ := by field_simp
    exact h.trans_eq heq
  have hval := le_antisymm hupper (hball_bound d hdn.le)
  have hd0 : d ≠ 0 := fun h => by simp [h] at hdn
  refine ⟨?_, mem_closedBall_zero_iff.mpr hdn.le, hval, ?_, fun _ v hv hle => ?_⟩
  · intro v hv
    rw [hval]
    exact hball_bound v (mem_closedBall_zero_iff.mp hv)
  · exact ⟨fun h => (hd0 h).elim, fun h => (not_le_of_gt (neg_lt_zero.mpr hr))
      (hval ▸ h d) |>.elim⟩
  have hvn := mem_closedBall_zero_iff.mp hv
  have hvinner : ⟪ξ, v⟫ ≤ -‖ξ‖ := (hξ v).trans (hle.trans_eq hval)
  have hvd : 1 ≤ ⟪v, d⟫ := by
    rw [hd, real_inner_smul_right, inner_neg_right, real_inner_comm ξ v]
    simpa only [neg_neg, inv_mul_cancel₀ hr.ne'] using
      mul_le_mul_of_nonneg_left (neg_le_neg hvinner) (inv_nonneg.mpr hr.le)
  have hsq : ‖v - d‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hdn]
    have hnv := pow_le_pow_left₀ (norm_nonneg v) hvn 2
    linarith only [hnv, hvd]
  have hvd0 : ‖v - d‖ = 0 := by nlinarith [norm_nonneg (v - d)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hvd0)

end Optimization
