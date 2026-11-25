/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SymmetryBreakingPhysical

/-!
# Physical error transfer for symmetry-breaking amplitude branches

The pressure quotient, velocity gradient, and reciprocal-viscosity errors
are bounded by the error in the normalized augmented variables.
-/

open MeasureTheory TopologicalSpace
open scoped Topology

noncomputable section

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 NonlinearGalerkin ContinuousLinearMap
open scoped Chapter08

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} (Ω : Opens (FlowSpace d))
variable [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace d)))]

local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Y" => StokesDiscretePair Ω X Q
local notation "Even[" S "]" => involutionEven S
local notation "Odd[" S "]" => involutionOdd S
local notation "T[" S "]" => SymmetryState (Even[S]) (Odd[S])
private theorem inv_error {b ν μ : ℝ} (hb : 0 < b) (hν : b ≤ ν) (hμ : b ≤ μ) :
    |μ⁻¹ - ν⁻¹| ≤ (1 / b ^ 2) * |μ - ν| := by
  have hν' := hb.trans_le hν
  have hμ' := hb.trans_le hμ
  rw [inv_sub_inv hμ'.ne' hν'.ne', abs_div, abs_mul, abs_of_pos hμ', abs_of_pos hν',
    abs_sub_comm ν μ, div_mul_eq_mul_div, one_mul]
  apply (div_le_div_iff₀ (mul_pos hμ' hν') (sq_pos_of_pos hb)).2
  exact mul_le_mul_of_nonneg_left (by rw [pow_two]; gcongr) (abs_nonneg _)

set_option synthInstance.maxHeartbeats 250000 in
-- Infer the mixed Sobolev norms through their parity subspaces.
set_option maxHeartbeats 3500000 in
-- Reduce the physical and augmented mixed Sobolev norms.
/-- Reconstruction at a bounded signed amplitude controls the physical state error. -/
theorem symmetryBreakingState_error_le {S : Y →L[ℝ] Y} (s : ℝ) (x y : T[S]) :
    symmetryBreakingPhysicalError Ω
      (symmetryBreakingState Ω (S := S) s y) (symmetryBreakingState Ω (S := S) s x) ≤
      (1 + |s|) * ‖y - x‖ := by
  exact (enclosedNavierStokesFold_physicalError_le Ω
    (symmetryBreakingState Ω (S := S) s y) (symmetryBreakingState Ω (S := S) s x)).trans
    (involution_reconstruct_error_le (S := S) s x y)

set_option synthInstance.maxHeartbeats 250000 in
-- Infer the full mixed norm from the two parity subspaces.
set_option maxHeartbeats 3500000 in
-- Combine the reciprocal parameter and mixed state estimates.
/-- A common positive viscosity lower bound controls the physical gradient,
pressure quotient, and Reynolds-number error of amplitude reconstruction. -/
theorem symmetryBreakingState_reynolds_error_le {S : Y →L[ℝ] Y}
    (s : ℝ) (x y : T[S]) {b : ℝ} (hb : 0 < b) (hx : b ≤ x.1) (hy : b ≤ y.1) :
    |y.1⁻¹ - x.1⁻¹| +
      symmetryBreakingPhysicalError Ω
      (symmetryBreakingState Ω (S := S) s y) (symmetryBreakingState Ω (S := S) s x) ≤
      (1 / b ^ 2 + 1 + |s|) * ‖y - x‖ := by
  have hν : |y.1 - x.1| ≤ ‖y - x‖ := le_max_left _ _
  calc
    _ ≤ (1 / b ^ 2) * |y.1 - x.1| + (1 + |s|) * ‖y - x‖ :=
      add_le_add (inv_error hb hx hy) (symmetryBreakingState_error_le Ω s x y)
    _ ≤ (1 / b ^ 2) * ‖y - x‖ + (1 + |s|) * ‖y - x‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hν (by positivity)) le_rfl
    _ = _ := by ring

end ElmanSilvesterWathen.Chapter08
