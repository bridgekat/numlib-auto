/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Galerkin.Stabilized.StabilizedGalerkin

/-!
# Linear Galerkin error with a penalty consistency term
-/

namespace NonlinearGalerkin

open ContinuousLinearMap

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A stable penalized Galerkin problem has a unique solution. The
comparison bound includes the residual of the penalty on the comparison
field, so the penalty may be inconsistent on the full trial space. -/
theorem existsUnique_stabilized_linearGalerkin_consistency
    (i : Y →ₗᵢ[ℝ] X) (A C : X →L[ℝ] X →L[ℝ] ℝ)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ y, γ * ‖y‖ ≤ ‖((A - C).bilinearComp i.toContinuousLinearMap i.toContinuousLinearMap) y‖)
    (x : X) :
    ∃ y : Y, (∀ z : Y, A (i y) (i z) - C (i y) (i z) = A x (i z)) ∧
      (∀ w : Y, ‖i y - x‖ ≤ (1 + ‖A‖ / γ) * ‖i w - x‖ + ‖C (i w)‖ / γ) ∧
      ∀ w : Y, (∀ z : Y, A (i w) (i z) - C (i w) (i z) = A x (i z)) → w = y := by
  obtain ⟨y, hy, _, hu⟩ := existsUnique_stabilized_linearGalerkin_isometric
    i A C ⊥ bot_le (fun w => by
      have hw : (w : X) = 0 := by simpa only [Submodule.mem_bot] using w.property
      rw [hw, map_zero]) hγ hB x
  refine ⟨y, hy, ?_, hu⟩
  intro w
  let B := (A - C).bilinearComp i.toContinuousLinearMap i.toContinuousLinearMap
  have hres (t : Y) : B (y - w) t = A (x - i w) (i t) + C (i w) (i t) := by
    rw [map_sub, sub_apply]
    change (A (i y) (i t) - C (i y) (i t)) - (A (i w) (i t) - C (i w) (i t)) = _
    rw [hy, map_sub, sub_apply]
    ring
  have hbound : ‖B (y - w)‖ ≤ ‖A‖ * ‖x - i w‖ + ‖C (i w)‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro t
    rw [hres, add_mul, ← i.norm_map t]
    refine (norm_add_le _ _).trans (add_le_add (A.le_opNorm₂ _ _) ((C (i w)).le_opNorm _))
  have hdist : ‖i y - i w‖ ≤ (‖A‖ * ‖i w - x‖ + ‖C (i w)‖) / γ := by
    rw [← map_sub, i.norm_map, le_div_iff₀ hγ, mul_comm _ γ, norm_sub_rev (i w)]
    exact (hB (y - w)).trans hbound
  calc
    ‖i y - x‖ = ‖(i y - i w) + (i w - x)‖ := congrArg norm (by abel)
    _ ≤ ‖i y - i w‖ + ‖i w - x‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add hdist le_rfl).trans_eq (by ring)

/-- A lift in the kernel of the penalty transports the stabilized estimate
to an affine trial space. The penalty residual is measured on the comparison. -/
theorem existsUnique_stabilized_linearGalerkin_affine_consistency
    (i : Y →ₗᵢ[ℝ] X) (A C : X →L[ℝ] X →L[ℝ] ℝ)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ y, γ * ‖y‖ ≤ ‖((A - C).bilinearComp i.toContinuousLinearMap i.toContinuousLinearMap) y‖)
    (x lift : X) (hC : C lift = 0) :
    let row := fun (y z : Y) =>
      A (lift + i y) (i z) - C (lift + i y) (i z) = A x (i z)
    ∃ y : Y, (∀ z, row y z) ∧
      (∀ w : Y, ‖lift + i y - x‖ ≤
        (1 + ‖A‖ / γ) * ‖lift + i w - x‖ + ‖C (i w)‖ / γ) ∧
      ∀ w : Y, (∀ z, row w z) → w = y := by
  intro row
  obtain ⟨y, hy, herr, hu⟩ :=
    existsUnique_stabilized_linearGalerkin_consistency i A C hγ hB (x - lift)
  have hrow (w z : Y) :
      row w z ↔ A (i w) (i z) - C (i w) (i z) = A (x - lift) (i z) := by
    dsimp only [row]
    rw [map_add, add_apply, map_add, add_apply, hC, zero_apply, zero_add, map_sub, sub_apply]
    constructor <;> intro h <;> linarith only [h]
  exact ⟨y, fun z => (hrow y z).mpr (hy z), fun w => by
    simpa only [show ∀ v : Y, i v - (x - lift) = lift + i v - x from fun v => by abel]
      using herr w, fun w hw => hu w fun z => (hrow w z).mp (hw z)⟩


end
end NonlinearGalerkin
