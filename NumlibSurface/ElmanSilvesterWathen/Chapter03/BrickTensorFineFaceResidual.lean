/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTensorFineFaceVelocity
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodAveragingStability

/-! # Signed balance and mesh-uniform size of all fine-face residuals -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set TopologicalSpace

noncomputable section

namespace StokesBrickTaylorHoodTensorGrid

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} [Finite I] {M : PoissonBrickMesh Ω I} {nx ny nz : ℕ}
  (G : StokesBrickTaylorHoodTensorGrid M nx ny nz)

local notation "J" => StokesBrickFineTensorIndex nx ny nz
local notation "F" => StokesBrickInteriorFineFace nx ny nz
local notation "K[" i "]" => (M.partition.cell (G.cells i) : Set V)
local notation "C[" i "]" => G.cartesianCell i (e := G.cells i) rfl
local notation "U" => stokesZeroBoundaryVelocity Ω
local notation "Q[" u "]" => stokesBrickQ2VelocityAveragingL M u

/-- The physical homogeneous velocity minus its Q₂ incident-mean interpolant. -/
def stokesBrickAveragingResidualVelocity (u : U) : U :=
  ⟨u.val - Q[u].val, (stokesZeroBoundaryVelocity Ω).sub_mem u.property
    (stokesBrickTaylorHoodVelocity_le_zeroBoundary M Q[u].property)⟩

/-- The integrated normal residual of the actual homogeneous Q₂ averaging map
on every interior fine face, including faces inside a plate. -/
def fineFaceNormalResidual (u : U) (e : F) : ℝ :=
  G.fineFaceFlux e (stokesBrickAveragingResidualVelocity (M := M) u)

/-- The residual amplitudes assemble into the exact discrepancy of each
weighted collection of physical fine-cell divergence moments. -/
theorem fineFaceNormalResidual_balance (u : U) (w : J → ℝ) :
    (∑ i : J, w i * ∫ x in K[i],
      stokesDivergence Ω (stokesBrickAveragingResidualVelocity (M := M) u).val x) =
      ∑ e : F, G.fineFaceNormalResidual u e * (w e.low - w e.high) :=
  G.weighted_cellDivergence_eq_fineFaceFlux w (stokesBrickAveragingResidualVelocity (M := M) u)

private def lowerSideEmbedding : F ↪ J × Fin 3 where
  toFun e := (e.low, e.axis)
  inj' e f h := by
    change (e.low, e.axis) = (f.low, f.axis) at h
    have hp : e.low = f.low ∧ e.axis = f.axis := Prod.mk.inj h
    exact StokesBrickInteriorFineFace.eq_of_low_axis (e := e) (f := f) hp.1 hp.2

set_option maxHeartbeats 1900000 in
-- Each lower brick and axis occurs at most once in the oriented face sum.
/-- The squared integrated normal residuals on all fine faces have a
mesh-uniform weighted bound under the common fine-width estimate. -/
theorem fineFaceNormalResidual_sq_sum_le {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ (i : J) k, h ≤ G.width i k ∧ G.width i k ≤ ρ * h) (u : U) :
    (∑ e : F, (G.fineFaceNormalResidual u e) ^ 2 / h ^ 3) ≤
      27 * (2 * ρ ^ 3 + 52488 * ρ ^ 5) * stokesVelocityGradientNorm u.val ^ 2 := by
  classical
  let f (p : J × Fin 3) := G.averagingPatchEnergy p.1 u p.2
  let B : ℝ := 2 * ρ ^ 3 + 52488 * ρ ^ 5
  let j : F ↪ J × Fin 3 := lowerSideEmbedding
  have hf (p : J × Fin 3) : 0 ≤ f p :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp : (∑ p : J × Fin 3, f p) ≤ 27 * stokesVelocityGradientNorm u.val ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    unfold stokesVelocityGradientNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => (G.averagingPatchEnergy_sum_le u k).trans_eq
      (congrArg (27 * ·) (G.averagingCellEnergy_sum_eq u k))
  calc
    _ ≤ ∑ e : F, B * f (j e) := by
      refine Finset.sum_le_sum fun e _ => ?_
      exact G.averagingTraceResidual_scaled_sq_le hh hρ hs e.low u e.axis e.axis true
    _ = ∑ p ∈ Finset.univ.map j, B * f p := by rw [Finset.sum_map]
    _ ≤ ∑ p : J × Fin 3, B * f p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => mul_nonneg hB (hf p)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hp hB).trans_eq (by dsimp [B]; ring)

end StokesBrickTaylorHoodTensorGrid
end
end ElmanSilvesterWathen.Chapter03
