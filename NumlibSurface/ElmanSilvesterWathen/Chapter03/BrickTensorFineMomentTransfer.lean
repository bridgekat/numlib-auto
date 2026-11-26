/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTensorFineFaceCorrection

/-! # Stable homogeneous Q₂ interpolation preserving each fine-brick divergence moment -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} (M : PoissonBrickMesh Ω I)
local notation "mΩ" => volume.restrict (Ω : Set V)
local notation "K[" i "]" => (M.partition.cell i : Set V)

private theorem indicatorMemLp (i : I) : MemLp (K[i].indicator (fun _ => (1 : ℝ))) 2 mΩ := by
  let _ : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 M.bounded.measure_lt_top.ne
  exact (memLp_const 1).indicator (M.partition.cell i).isOpen.measurableSet.nullMeasurableSet

/-- The integral of weak divergence on a selected fine brick as a linear functional. -/
def stokesBrickFineCellMoment (i : I) : StokesVelocity Ω →ₗ[ℝ] ℝ :=
  (stokesPressureForm Ω ((indicatorMemLp M i).toLp _)).toLinearMap

/-- The functional is exactly the physical integral on the selected open brick. -/
theorem stokesBrickFineCellMoment_apply (i : I) (u : StokesVelocity Ω) :
    stokesBrickFineCellMoment M i u = ∫ x in K[i], stokesDivergence Ω u x := by
  let D := stokesDivergence Ω u
  change ⟪(indicatorMemLp M i).toLp _, D⟫_ℝ = _
  rw [L2.inner_eq_integral_mul, ← Measure.restrict_restrict_of_subset (M.partition.cell_le i)]
  rw [← integral_indicator (M.partition.cell i).isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [(indicatorMemLp M i).coeFn_toLp] with x hx
  change (indicatorMemLp M i).toLp _ x * D x = (K[i].indicator (fun y => D y)) x
  rw [hx]
  by_cases h : x ∈ K[i] <;> simp [h]

namespace StokesBrickTaylorHoodTensorGrid

variable {M} [Finite I] {nx ny nz : ℕ} (G : StokesBrickTaylorHoodTensorGrid M nx ny nz)
local notation "J" => StokesBrickFineTensorIndex nx ny nz
local notation "F" => StokesBrickInteriorFineFace nx ny nz
local notation "X" => stokesBrickTaylorHoodVelocity M
local notation "U" => stokesZeroBoundaryVelocity Ω
local notation "Q[" u "]" => stokesBrickQ2VelocityAveragingL M u

/-- The physical homogeneous averaging velocity with all oriented fine-face residuals restored. -/
def correctedFineAveraging (u : U) : X :=
  Q[u] + G.fineFaceCorrectionSum (G.fineFaceNormalResidual u)

set_option maxHeartbeats 2000000 in
-- Evaluate the signed residual identity on the indicator of a single fine brick.
/-- The corrected physical Q₂ velocity preserves every fine-cell divergence moment. -/
theorem correctedFineAveraging_cellMoment (u : U) (i : J) :
    (∫ x in K[G.cells i], stokesDivergence Ω (G.correctedFineAveraging u).val x) =
      ∫ x in K[G.cells i], stokesDivergence Ω u.val x := by
  classical
  let L := stokesBrickFineCellMoment M (G.cells i)
  let δ (j : J) : ℝ := if j = i then 1 else 0
  have hbalance := G.fineFaceNormalResidual_balance u δ
  have hi : (∑ j : J, δ j * ∫ x in K[G.cells j], stokesDivergence Ω
      (stokesBrickAveragingResidualVelocity (M := M) u).val x) = L (u.val - Q[u].val) := by
    simp only [δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (stokesBrickFineCellMoment_apply M _ _).symm
  rw [hi, map_sub] at hbalance
  have hcorr : L (G.fineFaceCorrectionSum (G.fineFaceNormalResidual u)).val =
      ∑ e : F, G.fineFaceNormalResidual u e * (δ e.low - δ e.high) := by
    simp only [fineFaceCorrectionSum, Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    change stokesBrickFineCellMoment M (G.cells i)
      (G.interiorFineFaceCorrection e (G.fineFaceNormalResidual u e)).val = _
    rw [stokesBrickFineCellMoment_apply, G.interiorFineFaceCorrection_cellFlux]
    simp only [δ, mul_sub, mul_ite, mul_one, mul_zero, eq_comm]
  rw [← stokesBrickFineCellMoment_apply, ← stokesBrickFineCellMoment_apply]
  change L (Q[u].val + (G.fineFaceCorrectionSum (G.fineFaceNormalResidual u)).val) = L u.val
  rw [map_add, hcorr, ← hbalance]
  ring

/-- Every physical cellwise constant pressure has exactly the same weak
divergence pairing before and after the corrected transfer. -/
theorem correctedFineAveraging_cellConstants (u : U) (p : StokesPressure Ω) (c : J → ℝ)
    (hp : ∀ j, (p : V → ℝ) =ᵐ[volume.restrict K[G.cells j]] fun _ => c j) :
    stokesPressureForm Ω p (G.correctedFineAveraging u).val = stokesPressureForm Ω p u.val := by
  have hrow (v : StokesVelocity Ω) : stokesPressureForm Ω p v =
      ∑ j, c j * ∫ x in K[G.cells j], stokesDivergence Ω v x := by
    change ⟪p, stokesDivergence Ω v⟫_ℝ = _
    rw [L2.inner_eq_integral_mul, G.fineElementPartition.integral_mul_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (∫ x in K[G.cells j], p x * stokesDivergence Ω v x) = _
    rw [← integral_const_mul]
    exact integral_congr_ae ((hp j).mono fun x hx =>
      congrArg (fun y : ℝ => y * stokesDivergence Ω v x) hx)
  rw [hrow, hrow]
  exact Finset.sum_congr rfl fun j _ => congrArg (c j * ·) (G.correctedFineAveraging_cellMoment u j)

/-- The mesh-independent gradient factor for fine-cell moment preservation. -/
def fineAveragingGradientFactor (ρ : ℝ) : ℝ :=
  Real.sqrt (34012224 * ρ ^ 4) +
    Real.sqrt (2916 * ρ ^ 3 * (27 * (2 * ρ ^ 3 + 52488 * ρ ^ 5)))

set_option maxHeartbeats 1500000 in
-- Combine the stable averaging estimate with the all-fine-face residual and correction costs.
/-- The fine-moment-preserving Q₂ velocity has a mesh-uniform gradient bound. -/
theorem correctedFineAveraging_grad_le {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ j : J, ∀ k, h ≤ G.width j k ∧ G.width j k ≤ ρ * h) (u : U) :
    stokesVelocityGradientNorm (G.correctedFineAveraging u).val ≤
      fineAveragingGradientFactor ρ * stokesVelocityGradientNorm u.val := by
  have hU : 0 ≤ stokesVelocityGradientNorm u.val := Real.sqrt_nonneg _
  have ha := G.averagingGradient_sq_le hh hρ hs u
  have hc := (G.fineFaceCorrectionSum_grad_sq_le hh hρ hs (G.fineFaceNormalResidual u)).trans
    (mul_le_mul_of_nonneg_left (G.fineFaceNormalResidual_sq_sum_le hh hρ hs u) (by positivity))
  have ha' : stokesVelocityGradientNorm Q[u].val ≤
      Real.sqrt (34012224 * ρ ^ 4) * stokesVelocityGradientNorm u.val := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hU)).1
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 34012224 * ρ ^ 4)]
    exact ha
  have hc' : stokesVelocityGradientNorm (G.fineFaceCorrectionSum (G.fineFaceNormalResidual u)).val ≤
      Real.sqrt (2916 * ρ ^ 3 * (27 * (2 * ρ ^ 3 + 52488 * ρ ^ 5))) *
        stokesVelocityGradientNorm u.val := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hU)).1
    have hC : 0 ≤ 2916 * ρ ^ 3 * (27 * (2 * ρ ^ 3 + 52488 * ρ ^ 5)) := by positivity
    rw [mul_pow, Real.sq_sqrt hC]
    exact hc.trans_eq (by ring)
  exact (stokesBrickVelocityGradient_add_le _ _).trans
    ((add_le_add ha' hc').trans_eq (by rw [fineAveragingGradientFactor, add_mul]))

/-- A continuous divergence inverse gives a mesh-uniform homogeneous Q₂ test
for every mean-zero physical fine-cell constant pressure. -/
theorem exists_fineCellConstantTest [IsFiniteMeasure mΩ] {h ρ L : ℝ}
    (hh : 0 < h) (hρ : 0 < ρ)
    (hs : ∀ j : J, ∀ k, h ≤ G.width j k ∧ G.width j k ≤ ρ * h)
    (R : stokesMeanZeroPressure Ω →L[ℝ] U) (hR : ‖R‖ ≤ L)
    (hright : Function.RightInverse R (stokesZeroBoundaryDivergence Ω))
    (p : stokesMeanZeroPressure Ω) (c : J → ℝ)
    (hp : ∀ j, (p.val : V → ℝ) =ᵐ[volume.restrict K[G.cells j]] fun _ => c j) :
    ∃ w : X, stokesPressureForm Ω p.val w.val = ‖p‖ ^ 2 ∧
      stokesVelocityGradientNorm w.val ≤ (fineAveragingGradientFactor ρ * L) * ‖p‖ := by
  let u := R p
  have hdiv : stokesDivergence Ω u.val = p.val := congrArg Subtype.val (hright p)
  have hu : ‖u‖ ≤ L * ‖p‖ :=
    (R.le_opNorm p).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  refine ⟨G.correctedFineAveraging u, ?_, ?_⟩
  · rw [G.correctedFineAveraging_cellConstants u p.val c hp]
    change ⟪p.val, stokesDivergence Ω u.val⟫_ℝ = _
    rw [hdiv, real_inner_self_eq_norm_sq]
    rfl
  · have hC : 0 ≤ fineAveragingGradientFactor ρ :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact (G.correctedFineAveraging_grad_le hh hρ hs u).trans
      ((mul_le_mul_of_nonneg_left ((stokesVelocityGradientNorm_le u.val).trans hu) hC).trans_eq
        (by rw [mul_assoc]))

end StokesBrickTaylorHoodTensorGrid
end
end ElmanSilvesterWathen.Chapter03
