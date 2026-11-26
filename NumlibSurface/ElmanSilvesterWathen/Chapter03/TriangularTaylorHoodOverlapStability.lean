/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularFortinTransfer
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodOverlap

/-!
# Triangular Taylor–Hood inf–sup stability from overlapping triples

The physical midpoint tests control the affine fluctuation about the
cellwise constants. The fitted Fortin transfer supplies an exact coarse
test for those constants, yielding a uniform lower bound for the
mean-zero pressure in §§3.3.3 and 3.4.1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "P[" Ω "]" => StokesPressure Ω

variable {D : Opens V}

set_option maxHeartbeats 800000 in
-- Elaborate the pressure pairing on the projected pressure and the velocity subtype.
private theorem coarseNorm_le_dual_add_fluctuation
    (X : Submodule ℝ (StokesVelocity D)) (p q : P[D]) {C : ℝ}
    (hC : 0 ≤ C)
    (htest : ∃ v : X, ‖v‖ ≤ C * ‖q‖ ∧ stokesPressureForm D q v.val = ‖q‖ ^ 2) :
    ‖q‖ ≤ C * (‖(stokesPressureForm D p).comp X.subtypeL‖ +
      ‖stokesPressureForm D‖ * ‖p - q‖) := by
  let F := (stokesPressureForm D p).comp X.subtypeL
  let r := p - q
  let B := ‖stokesPressureForm D‖
  by_cases hzero : ‖q‖ = 0
  · rw [hzero]
    positivity
  have hpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  obtain ⟨v, hv, hp⟩ := htest
  have hrow : stokesPressureForm D q v.val = F v - stokesPressureForm D r v.val := by
    change stokesPressureForm D q v.val = stokesPressureForm D p v.val - _
    have hsum : stokesPressureForm D (r + q) v.val = stokesPressureForm D p v.val :=
      congrArg (fun y : P[D] => stokesPressureForm D y v.val) (sub_add_cancel p q)
    rw [map_add, add_apply] at hsum
    linarith only [hsum]
  have hb : ‖q‖ ^ 2 ≤ (‖F‖ + B * ‖r‖) * (C * ‖q‖) := calc
    _ = F v - stokesPressureForm D r v.val := hp.symm.trans hrow
    _ ≤ ‖F v‖ + ‖stokesPressureForm D r v.val‖ :=
      add_le_add (le_abs_self _) (neg_le_abs _)
    _ ≤ ‖F‖ * ‖v‖ + (B * ‖r‖) * ‖v‖ :=
      add_le_add (F.le_opNorm _) ((stokesPressureForm D).le_opNorm₂ _ _)
    _ = (‖F‖ + B * ‖r‖) * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by dsimp only [B]; positivity)
  change ‖q‖ ≤ C * (‖F‖ + B * ‖r‖)
  apply le_of_mul_le_mul_right _ hpos
  calc
    ‖q‖ * ‖q‖ = ‖q‖ ^ 2 := (pow_two _).symm
    _ ≤ _ := hb.trans_eq (by ring)

set_option maxHeartbeats 1900000 in
-- The pressure projection belongs to the identity-owner cell-constant space.
/-- **Sections 3.3.3 and 3.4.1** of [elman2014finite].
For a bounded connected planar Lipschitz domain, a common positive lower
angle bound and a bounded-overlap covering by three-cell chains give a
mesh-uniform pressure inf–sup bound for the enclosed triangular
Taylor–Hood spaces. The coarse space used in the proof is the space of
discontinuous constants on individual cells. -/
theorem stokesTriangleP2P1_uniformInfSup_of_threeCellCover
    [IsFiniteMeasure (volume.restrict (D : Set V))]
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3)
    (N K : ℕ) :
    ∃ β > 0, ∀ (T : Triangulation D) (hfront : T.FrontierSubsetEdges)
      {E : Type*} [Fintype E] [DecidableEq E] (G : StokesTriangleThreeCellCover T E),
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) →
      (∀ i, (G.incidentEdges i).card ≤ N) →
      (∀ e, (Finset.univ.filter fun i => G.firstEdge i = e).card ≤ K) →
      (∀ e, (Finset.univ.filter fun i => G.secondEdge i = e).card ≤ K) →
      ∀ p : stokesTriangleP1MeanZero T, β * ‖p‖ ≤
        ‖(stokesPressureForm D p.val).comp (stokesTriangleP2Velocity T hfront).subtypeL‖ := by
  obtain ⟨C, hC, hcoarse⟩ := stokesTriangle_coarseDivergenceTest_lipschitz hD hb hc hθ hθ'
  obtain ⟨R, hR, hΩ⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hR.le hΩ
  let S := stokesTriangleOverlapFluctuationConstant θ α N K
  let B := ‖stokesPressureForm D‖
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  let L := S + C * (1 + B * S)
  have hL : 0 < L := by dsimp only [L, B]; positivity
  refine ⟨L⁻¹, inv_pos.mpr hL, ?_⟩
  intro T hfront E _ _ G hangle hN hfirst hsecond p
  let X := stokesTriangleP2Velocity T hfront
  let A := stokesTriangleMacroPressure T id
  let q : A := ⟨A.starProjection p.val, A.starProjection_apply_mem p.val⟩
  let r := p.val - q.val
  let F := (stokesPressureForm D p.val).comp X.subtypeL
  have hfl : ‖r‖ ≤ S * ‖F‖ := by
    obtain ⟨w, hw, hEq⟩ := p.property.1
    let w' : T.polySpace 2 1 := ⟨w, hw⟩
    have he : weakDeriv (w' : H[D]) 0 = p.val := hEq
    simpa only [he] using G.fluctuation_le_dual hfront w' hθ hα hangle N K hN
      hfirst hsecond (fun v => hcoer v.val
        (stokesTriangleP2Velocity_le_zeroBoundary T hfront v.property))
  have hqzero : q.val ∈ stokesMeanZeroPressure D :=
    stokesTriangleMacroPressure_project_meanZero T id ⟨p.val, p.property.2⟩
  have hq : ‖q.val‖ ≤ C * (‖F‖ + B * ‖r‖) :=
    coarseNorm_le_dual_add_fluctuation X p.val q.val hC.le
      (hcoarse T hfront hangle id q hqzero)
  have hsplit : p.val = r + q.val := (sub_add_cancel _ _).symm
  have hp : ‖p‖ ≤ L * ‖F‖ := calc
    _ ≤ ‖r‖ + ‖q.val‖ := by
      change ‖p.val‖ ≤ _
      rw [hsplit]
      exact norm_add_le _ _
    _ ≤ S * ‖F‖ + C * (‖F‖ + B * (S * ‖F‖)) :=
      add_le_add hfl (hq.trans (mul_le_mul_of_nonneg_left
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hfl (norm_nonneg _))) hC.le))
    _ = _ := by dsimp only [L]; ring
  change L⁻¹ * ‖p‖ ≤ ‖F‖
  calc
    _ ≤ L⁻¹ * (L * ‖F‖) := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hL.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]

end

end ElmanSilvesterWathen.Chapter03
