/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2PZeroTransfer
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousMeshStability

/-!
# Elman, Silvester and Wathen, Chapter 3: Uniform Q₂–P₋₁ stability on fitted rectangular grids

This module accompanies Chapter 3 of [elman2014finite]. A continuous divergence bound gives a
uniformly bounded homogeneous Q₂ velocity test for every gauged cellwise constant pressure on the
fitted mesh.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I : Type*} [Fintype I]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}

private theorem stokesRectangleMacroelementCells_singleton (i : I) :
    stokesRectangleMacroelementCells (stokesRectangleSingletonMacroelement M R) i = {i} := by
  classical
  ext j
  rw [Finset.mem_singleton]
  change j ∈ (Finset.univ.filter fun k => k = i) ↔ j = i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem stokesRectangleMacroelementGaugedProjection_singleton
    [IsFiniteMeasure (volume.restrict (Ω : Set V))] (p : stokesRectanglePZeroMeanZero M) :
    stokesRectangleMacroelementGaugedProjection (stokesRectangleSingletonMacroelement M R) p =
      p := by
  apply Subtype.ext
  let A := stokesRectangleSingletonMacroelement M R
  change stokesRectangleMacroelementProjection A (p : StokesPressure Ω) = p
  apply Submodule.starProjection_eq_self_iff.mpr
  obtain ⟨c, hc⟩ := p.property.1
  exact ⟨c, hc⟩

set_option maxHeartbeats 4200000 in
-- The density argument uses cellwise divergence and the gauged pressure subtype.
/-- A continuous divergence bound gives a uniformly bounded homogeneous
Q₂ velocity test for every gauged cellwise constant pressure on the fitted mesh. -/
theorem stokesRectangleQ2PZero_divergenceTest [Nonempty I]
    [IsFiniteMeasure (volume.restrict (Ω : Set V))] (R : PoissonRectangleSideRefinement M)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ α L : ℝ} (hρ : 0 ≤ ρ) (hα : 0 < α) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (hcoer : ∀ v ∈ stokesZeroBoundaryVelocity Ω, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (hdiv : ∀ q : stokesMeanZeroPressure Ω, ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) v)
    (p : stokesRectanglePZeroMeanZero M) :
    ∃ v : stokesRectangleQ2VelocitySpace M, ‖v‖ ≤ (2 * (496 * ρ / Real.sqrt α) * (L + 1)) * ‖p‖ ∧
      ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : StokesPressure Ω) v := by
  classical
  let A := stokesRectangleSingletonMacroelement M R
  let X := stokesZeroBoundaryVelocity Ω
  let Xh := stokesRectangleQ2VelocitySpace M
  let K := 496 * ρ / Real.sqrt α
  have hαs : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hfrontier : frontier (Ω : Set V) =
      M.essentialSides (poissonRectangleDirichletSides M R) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      M.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  have htransfer (u : X) (hu : u ∈ stokesSmoothZeroBoundaryVelocities Ω) :
      ∃ v : Xh, ‖v‖ ≤ K * ‖u‖ ∧ ∀ i,
        (∑ j ∈ stokesRectangleMacroelementCells A i,
          ∫ x in ((M.cells j).cell : Set V), stokesDivergence Ω v x) =
        ∑ j ∈ stokesRectangleMacroelementCells A i,
          ∫ x in ((M.cells j).cell : Set V), stokesDivergence Ω u x := by
    obtain ⟨f, hf, hrep, hzero⟩ := stokesSmoothZeroBoundaryVelocities_hasRepresentative Ω u hu
    have hz k e (he : e ∈ poissonRectangleDirichletSides M R) :
        EqOn (f k) 0 ((M.cells e.1).edge e.2) := by
      intro x hx
      apply hzero k
      rw [hfrontier]
      exact mem_iUnion₂.mpr ⟨e, he, hx⟩
    obtain ⟨v, hn, hp⟩ :=
      stokesRectangleQ2_smoothPZeroTransfer (R := R) hreg hρ hα ha hcoer u f hf hrep hz
    refine ⟨v, hn, fun i => ?_⟩
    have hc := hp (fun j => if j = i then 1 else 0)
    simp only [stokesPressureForm_rectanglePZeroExpansion] at hc
    rw [show stokesRectangleMacroelementCells A i = {i} from
      stokesRectangleMacroelementCells_singleton (M := M) (R := R) i,
      Finset.sum_singleton, Finset.sum_singleton]
    simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hc
  obtain ⟨v, hv⟩ := stokesRectangle_coarseDivergenceTest_of_dense_transfer A X Xh hK hdiv
    (stokesSmoothZeroBoundaryVelocities Ω) (dense_stokesSmoothZeroBoundaryVelocities Ω) htransfer p
  dsimp only at hv
  exact ⟨v, by
    simpa only [A, K, stokesRectangleMacroelementGaugedProjection_singleton] using hv⟩

set_option maxHeartbeats 4200000 in
-- The two pressure components and their restrictions to the assembled subtype are kept explicit.
/-- The physical homogeneous Q₂–P₋₁ pair has a uniform inf–sup constant over
all fitted whole-side rectangular meshes with a common aspect bound. The
pressure is gauged by its global mean, and the continuous domain divergence
bound is assumed. The constant is independent of the cell sizes and counts. -/
theorem stokesRectDiscontinuousGeneralGridStability
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ L : ℝ} (hρ : 1 ≤ ρ) (hL : 0 ≤ L)
    (hdiv : ∀ q : stokesMeanZeroPressure Ω, ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) v) :
    ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (_R : PoissonRectangleSideRefinement M)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (p : stokesRectanglePMinusOneMeanZero M),
      β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp
        (stokesRectangleQ2VelocitySpace M).subtypeL‖ := by
  obtain ⟨rad, hrad, hdom⟩ := hbounded.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hrad.le hdom
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  have hαs : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  let C := 2 * (496 * ρ / Real.sqrt α) * (L + 1)
  let S := Real.sqrt (((81 / 32) * ρ) * (2 * ((256 / 45) * ρ) / α))
  let B := ‖stokesPressureForm Ω‖
  let T := S + C * (1 + B * S) + 1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hT : 0 < T := by dsimp only [T, S, B]; positivity
  refine ⟨T⁻¹, inv_pos.mpr hT, ?_⟩
  intro I _ _ M R ha q
  let X := stokesRectangleQ2VelocitySpace M
  let p : StokesPressure Ω := q
  let f := stokesRectanglePZeroProjection M p
  let D := (stokesPressureForm Ω p).comp X.subtypeL
  have hpf : ‖p - f‖ ≤ S * ‖D‖ :=
    stokesRectDiscontinuous_centerMoment_bound M hρ hα ha hcoer p q.property.1
  let f₀ : stokesRectanglePZeroMeanZero M :=
    ⟨f, stokesRectanglePZeroProjection_mem_meanZero M R q.property.2⟩
  obtain ⟨v, hv, hpair⟩ :=
    stokesRectangleQ2PZero_divergenceTest (R := R) hreg hρ₀ hα ha hcoer hdiv f₀
  change ‖v‖ ≤ C * ‖f‖ at hv
  change ‖f‖ ^ 2 ≤ stokesPressureForm Ω f v at hpair
  have hf : ‖f‖ ≤ C * (1 + B * S) * ‖D‖ := by
    by_cases h : f = 0
    · rw [h, norm_zero]
      positivity
    have hfp : 0 < ‖f‖ := norm_pos_iff.mpr h
    have hs : stokesPressureForm Ω f v =
        D v - stokesPressureForm Ω (p - f) v := by
      simp only [D, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, map_sub,
        sub_apply, sub_sub_cancel]
    have hDv : D v ≤ ‖D‖ * ‖v‖ := (le_abs_self _).trans (D.le_opNorm v)
    have hBv : -stokesPressureForm Ω (p - f) v ≤ (B * ‖p - f‖) * ‖v‖ :=
      (neg_le_abs _).trans ((stokesPressureForm Ω).le_opNorm₂ _ (v : StokesVelocity Ω))
    have hbound : ‖f‖ ^ 2 ≤ (C * (1 + B * S) * ‖D‖) * ‖f‖ := by
      calc
        _ ≤ stokesPressureForm Ω f v := hpair
        _ ≤ (‖D‖ + B * ‖p - f‖) * ‖v‖ := by
          rw [hs, add_mul]
          linarith only [hDv, hBv]
        _ ≤ (‖D‖ + B * (S * ‖D‖)) * (C * ‖f‖) :=
          mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpf (norm_nonneg _)))
            hv (norm_nonneg _) (by dsimp only [B, S]; positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using hbound) hfp
  have hP : ‖p‖ ≤ T * ‖D‖ := by
    calc
      _ = ‖(p - f) + f‖ := congrArg norm (sub_add_cancel p f).symm
      _ ≤ ‖p - f‖ + ‖f‖ := norm_add_le _ _
      _ ≤ S * ‖D‖ + C * (1 + B * S) * ‖D‖ := add_le_add hpf hf
      _ = (S + C * (1 + B * S)) * ‖D‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  change T⁻¹ * ‖p‖ ≤ ‖D‖
  rwa [inv_mul_eq_div, div_le_iff₀ hT, mul_comm]

end
end ElmanSilvesterWathen.Chapter03
