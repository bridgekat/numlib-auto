/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularCoarsePressureStability
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousCenterMoments
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousEdgeMoments

/-!
# Elman, Silvester and Wathen, Chapter 3: Uniform inf–sup stability of rectangular Q₂–P₋₁ on four-cell macroelements

This module accompanies Chapter 3 of [elman2014finite]. The homogeneous rectangular discontinuous
affine pressure space with its single physical mean-zero gauge.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V}

/-- The homogeneous rectangular discontinuous affine pressure space with its
single physical mean-zero gauge. -/
def stokesRectanglePMinusOneMeanZero {I : Type*}
    [IsFiniteMeasure (volume.restrict (Ω : Set V))] (M : PoissonRectangleQ1Mesh Ω I) :
    Submodule ℝ (StokesPressure Ω) :=
  stokesRectPhysicalPMinusOne M ⊓ stokesMeanZeroPressure Ω

private theorem pressureRestriction_norm_le (X : Submodule ℝ (StokesVelocity Ω))
    (p : StokesPressure Ω) :
    ‖(stokesPressureForm Ω p).comp X.subtypeL‖ ≤ ‖stokesPressureForm Ω‖ * ‖p‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  exact (stokesPressureForm Ω).le_opNorm₂ p (v : StokesVelocity Ω)

private theorem pressureRestriction_sub_le (X : Submodule ℝ (StokesVelocity Ω))
    (p r : StokesPressure Ω) :
    ‖(stokesPressureForm Ω (p - r)).comp X.subtypeL‖ ≤
      ‖(stokesPressureForm Ω p).comp X.subtypeL‖ + ‖stokesPressureForm Ω‖ * ‖r‖ := by
  let b (z : StokesPressure Ω) : X →L[ℝ] ℝ := (stokesPressureForm Ω z).comp X.subtypeL
  have hb : b (p - r) = b p - b r := by
    ext v
    change stokesPressureForm Ω (p - r) v =
      stokesPressureForm Ω p v - stokesPressureForm Ω r v
    rw [map_sub, sub_apply]
  change ‖b (p - r)‖ ≤ ‖b p‖ + ‖stokesPressureForm Ω‖ * ‖r‖
  calc
    _ = ‖b p - b r‖ := congrArg norm hb
    _ ≤ ‖b p‖ + ‖b r‖ := norm_sub_le (b p) (b r)
    _ ≤ _ := add_le_add le_rfl (pressureRestriction_norm_le X r)

private theorem coarse_norm_le (X : Submodule ℝ (StokesVelocity Ω))
    (p q : StokesPressure Ω) {C : ℝ} (hC : 0 ≤ C)
    (v : X) (hv : ‖v‖ ≤ C * ‖q‖) (hpair : ‖q‖ ^ 2 ≤ stokesPressureForm Ω q v) :
    ‖q‖ ≤ C * (‖(stokesPressureForm Ω p).comp X.subtypeL‖ +
      ‖stokesPressureForm Ω‖ * ‖p - q‖) := by
  let F := (stokesPressureForm Ω p).comp X.subtypeL
  let B := ‖stokesPressureForm Ω‖
  by_cases h : q = 0
  · simp only [h, norm_zero, sub_zero]
    positivity
  have hq : 0 < ‖q‖ := norm_pos_iff.mpr h
  have hsplit : stokesPressureForm Ω q v =
      F v - stokesPressureForm Ω (p - q) v := by
    simp only [F, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, map_sub,
      sub_apply, sub_sub_cancel]
  have hp : F v ≤ ‖F‖ * ‖v‖ := (le_abs_self _).trans (F.le_opNorm v)
  have hr : -stokesPressureForm Ω (p - q) v ≤ (B * ‖p - q‖) * ‖v‖ :=
    (neg_le_abs _).trans ((stokesPressureForm Ω).le_opNorm₂ _ (v : StokesVelocity Ω))
  have hbound : ‖q‖ ^ 2 ≤ C * (‖F‖ + B * ‖p - q‖) * ‖q‖ := by
    calc
      _ ≤ stokesPressureForm Ω q v := hpair
      _ ≤ (‖F‖ + B * ‖p - q‖) * ‖v‖ := by rw [hsplit, add_mul]; linarith only [hp, hr]
      _ ≤ (‖F‖ + B * ‖p - q‖) * (C * ‖q‖) :=
        mul_le_mul_of_nonneg_left hv (by dsimp only [B]; positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ hq
  simpa only [pow_two] using hbound

/-- The internal midpoint moments control the L² fine-cell fluctuation
about the macroelement means. The same estimate works for every partition
with the fixed four-cell reference incidence. -/
theorem stokesRectDiscontinuous_macroDeviation_le
    {I J : Type*} [Fintype I] [Fintype J]
    {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
    (A : StokesRectangleMacroelementPartition (J := J) M R)
    (refs : ∀ j, StokesRectangleMacroelementReference (id : Fin 4 → Fin 4) (fun a => a + 1) A j)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ α γ : ℝ} (hρ : 1 ≤ ρ) (hα : 0 < α) (hγ : 0 < γ)
    (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (hcoer : ∀ v ∈ stokesZeroBoundaryVelocity Ω,
      α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (hlocal : ∀ (j : J) (c : I → ℝ),
      (∑ i ∈ stokesRectangleMacroelementCells A j,
          ((M.cells i).width * (M.cells i).height) * c i) = 0 →
        γ * (∑ i ∈ stokesRectangleMacroelementCells A j,
          ((M.cells i).width * (M.cells i).height) * c i ^ 2) ≤
          stokesRectangleMacroelementMeanArea A j *
            ∑ e : ↥(A.internal j), stokesRectanglePZeroJump A c j e ^ 2)
    (c : I → ℝ) :
    let p := stokesRectanglePZeroExpansion M c
    ‖p - stokesRectangleMacroelementProjection A p‖ ≤
      Real.sqrt (((144 * ρ ^ 9) / α) / γ) *
        ‖(stokesPressureForm Ω p).comp (stokesRectangleQ2VelocitySpace M).subtypeL‖ := by
  dsimp only
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  let p := stokesRectanglePZeroExpansion M c
  have hp : p ∈ LinearMap.range (stokesRectanglePZeroExpansion M) := ⟨c, rfl⟩
  have hfl := stokesRectangleMacroelementPressureForm_controls_fluctuation A
    (zero_le_one : (0 : ℝ) ≤ 1) hlocal hp
  rw [one_mul] at hfl
  have hform : stokesRectangleMacroelementPressureForm A 1 p p =
      stokesRectangleMacroelementJump A 1 c c :=
    stokesRectangleMacroelementPressureForm_expansion A 1 c c
  rw [hform] at hfl
  have hs := hfl.trans (stokesRectDiscontinuous_edgeMoment_bound A refs hreg hρ hα ha hcoer c)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hE : 0 ≤ ((144 * ρ ^ 9) / α) / γ := by positivity
  rw [mul_pow, Real.sq_sqrt hE, div_mul_eq_mul_div, le_div_iff₀ hγ, mul_comm _ γ]
  exact hs

set_option maxHeartbeats 5500000 in
-- The coarse test specializes a bounded-domain transfer with several subtype carriers.
/-- The macroelement argument of (3.126)–(3.129) in [elman2014finite] for the
actual fitted rectangular Q₂–P₋₁ method. A fixed continuous divergence
bound, shape bound, and physical four-cell macroelement configuration give
a positive inf–sup constant uniform in the fine mesh and its partition. -/
theorem stokesRectDiscontinuousMeshStability
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ L : ℝ} (hρ : 1 ≤ ρ) (hL : 0 ≤ L)
    (hdiv : ∀ q : stokesMeanZeroPressure Ω, ∃ u : stokesZeroBoundaryVelocity Ω,
      ‖u‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) u) :
    ∃ β > 0, ∀ {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J] [Nonempty I]
      {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
      (A : StokesRectangleMacroelementPartition (J := J) M R)
      (_nodes : StokesRectangleMacroelementNodes A)
      (_refs : ∀ j,
        StokesRectangleMacroelementReference (id : Fin 4 → Fin 4) (fun a => a + 1) A j)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (_hh : M.meshSize ≤ 1)
      (p : stokesRectanglePMinusOneMeanZero M),
      β * ‖p‖ ≤
        ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp
          (stokesRectangleQ2VelocitySpace M).subtypeL‖ := by
  obtain ⟨rad, hrad, hdom⟩ := hbounded.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hrad.le hdom
  obtain ⟨γ, hγ, hgraph⟩ := exists_stokesRectangleMacroelement_reference_coercivity
    (id : Fin 4 → Fin 4) (fun a => a + 1) q1p0FourCellGraph_connected
  obtain ⟨C, hC, hCoarse⟩ :=
    exists_stokesRectangle_coarseDivergenceTest_of_macroelement_nodes ρ L hρ hL
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  let B := ‖stokesPressureForm Ω‖
  let S := Real.sqrt (((81 / 32) * ρ) * (2 * ((256 / 45) * ρ) / α))
  let E := Real.sqrt (((144 * ρ ^ 9) / α) / γ)
  let K := S + E * (1 + B * S)
  let T := C + (1 + C * B) * K + 1
  have hT : 0 < T := by dsimp only [T, K, E, S, B]; positivity
  refine ⟨T⁻¹, inv_pos.mpr hT, ?_⟩
  intro I J _ _ _ _ M R A nodes refs ha hh q
  classical
  let X := stokesRectangleQ2VelocitySpace M
  let p : StokesPressure Ω := q
  let D (w : StokesPressure Ω) := ‖(stokesPressureForm Ω w).comp X.subtypeL‖
  let f := stokesRectanglePZeroProjection M p
  let g := stokesRectangleMacroelementProjection A f
  have hD₀ (w : StokesPressure Ω) : 0 ≤ D w := norm_nonneg _
  have hg₁ : ‖p - f‖ ≤ S * D p :=
    stokesRectDiscontinuous_centerMoment_bound M hρ hα ha hcoer p q.property.1
  have hp : p ∈ LinearMap.range (stokesRectPhysicalPressureExpansion M) := by
    rw [stokesRectPhysicalPressureExpansion_range M]
    exact q.property.1
  obtain ⟨c, hc⟩ := hp
  have hf : f = stokesRectanglePZeroExpansion M (fun i => c i 0) := by
    change stokesRectanglePZeroProjection M p = _
    rw [← hc, stokesRectPhysicalPressureExpansion_pzeroProjection]
  have hfg : ‖f - g‖ ≤ E * D f := by
    simpa only [g, E, D, hf] using stokesRectDiscontinuous_macroDeviation_le A refs hreg
      hρ hα hγ ha hcoer (fun j => hgraph A j (refs j)) (fun i => c i 0)
  have hDf : D f ≤ (1 + B * S) * D p := by
    have h := pressureRestriction_sub_le X p (p - f)
    rw [sub_sub_cancel] at h
    calc
      _ ≤ D p + B * ‖p - f‖ := h
      _ ≤ D p + B * (S * D p) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hg₁ (norm_nonneg _))
      _ = _ := by ring
  have hpg : ‖p - g‖ ≤ K * D p := by
    calc
      _ = ‖(p - f) + (f - g)‖ := congrArg norm (by abel)
      _ ≤ ‖p - f‖ + ‖f - g‖ := norm_add_le _ _
      _ ≤ S * D p + E * ((1 + B * S) * D p) :=
        add_le_add hg₁ (hfg.trans (mul_le_mul_of_nonneg_left hDf (Real.sqrt_nonneg _)))
      _ = _ := by ring
  let F : stokesRectanglePZeroMeanZero M :=
    ⟨f, stokesRectanglePZeroProjection_mem_meanZero M R q.property.2⟩
  let hI := M.triangulation.interiorEdgesSubset_of_regularOpen hreg
  have hfrontier : frontier (Ω : Set V) =
      M.essentialSides (poissonRectangleDirichletSides M R) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      M.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  have hsmooth (u : stokesZeroBoundaryVelocity Ω)
      (hu : u ∈ stokesSmoothZeroBoundaryVelocities Ω) :
      ∃ F : Fin 2 → V → ℝ, (∀ a, ContDiff ℝ 1 (F a)) ∧
        (∀ a, fn ((u : StokesVelocity Ω) a) =ᵐ[volume.restrict (Ω : Set V)] F a) ∧
        ∀ a e, e ∈ poissonRectangleDirichletSides M R →
          EqOn (F a) 0 ((M.cells e.1).edge e.2) := by
    obtain ⟨F, hC, hrep, hz⟩ := stokesSmoothZeroBoundaryVelocities_hasRepresentative Ω u hu
    refine ⟨F, hC, hrep, ?_⟩
    intro a e he x hx
    apply hz a
    rw [hfrontier]
    exact mem_iUnion₂.mpr ⟨e, he, hx⟩
  obtain ⟨v, hv, hpair⟩ := hCoarse A nodes refs ha hh (stokesZeroBoundaryVelocity Ω) X
    (M.triangulation.traceFamily hI) (fun _ w => stokesRectangleQ1VelocityTestSpace_le_q2 M R
      hI hfrontier.le w) (stokesSmoothZeroBoundaryVelocities Ω)
    (dense_stokesSmoothZeroBoundaryVelocities Ω) hsmooth hdiv F
  have hc₂ : ‖g‖ ≤ C * (D p + B * ‖p - g‖) :=
    coarse_norm_le X p g hC.le v hv hpair
  have hP : ‖p‖ ≤ T * D p := by
    calc
      _ = ‖(p - g) + g‖ := congrArg norm (sub_add_cancel p g).symm
      _ ≤ ‖p - g‖ + ‖g‖ := norm_add_le _ _
      _ ≤ K * D p + C * (D p + B * (K * D p)) :=
        add_le_add hpg (hc₂.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpg (norm_nonneg _))) hC.le))
      _ = (C + (1 + C * B) * K) * D p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hD₀ p)
  change T⁻¹ * ‖p‖ ≤ D p
  rwa [inv_mul_eq_div, div_le_iff₀ hT, mul_comm]

end

end ElmanSilvesterWathen.Chapter03
