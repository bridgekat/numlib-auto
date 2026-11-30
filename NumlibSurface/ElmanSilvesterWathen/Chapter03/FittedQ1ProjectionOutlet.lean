/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1ProjectionPressure
import NumlibSurface.ElmanSilvesterWathen.Chapter03.LocallyWeightedProjectionStability

/-!
# Elman, Silvester and Wathen, Chapter 3: Full-pressure projection stability for fitted rectangular outlet spaces

The enclosed Q₁ test space controls the mean-free part of the pressure. A uniformly bounded
conforming Q₁ velocity with positive outward flux controls the constant. The cell-average projection
acts on the full pressure space of (3.135) of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 ContinuousLinearMap MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
variable {Ω : Opens V}

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "X₀" => stokesZeroBoundaryVelocity Ω

/-- The assembled Q₁ velocity space subject to homogeneous essential trace. -/
def stokesRectangleQ1MixedTestSpace {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
    {B : BoundaryData Ω} (T : B.TraceFamily) (Γ : Set V) : Submodule ℝ U where
  carrier := {v | (∀ a, v a ∈ M.q1Space) ∧ stokesBoundaryTrace Ω T Γ v = 0}
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, map_zero _⟩
  add_mem' hu hv := ⟨fun a => Submodule.add_mem _ (hu.1 a) (hv.1 a), by
    rw [map_add, hu.2, hv.2, add_zero]⟩
  smul_mem' c _ hu := ⟨fun a => Submodule.smul_mem _ c (hu.1 a), by
    rw [map_smul, hu.2, smul_zero]⟩

/-- Enclosed conforming Q₁ velocities embed in each mixed essential trace
space once the exterior sides cover the frontier. -/
theorem stokesRectangleQ1VelocityTestSpace_le_mixed {I : Type*} [Fintype I]
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (hI : M.triangulation.InteriorEdgesSubset)
    (hcover : frontier (Ω : Set V) ⊆ M.essentialSides (poissonRectangleDirichletSides M R))
    {B : BoundaryData Ω} (T : B.TraceFamily) (Γ : Set V) :
    stokesRectangleQ1VelocityTestSpace M R hI ≤ stokesRectangleQ1MixedTestSpace M T Γ :=
  fun _ hv => ⟨fun a => (hv a).1,
    stokesZeroBoundaryVelocity_le_ker_trace Ω T Γ
      (stokesRectangleQ1VelocityTestSpace_le_zeroBoundary M R hI hcover hv)⟩

variable [IsFiniteMeasure (volume.restrict (Ω : Set V))]

local notation "c" => stokesConstantPressure Ω
local notation "Q₀" => stokesMeanZeroPressure Ω

set_option maxHeartbeats 3500000 in
-- The constant mode is tested by the physical flux of a velocity in the subspace.
/-- A positive outward flux test controls the full pressure by its
volume mean-free part and its restricted divergence dual norm. -/
theorem stokesPressure_norm_le_meanFree_add_flux
    {B : BoundaryData Ω} (T : B.TraceFamily) {X : Submodule ℝ U}
    {K δ : ℝ} (hδ : 0 < δ) (w : X)
    (hwN : ‖w‖ ≤ K) (hwF : δ ≤ stokesBoundaryFlux Ω B T (w : U)) (p : P) :
    let z := stokesPressureMeanZeroProjection Ω p
    let G := (stokesPressureForm Ω p).comp X.subtypeL
    ‖p‖ ≤ ‖z‖ + (‖c‖ * (K / δ)) * (‖G‖ + ‖stokesPressureForm Ω‖ * ‖z‖) := by
  intro z G
  let F := stokesPressureForm Ω
  let t := ⟪c, p⟫_ℝ / ⟪c, c⟫_ℝ
  have hz : z = p - t • c := rfl
  have hsplit : t • c = p - z := by rw [hz, sub_sub_cancel]
  have hw : δ ≤ ‖F c (w : U)‖ := by
    change δ ≤ ‖stokesPressureForm Ω c (w : U)‖
    rw [stokesPressureForm_one_eq_boundaryFlux Ω B T c (memLp_const (1 : ℝ)).coeFn_toLp]
    exact hwF.trans (le_abs_self _)
  have ht : ‖t‖ ≤ (K / δ) * (‖G‖ + ‖F‖ * ‖z‖) := by
    have hb : ‖t‖ * δ ≤ (‖G‖ + ‖F‖ * ‖z‖) * K := calc
      _ ≤ ‖t‖ * ‖F c (w : U)‖ := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _ = ‖F (t • c) (w : U)‖ := by rw [map_smul, smul_apply, smul_eq_mul, norm_mul]
      _ ≤ ‖G w‖ + ‖F z (w : U)‖ := by
        rw [hsplit, map_sub, sub_apply]
        exact norm_sub_le _ _
      _ ≤ ‖G‖ * ‖w‖ + (‖F‖ * ‖z‖) * ‖w‖ :=
        add_le_add (G.le_opNorm w) (F.le_opNorm₂ z (w : U))
      _ = (‖G‖ + ‖F‖ * ‖z‖) * ‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hwN (by positivity)
    convert (le_div_iff₀ hδ).mpr hb using 1
    ring
  calc
    _ = ‖z + t • c‖ := congrArg norm (by rw [hsplit, add_sub_cancel])
    _ ≤ ‖z‖ + ‖t • c‖ := norm_add_le _ _
    _ ≤ ‖z‖ + ‖c‖ * ((K / δ) * (‖G‖ + ‖F‖ * ‖z‖)) := by
      rw [norm_smul, mul_comm ‖t‖]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    _ = _ := by ring

set_option maxHeartbeats 5500000 in
-- The mean-free test is enclosed and the constant test uses the physical mixed trace.
/-- The mixed weak inf–sup estimate with the locally weighted pressure
defect. The constant is fixed by the aspect bound and the common norm
and flux bounds of the mixed tests. Every weak H¹ pressure is allowed. -/
theorem exists_lemma_3_15_mixed_dual_norm_locally_weighted_of_flux
    {B : BoundaryData Ω} (T : B.TraceFamily) (Γ : Set V)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ L r K δ : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hdiv : ∀ p : Q₀, ∃ u : X₀, ‖u‖ ≤ L * ‖p‖ ∧
      ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : P) u) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
      (_S : PoissonRectangleSideRefinement M), (∀ i, (M.cells i).aspect ≤ ρ) →
      (∃ w : stokesRectangleQ1MixedTestSpace M T Γ,
        ‖w‖ ≤ K ∧ δ ≤ stokesBoundaryFlux Ω B T (w : U)) →
      ∀ p : SobolevEuclidean 2 1 2 Ω,
        c₁ * ‖weakDeriv p 0‖ - c₂ * stokesRectangleWeightedPressureGradient M p ≤
          ‖(stokesPressureForm Ω (weakDeriv p 0)).comp
            (stokesRectangleQ1MixedTestSpace M T Γ).subtypeL‖ := by
  obtain ⟨a, ha, d, hd, hmean⟩ :=
    exists_lemma_3_15_meanFree_dual_norm_locally_weighted ρ L r hρ hL hr
  let A := (1 + d) / a
  have hA : 0 < A := div_pos (add_pos zero_lt_one hd) ha
  let J := ‖c‖ * (K / δ)
  have hJ : 0 ≤ J := mul_nonneg (norm_nonneg _) (div_nonneg hK hδ.le)
  let F := stokesPressureForm Ω
  let D := A + J * (1 + ‖F‖ * A)
  have hD : 0 < D := add_pos_of_pos_of_nonneg hA (mul_nonneg hJ
    (add_nonneg zero_le_one (mul_nonneg (norm_nonneg _) hA.le)))
  refine ⟨D⁻¹, inv_pos.mpr hD, 1, zero_lt_one, ?_⟩
  intro I _ M S hshape hflux p
  let X := stokesRectangleQ1MixedTestSpace M T Γ
  let hI := M.triangulation.interiorEdgesSubset_of_regularOpen hreg
  have hcover : frontier (Ω : Set V) ⊆
      M.essentialSides (poissonRectangleDirichletSides M S) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      M.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  have hY : stokesRectangleQ1VelocityTestSpace M S hI ≤ X :=
    stokesRectangleQ1VelocityTestSpace_le_mixed M S hI hcover T Γ
  let p₀ := weakDeriv p 0
  let z := stokesPressureMeanZeroProjection Ω p₀
  let G := (stokesPressureForm Ω p₀).comp X.subtypeL
  let W := stokesRectangleWeightedPressureGradient M p
  let E := ‖G‖ + W
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hG : ‖G‖ ≤ E := le_add_of_nonneg_right hW
  have hq := hmean M S hI X hY hcover hshape hΩ hdiv p
  change a * ‖z‖ - d * W ≤ ‖G‖ at hq
  have hz : ‖z‖ ≤ A * E := by
    change ‖z‖ ≤ ((1 + d) / a) * E
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm ‖z‖]
    dsimp only [E]
    nlinarith only [hq, hW, mul_nonneg hd.le (norm_nonneg G)]
  obtain ⟨w, hwN, hwF⟩ := hflux
  have hb : ‖p₀‖ ≤ ‖z‖ + J * (‖G‖ + ‖F‖ * ‖z‖) :=
    stokesPressure_norm_le_meanFree_add_flux T hδ w hwN hwF p₀
  have hp : ‖p₀‖ ≤ D * E := calc
    _ ≤ A * E + J * (E + ‖F‖ * (A * E)) :=
      hb.trans (add_le_add hz (mul_le_mul_of_nonneg_left
        (add_le_add hG (mul_le_mul_of_nonneg_left hz (norm_nonneg F))) hJ))
    _ = _ := by dsimp only [D]; ring
  change D⁻¹ * ‖p₀‖ - 1 * W ≤ ‖G‖
  have hp' : ‖p₀‖ / D ≤ E := (div_le_iff₀ hD).mpr (hp.trans_eq (mul_comm D E))
  rw [inv_mul_eq_div, one_mul]
  dsimp only [E] at hp'
  linarith only [hp']

set_option maxHeartbeats 7500000 in
-- The enclosed pressure estimate is transferred between two different velocity subtypes.
/-- The full conforming pressure is controlled by the restricted divergence
and the physical projection fluctuation. Each mixed discrete space supplies
a velocity with bounded Sobolev norm and a common positive outward flux.
The pressure bound is chosen before the mesh. -/
theorem exists_stokesRectangleQ1Projection_fullPressureControl_uniform_of_flux
    {B : BoundaryData Ω} (T : B.TraceFamily) (Γ : Set V)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ L r K δ : ℝ} (hρ : 1 ≤ ρ)
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r)
    (hK : 0 ≤ K) (hδ : 0 < δ)
    (hdiv : ∀ p : Q₀, ∃ u : X₀, ‖u‖ ≤ L * ‖p‖ ∧
      ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : P) u) :
    ∃ β > 0, ∀ {I : Type*} [Fintype I] (N : PoissonRectangleQ1Mesh Ω I)
      (_S : PoissonRectangleSideRefinement N), (∀ i, (N.cells i).aspect ≤ ρ) →
      (∃ w : stokesRectangleQ1MixedTestSpace N T Γ,
        ‖w‖ ≤ K ∧ δ ≤ stokesBoundaryFlux Ω B T (w : U)) →
      ∀ p : stokesRectangleQ1PressureSpace N,
        β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : P)).comp
          (stokesRectangleQ1MixedTestSpace N T Γ).subtypeL‖ +
            Real.sqrt (stokesRectanglePressureProjectionForm N p p) := by
  obtain ⟨a, ha, d, hd, hweak⟩ :=
    exists_lemma_3_15_mixed_dual_norm_locally_weighted_of_flux T Γ hreg
      (zero_le_one.trans hρ) hL hr hΩ hK hδ hdiv
  obtain ⟨D, hD, hinv⟩ := exists_stokesRectangleQ1Projection_inverse_locally_weighted
  let A := D * ρ
  have hA : 0 ≤ A := mul_nonneg hD.le (zero_le_one.trans hρ)
  let C := 1 + d * A
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hd.le hA)
  refine ⟨a / C, div_pos ha hC, ?_⟩
  intro I _ N S hshape hflux p
  let X := stokesRectangleQ1MixedTestSpace N T Γ
  let F := (stokesPressureForm Ω (p : P)).comp X.subtypeL
  let W := ‖stokesRectanglePressureFluctuation N (p : P)‖
  obtain ⟨s, hs, hs₀⟩ := p.property
  have hsval : weakDeriv s 0 = (p : P) := hs₀
  have hgrad := hinv N ⟨s, hs⟩ hρ hshape
  change stokesRectangleWeightedPressureGradient N s ≤
    A * ‖stokesRectanglePressureFluctuation N (weakDeriv s 0)‖ at hgrad
  rw [hsval] at hgrad
  have hdual := hweak N S hshape hflux s
  rw [hsval] at hdual
  change a * ‖p‖ - d * stokesRectangleWeightedPressureGradient N s ≤ ‖F‖ at hdual
  have hgrad' : d * stokesRectangleWeightedPressureGradient N s ≤ d * (A * W) :=
    mul_le_mul_of_nonneg_left hgrad hd.le
  have hb : a * ‖p‖ ≤ C * (‖F‖ + W) := by
    dsimp only [C]
    nlinarith only [hdual, hgrad', mul_nonneg (mul_nonneg hd.le hA) (norm_nonneg F),
      show 0 ≤ W from norm_nonneg _]
  rw [stokesRectanglePressureProjectionForm_self]
  change (a / C) * ‖p‖ ≤ ‖F‖ + Real.sqrt (W ^ 2)
  rw [Real.sqrt_sq (norm_nonneg _), div_mul_eq_mul_div, div_le_iff₀ hC]
  exact hb.trans_eq (mul_comm _ _)

set_option maxHeartbeats 2400000 in
-- Specialization elaborates the family of discrete pressure subtypes.
/-- Full-pressure control on a fitted family with a common physical flux bound. -/
theorem exists_stokesRectangleQ1Projection_fullPressureControl_of_flux
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (M : ∀ k, PoissonRectangleQ1Mesh Ω (ι k)) (R : ∀ k, PoissonRectangleSideRefinement (M k))
    {B : BoundaryData Ω} (T : B.TraceFamily) (Γ : Set V)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ L r K δ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ k i, ((M k).cells i).aspect ≤ ρ)
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r)
    (hK : 0 ≤ K) (hδ : 0 < δ)
    (hdiv : ∀ p : Q₀, ∃ u : X₀, ‖u‖ ≤ L * ‖p‖ ∧
      ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : P) u)
    (hflux : ∀ k, ∃ w : stokesRectangleQ1MixedTestSpace (M k) T Γ,
      ‖w‖ ≤ K ∧ δ ≤ stokesBoundaryFlux Ω B T (w : U)) :
    ∃ β > 0, ∀ k (p : stokesRectangleQ1PressureSpace (M k)),
      β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : P)).comp
        (stokesRectangleQ1MixedTestSpace (M k) T Γ).subtypeL‖ +
          Real.sqrt (stokesRectanglePressureProjectionForm (M k) p p) := by
  obtain ⟨β, hβ, hp⟩ := exists_stokesRectangleQ1Projection_fullPressureControl_uniform_of_flux
    T Γ hreg hρ hL hr hΩ hK hδ hdiv
  exact ⟨β, hβ, fun k => hp (M k) (R k) (ha k) (hflux k)⟩

set_option maxHeartbeats 9000000 in
-- The physical mixed form is the lifted sum-norm version of the three component forms.
/-- With coercive viscosity on the homogeneous essential trace space, a
uniform fitted Q₁ outlet flux test gives mixed B-stability on the full
pressure space of the projection-stabilized method. The stability constant
is uniform over all meshes meeting the same flux and aspect bounds. -/
theorem exists_stokesRectangleQ1Projection_mixed_bStable_uniform_of_flux
    {B : BoundaryData Ω} (T : B.TraceFamily) (Γ : Set V)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ L r K δ α : ℝ} (hρ : 1 ≤ ρ)
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r)
    (hK : 0 ≤ K) (hδ : 0 < δ) (hα : 0 < α)
    (hdiv : ∀ p : Q₀, ∃ u : X₀, ‖u‖ ≤ L * ‖p‖ ∧
      ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : P) u)
    (hcoer : ∀ u : (stokesBoundaryTrace Ω T Γ).ker, α * ‖u‖ ^ 2 ≤ stokesVelocityForm Ω u u) :
    ∃ γ > 0, ∀ {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
      (_R : PoissonRectangleSideRefinement M), (∀ i, (M.cells i).aspect ≤ ρ) →
      (∃ w : stokesRectangleQ1MixedTestSpace M T Γ,
        ‖w‖ ≤ K ∧ δ ≤ stokesBoundaryFlux Ω B T (w : U)) →
      let X := stokesRectangleQ1MixedTestSpace M T Γ
      let Q := stokesRectangleQ1PressureSpace M
      ∀ z : StokesDiscretePair Ω X Q,
        γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω X Q -
          stokesRectanglePressureProjectionPenalty M X Q) z‖ := by
  obtain ⟨β, hβ, hp⟩ := exists_stokesRectangleQ1Projection_fullPressureControl_uniform_of_flux
    T Γ hreg hρ hL hr hΩ hK hδ hdiv
  obtain ⟨γ, hγ, hstab⟩ := NonlinearGalerkin.exists_mixed_bStable_of_pressure_control
    hα hβ (norm_nonneg (stokesVelocityForm Ω))
  refine ⟨γ, hγ, ?_⟩
  intro I _ M R ha hflux X Q z
  let A := (stokesVelocityForm Ω).bilinearComp X.subtypeL X.subtypeL
  let D := (stokesPressureForm Ω).bilinearComp Q.subtypeL X.subtypeL
  let C := (stokesRectanglePressureProjectionForm M).bilinearComp
    Q.subtypeL Q.subtypeL
  have hA : ‖A‖ ≤ ‖stokesVelocityForm Ω‖ := by
    apply opNorm_le_bound _ (norm_nonneg _)
    intro u
    apply opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro v
    exact (stokesVelocityForm Ω).le_opNorm₂ (u : U) (v : U)
  have hC (p : Q) : 0 ≤ C p p := by
    change 0 ≤ stokesRectanglePressureProjectionForm M p p
    rw [stokesRectanglePressureProjectionForm_self]
    exact sq_nonneg _
  have hα' (u : X) : α * ‖u‖ ^ 2 ≤ A u u := by
    let v : (stokesBoundaryTrace Ω T Γ).ker := ⟨(u : U), u.property.2⟩
    exact hcoer v
  have hp' (p : Q) : β * ‖p‖ ≤ ‖D p‖ + Real.sqrt (C p p) := hp M R ha hflux p
  have hγz := hstab A D C hA hα' hC hp' z
  let e := (WithLp.prodContinuousLinearEquiv 1 ℝ X Q).toContinuousLinearMap
  have he : (NonlinearGalerkin.stabilizedMixedForm A D C).bilinearComp e e z =
      (stokesDiscreteMixedForm Ω X Q -
        stokesRectanglePressureProjectionPenalty M X Q) z := by
    apply ContinuousLinearMap.ext
    intro w
    change NonlinearGalerkin.stabilizedMixedForm A D C (z.fst, z.snd) (w.fst, w.snd) =
      stokesDiscreteMixedForm Ω X Q z w -
        stokesRectanglePressureProjectionPenalty M X Q z w
    rw [NonlinearGalerkin.stabilizedMixedForm_apply, stokesDiscreteMixedForm_apply,
      stokesMixedForms_apply]
    change A z.fst w.fst - D z.snd w.fst - D w.snd z.fst - C z.snd w.snd =
      A z.fst w.fst - D w.snd z.fst - D z.snd w.fst - C z.snd w.snd
    ring
  exact he ▸ hγz

set_option maxHeartbeats 3200000 in
-- Specialization elaborates both dependent mixed spaces.
/-- Mixed B-stability on a fitted family with a common physical flux bound. -/
theorem exists_stokesRectangleQ1Projection_mixed_bStable_of_flux
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (M : ∀ k, PoissonRectangleQ1Mesh Ω (ι k)) (R : ∀ k, PoissonRectangleSideRefinement (M k))
    {B : BoundaryData Ω} (T : B.TraceFamily) (Γ : Set V)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ L r K δ α : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ k i, ((M k).cells i).aspect ≤ ρ)
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r)
    (hK : 0 ≤ K) (hδ : 0 < δ) (hα : 0 < α)
    (hdiv : ∀ p : Q₀, ∃ u : X₀, ‖u‖ ≤ L * ‖p‖ ∧
      ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : P) u)
    (hcoer : ∀ u : (stokesBoundaryTrace Ω T Γ).ker, α * ‖u‖ ^ 2 ≤ stokesVelocityForm Ω u u)
    (hflux : ∀ k, ∃ w : stokesRectangleQ1MixedTestSpace (M k) T Γ,
      ‖w‖ ≤ K ∧ δ ≤ stokesBoundaryFlux Ω B T (w : U)) :
    let X (k : ℕ) := stokesRectangleQ1MixedTestSpace (M k) T Γ
    let Q (k : ℕ) := stokesRectangleQ1PressureSpace (M k)
    ∃ γ > 0, ∀ k (z : StokesDiscretePair Ω (X k) (Q k)),
      γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω (X k) (Q k) -
        stokesRectanglePressureProjectionPenalty (M k) (X k) (Q k)) z‖ := by
  obtain ⟨γ, hγ, hB⟩ := exists_stokesRectangleQ1Projection_mixed_bStable_uniform_of_flux
    T Γ hreg hρ hL hr hΩ hK hδ hα hdiv hcoer
  exact ⟨γ, hγ, fun k => hB (M k) (R k) (ha k) (hflux k)⟩

end
end ElmanSilvesterWathen.Chapter03
