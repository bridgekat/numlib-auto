/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1ProjectionPressure
import NumlibSurface.ElmanSilvesterWathen.Chapter03.LocallyWeightedProjectionStability

/-!
# Full-pressure projection stability for fitted rectangular outlet spaces

The enclosed Q₁ test space controls the mean-free part of the pressure.
A uniformly bounded conforming Q₁ velocity with positive outward flux
controls the constant. The cell-average projection acts on the full
pressure space of (3.135) of [elman2014finite].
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

private theorem pressure_constant_eq_zero_on_enclosed (v : X₀) :
    stokesPressureForm Ω c (v : U) = 0 := by
  exact (mem_stokesMeanZeroPressure_iff_inner Ω _).mp
    (stokesDivergence_mem_meanZero_of_zeroBoundary v)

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
  obtain ⟨a, ha₀, d, hd₀, htest⟩ :=
    exists_lemma_3_15_dual_norm_locally_weighted ρ L r (zero_le_one.trans hρ) hL hr
  obtain ⟨D, hD, hinv⟩ := exists_stokesRectangleQ1Projection_inverse_locally_weighted
  let qFactor := (1 + d * (D * ρ)) / a
  have hqFactor : 0 < qFactor := by dsimp [qFactor]; positivity
  let Bnorm := ‖stokesPressureForm Ω‖
  let F := qFactor + ‖c‖ * (K / δ) * (1 + Bnorm * qFactor)
  have hF : 0 < F := by dsimp [F, Bnorm]; positivity
  refine ⟨F⁻¹, inv_pos.mpr hF, ?_⟩
  intro I _ N S ha hflux p
  let X := stokesRectangleQ1MixedTestSpace N T Γ
  let hI := N.triangulation.interiorEdgesSubset_of_regularOpen hreg
  let Y := stokesRectangleQ1VelocityTestSpace N S hI
  have hcover : frontier (Ω : Set V) ⊆
      N.essentialSides (poissonRectangleDirichletSides N S) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      N.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  have hY : Y ≤ X := stokesRectangleQ1VelocityTestSpace_le_mixed N S hI hcover T Γ
  have hy0 : Y ≤ X₀ := stokesRectangleQ1VelocityTestSpace_le_zeroBoundary N S hI hcover
  let t := ⟪c, (p : P)⟫_ℝ / ⟪c, c⟫_ℝ
  let z := stokesPressureMeanZeroProjection Ω (p : P)
  have hz : z = (p : P) - t • c := rfl
  have hQc : c ∈ stokesRectangleQ1PressureSpace N := stokesConstantPressure_mem_rectangleQ1 N
  have hQz : z ∈ stokesRectangleQ1PressureSpace N := hz ▸
    (show (p : P) - t • c ∈ stokesRectangleQ1PressureSpace N from
      (stokesRectangleQ1PressureSpace N).sub_mem p.property
        ((stokesRectangleQ1PressureSpace N).smul_mem t hQc))
  have hz₀ := stokesPressureMeanZeroProjection_mem Ω (p : P)
  let G := (stokesPressureForm Ω (p : P)).comp X.subtypeL
  let g := ‖stokesRectanglePressureFluctuation N (p : P)‖
  let E := ‖G‖ + g
  have hg : 0 ≤ g := norm_nonneg _
  have hE : 0 ≤ E := add_nonneg (norm_nonneg _) hg
  have hfl : stokesRectanglePressureFluctuation N z =
      stokesRectanglePressureFluctuation N (p : P) := by
    rw [hz, map_sub, map_smul, stokesRectanglePressureFluctuation_constant, smul_zero, sub_zero]
  obtain ⟨s, hs, hsZ⟩ := hQz
  have hsZ' : weakDeriv s 0 = z := hsZ
  have hinf := htest N S hI Y le_rfl hcover ha hΩ hdiv s (hsZ'.symm ▸ hz₀)
  have hw := hinv N ⟨s, hs⟩ hρ ha
  change stokesRectangleWeightedPressureGradient N s ≤ D * ρ *
    ‖stokesRectanglePressureFluctuation N (weakDeriv s 0)‖ at hw
  rw [hsZ', hfl] at hw
  rw [hsZ'] at hinf
  have hGy : ‖(stokesPressureForm Ω z).comp Y.subtypeL‖ ≤ ‖G‖ := by
    apply opNorm_le_bound _ (norm_nonneg G)
    intro v
    change ‖stokesPressureForm Ω z v‖ ≤ ‖G‖ * ‖v‖
    have h0 : stokesPressureForm Ω c (v : U) = 0 :=
      pressure_constant_eq_zero_on_enclosed ⟨(v : U), hy0 v.property⟩
    rw [hz, map_sub, sub_apply, map_smul, smul_apply, h0, smul_zero, sub_zero]
    exact G.le_opNorm (Submodule.inclusion hY v)
  have hzNorm : ‖z‖ ≤ qFactor * E := by
    have h1 := hinf.trans hGy
    have h2 := mul_le_mul_of_nonneg_left hw hd₀.le
    change d * stokesRectangleWeightedPressureGradient N s ≤ d * (D * ρ * g) at h2
    have h3 := mul_nonneg (mul_nonneg hd₀.le (mul_nonneg hD.le (zero_le_one.trans hρ)))
      (norm_nonneg G)
    change ‖z‖ ≤ ((1 + d * (D * ρ)) / a) * E
    rw [div_mul_eq_mul_div, le_div_iff₀ ha₀]
    dsimp only [E]
    nlinarith only [h1, h2, h3, hg]
  obtain ⟨w, hwN, hwF⟩ := hflux
  have hwPair : δ ≤ ‖stokesPressureForm Ω c (w : U)‖ := by
    rw [stokesPressureForm_one_eq_boundaryFlux Ω B T c (memLp_const (1 : ℝ)).coeFn_toLp]
    exact hwF.trans (le_abs_self _)
  have htSplit : t • c = (p : P) - z := by rw [hz, sub_sub_cancel]
  have htNorm : ‖t‖ ≤ (K / δ) * (1 + Bnorm * qFactor) * E := by
    have hb : ‖t‖ * δ ≤ (‖G‖ + Bnorm * ‖z‖) * K := calc
      _ ≤ ‖t‖ * ‖stokesPressureForm Ω c (w : U)‖ :=
        mul_le_mul_of_nonneg_left hwPair (norm_nonneg _)
      _ = ‖stokesPressureForm Ω (t • c) (w : U)‖ := by
        rw [map_smul, smul_apply, smul_eq_mul, norm_mul]
      _ ≤ ‖G w‖ + ‖stokesPressureForm Ω z (w : U)‖ := by
        rw [htSplit, map_sub, sub_apply]
        exact norm_sub_le _ _
      _ ≤ ‖G‖ * ‖w‖ + (Bnorm * ‖z‖) * ‖w‖ :=
        add_le_add (G.le_opNorm w) ((stokesPressureForm Ω).le_opNorm₂ z (w : U))
      _ = (‖G‖ + Bnorm * ‖z‖) * ‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hwN (by dsimp only [Bnorm]; positivity)
    have hf := hb.trans (mul_le_mul_of_nonneg_right
      (add_le_add (le_add_of_nonneg_right hg)
        (mul_le_mul_of_nonneg_left hzNorm (by dsimp only [Bnorm]; positivity))) hK)
    convert (le_div_iff₀ hδ).mpr hf using 1
    ring
  have hpNorm : ‖p‖ ≤ F * E := by
    change ‖(p : P)‖ ≤ _
    calc
      _ = ‖z + t • c‖ := congrArg norm (by rw [htSplit, add_sub_cancel])
      _ ≤ ‖z‖ + ‖t • c‖ := norm_add_le _ _
      _ ≤ qFactor * E + ‖c‖ * ((K / δ) * (1 + Bnorm * qFactor) * E) := by
        rw [norm_smul, mul_comm ‖t‖]
        exact add_le_add hzNorm (mul_le_mul_of_nonneg_left htNorm (norm_nonneg _))
      _ = F * E := by dsimp only [F]; ring
  change F⁻¹ * ‖p‖ ≤ ‖G‖ + Real.sqrt (stokesRectanglePressureProjectionForm N p p)
  rw [stokesRectanglePressureProjectionForm_self]
  change F⁻¹ * ‖p‖ ≤ ‖G‖ + Real.sqrt (g ^ 2)
  rw [Real.sqrt_sq hg, ← show E = ‖G‖ + g from rfl, inv_mul_eq_div, div_le_iff₀ hF, mul_comm]
  exact hpNorm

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
