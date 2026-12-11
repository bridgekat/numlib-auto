/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FullPressureOutletStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2Q1Connected
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.EnclosedContinuousStokes
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.ProjectionPressureApproximation

/-!
# Elman, Silvester and Wathen, Chapter 3: Assembled mixed-boundary Taylor–Hood spaces

This module accompanies Chapter 3 of [elman2014finite]. The full physical continuous bilinear
pressure space, including the constant mode.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

variable {Ω : Opens V} {I : Type*}

/-- The full physical continuous bilinear pressure space, including the constant mode. -/
def stokesRectangleQ1PressureSpace (M : PoissonRectangleQ1Mesh Ω I) :
    Submodule ℝ (StokesPressure Ω) :=
  M.q1Space.map (fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume).toLinearMap

/-- The homogeneous relative to essential data velocity space has the actual
assembled tensor Q₂ carrier and the kernel of the physical essential trace. -/
def stokesRectangleQ2MixedTestSpace (M : PoissonRectangleQ1Mesh Ω I)
    {B : BoundaryData Ω} (T : B.TraceFamily) (Γ : Set V) :
    Submodule ℝ (StokesVelocity Ω) where
  carrier := {v | (∀ a, v a ∈ M.tensorSpace G₂) ∧ stokesBoundaryTrace Ω T Γ v = 0}
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, map_zero _⟩
  add_mem' hu hv := ⟨fun i => Submodule.add_mem _ (hu.1 i) (hv.1 i), by
    rw [map_add, hu.2, hv.2, add_zero]⟩
  smul_mem' c _ hu := ⟨fun i => Submodule.smul_mem _ c (hu.1 i), by
    rw [map_smul, hu.2, smul_zero]⟩

/-- The assembled velocity constraints consist of the componentwise nodal carrier
and the physical homogeneous essential trace. -/
theorem mem_stokesRectangleQ2MixedTestSpace (M : PoissonRectangleQ1Mesh Ω I)
    {B : BoundaryData Ω} (T : B.TraceFamily) (Γ : Set V) (v : StokesVelocity Ω) :
    v ∈ stokesRectangleQ2MixedTestSpace M T Γ ↔
      (∀ a, v a ∈ M.tensorSpace G₂) ∧ stokesBoundaryTrace Ω T Γ v = 0 :=
  Iff.rfl

/-- An enclosed assembled Q₂ velocity is a test for any essential boundary part. -/
theorem stokesRectangleQ2VelocitySpace_le_mixed (M : PoissonRectangleQ1Mesh Ω I)
    {B : BoundaryData Ω} (T : B.TraceFamily) (Γ : Set V) :
    stokesRectangleQ2VelocitySpace M ≤ stokesRectangleQ2MixedTestSpace M T Γ :=
  fun _ hv => ⟨fun a => (hv a).1,
    stokesZeroBoundaryVelocity_le_ker_trace Ω T Γ (fun a => (hv a).2)⟩

private theorem enclosedQ2_constant_pairing_zero (M : PoissonRectangleQ1Mesh Ω I)
    [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    {B : BoundaryData Ω} (T : B.TraceFamily)
    (v : stokesRectangleQ2VelocitySpace M) :
    stokesPressureForm Ω (stokesConstantPressure Ω) v = 0 := by
  change ⟪stokesConstantPressure Ω, stokesDivergence Ω (v : StokesVelocity Ω)⟫_ℝ = 0
  rw [stokesConstantPressure_inner]
  exact stokesDivergence_integral_eq_zero_of_fullTrace Ω T
    (stokesZeroBoundaryVelocity_le_ker_trace Ω T univ (fun a => (v.property a).2))

set_option maxHeartbeats 5000000 in
-- The two pressure spaces and the two trace constraints use the same ambient weak forms.
/-- A uniform outward flux test on each mixed fitted rectangular mesh extends
the enclosed Taylor–Hood bound to its full continuous pressure space.
The domain, essential trace, aspect bound and flux bounds are fixed before
the mesh is chosen. -/
theorem stokesRectQ2Q1MixedUniformInfSup_of_flux
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    {B : BoundaryData Ω} (T : B.TraceFamily) (Γ : Set V)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hconn : IsPreconnected (Ω : Set V)) {ρ L δ K : ℝ}
    (hρ : 1 ≤ ρ) (hL : 0 ≤ L) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hdiv : ∀ q : stokesMeanZeroPressure Ω, ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) v) :
    ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_R : PoissonRectangleSideRefinement M)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ),
      (∃ w : stokesRectangleQ2MixedTestSpace M T Γ,
        ‖w‖ ≤ K ∧ δ ≤ stokesBoundaryFlux Ω B T (w : StokesVelocity Ω)) →
      ∀ p : stokesRectangleQ1PressureSpace M,
        β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp
          (stokesRectangleQ2MixedTestSpace M T Γ).subtypeL‖ := by
  obtain ⟨β₀, hβ₀, hmean⟩ :=
    stokesRectQ2Q1UniformInfSup_connected Ω B.isBounded hreg hconn hρ hL hdiv
  obtain ⟨β, hβ, hb⟩ := stokesFullPressureInfSup_of_constantTest Ω hβ₀ hδ hK
  refine ⟨β, hβ, fun M R ha hw p => ?_⟩
  obtain ⟨w, hnorm, hflux⟩ := hw
  have hpair : stokesPressureForm Ω (stokesConstantPressure Ω) w =
      stokesBoundaryFlux Ω B T (w : StokesVelocity Ω) :=
    stokesPressureForm_one_eq_boundaryFlux Ω B T (stokesConstantPressure Ω)
      (memLp_const (1 : ℝ)).coeFn_toLp w
  refine hb (stokesRectangleQ2VelocitySpace M) (stokesRectangleQ2MixedTestSpace M T Γ)
    (stokesRectangleQ1PressureSpace M) (stokesRectangleQ2VelocitySpace_le_mixed M T Γ)
    (stokesConstantPressure_mem_rectangleQ1 M) (enclosedQ2_constant_pairing_zero M T)
    (hmean M R ha) w hnorm ?_ p
  rw [hpair, Real.norm_eq_abs]
  exact hflux.trans (le_abs_self _)

end
end ElmanSilvesterWathen.Chapter03
