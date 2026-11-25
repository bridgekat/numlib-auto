/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealNavierStokesFirstOrder
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealMeshDensity
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedContinuousStokes

/-! # Convergence of the enclosed ideally stabilized approximation -/

open ContinuousLinearMap Filter MeasureTheory Module SobolevMultiIndex TopologicalSpace
open scoped ENNReal Topology

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03
open scoped Chapter08
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Pair" => StokesDiscretePair Ω

set_option synthInstance.maxHeartbeats 220000 in
-- Elaborate the finite-dimensional mixed trial spaces.
set_option maxHeartbeats 11500000 in
-- The fitted geometry, trace, and mixed-space data are dependent on the level.
/-- **Proposition 8.8** at a fixed viscosity. Compactness of the physical
velocity embedding suffices for the enclosed ideally stabilized rate. -/
theorem proposition_8_8_enclosed_of_compact
    {r : ℝ} (hr : 0 ≤ r) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r)
    {B : BoundaryData Ω} (tr : B.TraceFamily) (E : NavierStokesL4Embedding Ω)
    (hK : IsCompactOperator E.toL4)
    (ℓ : U →L[ℝ] ℝ) {ν : ℝ} (hν : 0 < ν)
    (u : Fin 2 → SobolevEuclidean 2 2 2 Ω) (p : SobolevEuclidean 2 1 2 Ω)
    (hp : weakDeriv p 0 ∈ Q)
    (hexact : IsWeakNavierStokesForLoad Ω E (stokesBoundaryTrace Ω tr Set.univ) 0 ν ℓ
      (stokesVelocityOfH2 Ω u) (weakDeriv p 0))
    (hNewton : (scaledNavierStokesMixedJacobian Ω E X Q ν (stokesVelocityOfH2 Ω u)).IsInvertible)
    {L : ℝ} (hL : 0 ≤ L)
    (hdiv : ∀ q : Q, ∃ v : X,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : P) v)
    {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, LinearOrder (J n)] [∀ n, Nonempty (I n)]
    (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n)) (R : ∀ n, PoissonRectangleSideRefinement (M n))
    (A : ∀ n, StokesRectangleMacroelementPartition (J := J n) (M n) (R n))
    (G : ∀ n, StokesRectangleMacroelementGeometry (A n))
    (conn : ∀ n, StokesRectangleMacroelementConnectivity (G n))
    (refs : ∀ n (j : J n), StokesRectangleMacroelementReference
      (id : Fin 4 → Fin 4) (fun a => a + 1) (A n) j)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    (hh : ∀ n, (M n).meshSize ≤ 1)
    (hmesh : Tendsto (fun n => (M n).meshSize) atTop (𝓝 0))
    (Xh : ℕ → Submodule ℝ U) [∀ n, FiniteDimensional ℝ (Xh n)]
    (hX : ∀ n, Xh n ≤ X)
    (hmem : ∀ n (v : U),
      (∀ a, v a ∈ (M n).q1TestSpace tr (poissonRectangleDirichletSides (M n) (R n))) → v ∈ Xh n)
    (f : Fin 2 → V → ℝ)
    (hf : ∀ a, fn (u a) =ᵐ[volume.restrict (Ω : Set V)] f a)
    (hcont : ∀ a, ContinuousOn (f a) (closure (Ω : Set V)))
    (hz : ∀ a, Set.EqOn (f a) 0 (frontier (Ω : Set V))) :
    ∃ C > 0, ∀ᶠ n in atTop, ∃ y : Pair (Xh n) (stokesRectanglePZeroMeanZero (M n)),
      IsIdeallyStabilizedNavierStokes Ω E (Xh n) (stokesRectanglePZeroMeanZero (M n)) (A n)
        ν 0 ℓ y.fst (ν • y.snd) ∧
      stokesVelocityGradientNorm (stokesVelocityOfH2 Ω u - y.fst.val) +
        ‖weakDeriv p 0 - ν • (y.snd : P)‖ ≤ C * (M n).meshSize *
          (Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a)) + gradNorm p) := by
  let D := stokesSmoothZeroBoundaryVelocities Ω
  have hSides (n : ℕ) : (M n).essentialSides (poissonRectangleDirichletSides (M n) (R n)) ⊆
      frontier (Ω : Set V) :=
    poissonRectangleEssentialSides_subset_frontier (M n) (R n)
      (poissonRectangleDirichletSides (M n) (R n)) (fun e he => by
        simpa only [poissonRectangleDirichletSides, Finset.mem_filter, Finset.mem_univ, true_and]
          using he)
  have hSmooth : ∀ v ∈ D, ∃ g : Fin 2 → V → ℝ,
      (∀ a, ContDiff ℝ 1 (g a)) ∧
      (∀ a, fn ((v : U) a) =ᵐ[volume.restrict (Ω : Set V)] g a) ∧
      ∀ n a e, e ∈ poissonRectangleDirichletSides (M n) (R n) →
        Set.EqOn (g a) 0 (((M n).cells e.1).edge e.2) := by
    intro v hv
    obtain ⟨g, hg, hrep, h0⟩ := stokesSmoothZeroBoundaryVelocities_hasRepresentative Ω v hv
    exact ⟨g, hg, hrep, fun n a e he x hx => h0 a (hSides n (Set.mem_iUnion₂.mpr ⟨e, he, hx⟩))⟩
  obtain ⟨α, hα, hc⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr hΩ
  obtain ⟨γ, hγ, hB⟩ := exists_stokesRectangleIdeal_bStable_of_macroelement_nodes M R A
    (fun n => stokesRectangleMacroelementNodes_of_connectivity (G n) (conn n)) refs hρ ha hh
    X Xh tr hmem D (dense_stokesSmoothZeroBoundaryVelocities Ω) hSmooth hα hL
    (fun n v => hc (v : U) (hX n v.property)) hdiv
  have hcard (n : ℕ) (j : J n) : (stokesRectangleMacroelementCells (A n) j).card ≤ 4 := by
    have hcj := Fintype.card_congr (refs n j).cells
    simpa only [Fintype.card_fin, Fintype.card_coe] using hcj.ge
  have hbounded := Metric.isBounded_ball.subset hΩ
  have hU := tendsto_stokesRectangleZeroBoundaryVelocity_infDist M R hbounded Xh hX tr hmem
    hρ ha hh hmesh
  have hP := tendsto_stokesRectangleCoarseMeanZero_infDist M R hbounded A G hcard hmesh
  have hu : stokesVelocityOfH2 Ω u ∈ X := by
    intro a
    exact SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier ENNReal.ofNat_ne_top
      _ (hf a) (hcont a) (hz a)
  have hI (n : ℕ) : stokesRectangleQ1VelocityInterpolant (M n) f ∈ Xh n :=
    hmem n _ (fun a => stokesRectangleQ1VelocityInterpolant_component_mem_of_zero (M n) tr _ f
      (fun k => (hz k).mono (hSides n)) a)
  have hclosedQ : IsClosed (Q : Set P) := (innerSL ℝ (stokesConstantPressure Ω)).isClosed_ker
  let : CompleteSpace X := (isClosed_stokesZeroBoundaryVelocity Ω).completeSpace_coe
  let : CompleteSpace Q := hclosedQ.completeSpace_coe
  have hS := stokesZeroBoundaryMixedForm_isInvertible hr hΩ hL hdiv
  exact navierStokesIdealGalerkin_firstOrder E
    (stokesZeroBoundaryVelocity_le_ker_trace Ω tr Set.univ) ℓ hν u hu p hp hexact hK hS hNewton
    M R A G hcard Xh hX hU hP hγ hB hρ ha hh f hf hcont hI

set_option synthInstance.maxHeartbeats 220000 in
-- Elaborate the finite-dimensional mixed trial spaces.
set_option maxHeartbeats 11500000 in
-- The fitted geometry, trace, and mixed-space data are dependent on the level.
/-- **Proposition 8.8**, for enclosed homogeneous flow on a bounded
planar Sobolev extension domain. On the fitted rectangular family, the
geometric interior-node condition gives stability and mesh refinement
gives density. The physical pressure includes the viscosity scaling. -/
theorem proposition_8_8_enclosed
    {r : ℝ} (hr : 0 ≤ r) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r)
    (hExtend : IsSobolevExtensionDomainAll 2 Ω)
    {B : BoundaryData Ω} (tr : B.TraceFamily) (E : NavierStokesL4Embedding Ω)
    (ℓ : U →L[ℝ] ℝ) {ν : ℝ} (hν : 0 < ν)
    (u : Fin 2 → SobolevEuclidean 2 2 2 Ω) (p : SobolevEuclidean 2 1 2 Ω)
    (hp : weakDeriv p 0 ∈ Q)
    (hexact : IsWeakNavierStokesForLoad Ω E (stokesBoundaryTrace Ω tr Set.univ) 0 ν ℓ
      (stokesVelocityOfH2 Ω u) (weakDeriv p 0))
    (hNewton : (scaledNavierStokesMixedJacobian Ω E X Q ν (stokesVelocityOfH2 Ω u)).IsInvertible)
    {L : ℝ} (hL : 0 ≤ L)
    (hdiv : ∀ q : Q, ∃ v : X,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : P) v)
    {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, LinearOrder (J n)] [∀ n, Nonempty (I n)]
    (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n)) (R : ∀ n, PoissonRectangleSideRefinement (M n))
    (A : ∀ n, StokesRectangleMacroelementPartition (J := J n) (M n) (R n))
    (G : ∀ n, StokesRectangleMacroelementGeometry (A n))
    (conn : ∀ n, StokesRectangleMacroelementConnectivity (G n))
    (refs : ∀ n (j : J n), StokesRectangleMacroelementReference
      (id : Fin 4 → Fin 4) (fun a => a + 1) (A n) j)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    (hh : ∀ n, (M n).meshSize ≤ 1)
    (hmesh : Tendsto (fun n => (M n).meshSize) atTop (𝓝 0))
    (Xh : ℕ → Submodule ℝ U) [∀ n, FiniteDimensional ℝ (Xh n)]
    (hX : ∀ n, Xh n ≤ X)
    (hmem : ∀ n (v : U),
      (∀ a, v a ∈ (M n).q1TestSpace tr (poissonRectangleDirichletSides (M n) (R n))) → v ∈ Xh n)
    (f : Fin 2 → V → ℝ)
    (hf : ∀ a, fn (u a) =ᵐ[volume.restrict (Ω : Set V)] f a)
    (hcont : ∀ a, ContinuousOn (f a) (closure (Ω : Set V)))
    (hz : ∀ a, Set.EqOn (f a) 0 (frontier (Ω : Set V))) :
    ∃ C > 0, ∀ᶠ n in atTop, ∃ y : Pair (Xh n) (stokesRectanglePZeroMeanZero (M n)),
      IsIdeallyStabilizedNavierStokes Ω E (Xh n) (stokesRectanglePZeroMeanZero (M n)) (A n)
        ν 0 ℓ y.fst (ν • y.snd) ∧
      stokesVelocityGradientNorm (stokesVelocityOfH2 Ω u - y.fst.val) +
        ‖weakDeriv p 0 - ν • (y.snd : P)‖ ≤ C * (M n).meshSize *
          (Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a)) + gradNorm p) := by
  have hμ : volume (Ω : Set V) ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using
      (measure_lt_top (volume.restrict (Ω : Set V)) Set.univ).ne
  exact proposition_8_8_enclosed_of_compact hr hΩ tr E (E.isCompactOperator_two hExtend hμ)
    ℓ hν u p hp hexact hNewton hL hdiv M R A G conn refs hρ ha hh hmesh Xh hX hmem f hf hcont hz

end
end ElmanSilvesterWathen.Chapter08
