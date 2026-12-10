/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.StokesFirstOrder
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementNodeGeometry
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesZeroBoundaryVelocity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularVelocityApproximation

/-!
# Elman, Silvester and Wathen, Chapter 8: The physical enclosed Stokes convergence theorem

This module accompanies Chapter 8 of [elman2014finite]. The component gradient seminorm used in the
Stokes energy estimate.
-/

open EuclideanSpace MeasureTheory Module Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03
open scoped Chapter08

noncomputable section

local notation "V" => FlowSpace 2

/-- The component gradient seminorm used in the Stokes energy estimate. -/
def stokesVelocityGradientNorm {d : ℕ} {Ω : Opens (FlowSpace d)} (u : StokesVelocity Ω) : ℝ :=
  Real.sqrt (∑ a : Fin d, gradNorm (u a) ^ 2)

/-- The velocity gradient seminorm is bounded by the full Sobolev norm. -/
theorem stokesVelocityGradientNorm_le {d : ℕ} {Ω : Opens (FlowSpace d)} (u : StokesVelocity Ω) :
    stokesVelocityGradientNorm u ≤ ‖u‖ := by
  rw [stokesVelocityGradientNorm, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun a _ => (sq_le_sq₀ (gradNorm_nonneg _) (norm_nonneg _)).mpr
    (gradNorm_le_norm (u a))

/-- A continuous interpolated component has zero trace on the selected
sides if its input vanishes there. -/
theorem stokesRectangleQ1VelocityInterpolant_component_mem_of_zero {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) {B : BoundaryData Ω} (tr : B.TraceFamily)
    (S : Finset (I × Fin 4)) (f : Fin 2 → V → ℝ)
    (hz : ∀ a, Set.EqOn (f a) 0 (M.essentialSides S)) (a : Fin 2) :
    stokesRectangleQ1VelocityInterpolant M f a ∈ M.q1TestSpace tr S := by
  change M.q1Interp (f a) ∈ M.q1TestSpace tr S
  refine ⟨M.q1Interp_mem _, ?_⟩
  have he : M.AgreeOnSideVertices S (f a) 0 := by
    intro e hm
    have h {x : V} (hx : x ∈ (M.cells e.1).edge e.2) : f a x = 0 :=
      hz a (Set.mem_iUnion₂.mpr ⟨e, hm, hx⟩)
    exact ⟨h (left_mem_segment ℝ _ _), h (right_mem_segment ℝ _ _)⟩
  change poissonBoundaryTrace tr (M.essentialSides S) (M.q1Interp (f a)) = 0
  rw [M.q1Interp_trace_eq_of_agree tr S he,
    show M.q1Interp 0 = 0 from M.q1InterpLinear.map_zero, map_zero]

set_option maxHeartbeats 800000 in
-- The weak equations and the error norm involve three different Sobolev product spaces.
set_option synthInstance.maxHeartbeats 210000 in
/-- **Theorem 3.11**, for bounded, enclosed flow on a fitted rectangular
family with four-cell macroelements. The geometric interior-node
condition supplies the pressure tests. The continuous divergence bound
is stated on (H^1_0), and the pressure is matched in the mean-zero gauge. -/
theorem theorem_3_11_enclosed
    {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    {r : ℝ} (hr : 0 ≤ r) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r)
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
    (Xh : ℕ → Submodule ℝ (StokesVelocity Ω)) [∀ n, FiniteDimensional ℝ (Xh n)]
    (hX : ∀ n, Xh n ≤ stokesZeroBoundaryVelocity Ω)
    {B : BoundaryData Ω} (tr : B.TraceFamily)
    (hmem : ∀ n (v : StokesVelocity Ω),
      (∀ a, v a ∈ (M n).q1TestSpace tr (poissonRectangleDirichletSides (M n) (R n))) → v ∈ Xh n)
    {L : ℝ} (hL : 0 ≤ L)
    (hdiv : ∀ q : stokesMeanZeroPressure Ω, ∃ u : stokesZeroBoundaryVelocity Ω,
      ‖u‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) u)
    (u : Fin 2 → SobolevEuclidean 2 2 2 Ω) (p : SobolevEuclidean 2 1 2 Ω)
    (f : Fin 2 → V → ℝ) (hf : ∀ a, fn (u a) =ᵐ[volume.restrict (Ω : Set V)] f a)
    (hcont : ∀ a, ContinuousOn (f a) (closure (Ω : Set V)))
    (hz : ∀ a, Set.EqOn (f a) 0 (frontier (Ω : Set V)))
    (hp : weakDeriv p 0 ∈ stokesMeanZeroPressure Ω)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ)
    (hweak : ∀ (v : stokesZeroBoundaryVelocity Ω) (q : stokesMeanZeroPressure Ω),
      stokesMixedForms Ω (stokesVelocityOfH2 Ω u, weakDeriv p 0) (v, q) = ℓ v) :
    ∃ C > 0, ∀ n,
      let Qh := stokesRectanglePZeroMeanZero (M n)
      ∃ y : StokesDiscretePair Ω (Xh n) Qh,
        (∀ z : StokesDiscretePair Ω (Xh n) Qh,
          stabilizedStokesMixedForm Ω (stokesRectangleMacroelementPressureForm (A n) (1 / 4))
            (y.fst, y.snd) (z.fst, z.snd) = ℓ z.fst) ∧
        stokesVelocityGradientNorm (stokesVelocityOfH2 Ω u - y.fst.val) +
          ‖weakDeriv p 0 - (y.snd : StokesPressure Ω)‖ ≤ C * (M n).meshSize *
            (Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a)) + gradNorm p) := by
  let X := stokesZeroBoundaryVelocity Ω
  let D := stokesSmoothZeroBoundaryVelocities Ω
  let Q := stokesMeanZeroPressure Ω
  let nodes (n : ℕ) := stokesRectangleMacroelementNodes_of_connectivity (G n) (conn n)
  have hSides (n : ℕ) : (M n).essentialSides (poissonRectangleDirichletSides (M n) (R n)) ⊆
      frontier (Ω : Set V) := by
    refine poissonRectangleEssentialSides_subset_frontier (M n) (R n) _ ?_
    intro e he
    simpa only [poissonRectangleDirichletSides, Finset.mem_filter, Finset.mem_univ, true_and]
      using he
  have hSmooth : ∀ v ∈ D, ∃ g : Fin 2 → V → ℝ,
      (∀ a, ContDiff ℝ 1 (g a)) ∧ (∀ a, fn ((v : StokesVelocity Ω) a) =ᵐ[
        volume.restrict (Ω : Set V)] g a) ∧
      ∀ n a e, e ∈ poissonRectangleDirichletSides (M n) (R n) →
        Set.EqOn (g a) 0 (((M n).cells e.1).edge e.2) := by
    intro v hv
    obtain ⟨g, hg, hrep, h0⟩ := stokesSmoothZeroBoundaryVelocities_hasRepresentative Ω v hv
    refine ⟨g, hg, hrep, fun n a e he x hx => ?_⟩
    exact h0 a (hSides n (Set.mem_iUnion₂.mpr ⟨e, he, hx⟩))
  have hu : stokesVelocityOfH2 Ω u ∈ X := by
    intro a
    exact SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier ENNReal.ofNat_ne_top
      _ (hf a) (hcont a) (hz a)
  have hI (n : ℕ) : stokesRectangleQ1VelocityInterpolant (M n) f ∈ Xh n :=
    hmem n _ (fun a => stokesRectangleQ1VelocityInterpolant_component_mem_of_zero (M n) tr _ f
      (fun k => (hz k).mono (hSides n)) a)
  obtain ⟨α, hα, hc⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr hΩ
  obtain ⟨C, hC, hsol⟩ := theorem_3_11_homogeneous_rectangles M R A nodes refs hρ ha hh X Xh tr hmem
    D (dense_stokesSmoothZeroBoundaryVelocities Ω) hSmooth hα hL
    (fun n v => hc (v : StokesVelocity Ω) (hX n v.property)) hdiv G hX u p f hf hcont hI hu hp
  refine ⟨C, hC, fun n => ?_⟩
  obtain ⟨y, hy, hyerr⟩ := hsol n
  refine ⟨y, ?_, ?_⟩
  · intro z
    rw [stabilizedStokesMixedForm_apply]
    exact (hy z).trans (hweak (Submodule.inclusion (hX n) z.fst)
      (Submodule.inclusion (show stokesRectanglePZeroMeanZero (M n) ≤ Q from inf_le_right) z.snd))
  · refine (add_le_add (stokesVelocityGradientNorm_le _) le_rfl).trans ?_
    rw [norm_sub_rev (stokesVelocityOfH2 Ω u), norm_sub_rev (weakDeriv p 0)]
    rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd] at hyerr
    change ‖(y.fst : StokesVelocity Ω) - stokesVelocityOfH2 Ω u‖ +
      ‖(y.snd : StokesPressure Ω) - weakDeriv p 0‖ ≤ _ at hyerr
    exact hyerr

end
end ElmanSilvesterWathen.Chapter08
