/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementVelocityTransfer
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.CoarseDivergenceDenseTransfer

/-!
# Elman, Silvester and Wathen, Chapter 3: Physical tests for macroelement-constant pressures

This module accompanies Chapter 3 of [elman2014finite]. The physical macroelement node corrections
supply a uniform coarse pressure test whenever the continuous problem has a divergence bound and the
smooth zero-trace velocity class is dense.
-/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2

set_option maxHeartbeats 3500000 in
-- The continuous velocity subspace and the fine velocity subtype carry separate ambient coercions.
/-- The physical macroelement node corrections supply a uniform coarse
pressure test whenever the continuous problem has a divergence bound
and the smooth zero-trace velocity class is dense. -/
theorem exists_stokesRectangle_coarseDivergenceTest_of_macroelement_nodes
    (ρ L : ℝ) (hρ : 1 ≤ ρ) (hL : 0 ≤ L) :
    ∃ C > 0, ∀ {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
      {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J] [Nonempty I]
      {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
      (A : StokesRectangleMacroelementPartition (J := J) M R)
      (_nodes : StokesRectangleMacroelementNodes A)
      (_refs : ∀ j, StokesRectangleMacroelementReference (id : Fin 4 → Fin 4) (fun a => a + 1) A j)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (_hh : M.meshSize ≤ 1)
      (X Xh : Submodule ℝ (StokesVelocity Ω)) {B : BoundaryData Ω} (tr : B.TraceFamily)
      (_hm : ∀ v : StokesVelocity Ω,
        (∀ a, v a ∈ M.q1TestSpace tr (poissonRectangleDirichletSides M R)) → v ∈ Xh)
      (D : Set X) (_hD : Dense D)
      (_hSmooth : ∀ u ∈ D, ∃ f : Fin 2 → V → ℝ,
        (∀ a, ContDiff ℝ 1 (f a)) ∧
        (∀ a, fn ((u : StokesVelocity Ω) a) =ᵐ[volume.restrict (Ω : Set V)] f a) ∧
        ∀ a e, e ∈ poissonRectangleDirichletSides M R →
          Set.EqOn (f a) 0 ((M.cells e.1).edge e.2))
      (_hdiv : ∀ q : stokesMeanZeroPressure Ω, ∃ u : X,
        ‖u‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) u)
      (p : stokesRectanglePZeroMeanZero M),
      ∃ v : Xh,
        let p₀ := stokesRectangleMacroelementGaugedProjection A p
        ‖v‖ ≤ C * ‖p₀‖ ∧ ‖p₀‖ ^ 2 ≤ stokesPressureForm Ω (p₀ : StokesPressure Ω) v := by
  obtain ⟨K, hK, hNorm⟩ := exists_stokesRectangleConservativeVelocityInterpolant_norm_le ρ hρ
  refine ⟨2 * K * (L + 1), by positivity, ?_⟩
  intro Ω _ I J _ _ _ _ M R A nodes refs ha hh X Xh B tr hm D hD hSmooth hdiv p
  apply stokesRectangle_coarseDivergenceTest_of_dense_transfer A X Xh hK.le hdiv D hD _ p
  intro u hu
  obtain ⟨f, hf, huF, hz⟩ := hSmooth u hu
  let v := stokesRectangleConservativeVelocityInterpolant A nodes f
  have hv : v ∈ Xh := hm v (fun a =>
    stokesRectangleConservativeVelocityInterpolant_component_mem A nodes tr f a)
  refine ⟨⟨v, hv⟩, hNorm A nodes refs ha hh (u : StokesVelocity Ω) hf huF hz, ?_⟩
  intro j
  exact stokesRectangleConservativeVelocityInterpolant_divergence_preserving A nodes
    (u : StokesVelocity Ω) f hf huF hz j

end
end ElmanSilvesterWathen.Chapter03
