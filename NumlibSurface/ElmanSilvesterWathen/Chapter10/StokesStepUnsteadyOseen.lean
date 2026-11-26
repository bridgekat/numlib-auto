/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepCartesian
import NumlibSurface.ElmanSilvesterWathen.Chapter10.FittedNaturalUnsteadyOseen

/-! # The small-step unsteady Oseen Schur comparison on the backward-facing step -/

namespace ElmanSilvesterWathen.Chapter10

open Chapter01 Chapter03 Chapter04 Chapter08 Chapter09 Filter Matrix MeasureTheory Set
  TopologicalSpace
open scoped Matrix Topology

noncomputable section

local notation "D" => stokesStepOpenDomain

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype

set_option maxHeartbeats 7500000 in
-- The actual square cells and five essential walls supply the fitted hypotheses.
open scoped Classical in
/-- **Example 10.1.3** and **Section 10.3** of [elman2014finite]. On sufficiently
fine physical Cartesian meshes of the backward-facing step, the full-pressure
Taylor–Hood system is invertible at sufficiently small time steps. Its limiting
Schur complement is bounded above and below by the half-scaled diagonal-mass
pressure Laplacian with the mesh-independent factors $4$ and $16/25$. -/
theorem stokesStep_unsteadyOseen_smallStep_schur (A : ℝ) :
    ∃ E : NavierStokesL4Embedding D, ∃ m₀ : ℕ, 0 < m₀ ∧
      ∀ (m : ℕ) (hm : 0 < m), m₀ ≤ m → ∀ (w : StokesVelocity D) (ν : ℝ),
      let M := stokesStepQ1Mesh hm
      let φ := fittedMixedQ2VelocityBasis M stokesStepDomain_isLipschitzDomain
        stokesStepDomain_bounded (measurableSet_stokesStepEssential A)
        (stokesStepQ1Mesh_essentialBoundaryFitted hm A)
      let ψ := stokesFittedTaylorHoodFullPressureBasis M
      let B := mixedStokesDivergence D φ ψ
      let Q := unsteadyVelocityMass D φ
      let K := mixedStokesStiffness D φ
      let N := vectorConvectionMatrix D E φ w
      let L := pressureDivergenceLaplacian (diagonal Q.diag) B
      let C := (2 : ℝ)⁻¹ • pressureDivergenceLaplacian Q B
      Function.Injective Bᵀ.mulVec ∧ L.PosDef ∧
        (∃ ε > 0, ∀ k : ℝ, |k| < ε →
          Function.Injective (unsteadyOseenMatrix Q K N B ν k).mulVec) ∧
        Tendsto (unsteadyOseenSchur Q K N B ν) (𝓝 0) (𝓝 C) ∧
        ∀ q : M.Vertex → ℝ, (16 / 25) * ((q ⬝ᵥ (L *ᵥ q)) / 2) ≤ q ⬝ᵥ (C *ᵥ q) ∧
          q ⬝ᵥ (C *ᵥ q) ≤ 4 * ((q ⬝ᵥ (L *ᵥ q)) / 2) := by
  obtain ⟨O, hO, hnatural, hne⟩ := stokesStep_exists_openNaturalOutlet A
  obtain ⟨E, η, hη, h⟩ := fittedNaturalOutlet_unsteadyOseen_smallStep_schur (Ω := D)
    stokesStepDomain_isLipschitzDomain stokesStepDomain_bounded stokesStepDomain_isConnected
    (measurableSet_stokesStepEssential A) (stokesStepEssential_measure_pos A).ne'
    hO hnatural hne (ρ := 1) le_rfl
  obtain ⟨n, hn⟩ := exists_nat_gt η⁻¹
  have hn₀ : 0 < n := by
    exact_mod_cast (inv_pos.mpr hη).trans hn
  refine ⟨E, n, hn₀, fun m hm hnm w ν => ?_⟩
  let : Nontrivial (StokesStepCell m) := stokesStepCell_nontrivial hm
  have hm' : η⁻¹ ≤ (m : ℝ) := hn.le.trans (by exact_mod_cast hnm)
  have hmη : (stokesStepQ1Mesh hm).meshSize ≤ η := by
    rw [stokesStepQ1Mesh_meshSize hm, stokesStepWidth]
    exact (inv_le_comm₀ (by positivity : 0 < (m : ℝ)) hη).2 hm'
  exact h (stokesStepQ1Mesh hm) (stokesStepSideRefinement hm)
    (fun i => (stokesStepQ1Mesh_aspect hm i).le)
    (stokesStepQ1Mesh_essentialBoundaryFitted hm A) hmη w ν

end

end ElmanSilvesterWathen.Chapter10
