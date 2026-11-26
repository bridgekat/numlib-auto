/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter10.FittedUnsteadyStrongOutletPCD
import NumlibSurface.ElmanSilvesterWathen.Chapter10.StokesStepUnsteadyOseen

/-! # The fitted auxiliary pressure outlet and unsteady PCD on the physical step -/

namespace ElmanSilvesterWathen.Chapter10

open Chapter01 Chapter03 Chapter04 Chapter08 Chapter09 Filter Matrix MeasureTheory Set
  TopologicalSpace
open scoped Matrix Topology

noncomputable section

local notation "D" => stokesStepOpenDomain

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype

/-- The entire physical outflow of Example 10.1.3 supplies the strong
auxiliary pressure trace on the fitted step mesh. -/
theorem stokesStep_fittedUnsteadyPCDOutlet {m : ℕ} (hm : 0 < m) (a : ℝ) :
    FittedUnsteadyPCDOutlet (stokesStepQ1Mesh hm) (example_3_1_2 a).naturalBoundary
      stokesStepDomain_isLipschitzDomain stokesStepDomain_bounded := by
  obtain ⟨hsub, hfit⟩ := stokesStepQ1Mesh_naturalOutletFitted hm a
  have hclosed : IsClosed {x : FlowSpace 2 | x 0 = 5} :=
    isClosed_eq (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const
  have hopen : IsOpen {x : FlowSpace 2 | x 1 ∈ Ioo (-1 : ℝ) 1} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact ⟨hclosed.measurableSet.inter hopen.measurableSet, hsub,
    stokesStep_naturalBoundary_closure_ae_eq a, hfit⟩

set_option maxHeartbeats 11000000 in
-- The pressure Laplacian uses the exact full velocity divergence on the step.
open scoped Classical in
/-- **Section 10.3** and **Example 10.1.3** of [elman2014finite]. The fitted
backward-facing step has a full-pressure PCD action using the physical
strong outlet auxiliary pressure space with a volume-mass outlet reaction.
On the sufficiently fine square meshes the action is invertible for
sufficiently small steps. Its limiting quadratic form and the exact
Schur limit have the common mesh-independent comparison factors
$16/25$ and $4$. -/
theorem unsteadyOseenPreconditionerOtherGeometry (a : ℝ) :
    ∃ E : NavierStokesL4Embedding D, ∃ m₀ : ℕ, 0 < m₀ ∧
      ∀ (m : ℕ) (hm : 0 < m), m₀ ≤ m →
      ∀ (w : StokesVelocity D) (wp : Lp (FlowSpace 2) ⊤ (volume.restrict stepDomain)) (ν : ℝ),
      let M := stokesStepQ1Mesh hm
      let φ := fittedMixedQ2VelocityBasis M stokesStepDomain_isLipschitzDomain
        stokesStepDomain_bounded (measurableSet_stokesStepEssential a)
        (stokesStepQ1Mesh_essentialBoundaryFitted hm a)
      let ψ := stokesFittedTaylorHoodFullPressureBasis M
      let B := mixedStokesDivergence D φ ψ
      let Q := unsteadyVelocityMass D φ
      let K := mixedStokesStiffness D φ
      let N := vectorConvectionMatrix D E φ w
      let L := pressureDivergenceLaplacian (diagonal Q.diag) B
      let P := (2 : ℝ)⁻¹ • L
      let C := (2 : ℝ)⁻¹ • pressureDivergenceLaplacian Q B
      let pcd := fun k => fittedUnsteadyStrongOutletPCD M (example_3_1_2 a).naturalBoundary
        (stokesStep_fittedUnsteadyPCDOutlet hm a) L ν k wp
      P.PosDef ∧ (∀ᶠ k in 𝓝 (0 : ℝ), IsUnit (pcd k)) ∧
        Tendsto pcd (𝓝 0) (𝓝 P) ∧
        Tendsto (unsteadyOseenSchur Q K N B ν) (𝓝 0) (𝓝 C) ∧
        ∀ q : M.Vertex → ℝ, (16 / 25) * (q ⬝ᵥ (P *ᵥ q)) ≤ q ⬝ᵥ (C *ᵥ q) ∧
          q ⬝ᵥ (C *ᵥ q) ≤ 4 * (q ⬝ᵥ (P *ᵥ q)) := by
  obtain ⟨E, m₀, hm₀, h⟩ := stokesStep_unsteadyOseen_smallStep_schur a
  refine ⟨E, m₀, hm₀, ?_⟩
  intro m hm h₀ w wp ν M φ ψ B Q K N L P C pcd
  obtain ⟨_, hL, _, hlim, hcomp⟩ := h m hm h₀ w ν
  obtain ⟨hunit, hpcd⟩ := fittedUnsteadyStrongOutletPCD_smallStep M
    (example_3_1_2 a).naturalBoundary (stokesStep_fittedUnsteadyPCDOutlet hm a) L hL ν wp
  refine ⟨hL.smul (by norm_num : 0 < (2 : ℝ)⁻¹), hunit, hpcd, hlim, fun q => ?_⟩
  have hq : q ⬝ᵥ (P *ᵥ q) = (q ⬝ᵥ (L *ᵥ q)) / 2 := by
    simp only [P, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div]
  rw [hq]
  exact hcomp q

end

end ElmanSilvesterWathen.Chapter10
