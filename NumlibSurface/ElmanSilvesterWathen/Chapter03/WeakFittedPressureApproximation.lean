/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularClement
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ProjectionPressureApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularMixedTaylorHood

/-!
# Elman, Silvester and Wathen, Chapter 3: Approximation of physical H¹ pressures by all-free rectangular averaging

The local Clément volume estimate applies directly to the weak pressure representative with empty
essential sides. Projection onto the conforming volume space preserves the volume-mean-zero gauge.
This material accompanies Chapter 3 of [elman2014finite].
-/

open EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

set_option maxHeartbeats 4500000 in
-- The cellwise interpolation errors and the pressure projection use different carriers.
/-- For side-connected all-free patches, the local weak Clément estimate
gives first-order physical pressure approximation in the full conforming
Q₁ space of Theorem 3.14, including the ungauged outlet pressure. -/
theorem exists_stokesRectangleQ1Pressure_error_le_of_sideChains (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C > 0, ∀ {Ω : Opens V}
      {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (_hI : M.triangulation.InteriorEdgesSubset),
      PoissonRectangleAveragingVertexConnectivity M R →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ p : H[Ω],
        ∃ y : stokesRectangleQ1PressureSpace M,
          ‖weakDeriv p 0 - (y : StokesPressure Ω)‖ ≤ C * M.meshSize * gradNorm p := by
  obtain ⟨A, _, hA, _, hCl⟩ := lemma_1_26_rectangular_of_sideChains ρ hρ
  refine ⟨4 * A, by positivity, ?_⟩
  intro Ω I _ _ M R hI hpatch ha p
  let v := poissonRectangleAveragingInterpolant M ∅ (fn p)
  let K (i : I) := Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i,
    gradNorm (poissonRectangleRestrictH1 M j p) ^ 2)
  let tr := M.triangulation.traceFamily hI
  have hchain (i : I) (a : Fin 4) : PoissonRectangleAveragingSideChain M R ∅ i a := by
    obtain ⟨cells, m, hm, hstart, hend, hvertex, hsteps⟩ := hpatch i a
    refine ⟨cells, m, hm, hstart, hvertex, hsteps, Or.inr ⟨?_, hend⟩⟩
    simp [PoissonRectangleQ1Mesh.essentialSides]
  have htrace : poissonBoundaryTrace tr (M.essentialSides ∅) p = 0 := by
    have he : M.essentialSides ∅ = ∅ := by simp [PoissonRectangleQ1Mesh.essentialSides]
    rw [he]
    apply Lp.ext
    filter_upwards [ae_restrict_mem (μ := M.triangulation.boundaryMeasure) MeasurableSet.empty]
      with x hx
    exact hx.elim
  have hlocal := (hCl M R hI ∅ (by simp) hchain ha p htrace).2.1
  have hmesh : 0 ≤ M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  have herror : ‖weakDeriv (p - v) 0‖ ≤ 4 * A * M.meshSize * gradNorm p := by
    apply (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) hmesh) (gradNorm_nonneg _))).mp
    rw [poissonRectanglePartition_L2_sq_sum M.toPoissonRectanglePartition (p - v)]
    have hK (i : I) : K i ^ 2 =
        ∑ j ∈ poissonRectangleVertexPatch M i, gradNorm (poissonRectangleRestrictH1 M j p) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc
      _ ≤ ∑ i, (A * M.meshSize) ^ 2 * K i ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hlocal i).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (M.size_le_meshSize i) hA.le) (Real.sqrt_nonneg _))) 2
      _ = (A * M.meshSize) ^ 2 * ∑ i, K i ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (A * M.meshSize) ^ 2 * (16 * gradNorm p ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simp_rw [hK]
        rw [← poissonRectanglePartition_gradNorm_sq_sum M.toPoissonRectanglePartition p]
        exact poissonRectangle_vertexPatch_energy_sum_le M _ (fun _ => sq_nonneg _)
      _ = _ := by ring
  let L := fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume
  refine ⟨⟨L v, ⟨v, M.q1Interp_mem _, rfl⟩⟩, ?_⟩
  have he : ‖L (p - v)‖ ≤ 4 * A * M.meshSize * gradNorm p := herror
  rwa [map_sub] at he

set_option maxHeartbeats 4500000 in
-- The cellwise interpolation errors and the pressure projection use different carriers.
/-- For side-connected all-free patches, the local weak Clément estimate
gives first-order physical pressure approximation in the volume-mean-zero
Q₁ space of Theorem 3.14. The construction works directly on H¹ pressures. -/
theorem exists_stokesRectangleQ1MeanZero_error_le_of_sideChains (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C > 0, ∀ {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
      {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (_hI : M.triangulation.InteriorEdgesSubset),
      PoissonRectangleAveragingVertexConnectivity M R →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ p : H[Ω], weakDeriv p 0 ∈ stokesMeanZeroPressure Ω →
        ∃ y : stokesRectangleQ1MeanZero M,
          ‖weakDeriv p 0 - (y : StokesPressure Ω)‖ ≤ C * M.meshSize * gradNorm p := by
  obtain ⟨C, hC, happ⟩ := exists_stokesRectangleQ1Pressure_error_le_of_sideChains ρ hρ
  refine ⟨C, hC, ?_⟩
  intro Ω _ I _ _ M R hI hpatch ha p hp
  obtain ⟨v, hv⟩ := happ M R hI hpatch ha p
  let L := fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume
  let S := M.q1Space.map L.toLinearMap
  let : Fintype M.Vertex := M.vertexFintype
  let : FiniteDimensional ℝ M.q1Space := M.q1NodalInterpolation.finiteDimensional
  let : FiniteDimensional ℝ S := inferInstance
  let q := L p
  let G := S.starProjection
  have horth := S.starProjection_inner_eq_zero q _ (stokesConstantPressure_mem_rectangleQ1 M)
  have hgage : G q ∈ stokesMeanZeroPressure Ω := by
    change ⟪stokesConstantPressure Ω, G q⟫_ℝ = 0
    have hq : ⟪stokesConstantPressure Ω, q⟫_ℝ = 0 := hp
    rw [real_inner_comm, inner_sub_right, hq, zero_sub, neg_eq_zero] at horth
    exact horth
  let y : stokesRectangleQ1MeanZero M := ⟨G q, S.starProjection_apply_mem q, hgage⟩
  refine ⟨y, ?_⟩
  have hmin : ‖q - G q‖ ≤ ‖q - (v : StokesPressure Ω)‖ := by
    rw [S.starProjection_minimal]
    exact ciInf_le ⟨0, fun _ ⟨t, ht⟩ => ht ▸ norm_nonneg _⟩ (⟨v, v.property⟩ : S)
  exact hmin.trans hv

end
end ElmanSilvesterWathen.Chapter03
