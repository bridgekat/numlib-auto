/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PressureVertexPatch
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.ProjectionStokesStability

/-!
# Elman, Silvester and Wathen, Chapter 3: Approximation by the gauged conforming pressure space

This module accompanies Chapter 3 of [elman2014finite]. The constant-one pressure is in the physical
bilinear volume-value space before the mean-zero gauge is imposed.
-/

open EuclideanSpace Filter MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]

local notation "H" => SobolevEuclidean 2 1 2 Ω
local notation "P" => StokesPressure Ω
local notation "μ[" T "]" => volume.restrict (T : Set V)

/-- The constant-one pressure is in the physical bilinear volume-value
space before the mean-zero gauge is imposed. -/
theorem stokesConstantPressure_mem_rectangleQ1 {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I) :
    stokesConstantPressure Ω ∈
      M.q1Space.map (fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume).toLinearMap := by
  let _ := Fintype.ofFinite I
  let u := M.q1Interp (fun _ => 1)
  refine ⟨u, M.q1Interp_mem _, ?_⟩
  have hcell (i : I) : fn u =ᵐ[μ[(M.cells i).cell]] (fun _ => 1) := by
    refine (M.fn_q1Interp_on_cell (fun _ => 1) i).trans (.of_forall fun x => ?_)
    rw [rectangle_interp_sum]
    simpa only [mul_one] using rectangleQ1Shape_sum_eq_one (M.cells i) x
  have hμ : μ[Ω] = ∑ i, μ[(M.cells i).cell] :=
    (Measure.restrict_congr_set M.ae_union).symm.trans
      ((Measure.restrict_iUnion_ae M.pairwise_disjoint.aedisjoint
        (fun i => (M.cells i).cell.isOpen.measurableSet.nullMeasurableSet)).trans
          (Measure.sum_fintype _))
  have hconst : fn u =ᵐ[μ[Ω]] (fun _ => 1) := by
    change ∀ᵐ x ∂μ[Ω], fn u x = 1
    rw [hμ, ae_finsetSum_measure_iff]
    exact fun i _ => hcell i
  exact Lp.ext (hconst.trans (memLp_const (1 : ℝ)).coeFn_toLp.symm)

omit [IsFiniteMeasure μ[Ω]] in
private theorem gradient_continuous : Continuous (fun u : H => grad u) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => P)
  have hs : Continuous (fun u : H => fun a : Fin 2 => weakDeriv u (MultiIndexLE.single a)) :=
    continuous_pi fun a =>
      (weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume (MultiIndexLE.single a)).continuous
  exact e.symm.continuous.comp hs

set_option synthInstance.maxHeartbeats 170000 in
-- The finite dimensional volume space, the Sobolev gradient, and the gauge are distinct.
set_option maxHeartbeats 300000 in
/-- For a rectangular mesh with side-connected vertex patches the
physical conforming bilinear pressure space approximates every H¹
pressure with first order in the longest edge. The orthogonal
projection preserves the mean-zero gauge. -/
theorem exists_stokesRectangleQ1MeanZero_error_le :
    ∃ C > 0, ∀ {D : Opens V} [IsFiniteMeasure μ[D]]
      (_hExt : HasSobolevExtensionOn (⊤ : Submodule ℝ (SobolevEuclidean 2 1 2 D)))
      {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh D I) (R : PoissonRectangleSideRefinement M)
      (_hpatch : PoissonRectangleAveragingVertexConnectivity M R)
      {ρ : ℝ} (_hρ : 1 ≤ ρ) (_ha : ∀ i, (M.cells i).aspect ≤ ρ)
      (p : SobolevEuclidean 2 1 2 D), weakDeriv p 0 ∈ stokesMeanZeroPressure D →
      ∃ y : stokesRectangleQ1MeanZero M,
        ‖weakDeriv p 0 - (y : StokesPressure D)‖ ≤
        (4 * C + 24 * Real.sqrt ρ) * M.meshSize * gradNorm p := by
  obtain ⟨C, hC, hA⟩ := exists_poissonRectangleAveragingInterpolant_allFree_L2_error_le
  refine ⟨C, hC, ?_⟩
  intro D _ hExt I _ _ M R hpatch ρ hρ ha p hp
  let W := SobolevEuclidean 2 1 2 D
  let P₀ := StokesPressure D
  let L := fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 D volume
  let S := M.q1Space.map L.toLinearMap
  let : Fintype M.Vertex := M.vertexFintype
  let : FiniteDimensional ℝ M.q1Space := M.q1NodalInterpolation.finiteDimensional
  let : FiniteDimensional ℝ S := inferInstance
  let G := S.starProjection
  let q := L p
  let K := (4 * C + 24 * Real.sqrt ρ) * M.meshSize
  have hq : q ∈ stokesMeanZeroPressure D := hp
  have hconst : stokesConstantPressure D ∈ S := stokesConstantPressure_mem_rectangleQ1 M
  have horth := S.starProjection_inner_eq_zero q (stokesConstantPressure D) hconst
  have hgage : G q ∈ stokesMeanZeroPressure D := by
    change ⟪stokesConstantPressure D, G q⟫_ℝ = 0
    rw [real_inner_comm, inner_sub_right] at horth
    have hq0 : ⟪stokesConstantPressure D, q⟫_ℝ = 0 := hq
    change ⟪stokesConstantPressure D, q⟫_ℝ - ⟪stokesConstantPressure D, G q⟫_ℝ = 0 at horth
    linarith only [horth, hq0]
  let y : stokesRectangleQ1MeanZero M := ⟨G q, S.starProjection_apply_mem q, hgage⟩
  refine ⟨y, ?_⟩
  change ‖q - G q‖ ≤ K * gradNorm p
  let T := {u : W | ‖L u - G (L u)‖ ≤ K * gradNorm u}
  have hcl : IsClosed T :=
    isClosed_le (L.continuous.sub (G.continuous.comp L.continuous)).norm
      (continuous_const.mul (gradient_continuous (Ω := D)).norm)
  obtain ⟨f, hf, _, w, hw, ht⟩ :=
    SobolevEuclidean.exists_seq_contDiff_hasCompactSupport_tendsto_of_hasSobolevExtensionOn
      ENNReal.ofNat_ne_top hExt ⟨p, Submodule.mem_top⟩
  change p ∈ T
  refine hcl.mem_of_tendsto ht (Eventually.of_forall fun k => ?_)
  let v := poissonRectangleAveragingInterpolant M ∅ (f k)
  have hv : L v ∈ S := ⟨v, M.q1Interp_mem _, rfl⟩
  have hmin : ‖L (w k) - G (L (w k))‖ ≤ ‖L (w k) - L v‖ := by
    rw [S.starProjection_minimal]
    exact ciInf_le ⟨0, fun _ ⟨t, ht⟩ => ht ▸ norm_nonneg _⟩ (⟨L v, hv⟩ : S)
  have herr := hA M R (w k) ((hf k).of_le (by simp)) (hw k) hpatch ha M.size_le_meshSize
  change ‖L (w k - v)‖ ≤ K * gradNorm (w k) at herr
  rw [map_sub] at herr
  exact hmin.trans herr

end
end ElmanSilvesterWathen.Chapter03
