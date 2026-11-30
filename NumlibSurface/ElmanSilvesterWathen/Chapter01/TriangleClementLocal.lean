/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangleClementAssembly

/-!
# Elman, Silvester and Wathen, Chapter 1: Physical local interpolation defects from triangular vertex data

This module accompanies Chapter 1 of [elman2014finite]. An interval bound on all three vertices is
preserved throughout the closed physical triangle by the assembled $P_1$ interpolant.
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation Chapter06 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {D : Opens V} (M : Triangulation D)

local notation "μ[" K "]" => volume.restrict (M.Kopens K : Set V)
local notation "σ[" K "," a "]" => poissonTriangleIncidenceMeasure M K a

/-- An interval bound on all three vertices is preserved throughout the closed
physical triangle by the assembled $P_1$ interpolant. -/
theorem poissonTriangleP1Interpolant_abs_sub_le (K : M.elems)
    (g : V → ℝ) (c B : ℝ) (hdata : ∀ i : Fin 3, |g (K.1 i) - c| ≤ B)
    {x : V} (hx : x ∈ M.closedK K) :
    |M.polySpaceRep 2 (poissonP1Interpolant M g) x - c| ≤ B := by
  rw [poissonP1Interpolant_eqOn_cell M g K hx]
  obtain ⟨y, hy, rfl⟩ := hx
  change 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1 at hy
  let Δ := poissonTriangleSimplex M K
  change |poissonTriangleP1 Δ g
    (triangleAffine (K.1 0) (K.1 1) (K.1 2) y) - c| ≤ B
  rw [triangleAffine_eq _ _ _ (M.li K)]
  change |poissonTrianglePullback Δ (poissonTriangleP1 Δ g) y - c| ≤ B
  rw [poissonTriangleP1_pullback, poissonReferenceP1, nodalInterp_apply]
  have hnode (i : Fin 3) : poissonTrianglePullback Δ g (referenceTriangleVertex i) = g (K.1 i) :=
    congrArg g (M.affine_referenceTriangleVertex K i)
  simp only [hnode, smul_eq_mul]
  have hcenter : (∑ i, baryCoord i y * c) = c := by
    rw [← Finset.sum_mul, sum_baryCoord, one_mul]
  rw [← hcenter, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, baryCoord i y * B := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hn : 0 ≤ baryCoord i y := by
        fin_cases i <;> simp [baryCoord] <;> linarith
      rw [← mul_sub, abs_mul, abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (hdata i) hn
    _ = B := by rw [← Finset.sum_mul, sum_baryCoord, one_mul]

private theorem norm_L2_le_sqrt_measure_mul {μ : Measure V} [IsFiniteMeasure μ]
    {z : Lp ℝ 2 μ} {B : ℝ} (hB : 0 ≤ B) (hz : ∀ᵐ x ∂μ, |z x| ≤ B) :
    ‖z‖ ≤ Real.sqrt (μ.real univ) * B := by
  have h := Lp.norm_le_of_ae_bound (f := z) hB
    (by simpa only [Real.norm_eq_abs] using hz)
  change ‖z‖ ≤ μ.real univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * B at h
  have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [Real.sqrt_eq_rpow, one_div]
  rw [htwo] at h
  exact h

/-- The closed and open physical triangle have the same area. -/
theorem poissonTriangleCell_volume_real (K : M.elems) :
    volume.real (M.K K) = poissonTriangleArea (poissonTriangleSimplex M K) := by
  have hn : volume (frontier (M.K K)) = 0 := volume_frontier_openTriangle _ _ _
  rw [frontier, (M.isOpen_K K).interior_eq, M.closure_K] at hn
  change volume.real (M.K K) = volume.real (M.closedK K)
  exact measureReal_congr (ae_eq_set.2 ⟨by simp [sdiff_eq_empty.mpr (M.K_subset_closedK K)], hn⟩)

private theorem sqrt_cellMeasure_le_size (K : M.elems) :
    Real.sqrt (volume.real (M.K K)) ≤ poissonTriangleSize (poissonTriangleSimplex M K) := by
  rw [poissonTriangleCell_volume_real]
  apply (Real.sqrt_le_left (poissonTriangleCellSize_pos M K).le).2
  have h := (proposition_1_14 (poissonTriangleSimplex M K)).2
  have hs := Real.sin_le_one (poissonTriangleMinAngle (poissonTriangleSimplex M K))
  exact h.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans (by
    rw [mul_one]
    linarith only [sq_nonneg (poissonTriangleSize (poissonTriangleSimplex M K))]))

/-- Physical arclength assigns the incidence edge its Euclidean length. -/
theorem poissonTriangleIncidenceMeasure_real_univ (K : M.elems) (a : Fin 3) :
    (σ[K,a]).real univ = poissonTriangleIncidenceLength M K a := by
  rw [Measure.real, poissonTriangleIncidenceMeasure, edgeMeasure_apply _ _ MeasurableSet.univ]
  simp [poissonTriangleIncidenceLength, dist_eq_norm, norm_sub_rev]

/-- The constant cell function in the physical volume $L^2$ space. -/
def poissonTriangleCellConstant (K : M.elems) (c : ℝ) : Lp ℝ 2 μ[K] := by
  letI : IsFiniteMeasure μ[K] := (M.elemBoundaryData K).isFiniteMeasure_volume_restrict
  exact Lp.const 2 μ[K] c

/-- The constant edge function in physical arclength $L^2$. -/
def poissonTriangleEdgeConstant (K : M.elems) (a : Fin 3) (c : ℝ) : Lp ℝ 2 σ[K,a] :=
  Lp.const 2 σ[K,a] c

set_option maxHeartbeats 1700000 in
-- The same polynomial representative gives its volume values and its physical edge traces.
/-- Vertex discrepancies from a constant bound the interpolant's physical
volume and edge discrepancies with the appropriate length scales. -/
theorem poissonTriangleP1Interpolant_centered_bounds (g : V → ℝ) (K : M.elems) {c B : ℝ}
    (hB : 0 ≤ B) (hdata : ∀ i : Fin 3, |g (K.1 i) - c| ≤ B) :
    let w := poissonP1Interpolant M g
    ‖weakDeriv (triangulationRestrictH1 M K (w : H[D])) 0 -
        poissonTriangleCellConstant M K c‖ ≤ poissonTriangleSize (poissonTriangleSimplex M K) * B ∧
    ∀ a : Fin 3, ‖poissonTriangleIncidenceTraceL M K a (w : H[D]) -
        poissonTriangleEdgeConstant M K a c‖ ≤
      Real.sqrt (poissonTriangleIncidenceLength M K a) * B := by
  let w := poissonP1Interpolant M g
  let F := M.polySpaceRep 2 w
  have hF {x : V} (hx : x ∈ M.closedK K) : |F x - c| ≤ B :=
    poissonTriangleP1Interpolant_abs_sub_le M K g c B hdata hx
  let : IsFiniteMeasure μ[K] := (M.elemBoundaryData K).isFiniteMeasure_volume_restrict
  have hvol : fn (triangulationRestrictH1 M K (w : H[D])) =ᵐ[μ[K]] F :=
    (fn_restrictL (M.Kopens_le K) (w : H[D])).trans
      (ae_mono (Measure.restrict_mono (M.K_subset K) le_rfl) (M.fn_ae_eq_polySpaceRep 2 w))
  have hconst : (poissonTriangleCellConstant M K c : V → ℝ) =ᵐ[μ[K]] fun _ => c :=
    Lp.coeFn_const _ _ _
  refine ⟨?_, fun a => ?_⟩
  · have hb := norm_L2_le_sqrt_measure_mul hB (z :=
      weakDeriv (triangulationRestrictH1 M K (w : H[D])) 0 - poissonTriangleCellConstant M K c)
      (by
        filter_upwards [Lp.coeFn_sub (weakDeriv (triangulationRestrictH1 M K (w : H[D])) 0)
          (poissonTriangleCellConstant M K c), hvol, hconst,
          ae_restrict_mem (M.isOpen_K K).measurableSet] with x h₁ h₂ h₃ hx
        change (weakDeriv (triangulationRestrictH1 M K (w : H[D])) 0 : V → ℝ) x = F x at h₂
        rw [h₁, Pi.sub_apply, h₂, h₃]
        exact hF (M.K_subset_closedK K hx))
    have hsize := sqrt_cellMeasure_le_size M K
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      ← Measure.real] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hsize hB)
  · have ht : (poissonTriangleIncidenceTraceL M K a (w : H[D]) : V → ℝ) =ᵐ[σ[K,a]] F :=
      (poissonTriangleIncidenceTraceL_ae_eq M K a _).trans
        ((M.elemTraceL_ae_eq_of_continuousOn p₂ K (w : H[D]) (M.fn_ae_eq_polySpaceRep 2 w)
          (M.continuousOn_polySpaceRep 2 w)).filter_mono
            (ae_mono (edgeMeasure_le_triangleBoundaryMeasure K.1 a)))
    have hconstEdge : (poissonTriangleEdgeConstant M K a c : V → ℝ) =ᵐ[σ[K,a]] fun _ => c :=
      Lp.coeFn_const _ _ _
    have hb := norm_L2_le_sqrt_measure_mul hB (z :=
      poissonTriangleIncidenceTraceL M K a (w : H[D]) - poissonTriangleEdgeConstant M K a c)
      (by
        filter_upwards [Lp.coeFn_sub (poissonTriangleIncidenceTraceL M K a (w : H[D]))
          (poissonTriangleEdgeConstant M K a c), ht, hconstEdge,
          ae_mem_segment (K.1 a) (K.1 (a + 1))] with x h₁ h₂ h₃ hx
        rw [h₁, Pi.sub_apply, h₂, h₃]
        exact hF (segment_subset_closedTriangle_rot K.1 a hx))
    rwa [poissonTriangleIncidenceMeasure_real_univ] at hb

/-- The gradient on any cell sharing a vertex with the given triangle is
controlled by its vertex-patch energy. -/
theorem poissonTriangle_cellGrad_le_patchEnergy_of_vertex (v : H[D]) (K L : M.elems) (i b : Fin 3)
    (h : L.val b = K.val i) :
    gradNorm (triangulationRestrictH1 M L v) ≤
      Real.sqrt (poissonTriangleVertexPatchEnergy M v K) := by
  classical
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (poissonTriangleVertexPatchEnergy_nonneg M v K)]
  let f (a : Fin 3) (T : M.elems) (j : Fin 3) :=
    if triangleGlobalNode M (conformingTriangleP1 M).node K a =
        triangleGlobalNode M (conformingTriangleP1 M).node T j then
      gradNorm (triangulationRestrictH1 M T v) ^ 2 else 0
  have hf (a : Fin 3) (T : M.elems) (j : Fin 3) : 0 ≤ f a T j :=
    ite_nonneg (sq_nonneg _) le_rfl
  have hn : triangleGlobalNode M (conformingTriangleP1 M).node K i =
      triangleGlobalNode M (conformingTriangleP1 M).node L b :=
    Subtype.ext ((M.affine_referenceTriangleVertex K i).trans
      (h.symm.trans (M.affine_referenceTriangleVertex L b).symm))
  calc
    _ = f i L b := by simp [f, hn]
    _ ≤ ∑ j : Fin 3, f i L j := Finset.single_le_sum (fun j _ => hf i L j) (Finset.mem_univ b)
    _ ≤ ∑ T : M.elems, ∑ j : Fin 3, f i T j :=
      Finset.single_le_sum (fun T _ => Finset.sum_nonneg fun j _ => hf i T j) (Finset.mem_univ L)
    _ ≤ _ := Finset.single_le_sum
      (fun a _ => Finset.sum_nonneg fun T _ => Finset.sum_nonneg fun j _ => hf a T j)
      (Finset.mem_univ i)

/-- The triangle's gradient norm is controlled by its vertex-patch energy. -/
theorem poissonTriangle_cellGrad_le_patchEnergy (v : H[D]) (K : M.elems) :
    gradNorm (triangulationRestrictH1 M K v) ≤
      Real.sqrt (poissonTriangleVertexPatchEnergy M v K) :=
  poissonTriangle_cellGrad_le_patchEnergy_of_vertex M v K K 0 0 rfl

set_option maxHeartbeats 2400000 in
-- The centered element and arclength estimates use different dependent L² measures.
/-- Mean-free element and arclength estimates, together with the vertex
coefficient discrepancies, give the local bounds for the actual averaging
interpolant. The mean-free estimates need only the gradient on the cell. -/
theorem poissonTriangleP1Averaging_localBounds_of_centered
    (v : H[D]) {C₀ C₁ : ℝ} (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁)
    (hvol : ∀ K : M.elems, ‖weakDeriv (triangulationRestrictH1 M K v) 0 -
      poissonTriangleCellConstant M K (poissonTriangleCellMean M K v)‖ ≤
        C₀ * poissonTriangleSize (poissonTriangleSimplex M K) *
          gradNorm (triangulationRestrictH1 M K v))
    (hedge : ∀ (K : M.elems) (a : Fin 3), ‖poissonTriangleIncidenceTraceL M K a v -
      poissonTriangleEdgeConstant M K a (poissonTriangleCellMean M K v)‖ ≤
        C₀ * Real.sqrt (poissonTriangleIncidenceLength M K a) *
          gradNorm (triangulationRestrictH1 M K v))
    (hnodal : ∀ (K : M.elems) (i : Fin 3),
      |poissonTriangleP1AveragingData M v (K.1 i) - poissonTriangleCellMean M K v| ≤
        C₁ * Real.sqrt (poissonTriangleVertexPatchEnergy M v K)) :
    let e := v - (poissonTriangleP1AveragingInterpolant M v : H[D])
    ∀ K : M.elems,
      ‖weakDeriv (triangulationRestrictH1 M K e) 0‖ ≤
        (C₀ + C₁) * poissonTriangleSize (poissonTriangleSimplex M K) *
          Real.sqrt (poissonTriangleVertexPatchEnergy M v K) ∧
      ∀ a : Fin 3, ‖poissonTriangleIncidenceTraceL M K a e‖ ≤
        (C₀ + C₁) * Real.sqrt (poissonTriangleIncidenceLength M K a) *
          Real.sqrt (poissonTriangleVertexPatchEnergy M v K) := by
  intro e K
  let w : H[D] := poissonTriangleP1AveragingInterpolant M v
  let G := Real.sqrt (poissonTriangleVertexPatchEnergy M v K)
  let c := poissonTriangleCellMean M K v
  let h := poissonTriangleSize (poissonTriangleSimplex M K)
  have hG := poissonTriangle_cellGrad_le_patchEnergy M v K
  obtain ⟨hv, he⟩ := poissonTriangleP1Interpolant_centered_bounds M
    (poissonTriangleP1AveragingData M v) K (mul_nonneg h₁ (Real.sqrt_nonneg _)) (hnodal K)
  refine ⟨?_, fun a => ?_⟩
  · have hsub :
        weakDeriv (triangulationRestrictH1 M K e) 0 =
        weakDeriv (triangulationRestrictH1 M K v) 0 -
          weakDeriv (triangulationRestrictH1 M K w) 0 := by
      unfold triangulationRestrictH1
      change weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 (M.Kopens K) volume 0
        (restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.Kopens_le K) (v - w)) = _
      rw [map_sub, map_sub]
      rfl
    rw [hsub]
    let V₀ := weakDeriv (triangulationRestrictH1 M K v) 0
    let W := weakDeriv (triangulationRestrictH1 M K w) 0
    let Z := poissonTriangleCellConstant M K c
    change ‖V₀ - W‖ ≤ (C₀ + C₁) * h * G
    rw [show V₀ - W = (V₀ - Z) - (W - Z) by abel]
    calc
      _ ≤ ‖V₀ - Z‖ + ‖W - Z‖ := norm_sub_le _ _
      _ ≤ C₀ * h * G + h * (C₁ * G) :=
        add_le_add ((hvol K).trans (mul_le_mul_of_nonneg_left hG
          (mul_nonneg h₀ (poissonTriangleCellSize_pos M K).le))) hv
      _ = _ := by ring
  · let V₀ := poissonTriangleIncidenceTraceL M K a v
    let W := poissonTriangleIncidenceTraceL M K a w
    let Z := poissonTriangleEdgeConstant M K a c
    let d := Real.sqrt (poissonTriangleIncidenceLength M K a)
    change ‖poissonTriangleIncidenceTraceL M K a (v - w)‖ ≤ (C₀ + C₁) * d * G
    rw [map_sub]
    change ‖V₀ - W‖ ≤ _
    rw [show V₀ - W = (V₀ - Z) - (W - Z) by abel]
    calc
      _ ≤ ‖V₀ - Z‖ + ‖W - Z‖ := norm_sub_le _ _
      _ ≤ C₀ * d * G + d * (C₁ * G) :=
        add_le_add ((hedge K a).trans (mul_le_mul_of_nonneg_left hG
          (mul_nonneg h₀ (Real.sqrt_nonneg _)))) (he a)
      _ = _ := by ring

end
end ElmanSilvesterWathen.Chapter01
