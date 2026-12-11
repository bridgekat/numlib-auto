/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.ResidualLocalization

/-!
# Elman, Silvester and Wathen, Chapter 1: Weighted physical residual duality on conforming triangles

This module accompanies Chapter 1 of [elman2014finite]. Arclength on the edge of a physical triangle
at a given incidence.
-/

namespace ElmanSilvesterWathen.Chapter01

open Chapter06 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "L²[" D "]" => Lp ℝ 2 (volume.restrict (D : Set V))
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {D : Opens V} (M : Triangulation D)

local notation "K°[" K "]" => M.Kopens K

/-- Arclength on the edge of a physical triangle at a given incidence. -/
abbrev poissonTriangleIncidenceMeasure (K : M.elems) (a : Fin 3) : Measure V :=
  edgeMeasure (K.1 a) (K.1 (a + 1))

/-- Length of a physical triangle edge. -/
def poissonTriangleIncidenceLength (K : M.elems) (a : Fin 3) : ℝ :=
  dist (K.1 a) (K.1 (a + 1))

/-- Every edge of a nondegenerate triangular cell has positive length. -/
theorem poissonTriangleIncidenceLength_pos (K : M.elems) (a : Fin 3) :
    0 < poissonTriangleIncidenceLength M K a := by
  apply dist_pos.mpr
  intro h
  have he := (M.li_rot K a).ne_zero (0 : Fin 2)
  exact he (show K.1 (a + 1) - K.1 a = 0 from sub_eq_zero.mpr h.symm)

/-- Every triangular cell has positive diameter. -/
theorem poissonTriangleCellSize_pos (K : M.elems) :
    0 < poissonTriangleSize (poissonTriangleSimplex M K) := by
  refine (poissonTriangleIncidenceLength_pos M K 0).trans_le ?_
  exact Metric.dist_le_diam_of_mem (finite_range _).isBounded (mem_range_self _) (mem_range_self _)

/-- The physical weak cell trace, restricted to arclength on one edge. -/
def poissonTriangleIncidenceTraceL (K : M.elems) (a : Fin 3) :
    H[D] →L[ℝ] Lp ℝ 2 (poissonTriangleIncidenceMeasure M K a) :=
  (Lp.monoMeasureL (edgeMeasure_le_triangleBoundaryMeasure K.1 a)).comp (M.elemTraceL 2 p₂ K)

/-- The incidence-edge trace and the cell-boundary trace agree almost everywhere on the
edge. -/
theorem poissonTriangleIncidenceTraceL_ae_eq (K : M.elems) (a : Fin 3) (v : H[D]) :
    (poissonTriangleIncidenceTraceL M K a v : V → ℝ) =ᵐ[poissonTriangleIncidenceMeasure M K a]
      (M.elemTraceL 2 p₂ K v : V → ℝ) :=
  Lp.coeFn_monoMeasureL (edgeMeasure_le_triangleBoundaryMeasure K.1 a) _

/-- The conforming physical P₁ tests having homogeneous full trace. -/
def poissonTriangleP1ClosedTestSpace : Submodule ℝ H[D] :=
  M.polySpace 2 1 ⊓ (M.traceL 2 p₂).ker

local notation "L²∂[" K "," a "]" => Lp ℝ 2 (poissonTriangleIncidenceMeasure M K a)

/-- A scalar load assembled from the cell residual and the edge-incidence residuals. -/
def poissonTriangleVolumeEdgeDual (r : ∀ K, L²[K°[K]])
    (s : ∀ (K : M.elems) (a : Fin 3), L²∂[K,a]) : H[D] →L[ℝ] ℝ :=
  ∑ K, ((innerSL ℝ (r K)).comp
    ((weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 K°[K] volume 0).comp
      (restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.Kopens_le K))) -
    ∑ a, (innerSL ℝ (s K a)).comp (poissonTriangleIncidenceTraceL M K a))

/-- The volume-edge dual functional is the sum of cell residual pairings and edge trace
pairings. -/
theorem poissonTriangleVolumeEdgeDual_apply (r : ∀ K, L²[K°[K]])
    (s : ∀ (K : M.elems) (a : Fin 3), L²∂[K,a]) (v : H[D]) :
    poissonTriangleVolumeEdgeDual M r s v =
      ∑ K, (⟪r K, weakDeriv (triangulationRestrictH1 M K v) 0⟫_ℝ -
        ∑ a, ⟪s K a, poissonTriangleIncidenceTraceL M K a v⟫_ℝ) := by
  simp only [poissonTriangleVolumeEdgeDual, sum_apply, sub_apply]
  rfl

/-- The physical volume and edge pieces of the squared scalar residual indicator. -/
def poissonTriangleVolumeEdgeWeightedSq (r : ∀ K, L²[K°[K]])
    (s : ∀ (K : M.elems) (a : Fin 3), L²∂[K,a]) : ℝ :=
  ∑ K, (poissonTriangleSize (poissonTriangleSimplex M K) ^ 2 * ‖r K‖ ^ 2 +
    ∑ a, poissonTriangleIncidenceLength M K a * ‖s K a‖ ^ 2)

/-- The weighted sum of squared cell residual and edge trace norms is nonnegative. -/
theorem poissonTriangleVolumeEdgeWeightedSq_nonneg (r : ∀ K, L²[K°[K]])
    (s : ∀ (K : M.elems) (a : Fin 3), L²∂[K,a]) :
    0 ≤ poissonTriangleVolumeEdgeWeightedSq M r s :=
  Finset.sum_nonneg fun K _ => add_nonneg (by positivity)
    (Finset.sum_nonneg fun a _ =>
      mul_nonneg (poissonTriangleIncidenceLength_pos M K a).le (sq_nonneg _))

/-- The squared test norm dual to the physical residual weights. -/
def poissonTriangleWeightedDefectSq (v : H[D]) : ℝ :=
  ∑ K, ((‖weakDeriv (triangulationRestrictH1 M K v) 0‖ /
      poissonTriangleSize (poissonTriangleSimplex M K)) ^ 2 +
    ∑ a, (‖poissonTriangleIncidenceTraceL M K a v‖ /
      Real.sqrt (poissonTriangleIncidenceLength M K a)) ^ 2)

/-- A quantitative full-trace P₁ approximation property on a triangulation.
The same conforming polynomial must control both scaled defects. -/
def PoissonTriangleP1WeightedApproximation (C : ℝ) : Prop :=
  ∀ v : H[D], M.traceL 2 p₂ v = 0 →
    ∃ w : poissonTriangleP1ClosedTestSpace M,
      poissonTriangleWeightedDefectSq M (v - (w : H[D])) ≤ (C * gradNorm v) ^ 2

set_option maxHeartbeats 1900000 in
-- Cauchy–Schwarz uses a dependent cell type and the physical edge trace restrictions.
/-- The absolute volume-edge dual functional is bounded by the energy norm times the square
root of the weighted residual sum. -/
theorem poissonTriangleVolumeEdgeDual_abs_le (r : ∀ K, L²[K°[K]])
    (s : ∀ (K : M.elems) (a : Fin 3), L²∂[K,a]) (v : H[D]) :
    |poissonTriangleVolumeEdgeDual M r s v| ≤
      Real.sqrt (poissonTriangleVolumeEdgeWeightedSq M r s) *
        Real.sqrt (poissonTriangleWeightedDefectSq M v) := by
  let cellWeight (K : M.elems) := poissonTriangleSize (poissonTriangleSimplex M K)
  let edgeWeight (K : M.elems) (a : Fin 3) := Real.sqrt (poissonTriangleIncidenceLength M K a)
  let cellRes (K : M.elems) := cellWeight K * ‖r K‖
  let cellDef (K : M.elems) := ‖weakDeriv (triangulationRestrictH1 M K v) 0‖ / cellWeight K
  let edgeRes (K : M.elems) (a : Fin 3) := edgeWeight K a * ‖s K a‖
  let edgeDef (K : M.elems) (a : Fin 3) := ‖poissonTriangleIncidenceTraceL M K a v‖ / edgeWeight K a
  let R (z : M.elems × Option (Fin 3)) := z.2.elim (cellRes z.1) (edgeRes z.1)
  let E (z : M.elems × Option (Fin 3)) := z.2.elim (cellDef z.1) (edgeDef z.1)
  have hres : (∑ z, R z ^ 2) = poissonTriangleVolumeEdgeWeightedSq M r s := by
    simp only [Fintype.sum_prod_type, Fintype.sum_option, R, Option.elim_none, Option.elim_some,
      cellRes, edgeRes, cellWeight, edgeWeight, mul_pow, poissonTriangleVolumeEdgeWeightedSq,
      Real.sq_sqrt (poissonTriangleIncidenceLength_pos M _ _).le]
  have hdef : (∑ z, E z ^ 2) = poissonTriangleWeightedDefectSq M v := by
    simp only [Fintype.sum_prod_type, Fintype.sum_option, E, Option.elim_none, Option.elim_some]
    rfl
  rw [poissonTriangleVolumeEdgeDual_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ K, (cellRes K * cellDef K + ∑ a, edgeRes K a * edgeDef K a) := by
      refine Finset.sum_le_sum fun K _ => (abs_sub _ _).trans (add_le_add ?_ ?_)
      · have hz : cellWeight K ≠ 0 := (poissonTriangleCellSize_pos M K).ne'
        dsimp only [cellRes, cellDef]
        calc
          _ ≤ ‖r K‖ * ‖weakDeriv (triangulationRestrictH1 M K v) 0‖ := abs_real_inner_le_norm _ _
          _ = _ := by field_simp [hz]
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        have hz : edgeWeight K a ≠ 0 :=
          (Real.sqrt_pos.2 (poissonTriangleIncidenceLength_pos M K a)).ne'
        dsimp only [edgeRes, edgeDef]
        calc
          _ ≤ ‖s K a‖ * ‖poissonTriangleIncidenceTraceL M K a v‖ := abs_real_inner_le_norm _ _
          _ = _ := by field_simp [hz]
    _ = ∑ z, R z * E z := by
      simp only [Fintype.sum_prod_type, Fintype.sum_option, R, E, Option.elim_none,
        Option.elim_some]
    _ ≤ _ := by simpa only [hres, hdef] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ R E

/-- Under the weighted approximation property, orthogonality to the actual
homogeneous P₁ tests bounds the assembled physical dual residual. -/
theorem poissonTriangleVolumeEdgeDual_bound {C : ℝ} (hC : 0 ≤ C)
    (happrox : PoissonTriangleP1WeightedApproximation M C) (r : ∀ K, L²[K°[K]])
    (s : ∀ (K : M.elems) (a : Fin 3), L²∂[K,a])
    (horth : ∀ w : poissonTriangleP1ClosedTestSpace M, poissonTriangleVolumeEdgeDual M r s w = 0)
    (v : H[D]) (hv : M.traceL 2 p₂ v = 0) :
    |poissonTriangleVolumeEdgeDual M r s v| ≤
      C * gradNorm v * Real.sqrt (poissonTriangleVolumeEdgeWeightedSq M r s) := by
  obtain ⟨w, hw⟩ := happrox v hv
  have hd := (Real.sqrt_le_sqrt hw).trans_eq
    (Real.sqrt_sq (mul_nonneg hC (gradNorm_nonneg v)))
  have he : poissonTriangleVolumeEdgeDual M r s (v - (w : H[D])) =
      poissonTriangleVolumeEdgeDual M r s v := by
    rw [map_sub, horth w, sub_zero]
  rw [← he]
  exact (poissonTriangleVolumeEdgeDual_abs_le M r s _).trans
    ((mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))

end
end ElmanSilvesterWathen.Chapter01
