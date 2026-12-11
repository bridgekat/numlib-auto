/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section05

/-!
# Elman, Silvester and Wathen, Chapter 1: Norms on fitted rectangular partitions

This module accompanies Chapter 1 of [elman2014finite]. On a fitted rectangular partition the
squared gradient norms of the cell restrictions sum to the global squared gradient norm.
-/

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => (volume.restrict (Ω : Set V))

private abbrev restrictH1 {T Ω : Opens V} (h : T ≤ Ω) (u : H[Ω]) : H[T] :=
  restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume h u

/-- On a fitted rectangular partition the squared gradient norms of the
cell restrictions sum to the global squared gradient norm. -/
theorem poissonRectanglePartition_gradNorm_sq_sum {Ω : Opens V} {I : Type*} [Fintype I]
    (M : PoissonRectanglePartition Ω I) (v : H[Ω]) :
    (∑ i, gradNorm (restrictH1 (M.cell_le i) v) ^ 2) = gradNorm v ^ 2 := by
  have hV := memSobolev_fn v
  have h := sobolevSeminorm_rpow_eq_sum (p := 2) ENNReal.ofNat_ne_top
    M.cell_le M.pairwise_disjoint M.ae_union hV
  simp only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), ENNReal.rpow_natCast] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.pow_ne_top
    (hV.mono_set (M.cell_le i)).sobolevSeminorm_ne_top)] at he
  have hS : poissonTriangleDerivativeSq Ω 1 (fn v) =
      ∑ i, poissonTriangleDerivativeSq (M.cells i).cell 1 (fn v) := by
    simpa only [poissonTriangleDerivativeSq, ENNReal.toReal_pow] using he
  rw [← poissonTriangleDerivativeSq_one, hS]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← poissonTriangleDerivativeSq_one]
  unfold poissonTriangleDerivativeSq
  rw [sobolevSeminorm_congr_ae (fn_restrictL (M.cell_le i) v)]

/-- Squared (L^2) norms, including those of discontinuous functions,
add over the fitted cells. -/
theorem poissonRectanglePartition_LpTwo_sq_sum {Ω : Opens V} {I : Type*} [Fintype I]
    (M : PoissonRectanglePartition Ω I) (f : Lp ℝ 2 μ[Ω]) :
    ‖f‖ ^ 2 = ∑ i, ‖Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) f‖ ^ 2 := by
  let T (i : I) := (M.cells i).cell
  simp only [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
  rw [← setIntegral_congr_set M.ae_union]
  have hi : IntegrableOn (fun x : V => f x * f x) (Ω : Set V) :=
    (Lp.memLp f).integrable_mul (Lp.memLp f)
  change (∫ x in ⋃ j, (T j : Set V), f x * f x) = _
  rw [integral_iUnion_fintype (fun j => (T j).isOpen.measurableSet) M.pairwise_disjoint
    (fun j => hi.mono_set (M.cell_le j))]
  refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
  have h := Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le j) le_rfl) f
  exact h.symm.mul h.symm

/-- A fitted rectangular partition decomposes the squared (L^2) norm
of the volume values of a Sobolev function. -/
theorem poissonRectanglePartition_L2_sq_sum {Ω : Opens V} {I : Type*} [Fintype I]
    (M : PoissonRectanglePartition Ω I) (u : H[Ω]) :
    ‖weakDeriv u 0‖ ^ 2 = ∑ i, ‖weakDeriv (restrictH1 (M.cell_le i) u) 0‖ ^ 2 :=
  poissonRectanglePartition_LpTwo_sq_sum M (weakDeriv u 0)

end
end ElmanSilvesterWathen.Chapter01
