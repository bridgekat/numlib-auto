/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTileFaceGeometry

/-! # Integrated normal traces on physical Cartesian bricks -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "H[" U "]" => SobolevEuclidean 3 1 2 U

variable {Ω : Opens V} {I : Type*} (M : PoissonBrickMesh Ω I)

local notation "K" i => M.partition.cell i
local notation "m[" i "]" => volume.restrict (M.partition.cell i : Set V)

/-- Restrict a scalar Sobolev function and its weak derivatives to an actual brick. -/
def stokesBrickCellRestrictL (i : I) : H[Ω] →L[ℝ] H[K i] :=
  SobolevMultiIndex.restrictL ℝ (basisFun (Fin 3) ℝ).toBasis 1 2 volume
    (M.partition.cell_le i)

private theorem brick_finiteMeasure (i : I) : IsFiniteMeasure (m[i]) :=
  isFiniteMeasure_restrict.2 ((M.bounded.subset (M.partition.cell_le i)).measure_lt_top.ne)

/-- The bounded physical volume integral on a fine brick. -/
def stokesBrickCellIntegralL (i : I) : H[K i] →L[ℝ] ℝ := by
  let _ := brick_finiteMeasure M i
  exact Elliptic.load (K i) (Lp.const 2 (m[i]) 1)

/-- The volume integral evaluates the physical Sobolev representative. -/
theorem stokesBrickCellIntegralL_apply (i : I) (u : H[K i]) :
    stokesBrickCellIntegralL M i u = ∫ x in (K i : Set V), fn u x := by
  let _ := brick_finiteMeasure M i
  rw [stokesBrickCellIntegralL, Elliptic.load_apply]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := 2) (μ := m[i]) (1 : ℝ)] with x hx
  rw [hx, Function.const_apply, one_mul]

/-- The bounded physical mean on a fine brick. -/
def stokesBrickCellMeanL (i : I) : H[K i] →L[ℝ] ℝ :=
  (volume.real (K i : Set V))⁻¹ • stokesBrickCellIntegralL M i

/-- The mean evaluates the volume-normalized integral of the actual function. -/
theorem stokesBrickCellMeanL_apply (i : I) (u : H[K i]) :
    stokesBrickCellMeanL M i u =
      (∫ x in (K i : Set V), fn u x) / volume.real (K i : Set V) := by
  rw [stokesBrickCellMeanL, smul_apply, smul_eq_mul, div_eq_inv_mul,
    stokesBrickCellIntegralL_apply]

/-- The mean of a global field restricted to its physical brick. -/
def stokesBrickGlobalCellMeanL (i : I) : H[Ω] →L[ℝ] ℝ :=
  (stokesBrickCellMeanL M i).comp (stokesBrickCellRestrictL M i)

/-- The global cell mean uses the actual almost-everywhere representative. -/
theorem stokesBrickGlobalCellMeanL_apply (i : I) (u : H[Ω]) :
    stokesBrickGlobalCellMeanL M i u =
      (∫ x in (K i : Set V), fn u x) / volume.real (K i : Set V) := by
  rw [stokesBrickGlobalCellMeanL, ContinuousLinearMap.comp_apply, stokesBrickCellMeanL_apply]
  congr 1
  exact integral_congr_ae (SobolevMultiIndex.fn_restrictL _ u)

namespace StokesBrickCartesianCell

variable {M} {i : I} (C : StokesBrickCartesianCell M i)

/-- The physical area of a Cartesian facet normal to the given axis. -/
def traceArea (a : Fin 3) : ℝ := ∏ k ∈ Finset.univ.erase a, C.width k

/-- A Cartesian facet has positive physical area. -/
theorem traceArea_pos (a : Fin 3) : 0 < C.traceArea a :=
  Finset.prod_pos fun k _ => C.width_pos k

/-- Brick volume is the normal width times the physical facet area. -/
theorem width_mul_traceArea (a : Fin 3) :
    C.width a * C.traceArea a = volume.real (K i : Set V) := by
  rw [traceArea, C.volumeReal_eq, Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]

/-- The affine endpoint weight of the normal derivative in an unsigned face integral. -/
def traceWeight (a : Fin 3) (upper : Bool) (x : V) : ℝ :=
  stokesBrickUnitCoordinates C.lower C.width x a - if upper then 0 else 1

private theorem traceWeight_continuous (a : Fin 3) (upper : Bool) :
    Continuous (C.traceWeight a upper) := by
  unfold traceWeight stokesBrickUnitCoordinates
  fun_prop

private theorem traceWeight_abs_le (a : Fin 3) (upper : Bool) {x : V} (hx : x ∈ (K i : Set V)) :
    |C.traceWeight a upper x| ≤ 1 := by
  have ht := C.unitCoord_mem hx a
  have hh : 0 ≤ stokesBrickUnitCoordinates C.lower C.width x a ∧
      stokesBrickUnitCoordinates C.lower C.width x a ≤ 1 := ht
  cases upper <;> simp only [traceWeight, Bool.false_eq_true, ite_false, ite_true] <;>
    rw [abs_le] <;> constructor <;> linarith only [hh.1, hh.2]

private theorem traceWeight_memLp (a : Fin 3) (upper : Bool) :
    MemLp (C.traceWeight a upper) 2 (m[i]) := by
  let _ := brick_finiteMeasure M i
  apply MemLp.of_bound (C.traceWeight_continuous a upper).aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem (K i).isOpen.measurableSet] with x hx
  exact C.traceWeight_abs_le a upper hx

private def traceWeightLp (a : Fin 3) (upper : Bool) : Lp ℝ 2 (m[i]) :=
  (C.traceWeight_memLp a upper).toLp _

private def weightedPartialL (a : Fin 3) (upper : Bool) : H[K i] →L[ℝ] ℝ :=
  (innerSL ℝ (C.traceWeightLp a upper)).comp
    (weakDerivL ℝ (basisFun (Fin 3) ℝ).toBasis 1 2 (K i) volume (MultiIndexLE.single a))

private theorem weightedPartialL_apply (a : Fin 3) (upper : Bool) (u : H[K i]) :
    C.weightedPartialL a upper u =
      ∫ x in (K i : Set V), C.traceWeight a upper x * weakDeriv u (MultiIndexLE.single a) x := by
  change ⟪C.traceWeightLp a upper, weakDeriv u (MultiIndexLE.single a)⟫_ℝ = _
  rw [L2.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [(C.traceWeight_memLp a upper).coeFn_toLp] with x hx
  change C.traceWeightLp a upper x = _ at hx
  rw [hx]

/-- The integrated scalar trace on one Cartesian face, from its weak volume formula. -/
def integratedTraceL (a : Fin 3) (upper : Bool) : H[K i] →L[ℝ] ℝ :=
  (C.width a)⁻¹ • stokesBrickCellIntegralL M i + C.weightedPartialL a upper

/-- The integrated trace uses the actual weak normal derivative. -/
theorem integratedTraceL_apply (a : Fin 3) (upper : Bool) (u : H[K i]) :
    C.integratedTraceL a upper u =
      (C.width a)⁻¹ * (∫ x in (K i : Set V), fn u x) +
      ∫ x in (K i : Set V), C.traceWeight a upper x * weakDeriv u (MultiIndexLE.single a) x := by
  rw [integratedTraceL, add_apply, smul_apply,
    smul_eq_mul, stokesBrickCellIntegralL_apply, weightedPartialL_apply]

/-- The physical volume mean contributes its product with the face area. -/
theorem integratedTrace_sub_mean (a : Fin 3) (upper : Bool) (u : H[K i]) :
    C.integratedTraceL a upper u - C.traceArea a * stokesBrickCellMeanL M i u =
      ∫ x in (K i : Set V), C.traceWeight a upper x * weakDeriv u (MultiIndexLE.single a) x := by
  rw [C.integratedTraceL_apply, stokesBrickCellMeanL_apply, ← C.width_mul_traceArea a]
  field_simp [(C.width_pos a).ne', (C.traceArea_pos a).ne']
  ring

private theorem traceWeight_norm_sq_le (a : Fin 3) (upper : Bool) :
    ‖C.traceWeightLp a upper‖ ^ 2 ≤ volume.real (K i : Set V) := by
  let _ := brick_finiteMeasure M i
  rw [L2.norm_sq_eq_integral_sq]
  have hh : ∀ᵐ x ∂m[i], (C.traceWeightLp a upper x) ^ 2 ≤ (1 : ℝ) := by
    filter_upwards [(C.traceWeight_memLp a upper).coeFn_toLp,
      ae_restrict_mem (K i).isOpen.measurableSet] with x hx hk
    change C.traceWeightLp a upper x = _ at hx
    rw [hx, ← sq_abs]
    simpa only [one_pow] using
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 (C.traceWeight_abs_le a upper hk)
  refine (integral_mono_ae (Lp.memLp (C.traceWeightLp a upper)).integrable_sq
    (integrable_const _) hh).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one]

/-- The centered face integral only needs the normal weak derivative,
with physical cell volume as the squared constant. -/
theorem integratedTrace_sub_mean_sq_le (a : Fin 3) (upper : Bool) (u : H[K i]) :
    (C.integratedTraceL a upper u - C.traceArea a * stokesBrickCellMeanL M i u) ^ 2 ≤
      volume.real (K i : Set V) * ‖weakDeriv u (MultiIndexLE.single a)‖ ^ 2 := by
  rw [C.integratedTrace_sub_mean, ← C.weightedPartialL_apply]
  change ⟪C.traceWeightLp a upper, weakDeriv u (MultiIndexLE.single a)⟫_ℝ ^ 2 ≤ _
  rw [← sq_abs]
  calc
    _ ≤ (‖C.traceWeightLp a upper‖ * ‖weakDeriv u (MultiIndexLE.single a)‖) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (abs_real_inner_le_norm _ _)
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (C.traceWeight_norm_sq_le a upper) (sq_nonneg _)

private theorem weighted_integrable (a : Fin 3) (upper : Bool) (u : H[K i]) :
    Integrable (fun x => C.traceWeight a upper x * weakDeriv u (MultiIndexLE.single a) x)
      (m[i]) := by
  have h := (Lp.memLp (C.traceWeightLp a upper)).integrable_mul
    (Lp.memLp (weakDeriv u (MultiIndexLE.single a)))
  apply h.congr
  filter_upwards [(C.traceWeight_memLp a upper).coeFn_toLp] with x hx
  change C.traceWeightLp a upper x = _ at hx
  simp only [Pi.mul_apply, hx]

/-- Weak Gauss–Green in one physical coordinate with unsigned face integrals. -/
theorem integratedTrace_sub_eq_integral_partial (a : Fin 3) (u : H[K i]) :
    C.integratedTraceL a true u - C.integratedTraceL a false u =
      ∫ x in (K i : Set V), weakDeriv u (MultiIndexLE.single a) x := by
  rw [C.integratedTraceL_apply, C.integratedTraceL_apply, add_sub_add_left_eq_sub,
    ← integral_sub (C.weighted_integrable a true u) (C.weighted_integrable a false u)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [traceWeight, Bool.false_eq_true, ite_true, ite_false, sub_zero]
    ring

/-- The integrated face trace of a global field is computed on its actual cell restriction. -/
def globalIntegratedTraceL (a : Fin 3) (upper : Bool) : H[Ω] →L[ℝ] ℝ :=
  (C.integratedTraceL a upper).comp (stokesBrickCellRestrictL M i)

end StokesBrickCartesianCell
end
end ElmanSilvesterWathen.Chapter03
