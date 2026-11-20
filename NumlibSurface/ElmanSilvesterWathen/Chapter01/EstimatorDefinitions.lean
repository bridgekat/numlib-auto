/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section05

/-!
# Poisson energy errors and estimator effectivity

This module formalizes the energy-based comparison and estimator criteria in
§§1.5.1–1.5.2 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open MeasureTheory TopologicalSpace SobolevMultiIndex

variable {n : ℕ} {Ω : Opens (FlowSpace n)}

set_option hygiene false in
local notation "H" => SobolevEuclidean n 1 2 Ω

variable {σD σN : Measure (FlowSpace n)}
  {traceD : H →L[ℝ] Lp ℝ 2 σD} {traceN : H →L[ℝ] Lp ℝ 2 σN}
  {gN : Lp ℝ 2 σN} {f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))}
  {free : Submodule ℝ H} {u uh : H}

/-- Reference energy error computed from the exact and discrete gradient
energies in the numerical comparison of §1.5.2. -/
noncomputable def poissonReferenceEnergyError (u uh : H) : ℝ :=
  Real.sqrt |gradNorm u ^ 2 - gradNorm uh ^ 2|

/-- For homogeneous essential data, the square root of the energy difference
is the Galerkin energy error. -/
theorem poissonReferenceEnergyError_eq (hfree : free ≤ traceD.ker)
    (hu : isWeakPoissonSolution Ω traceD traceN 0 gN f u)
    (hh : isPoissonGalerkinSolution free 0 (poissonLoad traceN f gN) uh) :
    poissonReferenceEnergyError u uh = gradNorm (u - uh) := by
  have hv : (0 : H) ∈ poissonDiscreteSpaces free 0 := by
    change (0 : H) - 0 ∈ free
    simp
  have h := poissonGalerkin_error_pythagoras hfree hu hh hv
  rw [sub_zero, sub_zero] at h
  have hdiff : gradNorm u ^ 2 - gradNorm uh ^ 2 = gradNorm (u - uh) ^ 2 := by
    linarith only [h]
  rw [poissonReferenceEnergyError, hdiff, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_sq (gradNorm_nonneg _)]

/-- Global estimator from the cellwise squared energy estimators in (1.87). -/
noncomputable def poissonGlobalEstimator {ι : Type*} [Fintype ι] (η : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, η i ^ 2)

/-- The effectivity index is the ratio of the global estimator to the
reference error. The comparison uses positive reference errors. -/
noncomputable def poissonEffectivityIndex {ι : Type*} [Fintype ι] (η : ι → ℝ) (E : ℝ) : ℝ :=
  poissonGlobalEstimator η / E

/-- Asymptotic exactness means convergence of the effectivity index to
one along a family with eventually positive reference error. -/
def IsAsymptoticallyExactPoissonEstimator {ι : Type*} (Cell : ι → Type*)
    [∀ i, Fintype (Cell i)] (ℱ : Filter ι) (η : ∀ i, Cell i → ℝ) (E : ι → ℝ) : Prop :=
  (∀ᶠ i in ℱ, 0 < E i) ∧ Filter.Tendsto (fun i => poissonEffectivityIndex (η i) (E i)) ℱ (nhds 1)

/-- **Equation (1.87)** of [elman2014finite]. A common constant gives
reliability over the mesh family. -/
def IsReliablePoissonEstimator {ι : Type*} (Cell : ι → Type*)
    [∀ i, Fintype (Cell i)] (η : ∀ i, Cell i → ℝ) (E : ι → ℝ) : Prop :=
  ∃ C > 0, ∀ i, E i ^ 2 ≤ C * ∑ T, η i T ^ 2

/-- **Equation (1.88)** of [elman2014finite]. Local efficiency compares the
cell estimator with the energy error on its adjoining patch. -/
def IsLocallyEfficientPoissonEstimator {ι : Type*} (Cell : ι → Type*)
    (η patchError : ∀ i, Cell i → ℝ) : Prop :=
  ∃ C > 0, ∀ i T, η i T ≤ C * patchError i T

/-- Under reliability, the effectivity index has a positive lower bound at
every positive reference error in the family. -/
theorem poissonEffectivityIndex_lower_of_reliable {ι : Type*} (Cell : ι → Type*)
    [∀ i, Fintype (Cell i)] {η : ∀ i, Cell i → ℝ} {E : ι → ℝ}
    (h : IsReliablePoissonEstimator Cell η E) :
    ∃ c > 0, ∀ i, 0 < E i → c ≤ poissonEffectivityIndex (η i) (E i) := by
  obtain ⟨C, hC, h⟩ := h
  have hs : 0 < Real.sqrt C := Real.sqrt_pos_of_pos hC
  refine ⟨(Real.sqrt C)⁻¹, inv_pos.mpr hs, fun i hi => ?_⟩
  have hE := Real.sqrt_le_sqrt (h i)
  rw [Real.sqrt_sq hi.le, Real.sqrt_mul hC.le] at hE
  rw [poissonEffectivityIndex, le_div_iff₀ hi, inv_mul_eq_div, div_le_iff₀ hs]
  simpa only [poissonGlobalEstimator, mul_comm] using hE

end ElmanSilvesterWathen.Chapter01
