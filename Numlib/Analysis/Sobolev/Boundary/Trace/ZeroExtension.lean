/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Trace.Data
import Numlib.Analysis.Sobolev.Zero

/-!
# Zero extension from Green's formula for a Sobolev trace
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff Distributions ENNReal

noncomputable section

namespace BoundaryData.TraceFamily

variable {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {B : BoundaryData Ω}
  (T : B.TraceFamily)

local notation "𝔼" => EuclideanSpace ℝ (Fin N)

/-- For a Sobolev function with zero trace, the weak partial derivative of
its zero extension is the zero extension of its weak partial derivative.
Green's formula for the given trace family removes the boundary term. -/
theorem hasWeakIteratedLineDerivOn_indicator_of_traceL_eq_zero (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {u : SobolevEuclidean N 1 p Ω} (hu : T.traceL p hp u = 0)
    (i : Fin N) :
    HasWeakIteratedLineDerivOn ![EuclideanSpace.single i (1 : ℝ)]
      ((Ω : Set 𝔼).indicator (fn u))
      ((Ω : Set 𝔼).indicator (weakDeriv u (MultiIndexLE.single i))) ⊤ volume where
  locallyIntegrableOn :=
    ((SobolevMultiIndexZero.memLp_indicator_fn u).locallyIntegrable Fact.out).locallyIntegrableOn _
  locallyIntegrableOn_weakDeriv :=
    ((SobolevMultiIndexZero.memLp_indicator_weakDeriv u _).locallyIntegrable
      Fact.out).locallyIntegrableOn _
  integral_smul_eq φ := by
    have hG := T.green_contDiff p hp u φ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport i
    have h0 : ∫ x, (T.traceL p hp u : 𝔼 → ℝ) x * φ x * B.ν x i
        ∂B.σ = 0 := by
      rw [hu]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ p B.σ] with x hx
      rw [hx, Pi.zero_apply, zero_mul, zero_mul]
    rw [h0] at hG
    have hΩm := Ω.isOpen.measurableSet
    simp only [Opens.coe_top, Measure.restrict_univ, iteratedFDeriv_one_apply,
      Matrix.cons_val_zero, smul_eq_mul, pow_one]
    have e1 : (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) * (Ω : Set 𝔼).indicator (fn u) x)
        = (Ω : Set 𝔼).indicator fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) * fn u x := by
      funext x
      rw [Set.indicator_mul_right]
    have e2 : (fun x ↦ φ x * (Ω : Set 𝔼).indicator (weakDeriv u (MultiIndexLE.single i)) x)
        = (Ω : Set 𝔼).indicator fun x ↦ φ x * weakDeriv u (MultiIndexLE.single i) x := by
      funext x
      rw [Set.indicator_mul_right]
    rw [e1, e2, integral_indicator hΩm, integral_indicator hΩm]
    have e3 : ∫ x in (Ω : Set 𝔼), fderiv ℝ φ x (EuclideanSpace.single i 1) * fn u x
        = ∫ x in (Ω : Set 𝔼), fn u x * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    have e4 : ∫ x in (Ω : Set 𝔼), φ x * weakDeriv u (MultiIndexLE.single i) x
        = ∫ x in (Ω : Set 𝔼), weakDeriv u (MultiIndexLE.single i) x * φ x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    rw [e3, e4]
    linarith

/-- Every zero-trace Sobolev function extends by zero to a Sobolev function
on the whole space. The trace family supplies Green's formula. -/
theorem indicator_memSobolevMultiIndex_of_traceL_eq_zero (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {u : SobolevEuclidean N 1 p Ω} (hu : T.traceL p hp u = 0) :
    MemSobolevMultiIndex (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
      ((Ω : Set 𝔼).indicator (fn u)) 1 p ⊤ volume := by
  refine SobolevEuclidean.memSobolevMultiIndex_one_of_forall (Ω := ⊤) ?_
    (G := fun i ↦ (Ω : Set 𝔼).indicator (weakDeriv u (MultiIndexLE.single i))) (fun i ↦ ?_)
    fun i ↦ T.hasWeakIteratedLineDerivOn_indicator_of_traceL_eq_zero p hp hu i
  · simpa only [Opens.coe_top, Measure.restrict_univ] using
      SobolevMultiIndexZero.memLp_indicator_fn u
  · simpa only [Opens.coe_top, Measure.restrict_univ] using
      SobolevMultiIndexZero.memLp_indicator_weakDeriv u (MultiIndexLE.single i)

end BoundaryData.TraceFamily
