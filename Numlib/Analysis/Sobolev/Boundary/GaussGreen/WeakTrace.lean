/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Trace.Data

/-!
# Weak Gauss–Green with a constant test
-/

open EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal Topology

namespace BoundaryData.TraceFamily

/-- Gauss–Green with a constant test on a bounded domain, at every
finite Sobolev exponent including one. -/
theorem integral_weakDeriv_eq_trace_normal {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {B : BoundaryData Ω} (T : B.TraceFamily) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : SobolevEuclidean n 1 p Ω) (i : Fin n) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      weakDeriv u (MultiIndexLE.single i) x) =
      ∫ x, T.traceL p hp u x * B.ν x i ∂B.σ := by
  let V := EuclideanSpace ℝ (Fin n)
  let μ := volume.restrict (Ω : Set V)
  obtain ⟨φ, hf, hf₁, hfc, _⟩ :=
    B.isBounded.isCompact_closure.exists_contDiff_eqOn_one_hasCompactSupport
      isOpen_univ (Set.subset_univ _)
  have hder (x : V) (hx : x ∈ Ω) : fderiv ℝ φ x = 0 := by
    have heq : (fun _ : V => (1 : ℝ)) =ᶠ[𝓝 x] φ := by
      filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
      exact (hf₁ (subset_closure hy)).symm
    exact ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq heq.symm).fderiv
  have hg := T.green_contDiff p hp u φ (hf.of_le (by simp)) hfc i
  have h1 : (∫ x, weakDeriv u (MultiIndexLE.single i) x * φ x ∂μ) =
      ∫ x, weakDeriv u (MultiIndexLE.single i) x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [show φ x = 1 from hf₁ (subset_closure hx), mul_one]
  have h2 : (∫ x, fn u x * fderiv ℝ φ x (single i 1) ∂μ) = 0 := by
    have h0 : (fun x => fn u x * fderiv ℝ φ x (single i 1)) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      simp only [hder x hx, zero_apply, mul_zero]
    exact (integral_congr_ae h0).trans (by simp)
  have hb : (∫ x, T.traceL p hp u x * φ x * B.ν x i ∂B.σ) =
      ∫ x, T.traceL p hp u x * B.ν x i ∂B.σ := by
    apply integral_congr_ae
    filter_upwards [B.ae_mem_frontier] with x hx
    rw [show φ x = 1 from hf₁ (frontier_subset_closure hx), mul_one]
  change (∫ x, weakDeriv u (MultiIndexLE.single i) x * φ x ∂μ) +
    (∫ x, fn u x * fderiv ℝ φ x (single i 1) ∂μ) =
      ∫ x, T.traceL p hp u x * φ x * B.ν x i ∂B.σ at hg
  rwa [h1, h2, add_zero, hb] at hg

end BoundaryData.TraceFamily
