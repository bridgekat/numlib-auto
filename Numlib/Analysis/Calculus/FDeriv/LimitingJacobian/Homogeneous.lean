/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian

/-!
# Limiting Jacobians of positively homogeneous maps
-/

open Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If a positively homogeneous map agrees with a linear map on a nonempty
open set, that linear map belongs to its limiting Jacobian at zero. -/
theorem mem_limitingJacobianWithin_zero_of_eqOn_open_of_nonneg_homogeneous
    {f : E → F} {A : E →L[ℝ] F} {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (he : EqOn f A U) (hhom : ∀ (t : ℝ), 0 ≤ t → ∀ x, f (t • x) = t • f x) :
    A ∈ limitingJacobianWithin f univ 0 := by
  obtain ⟨u, hu⟩ := hne
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  let x (n : ℕ) := t n • u
  have hx : Tendsto x atTop (𝓝 0) := by
    have htendsto : Tendsto t atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [x, zero_smul] using htendsto.smul (tendsto_const_nhds (x := u))
  have hA (n : ℕ) : HasFDerivAt f A (x n) := by
    apply A.hasFDerivAt.congr_of_eventuallyEq
    have hs : Tendsto (fun y : E => (t n)⁻¹ • y) (𝓝 (x n)) (𝓝 u) := by
      have hc : ContinuousAt (fun y : E => (t n)⁻¹ • y) (x n) :=
        (continuous_const_smul ((t n)⁻¹ : ℝ)).continuousAt
      simpa only [x, inv_smul_smul₀ (ht n).ne'] using hc.tendsto
    filter_upwards [hs.eventually (hU.mem_nhds hu)] with y hy
    have hy' := he hy
    have hsc := hhom (t n) (ht n).le ((t n)⁻¹ • y)
    rw [hy', smul_inv_smul₀ (ht n).ne', ← map_smul, smul_inv_smul₀ (ht n).ne'] at hsc
    exact hsc
  exact ⟨x, fun n => ⟨mem_univ _, (hA n).differentiableAt⟩, hx,
    tendsto_const_nhds.congr fun n => (hA n).fderiv.symm⟩
