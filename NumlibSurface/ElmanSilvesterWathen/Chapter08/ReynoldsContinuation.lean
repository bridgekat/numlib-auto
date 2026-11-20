/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section02

/-!
# Reynolds-number continuation

A nearby solution on a continuous branch supplies a Newton starting pair
at a nonsingular parameter. The pressure corrections use a fixed gauge.
-/

open Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace ElmanSilvesterWathen.Chapter08

open Chapter03

variable {d : ℕ} (Ω : Opens (FlowSpace d)) (E : NavierStokesL4Embedding Ω)
  {σD : Measure (FlowSpace d)} (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
  (Q : Submodule ℝ (StokesPressure Ω))

local notation "V₀" => homogeneousVelocitySpace Ω traceD
local notation "X" => V₀ × Q
local notation "Y" => (V₀ →L[ℝ] ℝ) × (Q →L[ℝ] ℝ)

set_option maxHeartbeats 1200000 in
-- Allow the Newton chart and mixed derivative to elaborate at the selected viscosity.
/-- Reynolds-number continuation in §8.5 of [elman2014finite]. At a
nonsingular solution of a continuous branch, any sufficiently close
branch solution is a starting pair for the quadratically convergent
Newton iteration at the target Reynolds number. -/
theorem navierStokesContinuation {w : StokesBoundaryValues σD}
    {ℓ : StokesVelocity Ω →L[ℝ] ℝ} (lift : StokesVelocity Ω)
    (u : ℝ → V₀) (p : ℝ → Q) {I : Set ℝ} {R : ℝ} (hR : R ∈ I)
    (hbranch : ∀ r ∈ I, IsWeakNavierStokesForLoad Ω E traceD w r⁻¹ ℓ (lift + u r) (p r))
    (hcont : ContinuousWithinAt (fun r => (u r, p r)) I R)
    (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ e : V₀, stokesDivergence Ω e ∈ Q)
    (J : X ≃L[ℝ] Y)
    (hJ : (J : X →L[ℝ] Y) = navierStokesWeakJacobian Ω E traceD Q R⁻¹ (lift + u R)) :
    ∃ C > 0, ∀ᶠ R₀ in 𝓝[I] R,
      let x₀ : X := (u R₀, p R₀) - (u R, p R)
      let it := Newton.iterate (navierStokesNewtonChart Ω E traceD Q R⁻¹ (lift + u R))
        (navierStokesNewtonChartDerivative Ω E traceD Q R⁻¹ (lift + u R)) x₀
      Tendsto it atTop (𝓝 0) ∧
        ∀ k : ℕ, ‖it (k + 1)‖ ≤ C * ‖it k‖ ^ 2 ∧
          IsNavierStokesNewtonCorrection Ω E traceD R⁻¹ ℓ
            (lift + u R + (it k).1) (p R + (it k).2)
            (it (k + 1) - it k).1 (it (k + 1) - it k).2 := by
  obtain ⟨δ, hδ, C, hC, hh⟩ :=
    navierStokes_newton_local_quadratic Ω E traceD Q R⁻¹ (hbranch R hR) hQ hdiv J hJ
  have hi : Tendsto (fun s => (u s, p s) - (u R, p R)) (𝓝[I] R) (𝓝 (0 : X)) := by
    simpa only [sub_self] using hcont.tendsto.sub (tendsto_const_nhds (x := (u R, p R)))
  have hnorm : Tendsto (fun s => ‖(u s, p s) - (u R, p R)‖) (𝓝[I] R) (𝓝 0) := by
    simpa only [norm_zero] using hi.norm
  refine ⟨C, hC, ?_⟩
  filter_upwards [hnorm.eventually (eventually_lt_nhds hδ)] with r hr
  exact hh _ hr

end ElmanSilvesterWathen.Chapter08
