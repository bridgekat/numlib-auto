/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section02

/-!
# Newton iteration from arbitrary initial pressure

The initial pressure can be absorbed into the first pressure
correction in (8.32) of [elman2014finite]. From the first updated
pair onward the pressure is in the chosen gauge. The velocity
sequence and the quadratic estimates come from the mixed chart.
-/

open Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace ElmanSilvesterWathen.Chapter08

open Chapter03

variable {d : ℕ} (Ω : Opens (FlowSpace d)) (E : NavierStokesL4Embedding Ω)
  {σD : Measure (FlowSpace d)} (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
  (Q : Submodule ℝ (StokesPressure Ω)) (ν : ℝ)

local notation "V₀" => homogeneousVelocitySpace Ω traceD
local notation "X" => V₀ × Q
local notation "Y" => (V₀ →L[ℝ] ℝ) × (Q →L[ℝ] ℝ)

set_option maxHeartbeats 1200000 in
-- The first step compares two pressure corrections in the nested weak spaces.
/-- The local Newton theorem in §8.2.2 of [elman2014finite] allows an arbitrary
initial pressure. One mixed correction enters the chosen gauge, and the
velocity and every later pressure use the same quadratically convergent
trajectory for all choices of the initial pressure. -/
theorem navierStokes_newton_arbitraryInitialPressure {w : StokesBoundaryValues σD}
    {ℓ : StokesVelocity Ω →L[ℝ] ℝ} {u : StokesVelocity Ω} {p : StokesPressure Ω}
    (hs : IsWeakNavierStokesForLoad Ω E traceD w ν ℓ u p) (hp : p ∈ Q)
    (hQ : IsClosed (Q : Set (StokesPressure Ω)))
    (hdiv : ∀ e : V₀, stokesDivergence Ω e ∈ Q)
    (J : X ≃L[ℝ] Y)
    (hJ : (J : X →L[ℝ] Y) = navierStokesWeakJacobian Ω E traceD Q ν u) :
    ∃ δ > 0, ∃ C > 0, ∀ e₀ : V₀, ‖e₀‖ < δ →
      ∃ it : ℕ → X, it 0 = (e₀, 0) ∧ Tendsto it atTop (𝓝 0) ∧
        (∀ k : ℕ, ‖it (k + 1)‖ ≤ C * ‖it k‖ ^ 2) ∧
        ∀ (p₀ : StokesPressure Ω),
          let pressure := fun k : ℕ => if k = 0 then p₀ else p + ↑(it k).2
          Tendsto pressure atTop (𝓝 p) ∧
            (∀ k : ℕ, pressure (k + 1) ∈ Q) ∧
            ∀ k : ℕ, IsNavierStokesNewtonCorrection Ω E traceD ν ℓ
              (u + (it k).1) (pressure k) (it (k + 1) - it k).1
              (pressure (k + 1) - pressure k) := by
  obtain ⟨δ, hδ, C, hC, hh⟩ :=
    navierStokes_newton_local_quadratic Ω E traceD Q ν hs hQ hdiv J hJ
  refine ⟨δ, hδ, C, hC, fun e₀ he₀ => ?_⟩
  have h₀ : ‖((e₀, 0) : X)‖ < δ := by
    simpa only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg e₀)] using he₀
  let it := Newton.iterate (navierStokesNewtonChart Ω E traceD Q ν u)
    (navierStokesNewtonChartDerivative Ω E traceD Q ν u) (e₀, 0)
  obtain ⟨hlim, step⟩ := hh (e₀, 0) h₀
  refine ⟨it, rfl, hlim, fun k => (step k).1, ?_⟩
  intro p₀ pressure
  have hpC : Continuous fun x : X => p + ((x.2 : Q) : StokesPressure Ω) :=
    continuous_const.add (continuous_subtype_val.comp continuous_snd)
  have hpLim : Tendsto (fun k : ℕ => p + ↑(it k).2) atTop (𝓝 p) := by
    have hi : Tendsto it atTop (𝓝 0) := hlim
    simpa only [Function.comp_def, Prod.snd_zero, Submodule.coe_zero, add_zero]
      using hpC.continuousAt.tendsto.comp hi
  refine ⟨hpLim.congr' ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have h : k ≠ 0 := by omega
    simp only [pressure, ite_eq_right h]
  · intro k
    simp only [pressure, Nat.add_one_ne_zero, ite_false]
    exact Q.add_mem hp (it (k + 1)).2.property
  · intro k
    cases k with
    | zero =>
      let shift := p₀ - (p + ↑(it 0).2)
      have hshift := (newtonCorrection_pressure_shift Ω E traceD ν ℓ
        (u + (it 0).1) (p + ↑(it 0).2) ↑(it 1 - it 0).2 shift (it 1 - it 0).1).mpr (step 0).2
      have hOld : p + ↑(it 0).2 + shift = pressure 0 := by
        simp only [pressure, ite_true, shift]
        abel
      have hNew : (↑(it 1 - it 0).2 : StokesPressure Ω) - shift = pressure 1 - pressure 0 := by
        simp only [pressure, one_ne_zero, ite_false, ite_true, shift, Prod.snd_sub,
          Submodule.coe_sub]
        abel
      rw [hOld, hNew] at hshift
      exact hshift
    | succ k =>
      have hpDiff : pressure (k + 1 + 1) - pressure (k + 1) =
          (↑(it (k + 1 + 1) - it (k + 1)).2 : StokesPressure Ω) := by
        simp only [pressure, Nat.add_one_ne_zero, ite_false, Prod.snd_sub, Submodule.coe_sub]
        abel
      rw [hpDiff, show pressure (k + 1) = p + ↑(it (k + 1)).2 from by simp [pressure]]
      exact (step (k + 1)).2

end ElmanSilvesterWathen.Chapter08
