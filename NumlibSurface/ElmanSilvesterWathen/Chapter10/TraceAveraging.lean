/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section03

/-!
# Boundary traces during trapezoidal averaging

The mean of the endpoint velocities has the mean trace. For a positive
exponential ramp, restoring the prescribed midpoint trace adds a nonzero
multiple of the chosen profile lift. Its pressure moments determine the
divergence load for the next step.
-/

noncomputable section

open MeasureTheory TopologicalSpace

namespace ElmanSilvesterWathen.Chapter10

open Chapter03

variable {d : ℕ} (Ω : Opens (FlowSpace d)) {σD : Measure (FlowSpace d)}
  (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)

/-- Footnote 8 in §10.3 of [elman2014finite]. For distinct times and positive
ramp speed, averaging preserves the prescribed midpoint trace exactly when
the boundary profile vanishes. -/
theorem tr_averaged_boundary_trace {β t s : ℝ} (hβ : 0 < β) (hts : t < s)
    (g : StokesBoundaryValues σD) (old next : StokesVelocity Ω)
    (hold : traceD old = boundaryRamp β t • g)
    (hnext : traceD next = boundaryRamp β s • g) :
    traceD (thetaInterpolant (1 / 2) old next) =
      ((boundaryRamp β t + boundaryRamp β s) / 2) • g ∧
    (traceD (thetaInterpolant (1 / 2) old next) =
      boundaryRamp β ((t + s) / 2) • g ↔ g = 0) := by
  have havg : traceD (thetaInterpolant (1 / 2) old next) =
      ((boundaryRamp β t + boundaryRamp β s) / 2) • g := by
    rw [thetaInterpolant, map_add, map_smul, map_smul, hold, hnext, smul_smul, smul_smul,
      ← add_smul]
    congr 1
    ring
  refine ⟨havg, ?_⟩
  rw [havg]
  constructor
  · intro h
    have hz : (boundaryRamp β ((t + s) / 2) -
        (boundaryRamp β t + boundaryRamp β s) / 2) • g = 0 := by
      rw [sub_smul, h, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left
      (sub_pos.mpr (boundaryRamp_midpoint_strict hβ hts)).ne'
  · intro hg
    simp [hg]

/-- When both endpoints satisfy the pressure tests, resetting the mean
velocity to the midpoint trace gives the pressure moments of the chosen
profile lift times the scalar ramp gap. -/
theorem tr_averaged_trace_reset {β t s : ℝ} (hβ : 0 < β) (hts : t < s)
    (Q : Submodule ℝ (StokesPressure Ω)) (g : StokesBoundaryValues σD)
    (old next lift : StokesVelocity Ω)
    (hold : traceD old = boundaryRamp β t • g)
    (hnext : traceD next = boundaryRamp β s • g) (hlift : traceD lift = g)
    (holdDiv : equation_10_33 Ω Q old) (hnextDiv : equation_10_33 Ω Q next) :
    let gap := boundaryRamp β ((t + s) / 2) - (boundaryRamp β t + boundaryRamp β s) / 2
    let reset := thetaInterpolant (1 / 2) old next + gap • lift
    traceD reset = boundaryRamp β ((t + s) / 2) • g ∧
      (∀ q : Q, stokesPressureForm Ω q reset = gap * stokesPressureForm Ω q lift) ∧
      (equation_10_33 Ω Q reset ↔ equation_10_33 Ω Q lift) := by
  dsimp only
  have havg := (tr_averaged_boundary_trace Ω traceD hβ hts g old next hold hnext).1
  constructor
  · rw [map_add, havg, map_smul, hlift, ← add_smul]
    congr 1
    ring
  have hm (q : Q) :
      stokesPressureForm Ω q (thetaInterpolant (1 / 2) old next +
        (boundaryRamp β ((t + s) / 2) - (boundaryRamp β t + boundaryRamp β s) / 2) • lift) =
      (boundaryRamp β ((t + s) / 2) - (boundaryRamp β t + boundaryRamp β s) / 2) *
        stokesPressureForm Ω q lift := by
    simp only [thetaInterpolant, map_add, map_smul, holdDiv q, hnextDiv q, smul_eq_mul,
      mul_zero, zero_add]
  refine ⟨hm, ?_⟩
  unfold equation_10_33
  apply forall_congr'
  intro q
  rw [hm q, mul_eq_zero]
  exact or_iff_right (sub_pos.mpr (boundaryRamp_midpoint_strict hβ hts)).ne'

/-- A subsequent trapezoidal step restores discrete mass conservation
precisely by canceling the reset velocity's pressure moments. This is the
increment row (10.35), equivalently the load in (10.41). -/
theorem tr_averaged_reset_next_divergence_iff
    (Q : Submodule ℝ (StokesPressure Ω)) (old next lift inc : StokesVelocity Ω)
    (gap k : ℝ) (holdDiv : equation_10_33 Ω Q old) (hnextDiv : equation_10_33 Ω Q next) :
    equation_10_33 Ω Q (thetaInterpolant (1 / 2) old next + gap • lift + k • inc) ↔
      ∀ q : Q, k * stokesPressureForm Ω q inc = -(gap * stokesPressureForm Ω q lift) := by
  rw [equation_10_35]
  apply forall_congr'
  intro q
  simp only [thetaInterpolant, map_add, map_smul, holdDiv q, hnextDiv q, smul_eq_mul,
    mul_zero, zero_add]

end ElmanSilvesterWathen.Chapter10
