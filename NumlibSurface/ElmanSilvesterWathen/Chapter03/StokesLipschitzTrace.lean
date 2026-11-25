/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzKernel
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedContinuousStokes

/-! # The physical full trace and homogeneous Stokes velocities -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace ElmanSilvesterWathen.Chapter03

/-- On a bounded Lipschitz enclosure the kernel of the physical full vector
trace is exactly the velocity space with components in the closure of the
compactly supported smooth functions. -/
theorem stokesLipschitzFullTrace_ker_eq_zeroBoundary {d : ℕ} {Ω : Opens (FlowSpace (d + 1))}
    (hΩ : IsLipschitzDomain (Ω : Set (FlowSpace (d + 1))))
    (hb : Bornology.IsBounded (Ω : Set (FlowSpace (d + 1)))) :
    (stokesBoundaryTrace Ω (hΩ.traceFamily hb) univ).ker = stokesZeroBoundaryVelocity Ω := by
  ext v
  change stokesBoundaryTrace Ω (hΩ.traceFamily hb) univ v = 0 ↔
    ∀ i, v i ∈ SobolevEuclideanZero (d + 1) 1 2 Ω
  exact (stokesFullTrace_eq_zero_iff Ω (hΩ.traceFamily hb) v).trans
    (forall_congr' fun i => hΩ.traceL_eq_zero_iff_mem_zero hb 2 ENNReal.ofNat_ne_top (v i))

/-- The viscous energy is coercive in the full Sobolev norm on the kernel
of the physical full boundary trace of a bounded Lipschitz domain. -/
theorem stokesLipschitzFullTrace_coercive {d : ℕ} {Ω : Opens (FlowSpace (d + 1))}
    (hΩ : IsLipschitzDomain (Ω : Set (FlowSpace (d + 1))))
    (hb : Bornology.IsBounded (Ω : Set (FlowSpace (d + 1)))) :
    ∃ c > 0, ∀ v : (stokesBoundaryTrace Ω (hΩ.traceFamily hb) univ).ker,
      c * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v := by
  apply stokesVelocityForm_coercive_of_zeroTraceComponents hb
  intro v
  exact (le_of_eq (stokesLipschitzFullTrace_ker_eq_zeroBoundary hΩ hb)) v.property

end ElmanSilvesterWathen.Chapter03
