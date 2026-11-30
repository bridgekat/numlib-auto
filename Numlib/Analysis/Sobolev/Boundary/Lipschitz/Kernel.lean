/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.Atlas
import Numlib.Analysis.Sobolev.Boundary.Polygon.SegmentDomainKernel
import Numlib.Analysis.Sobolev.Boundary.Trace.TraceZeroExtension

/-!
# The kernel of the Sobolev trace on a bounded Lipschitz domain
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal

noncomputable section

namespace IsLipschitzDomain

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}

local notation "V" => EuclideanSpace ℝ (Fin (d + 1))

/-- A function with zero canonical trace on a bounded Lipschitz domain
belongs to the closure of the compactly supported smooth functions. -/
theorem mem_zero_of_traceL_eq_zero (hΩ : IsLipschitzDomain (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {u : SobolevEuclidean (d + 1) 1 p Ω} (hu : (hΩ.traceFamily hb).traceL p hp u = 0) :
    u ∈ SobolevEuclideanZero (d + 1) 1 p Ω :=
  hΩ.hasSegmentProperty.mem_zero_of_indicator_memSobolev hb hp
    ((hΩ.traceFamily hb).indicator_memSobolevMultiIndex_of_traceL_eq_zero p hp hu)

/-- The full trace vanishes exactly on the homogeneous Sobolev space.
Connectedness of the domain is unnecessary. -/
theorem traceL_eq_zero_iff_mem_zero (hΩ : IsLipschitzDomain (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : SobolevEuclidean (d + 1) 1 p Ω) :
    (hΩ.traceFamily hb).traceL p hp u = 0 ↔ u ∈ SobolevEuclideanZero (d + 1) 1 p Ω :=
  ⟨hΩ.mem_zero_of_traceL_eq_zero hb p hp, (hΩ.traceFamily hb).traceL_eq_zero_of_mem_zero hp⟩

/-- The kernel of the bounded canonical trace on a bounded Lipschitz domain
is the homogeneous Sobolev submodule. -/
theorem ker_traceL_eq_zero (hΩ : IsLipschitzDomain (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ((hΩ.traceFamily hb).traceL p hp).ker = SobolevEuclideanZero (d + 1) 1 p Ω := by
  ext u
  exact hΩ.traceL_eq_zero_iff_mem_zero hb p hp u

end IsLipschitzDomain
