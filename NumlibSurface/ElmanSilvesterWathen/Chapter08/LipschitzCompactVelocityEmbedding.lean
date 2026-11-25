/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PlanarCompactVelocityEmbedding

/-! # The compact velocity embedding on bounded Lipschitz domains -/

open MeasureTheory TopologicalSpace
open scoped ENNReal

noncomputable section

namespace ElmanSilvesterWathen.Chapter08

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- On a bounded planar Lipschitz domain the physical H¹ inclusion into L⁴
is a compact operator, as required for the steady convection form. -/
theorem NavierStokesL4Embedding.exists_compact_ofLipschitzDomain {Ω : Opens (FlowSpace 2)}
    (hΩ : IsLipschitzDomain (Ω : Set (FlowSpace 2)))
    (hb : Bornology.IsBounded (Ω : Set (FlowSpace 2))) :
    ∃ E : NavierStokesL4Embedding Ω, IsCompactOperator E.toL4 :=
  NavierStokesL4Embedding.exists_compact_ofExtensionTwo (hΩ.isSobolevExtensionDomain_two hb) hb

/-- Bounded three-dimensional Lipschitz domains have the compact physical
$H^1$ to $L^4$ embedding used in the three-dimensional steady convection form. -/
theorem NavierStokesL4Embedding.exists_compact_ofLipschitzDomain_three
    {Ω : Opens (FlowSpace 3)} (hΩ : IsLipschitzDomain (Ω : Set (FlowSpace 3)))
    (hb : Bornology.IsBounded (Ω : Set (FlowSpace 3))) :
    ∃ E : NavierStokesL4Embedding Ω, IsCompactOperator E.toL4 := by
  have hExt : IsSobolevExtensionDomain 3 2 Ω :=
    IsLipschitzDomain.isSobolevExtensionDomain_two (d := 2) hΩ hb
  let E := NavierStokesL4Embedding.ofExtensionThree hExt
  exact ⟨E, E.isCompactOperator_three hExt hb.measure_lt_top.ne⟩

end ElmanSilvesterWathen.Chapter08
