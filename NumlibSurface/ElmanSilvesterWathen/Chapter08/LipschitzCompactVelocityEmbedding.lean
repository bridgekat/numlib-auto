/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PlanarCompactVelocityEmbedding

/-! # The compact velocity embedding on bounded planar Lipschitz domains -/

open TopologicalSpace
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

end ElmanSilvesterWathen.Chapter08
