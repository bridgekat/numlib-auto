/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.PlanarCompactness
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section02

/-! # The compact planar Navier–Stokes embedding at exponent two -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

namespace ElmanSilvesterWathen.Chapter08

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

/-- A bounded planar first-order extension domain has the physical compact
embedding required for the Navier–Stokes convection form. -/
theorem NavierStokesL4Embedding.exists_compact_ofExtensionTwo {Ω : Opens V}
    (hΩ : IsSobolevExtensionDomain 2 2 Ω) (hb : Bornology.IsBounded (Ω : Set V)) :
    ∃ E : NavierStokesL4Embedding Ω, IsCompactOperator E.toL4 := by
  obtain ⟨E, hE, hae⟩ := HasSobolevExtensionOn.exists_compact_toL4 hΩ hb
  let i : H[Ω] →L[ℝ] (⊤ : Submodule ℝ H[Ω]) :=
    (ContinuousLinearMap.id ℝ H[Ω]).codRestrict ⊤ fun _ ↦ Submodule.mem_top
  exact ⟨⟨E.comp i, fun u ↦ hae (i u)⟩, hE.comp_clm i⟩

end ElmanSilvesterWathen.Chapter08
