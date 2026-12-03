/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Numlib.Analysis.Calculus.FiniteSelection

/-!
# Local composition of piecewise smooth selections
-/

open Filter Set Topology

namespace IsPiecewiseC1WithOn

variable {X Y Z ι κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [Finite κ]

/-- The composition of local piecewise `C¹` maps is piecewise `C¹`.
Only the inner pieces active at the base point are needed in the composition. -/
theorem exists_comp_near {f : Y → Z} {P : ι → Y → Z} {U : Set Y}
    {g : X → Y} {Q : κ → X → Y} {V : Set X} {a : X}
    (hf : IsPiecewiseC1WithOn f P U) (hg : IsPiecewiseC1WithOn g Q V)
    (hU : IsOpen U) (hV : IsOpen V) (ha : a ∈ V) (hga : g a ∈ U) :
    ∃ W ⊆ V, IsOpen W ∧ a ∈ W ∧ IsPiecewiseC1WithOn (f ∘ g)
      (fun i : ι × activePieces g Q a => P i.1 ∘ Q i.2) W := by
  have hQ (j : activePieces g Q a) : ∀ᶠ x in 𝓝 a, Q j x ∈ U := by
    have h := ((hg.2 j).continuousOn a ha).continuousAt (hV.mem_nhds ha)
    exact h.eventually (hU.mem_nhds (show Q j a ∈ U from (show g a = Q j a from j.2) ▸ hga))
  have hgU : ∀ᶠ x in 𝓝 a, g x ∈ U :=
    ((hg.1.1 a ha).continuousAt (hV.mem_nhds ha)).eventually (hU.mem_nhds hga)
  have hactive := hg.1.eventually_activePieces_subset (fun j => (hg.2 j).continuousOn) ha
  rw [nhdsWithin_eq_nhds.mpr (hV.mem_nhds ha)] at hactive
  let B := {x | x ∈ V ∧ g x ∈ U ∧ (∀ j : activePieces g Q a, Q j x ∈ U) ∧
    activePieces g Q x ⊆ activePieces g Q a}
  have hB : B ∈ 𝓝 a := by
    filter_upwards [hV.mem_nhds ha, hgU, eventually_all.mpr hQ, hactive] with x hx hxU hxQ hxA
    exact ⟨hx, hxU, hxQ, hxA⟩
  let W := interior B
  have hw {x : X} (hx : x ∈ W) : x ∈ B := interior_subset hx
  have hWV : W ⊆ V := fun _ hx => (hw hx).1
  have hmap : MapsTo g W U := fun _ hx => (hw hx).2.1
  refine ⟨W, hWV, isOpen_interior, mem_interior_iff_mem_nhds.mpr hB,
    ⟨⟨hf.1.1.comp (hg.1.1.mono hWV) hmap, ?_⟩, ?_⟩⟩
  · intro x hx
    obtain ⟨j, hj⟩ := hg.1.2 x (hWV hx)
    obtain ⟨i, hi⟩ := hf.1.2 (g x) (hmap hx)
    change g x = Q j x at hj
    change f (g x) = P i (g x) at hi
    exact ⟨(i, ⟨j, (hw hx).2.2.2 hj⟩), hi.trans (congrArg (P i) hj)⟩
  · intro i
    exact (hf.2 i.1).comp ((hg.2 i.2).mono hWV) (fun _ hx => (hw hx).2.2.1 i.2)

end IsPiecewiseC1WithOn
