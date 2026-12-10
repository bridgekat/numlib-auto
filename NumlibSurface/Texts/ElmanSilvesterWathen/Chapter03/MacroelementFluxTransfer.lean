/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementInterfaceNodes

/-!
# Elman, Silvester and Wathen, Chapter 3: Conservative macroelement velocity transfer

This module accompanies Chapter 3 of [elman2014finite]. List each adjoining pair of distinct
macroelements in one orientation.
-/

open MeasureTheory TopologicalSpace Set

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 SobolevMultiIndex

noncomputable section

local notation "V" => FlowSpace 2
local notation "sides" => stokesRectangleMacroelementPairSides
local notation "normalCoord" => (![1, 0, 1, 0] : Fin 4 → Fin 2)

variable {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

/-- List each adjoining pair of distinct macroelements in one orientation. -/
def stokesRectangleOrientedMacroelementPairs : Finset (J × J) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ (sides A p.1 p.2).Nonempty

local notation "Pairs" => (stokesRectangleOrientedMacroelementPairs A)

/-- Select one physical interior interface node for each adjoining pair. -/
abbrev StokesRectangleMacroelementNodes :=
  ∀ p : Pairs, StokesRectangleInterfaceNode A p.val.1 p.val.2

/-- The physical normal flux through one directed macroelement interface. -/
def stokesRectanglePairFlux (f : Fin 2 → V → ℝ) (j k : J) : ℝ :=
  ∑ e ∈ sides A j k, stokesRectangleSideFlux M f e

/-- Add one normalized nodal correction per interface, weighted by the
difference between the target physical flux and the starting nodal flux. -/
def stokesRectangleConservativeNodalData (nodes : StokesRectangleMacroelementNodes A)
    (f g : Fin 2 → V → ℝ) : Fin 2 → V → ℝ :=
  g + ∑ p : Pairs, (stokesRectanglePairFlux A f p.val.1 p.val.2 -
    stokesRectangleNodalPairFlux A p.val.1 p.val.2 g) • (nodes p).nodalData

/-- The corrected nodal data have zero values at essential vertices when
the original data do. -/
theorem stokesRectangleConservativeNodalData_zero_of_essential
    (nodes : StokesRectangleMacroelementNodes A) (f g : Fin 2 → V → ℝ)
    (hg : ∀ a x, x ∈ M.essentialSides (poissonRectangleDirichletSides M R) → g a x = 0)
    (a : Fin 2) {x : V} (hx : x ∈ M.essentialSides (poissonRectangleDirichletSides M R)) :
    stokesRectangleConservativeNodalData A nodes f g a x = 0 := by
  unfold stokesRectangleConservativeNodalData
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hg a x hx, zero_add,
    StokesRectangleInterfaceNode.nodalData_zero_of_essential _ _ hx, mul_zero,
    Finset.sum_const_zero]

private theorem conservative_pairFlux_eq_of_lt
    (nodes : StokesRectangleMacroelementNodes A) (f g : Fin 2 → V → ℝ)
    {j k : J} (hjk : j < k) :
    stokesRectangleNodalPairFlux A j k (stokesRectangleConservativeNodalData A nodes f g) =
      stokesRectanglePairFlux A f j k := by
  by_cases h : (sides A j k).Nonempty
  · let p : Pairs := ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, h⟩⟩
    unfold stokesRectangleConservativeNodalData
    rw [map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · have hp : stokesRectangleNodalPairFlux A j k (nodes p).nodalData = 1 :=
        (nodes p).nodalPairFlux_self
      rw [hp, mul_one]
      change stokesRectangleNodalPairFlux A j k g +
        (stokesRectanglePairFlux A f j k - stokesRectangleNodalPairFlux A j k g) = _
      ring
    · intro q _ hq
      have hne : (j, k) ≠ q.val := fun eq => hq (Subtype.ext eq.symm)
      rw [(nodes q).nodalPairFlux_other hjk hne, mul_zero]
    · simp
  · have hs : sides A j k = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [stokesRectangleNodalPairFlux, stokesRectanglePairFlux, hs]

/-- Each corrected flux equals the target in either orientation. -/
theorem stokesRectangleConservativeNodalData_pairFlux_eq
    (nodes : StokesRectangleMacroelementNodes A) (f g : Fin 2 → V → ℝ)
    {j k : J} (hjk : j ≠ k) :
    stokesRectangleNodalPairFlux A j k (stokesRectangleConservativeNodalData A nodes f g) =
      stokesRectanglePairFlux A f j k := by
  rcases lt_or_gt_of_ne hjk with h | h
  · exact conservative_pairFlux_eq_of_lt A nodes f g h
  · let w := stokesRectangleConservativeNodalData A nodes f g
    have he : stokesRectangleNodalPairFlux A j k w = -stokesRectangleNodalPairFlux A k j w := by
      rw [stokesRectangleNodalPairFlux_eq_integral, stokesRectangleNodalPairFlux_eq_integral]
      exact stokesRectangleMacroelement_pairFlux_swap A j k _
    rw [he, conservative_pairFlux_eq_of_lt A nodes f g h]
    exact (stokesRectangleMacroelement_pairFlux_swap A j k f).symm

set_option maxHeartbeats 1600000 in
-- The equality combines the finite incidence sums with restricted Sobolev representatives.
/-- On full-Dirichlet fitted rectangles the flux-corrected nodal
velocity has the same integrated weak divergence on every macroelement
as the smooth input velocity. -/
theorem stokesRectangleConservativeNodalData_divergence_preserving
    (nodes : StokesRectangleMacroelementNodes A)
    (u : StokesVelocity Ω) (f g : Fin 2 → V → ℝ) (hf : ∀ a, ContDiff ℝ 1 (f a))
    (hu : ∀ i a, fn (u a) =ᵐ[volume.restrict ((M.cells i).cell : Set V)] f a)
    (hbf : ∀ e, poissonRectangleIsBoundarySide M R e → stokesRectangleSideFlux M f e = 0)
    (hbg : ∀ a x, x ∈ M.essentialSides (poissonRectangleDirichletSides M R) → g a x = 0)
    (j : J) :
    (∑ i ∈ stokesRectangleMacroelementCells A j,
      ∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω
        (WithLp.toLp 2 fun a =>
          M.q1Interp (stokesRectangleConservativeNodalData A nodes f g a)) x) =
    ∑ i ∈ stokesRectangleMacroelementCells A j,
      ∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω u x := by
  let : DecidableEq J := Classical.decEq J
  let w := stokesRectangleConservativeNodalData A nodes f g
  have hv (e : I × Fin 4) (he : poissonRectangleIsBoundarySide M R e) :
      w (normalCoord e.2) (poissonRectangleSideEndpoints M e).1 = 0 ∧
      w (normalCoord e.2) (poissonRectangleSideEndpoints M e).2 = 0 := by
    have hmem : e ∈ poissonRectangleDirichletSides M R := by
      simp [poissonRectangleDirichletSides, he]
    have hz {x : V} (hx : x ∈ (M.cells e.1).edge e.2) :
        w (normalCoord e.2) x = 0 :=
      stokesRectangleConservativeNodalData_zero_of_essential A nodes f g hbg _
        (Set.mem_iUnion₂.mpr ⟨e, hmem, hx⟩)
    exact ⟨hz (left_mem_segment ℝ _ _), hz (right_mem_segment ℝ _ _)⟩
  rw [stokesRectangleMacroelement_Q1_integral_divergence_eq_interfaceFlux A j w hv,
    stokesRectangleMacroelement_integral_divergence_eq_interfaceFlux A j u f hf hu hbf,
    stokesRectangleMacroelement_sum_interfaceFlux_eq_sum_pairFlux A j,
    stokesRectangleMacroelement_sum_interfaceFlux_eq_sum_pairFlux A j]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← stokesRectangleNodalPairFlux_eq_integral A j k w]
  exact stokesRectangleConservativeNodalData_pairFlux_eq A nodes f g (Finset.mem_erase.mp hk).1.symm

end
end ElmanSilvesterWathen.Chapter03
