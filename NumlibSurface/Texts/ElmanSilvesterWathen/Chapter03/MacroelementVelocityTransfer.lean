/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementTransferStability

/-!
# Elman, Silvester and Wathen, Chapter 3: Trace and divergence of the conservative transfer

This module accompanies Chapter 3 of [elman2014finite]. Each component of the conservative velocity
satisfies the homogeneous trace on the full exterior boundary of the fitted mesh.
-/

open EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace Set

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)
  (nodes : StokesRectangleMacroelementNodes A)

/-- Each component of the conservative velocity satisfies the homogeneous
trace on the full exterior boundary of the fitted mesh. -/
theorem stokesRectangleConservativeVelocityInterpolant_component_mem
    {B : BoundaryData Ω} (tr : B.TraceFamily) (f : Fin 2 → V → ℝ) (a : Fin 2) :
    (stokesRectangleConservativeVelocityInterpolant A nodes f) a ∈
      M.q1TestSpace tr (poissonRectangleDirichletSides M R) := by
  let S := poissonRectangleDirichletSides M R
  let g := fun k => poissonRectangleAveragingData M S (f k)
  let w := stokesRectangleConservativeNodalData A nodes f g
  change M.q1Interp (w a) ∈ M.q1TestSpace tr S
  refine ⟨M.q1Interp_mem (w a), ?_⟩
  have hg (a : Fin 2) (x : V) (hx : x ∈ M.essentialSides S) : g a x = 0 := by
    classical
    simp [g, poissonRectangleAveragingData, hx]
  have hz (x : V) (hx : x ∈ M.essentialSides S) : w a x = 0 :=
    stokesRectangleConservativeNodalData_zero_of_essential A nodes f g hg a hx
  have he : M.AgreeOnSideVertices S (w a) 0 := by
    intro e hm
    have h (x : V) (hx : x ∈ (M.cells e.1).edge e.2) : x ∈ M.essentialSides S :=
      Set.mem_iUnion₂.mpr ⟨e, hm, hx⟩
    exact ⟨hz _ (h _ (left_mem_segment ℝ _ _)), hz _ (h _ (right_mem_segment ℝ _ _))⟩
  change poissonBoundaryTrace tr (M.essentialSides S) (M.q1Interp (w a)) = 0
  rw [M.q1Interp_trace_eq_of_agree tr S he,
    show M.q1Interp 0 = 0 from M.q1InterpLinear.map_zero, map_zero]

/-- The conservative interpolant preserves macroelement divergence
for smooth fields with zero values on the whole exterior. -/
theorem stokesRectangleConservativeVelocityInterpolant_divergence_preserving
    (u : StokesVelocity Ω) (f : Fin 2 → V → ℝ) (hf : ∀ a, ContDiff ℝ 1 (f a))
    (hu : ∀ a, fn (u a) =ᵐ[volume.restrict (Ω : Set V)] f a)
    (hz : ∀ a e, e ∈ poissonRectangleDirichletSides M R →
      Set.EqOn (f a) 0 ((M.cells e.1).edge e.2)) (j : J) :
    (∑ i ∈ stokesRectangleMacroelementCells A j,
      ∫ x in ((M.cells i).cell : Set V),
        stokesDivergence Ω (stokesRectangleConservativeVelocityInterpolant A nodes f) x) =
      ∑ i ∈ stokesRectangleMacroelementCells A j,
        ∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω u x := by
  let S := poissonRectangleDirichletSides M R
  let g := fun a => poissonRectangleAveragingData M S (f a)
  have hg (a : Fin 2) (x : V) (hx : x ∈ M.essentialSides S) : g a x = 0 := by
    classical
    simp [g, poissonRectangleAveragingData, hx]
  have hb (e : I × Fin 4) (he : poissonRectangleIsBoundarySide M R e) :
      stokesRectangleSideFlux M f e = 0 := by
    have hmem : e ∈ S := by simp [S, poissonRectangleDirichletSides, he]
    let a := (![1, 0, 1, 0] : Fin 4 → Fin 2) e.2
    let P := (poissonRectangleSideEndpoints M e).1
    let Q := (poissonRectangleSideEndpoints M e).2
    have ha : f a =ᵐ[poissonRectangleSideMeasure M e] 0 :=
      (ae_mem_segment P Q).mono fun x hx => hz a e hmem hx
    unfold stokesRectangleSideFlux
    change poissonRectangleSideNormalSign e.2 * (∫ x, f a x ∂poissonRectangleSideMeasure M e) = 0
    rw [integral_congr_ae ha]
    change poissonRectangleSideNormalSign e.2 * (∫ _ :
      V, (0 : ℝ) ∂poissonRectangleSideMeasure M e) = 0
    rw [integral_zero, mul_zero]
  exact stokesRectangleConservativeNodalData_divergence_preserving A nodes u f g hf
    (fun i a => (hu a).filter_mono (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl))) hb hg j

end
end ElmanSilvesterWathen.Chapter03
