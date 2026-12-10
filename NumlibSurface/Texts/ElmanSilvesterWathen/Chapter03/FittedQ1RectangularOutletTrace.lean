/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1ProjectionOutlet
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularOutletSubinterval
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularVelocityApproximation

/-!
# Elman, Silvester and Wathen, Chapter 3: Essential traces of fitted rectangular Q₁ velocities

This module accompanies Chapter 3 of [elman2014finite]. The nodal essential trace depends on the
values prescribed on the fitted essential frontier.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh D I)
    {B : BoundaryData D} (T : B.TraceFamily) {Γ : Set V}

private theorem ae_mem_fitted_essentialSide (hΓ : MeasurableSet Γ)
    (hfit : stokesRectangleEssentialBoundaryFitted M Γ) :
    ∀ᵐ x ∂B.σ.restrict Γ, ∃ i e, x ∈ (M.cells i).edge e ∧
      (M.cells i).edge e ⊆ frontier (D : Set V) ∩ Γ := by
  obtain ⟨sides, hsides⟩ := hfit
  filter_upwards [ae_restrict_of_ae B.ae_mem_frontier, ae_restrict_mem hΓ] with x hx hxΓ
  have hm : x ∈ M.essentialSides sides := hsides.symm ▸ ⟨hx, hxΓ⟩
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hm
  refine ⟨e.1, e.2, hxe, fun y hy => ?_⟩
  rw [← hsides]
  exact mem_iUnion₂.mpr ⟨e, he, hy⟩

private theorem q1Trace_ae_glued (f : V → ℝ) :
    (poissonBoundaryTrace T Γ (M.q1Interp f) : V → ℝ) =ᵐ[B.σ.restrict Γ] M.glued f :=
  (poissonBoundaryTrace_ae_eq T Γ _).trans (ae_restrict_of_ae
    (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ (M.fn_q1Interp f) (M.continuousOn_glued f)))

/-- The nodal essential trace depends on the values prescribed on the
fitted essential frontier. -/
theorem stokesRectangleQ1_nodalTrace_congr_of_fitted
    (hΓ : MeasurableSet Γ) (hfit : stokesRectangleEssentialBoundaryFitted M Γ)
    {f g : Fin 2 → V → ℝ} (hf : ∀ i, EqOn (f i) (g i) (frontier (D : Set V) ∩ Γ)) :
    stokesBoundaryTrace D T Γ (stokesRectangleQ1VelocityInterpolant M f) =
      stokesBoundaryTrace D T Γ (stokesRectangleQ1VelocityInterpolant M g) := by
  apply PiLp.ext
  intro a
  simp only [stokesBoundaryTrace_apply]
  change poissonBoundaryTrace T Γ (M.q1Interp (f a)) =
    poissonBoundaryTrace T Γ (M.q1Interp (g a))
  have heq : M.glued (f a) =ᵐ[B.σ.restrict Γ] M.glued (g a) := by
    filter_upwards [ae_mem_fitted_essentialSide M hΓ hfit] with x hx
    obtain ⟨i, e, he, hside⟩ := hx
    have hc := (M.cells i).edge_subset_closure_cell e he
    rw [M.glued_on_cell (f a) i hc, M.glued_on_cell (g a) i hc]
    apply PoissonRectangle.interpolate_eqOn_shared_edge rfl rfl
    · exact hf a (hside (left_mem_segment ℝ _ _))
    · exact hf a (hside (right_mem_segment ℝ _ _))
    · exact he
  exact Lp.ext ((q1Trace_ae_glued M T _).trans (heq.trans (q1Trace_ae_glued M T _).symm))

/-- The nodal lift attains the original physical essential trace when
the data are affine on every essential mesh side. -/
theorem stokesRectangleQ1_nodalTrace_eq_of_affine_of_fitted
    (hΓ : MeasurableSet Γ) (hfit : stokesRectangleEssentialBoundaryFitted M Γ)
    {f : Fin 2 → V → ℝ} {wD : StokesBoundaryValues (B.σ.restrict Γ)}
    (hdata : ∀ a, (wD a : V → ℝ) =ᵐ[B.σ.restrict Γ] f a)
    (haff : ∀ a i e, (M.cells i).edge e ⊆ frontier (D : Set V) ∩ Γ → ∀ t ∈ Icc (0 : ℝ) 1,
      let b := (M.cells i).vertex (PoissonRectangle.edgeStart e)
      let c := (M.cells i).vertex (PoissonRectangle.edgeEnd e)
      f a (AffineMap.lineMap b c t) = (1 - t) * f a b + t * f a c) :
    stokesBoundaryTrace D T Γ (stokesRectangleQ1VelocityInterpolant M f) = wD := by
  apply PiLp.ext
  intro a
  simp only [stokesBoundaryTrace_apply]
  change poissonBoundaryTrace T Γ (M.q1Interp (f a)) = wD a
  have hf : M.glued (f a) =ᵐ[B.σ.restrict Γ] f a := by
    filter_upwards [ae_mem_fitted_essentialSide M hΓ hfit] with x hx
    obtain ⟨i, e, he, hs⟩ := hx
    rw [M.glued_on_cell (f a) i ((M.cells i).edge_subset_closure_cell e he)]
    rw [PoissonRectangle.edge, segment_eq_image_lineMap] at he
    obtain ⟨t, ht, rfl⟩ := he
    rw [(M.cells i).interpolate_lineMap]
    exact (haff a i e hs t ht).symm
  exact Lp.ext ((q1Trace_ae_glued M T _).trans (hf.trans (hdata a).symm))

/-- Nodal interpolation of homogeneous essential data gives a physical
conforming velocity in the fitted mixed Q₁ space. -/
theorem stokesRectangleQ1VelocityInterpolant_mem_mixed_of_fitted
    (hΓ : MeasurableSet Γ) (hfit : stokesRectangleEssentialBoundaryFitted M Γ)
    (f : Fin 2 → V → ℝ) (hf : ∀ i, EqOn (f i) 0 (frontier (D : Set V) ∩ Γ)) :
    stokesRectangleQ1VelocityInterpolant M f ∈ stokesRectangleQ1MixedTestSpace M T Γ := by
  refine ⟨fun i => M.q1Interp_mem (f i), ?_⟩
  have hzero : stokesRectangleQ1VelocityInterpolant M (fun _ => 0) = 0 := by
    apply PiLp.ext
    intro i
    change M.q1Interp 0 = 0
    exact M.q1InterpLinear.map_zero
  rw [stokesRectangleQ1_nodalTrace_congr_of_fitted M T hΓ hfit hf, hzero, map_zero]

end
end ElmanSilvesterWathen.Chapter03
