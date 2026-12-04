/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.RegularProjection
import Numlib.Analysis.Analytic.EmbeddedAnalyticSignCells

/-!
# Regular analytic equations for vertical comparison cells
-/

open Filter Set Topology

namespace RealAnalyticGeometry

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Equations analytic on the closure of a piece and regular on the piece.
Near each point of the piece the equations define its germ. -/
structure RegularAnalyticEquationsOn (S : Set E) (G : E → F) : Prop where
  analyticOnNhd_closure : AnalyticOnNhd ℝ G (closure S)
  zero : ∀ x ∈ S, G x = 0
  surjective_fderiv : ∀ x ∈ S, Function.Surjective (fderiv ℝ G x)
  eventually_mem_iff : ∀ x ∈ S, ∀ᶠ z in 𝓝 x, z ∈ S ↔ G z = 0

/-- A piece has a finite-dimensional system of regular analytic equations. -/
def HasRegularAnalyticEquations (S : Set E) : Prop :=
  ∃ (n : ℕ) (G : E → EuclideanSpace ℝ (Fin n)), RegularAnalyticEquationsOn S G

/-- Systems of equations transport by analytic linear changes of target. -/
theorem RegularAnalyticEquationsOn.comp_left
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (e : F ≃L[ℝ] F') : RegularAnalyticEquationsOn S (fun x => e (G x)) := by
  refine ⟨(e.analyticOnNhd univ).comp hG.analyticOnNhd_closure (mapsTo_univ _ _),
    fun x hx => by rw [hG.zero x hx, map_zero], ?_, ?_⟩
  · intro x hx
    have h := (e.hasFDerivAt.comp x
      (hG.analyticOnNhd_closure x (subset_closure hx)).differentiableAt.hasFDerivAt).fderiv
    change Function.Surjective (fderiv ℝ (e ∘ G) x)
    rw [h]
    exact e.surjective.comp (hG.surjective_fderiv x hx)
  · intro x hx
    filter_upwards [hG.eventually_mem_iff x hx] with z hz
    simpa only [← map_zero e, e.injective.eq_iff] using hz

/-- Systems of equations transport by invertible affine changes of domain. -/
theorem RegularAnalyticEquationsOn.preimage_affine
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    (e : H ≃L[ℝ] E) (c : E) :
    RegularAnalyticEquationsOn ((fun x => e x + c) ⁻¹' S) (fun x => G (e x + c)) := by
  let φ : H ≃ₜ E := e.toHomeomorph.trans (Homeomorph.addRight c)
  have hφ (x : H) : φ x = e x + c := rfl
  have ha : AnalyticOnNhd ℝ φ univ := (e.toContinuousLinearMap.analyticOnNhd univ).add
    analyticOnNhd_const
  have hcl : MapsTo φ (closure (φ ⁻¹' S)) (closure S) :=
    (φ.isEmbedding.closure_eq_preimage_closure_image _).trans_subset
      (preimage_mono (closure_mono (image_preimage_subset _ _)))
  refine ⟨hG.analyticOnNhd_closure.comp (ha.mono (subset_univ _)) hcl, ?_, ?_, ?_⟩
  · intro x hx
    exact hG.zero (φ x) hx
  · intro x hx
    have hg := hG.analyticOnNhd_closure (φ x) (subset_closure hx)
    have h := (hg.differentiableAt.hasFDerivAt.comp x (e.hasFDerivAt.add_const c)).fderiv
    change Function.Surjective (fderiv ℝ (G ∘ φ) x)
    rw [h]
    exact (hG.surjective_fderiv (φ x) hx).comp e.surjective
  · intro x hx
    exact φ.continuous.continuousAt.tendsto.eventually (hG.eventually_mem_iff (φ x) hx)

/-- Restricting a piece to an open set preserves its regular equations. -/
theorem RegularAnalyticEquationsOn.inter_isOpen
    {S U : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G) (hU : IsOpen U) :
    RegularAnalyticEquationsOn (S ∩ U) G := by
  refine ⟨hG.analyticOnNhd_closure.mono (closure_mono inter_subset_left),
    fun x hx => hG.zero x hx.1, fun x hx => hG.surjective_fderiv x hx.1, ?_⟩
  intro x hx
  filter_upwards [hG.eventually_mem_iff x hx.1, hU.mem_nhds hx.2] with z hz hzu
  exact ⟨fun h => hz.mp h.1, fun h => ⟨hz.mpr h, hzu⟩⟩

/-- An open piece has a system with no equations. -/
theorem _root_.IsOpen.hasRegularAnalyticEquations {S : Set E} (hS : IsOpen S) :
    HasRegularAnalyticEquations S := by
  refine ⟨0, fun _ => 0, analyticOnNhd_const, fun _ _ => rfl, ?_, ?_⟩
  · intro x hx y
    exact ⟨x, Subsingleton.elim _ _⟩
  · intro x hx
    filter_upwards [hS.mem_nhds hx] with z hz
    exact iff_of_true hz rfl

/-- Regular equations pull back along the first projection. -/
theorem RegularAnalyticEquationsOn.prod_univ
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G) :
    RegularAnalyticEquationsOn (S ×ˢ (univ : Set ℝ)) (G ∘ Prod.fst) := by
  have hcl : MapsTo (Prod.fst : E × ℝ → E) (closure (S ×ˢ (univ : Set ℝ))) (closure S) := by
    rw [closure_prod_eq, closure_univ]
    exact fun _ h => h.1
  refine ⟨hG.analyticOnNhd_closure.comp analyticOnNhd_fst hcl,
    fun _ hx => hG.zero _ hx.1, ?_, ?_⟩
  · intro x hx
    rw [((hG.analyticOnNhd_closure x.1 (subset_closure hx.1)).differentiableAt.hasFDerivAt.comp x
      hasFDerivAt_fst).fderiv]
    exact (hG.surjective_fderiv x.1 hx.1).comp Prod.fst_surjective
  · intro x hx
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually
      (hG.eventually_mem_iff x.1 hx.1)] with z hz
    simpa only [mem_prod, mem_univ, and_true, Function.comp_apply] using hz

/-- A relatively open subset of a piece retains its system of regular analytic equations. -/
theorem RegularAnalyticEquationsOn.of_eventually_eq_of_subset
    {S T : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn T G) (hST : S ⊆ T)
    (he : ∀ x ∈ S, S =ᶠ[𝓝 x] T) : RegularAnalyticEquationsOn S G := by
  refine ⟨hG.analyticOnNhd_closure.mono (closure_mono hST),
    fun x hx => hG.zero x (hST hx), fun x hx => hG.surjective_fderiv x (hST hx), ?_⟩
  intro x hx
  filter_upwards [he x hx, hG.eventually_mem_iff x (hST hx)] with z h₁ h₂
  exact (Iff.of_eq h₁).trans h₂

end RealAnalyticGeometry
