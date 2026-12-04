/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.RegularSemianalyticCovers
import Numlib.Analysis.Analytic.SemianalyticConnectedSignCovers

/-!
# Regular analytic covers for monic sign cells
-/

open Polynomial Set SignType

namespace RealAnalyticGeometry

/-- The monic sign formula over a preconnected semianalytic embedded
analytic base with fixed root counts has a finite cover by sets that are
regular semianalytic pieces. -/
theorem exists_finset_regular_analytic_cover_of_monic_family_sign_cell
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T S : Set E} (hT : IsClosed T) (hTs : IsSemianalytic T)
    (hST : S ⊆ T) (hS : IsRegularSemianalyticPiece S)
    (d : ℕ) {a : ℕ → E → ℝ} (ha : ∀ j < d, AnalyticOnNhd ℝ (a j) T)
    {k m : ℕ} (hk : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.card = k)
    (hm : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.toFinset.card = m)
    {ι : Type*} (e : ι → ℕ) (c : ι → ℕ → E → ℝ)
    (hc : ∀ i j, j < e i → ContinuousOn (c i j) S)
    (hn : ∀ i, ∃ n, ∀ x ∈ S, (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset.card = n)
    (hmaster : ∀ i x, x ∈ S → (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset ⊆
      (monicWithLowerCoefficients d (a · x)).roots.toFinset)
    (P : (ι → SignType) → Prop) :
    ∃ D : Finset (Set (E × ℝ)), D.card ≤ 3 ^ m ∧
      (∀ U ∈ D, IsRegularSemianalyticPiece U) ∧
      {p | p.1 ∈ S ∧ P (fun i => sign ((monicWithLowerCoefficients (e i) (c i · p.1)).eval p.2))} =
        ⋃ U ∈ D, U := by
  classical
  obtain ⟨b, hb, hroots, hea⟩ :=
    exists_ordered_roots_with_embedded_analytic_comparison_cells
      hS.isEmbeddedAnalytic d (fun j hj => (ha j hj).mono hST) hk hm
  obtain ⟨I, hI⟩ := exists_finset_cover_by_monic_family_comparison_cells
    hS.isPreconnected d hb hroots
    e c hc hn hmaster P
  let C (σ : Fin m → SignType) := {p : E × ℝ | p.1 ∈ S ∧
    ∀ j, sign (p.2 - b p.1 j) = σ j}
  refine ⟨I.image C, card_image_finset_sign_patterns_le I C, ?_, ?_⟩
  · intro U hU
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨isSemianalytic_monic_root_comparison_cell_of_analyticOnNhd
        hT hTs hS.isSemianalytic hST d ha hm hroots σ,
      isPreconnected_vertical_comparison_cell hS.isPreconnected hb (fun x hx => (hroots x hx).1) σ,
      hea σ, hS.hasRegularAnalyticEquations.vertical_monic_root_comparison_cell
        hS.isPreconnected hT hST d ha hb
        (fun x hx => ⟨(hroots x hx).1, (hroots x hx).2, hk x hx⟩) σ,
      hS.hasAnalyticBoundaryBarrier.vertical_monic_root_comparison_cell hT hST d ha hb hroots σ⟩
  · rw [Finset.set_biUnion_finset_image]
    exact hI

end RealAnalyticGeometry
