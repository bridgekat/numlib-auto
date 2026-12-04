/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.MonicRootCellFrontierDimensions
import Numlib.Analysis.Analytic.RegularSemianalyticCovers
import Numlib.Analysis.Analytic.SemianalyticConnectedSignCovers

/-!
# Regular analytic covers for monic sign cells
-/

open Bornology Filter Polynomial Set SignType Topology

namespace RealAnalyticGeometry

/-- The monic sign formula over a preconnected semianalytic embedded
analytic base with fixed root counts has a finite cover by sets that are
regular semianalytic pieces. -/
theorem exists_finset_regular_analytic_cover_of_monic_family_sign_cell
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T S : Set E} (hT : IsClosed T) (hTs : IsSemianalytic T)
    (hST : S ⊆ T) (hS : IsRegularSemianalyticPiece S)
    (hSb : IsBounded S)
    (d : ℕ) (a : ℕ → analyticOnNhdSubring T)
    {k m : ℕ} (hk : ∀ x ∈ S, (monicWithLowerCoefficients d (fun j => (a j).val x)).roots.card = k)
    (hm : ∀ x ∈ S, (monicWithLowerCoefficients d (fun j => (a j).val x)).roots.toFinset.card = m)
    {ι : Type*} (e : ι → ℕ) (c : ι → ℕ → E → ℝ)
    (hc : ∀ i j, j < e i → ContinuousOn (c i j) S)
    (hn : ∀ i, ∃ n, ∀ x ∈ S, (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset.card = n)
    (hmaster : ∀ i x, x ∈ S → (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset ⊆
      (monicWithLowerCoefficients d (fun j => (a j).val x)).roots.toFinset)
    (P : (ι → SignType) → Prop) :
    ∃ D : Finset (Set (E × ℝ)), D.card ≤ 3 ^ m ∧
      (∀ U ∈ D, IsRegularSemianalyticPiece U) ∧
      {p | p.1 ∈ S ∧ P (fun i => sign ((monicWithLowerCoefficients (e i) (c i · p.1)).eval p.2))} =
        ⋃ U ∈ D, U := by
  classical
  let f (j : ℕ) := (a j).val
  have ha (j : ℕ) : AnalyticOnNhd ℝ (f j) T := (a j).property
  obtain ⟨b, hb, hroots'⟩ := exists_ordered_real_roots_with_analytic_germs
    d (a := f) (fun j _ => (ha j).mono hST) hk hm
  have hroots (x : E) (hx : x ∈ S) : StrictMono (b x) ∧
      range (b x) = ((monicWithLowerCoefficients d (f · x)).roots.toFinset : Set ℝ) :=
    ⟨(hroots' x hx).1, (hroots' x hx).2.1⟩
  have hG (i : Fin m) : HasAnalyticGermsOn (fun x => b x i) S :=
    fun x hx => (hroots' x hx).2.2 i
  obtain ⟨I, hI⟩ := exists_finset_cover_by_monic_family_comparison_cells
    hS.isPreconnected d hb hroots
    e c hc hn hmaster P
  let C (σ : Fin m → SignType) := {p : E × ℝ | p.1 ∈ S ∧
    ∀ j, sign (p.2 - b p.1 j) = σ j}
  refine ⟨I.image C, card_image_finset_sign_patterns_le I C, ?_, ?_⟩
  · intro U hU
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hU
    have hCs := isSemianalytic_monic_root_comparison_cell_of_analyticOnNhd
      hT hTs hS.isSemianalytic hST d (fun j _ => ha j) hm hroots σ
    refine ⟨hCs,
      isPreconnected_vertical_comparison_cell hS.isPreconnected hb (fun x hx => (hroots x hx).1) σ,
      hS.isEmbeddedAnalytic.vertical_comparison_cell hb
        (fun x hx => (hroots x hx).1) hG σ,
      hS.hasRegularAnalyticEquations.vertical_monic_root_comparison_cell
        hS.isPreconnected hT hST d (fun j _ => ha j) hb
        (fun x hx => ⟨(hroots x hx).1, (hroots x hx).2, hk x hx⟩) σ,
      hS.hasAnalyticBoundaryBarrier.vertical_monic_root_comparison_cell hT hST d
        (fun j _ => ha j) hb hroots σ, ?_⟩
    obtain ⟨n, hcharts, hboundary⟩ := hS.dimension_smallBoundary
    have hSdim := HasFiniteEmbeddedAnalyticCoverOfDimensionLE.of_piece
      hS.isSemianalytic hS.isPreconnected hcharts
    by_cases hne : (C σ).Nonempty
    · by_cases hEq : ∃ i, σ i = 0
      · obtain ⟨i, hi⟩ := hEq
        obtain ⟨p, hp⟩ := hne
        have he : C σ = S.graphOn (fun x => b x i) :=
          vertical_comparison_cell_eq_graphOn_of_zero (fun x hx => (hroots x hx).1) hi hp
        refine ⟨n, ?_, fun hcb => ?_⟩
        · rw [he]
          rintro ⟨x, y⟩ hy
          obtain ⟨hx, hxy⟩ := mem_graphOn.mp hy
          change b x i = y at hxy
          subst y
          exact (hcharts x hx).graphOn hx (hG i)
        · exact (hSdim.monic_root_cell_closureDiff hS.isSemianalytic hSb hT hTs hST d a
            hb hm hroots σ hcb (hboundary hSb)).2 ⟨i, hi⟩
      · refine ⟨n + 1, ?_, fun hcb => ?_⟩
        · intro p hp
          obtain ⟨π, g, hg, hπ, hgraph⟩ :=
            (hcharts p.1 hp.1).prod_univ (F := ℝ) p.2
          have he := vertical_comparison_cell_eventually_eq_prod_univ_of_ne_zero hb
            (fun i hi => hEq ⟨i, hi⟩) hp
          have hchart : HasEmbeddedAnalyticChartAtWithDimension (C σ) p
              (n + Module.finrank ℝ ℝ) := by
            refine ⟨π, g, hg, hπ, ?_⟩
            filter_upwards [he, hgraph] with z hz hzG
            exact (Iff.of_eq hz).trans hzG
          simpa only [Module.finrank_self] using hchart
        · simpa only [Nat.add_sub_cancel] using
            (hSdim.monic_root_cell_closureDiff hS.isSemianalytic hSb hT hTs hST d a
              hb hm hroots σ hcb (hboundary hSb)).1
    · have he : C σ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [he]
      exact ⟨0, by simp, fun _ => by simpa using
        (HasFiniteEmbeddedAnalyticCoverOfDimensionLE.empty (E := E × ℝ) 0)⟩
  · rw [Finset.set_biUnion_finset_image]
    exact hI

end RealAnalyticGeometry
