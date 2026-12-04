/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.ConnectedSignFamilies
import Numlib.Analysis.Analytic.OrderedRootComparisonCells

/-!
# Semianalytic and preconnected vertical sign covers
-/

open Polynomial Set SignType

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When all ordered comparison cells are semianalytic, the selected
finite cover of a vertical sign formula consists of semianalytic and
preconnected pieces.
The cover uses at most one piece per sign pattern. -/
theorem exists_finset_semianalytic_preconnected_cover_of_vertical_sign_cell_with_card_bound
    {S : Set E} (hS : IsPreconnected S) {n : ℕ} {b : E → Fin n → ℝ}
    (hb : ContinuousOn b S) (hmono : ∀ x ∈ S, StrictMono (b x))
    (hcell : ∀ σ : Fin n → SignType, IsSemianalytic
      {p : E × ℝ | p.1 ∈ S ∧ ∀ j, sign (p.2 - b p.1 j) = σ j})
    {ι : Type*} (f : ι → E × ℝ → ℝ) (hf : ∀ i, ContinuousOn (f i) (S ×ˢ univ))
    (hzero : ∀ i p, p.1 ∈ S → f i p = 0 → ∃ j, p.2 = b p.1 j)
    (hbranch : ∀ i j, (∀ x ∈ S, f i (x, b x j) = 0) ∨ (∀ x ∈ S, f i (x, b x j) ≠ 0))
    (P : (ι → SignType) → Prop) :
    ∃ D : Finset (Set (E × ℝ)), D.card ≤ 3 ^ n ∧ (∀ T ∈ D, IsSemianalytic T ∧ IsPreconnected T) ∧
      {p | p.1 ∈ S ∧ P (fun i => sign (f i p))} = ⋃ T ∈ D, T := by
  classical
  obtain ⟨I, he⟩ := exists_finset_cover_by_vertical_comparison_cells hS hb hmono f hf
    hzero hbranch P
  let C (σ : Fin n → SignType) := {p : E × ℝ | p.1 ∈ S ∧
    ∀ j, sign (p.2 - b p.1 j) = σ j}
  refine ⟨I.image C, card_image_finset_sign_patterns_le I C, ?_, ?_⟩
  · intro T hT
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hT
    exact ⟨hcell σ, isPreconnected_vertical_comparison_cell hS hb hmono σ⟩
  · rw [Finset.set_biUnion_finset_image]
    exact he

/-- When all ordered comparison cells are semianalytic, the selected
finite cover of a vertical sign formula consists of semianalytic and
preconnected pieces. -/
theorem exists_finset_semianalytic_preconnected_cover_of_vertical_sign_cell
    {S : Set E} (hS : IsPreconnected S) {n : ℕ} {b : E → Fin n → ℝ}
    (hb : ContinuousOn b S) (hmono : ∀ x ∈ S, StrictMono (b x))
    (hcell : ∀ σ : Fin n → SignType, IsSemianalytic
      {p : E × ℝ | p.1 ∈ S ∧ ∀ j, sign (p.2 - b p.1 j) = σ j})
    {ι : Type*} (f : ι → E × ℝ → ℝ) (hf : ∀ i, ContinuousOn (f i) (S ×ˢ univ))
    (hzero : ∀ i p, p.1 ∈ S → f i p = 0 → ∃ j, p.2 = b p.1 j)
    (hbranch : ∀ i j, (∀ x ∈ S, f i (x, b x j) = 0) ∨ (∀ x ∈ S, f i (x, b x j) ≠ 0))
    (P : (ι → SignType) → Prop) :
    ∃ D : Finset (Set (E × ℝ)), (∀ T ∈ D, IsSemianalytic T ∧ IsPreconnected T) ∧
      {p | p.1 ∈ S ∧ P (fun i => sign (f i p))} = ⋃ T ∈ D, T := by
  obtain ⟨D, _, hD, he⟩ :=
    exists_finset_semianalytic_preconnected_cover_of_vertical_sign_cell_with_card_bound
      hS hb hmono hcell f hf hzero hbranch P
  exact ⟨D, hD, he⟩

/-- Over a preconnected semianalytic sub-base of fixed real-root counts,
a monic family sign formula has a finite cover by semianalytic
preconnected pieces. The ordered roots of the analytic master polynomial
carry every real root of each tested polynomial.
The cover uses at most one piece per sign pattern. -/
theorem exists_finset_semianalytic_preconnected_cover_of_monic_family_sign_cell_with_card_bound
    {T S : Set E} (hT : IsClosed T) (hTs : IsSemianalytic T) (hSs : IsSemianalytic S)
    (hST : S ⊆ T) (hS : IsPreconnected S)
    (d : ℕ) {a : ℕ → E → ℝ} (ha : ∀ j < d, AnalyticOnNhd ℝ (a j) T)
    {k m : ℕ} (hk : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.card = k)
    (hm : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.toFinset.card = m)
    {ι : Type*} (e : ι → ℕ) (c : ι → ℕ → E → ℝ)
    (hc : ∀ i j, j < e i → ContinuousOn (c i j) S)
    (hn : ∀ i, ∃ n, ∀ x ∈ S, (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset.card = n)
    (hmaster : ∀ i x, x ∈ S → (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset ⊆
      (monicWithLowerCoefficients d (a · x)).roots.toFinset)
    (P : (ι → SignType) → Prop) :
    ∃ D : Finset (Set (E × ℝ)), D.card ≤ 3 ^ m ∧ (∀ T ∈ D, IsSemianalytic T ∧ IsPreconnected T) ∧
      {p | p.1 ∈ S ∧ P (fun i => sign ((monicWithLowerCoefficients (e i) (c i · p.1)).eval p.2))} =
        ⋃ T ∈ D, T := by
  classical
  obtain ⟨b, hb, hroots⟩ := exists_continuousOn_ordered_distinct_real_roots d
    (fun j hj => ((ha j hj).mono hST).continuousOn) hk hm
  obtain ⟨I, hI⟩ := exists_finset_cover_by_monic_family_comparison_cells hS d hb hroots
    e c hc hn hmaster P
  let C (σ : Fin m → SignType) := {p : E × ℝ | p.1 ∈ S ∧
    ∀ j, sign (p.2 - b p.1 j) = σ j}
  refine ⟨I.image C, card_image_finset_sign_patterns_le I C, ?_, ?_⟩
  · intro U hU
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨isSemianalytic_monic_root_comparison_cell_of_analyticOnNhd
        hT hTs hSs hST d ha hm hroots σ,
      isPreconnected_vertical_comparison_cell hS hb (fun x hx => (hroots x hx).1) σ⟩
  · rw [Finset.set_biUnion_finset_image]
    exact hI

/-- Over a preconnected semianalytic sub-base of fixed real-root counts,
a monic family sign formula has a finite cover by semianalytic
preconnected pieces. The ordered roots of the analytic master polynomial
carry every real root of each tested polynomial. -/
theorem exists_finset_semianalytic_preconnected_cover_of_monic_family_sign_cell
    {T S : Set E} (hT : IsClosed T) (hTs : IsSemianalytic T) (hSs : IsSemianalytic S)
    (hST : S ⊆ T) (hS : IsPreconnected S)
    (d : ℕ) {a : ℕ → E → ℝ} (ha : ∀ j < d, AnalyticOnNhd ℝ (a j) T)
    {k m : ℕ} (hk : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.card = k)
    (hm : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.toFinset.card = m)
    {ι : Type*} (e : ι → ℕ) (c : ι → ℕ → E → ℝ)
    (hc : ∀ i j, j < e i → ContinuousOn (c i j) S)
    (hn : ∀ i, ∃ n, ∀ x ∈ S, (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset.card = n)
    (hmaster : ∀ i x, x ∈ S → (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset ⊆
      (monicWithLowerCoefficients d (a · x)).roots.toFinset)
    (P : (ι → SignType) → Prop) :
    ∃ D : Finset (Set (E × ℝ)), (∀ T ∈ D, IsSemianalytic T ∧ IsPreconnected T) ∧
      {p | p.1 ∈ S ∧ P (fun i => sign ((monicWithLowerCoefficients (e i) (c i · p.1)).eval p.2))} =
        ⋃ T ∈ D, T := by
  obtain ⟨D, _, hD, he⟩ :=
    exists_finset_semianalytic_preconnected_cover_of_monic_family_sign_cell_with_card_bound
      hT hTs hSs hST hS d ha hk hm e c hc hn hmaster P
  exact ⟨D, hD, he⟩

end RealAnalyticGeometry
