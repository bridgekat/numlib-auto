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
  let f (i : ι) (p : E × ℝ) := (monicWithLowerCoefficients (e i) (c i · p.1)).eval p.2
  have hproj : MapsTo (Prod.fst : E × ℝ → E) (S ×ˢ univ) S := fun _ h => h.1
  have hf (i : ι) : ContinuousOn (f i) (S ×ˢ univ) := by
    simp only [f, eval_monicWithLowerCoefficients]
    refine (continuous_snd.continuousOn.pow _).add (continuousOn_finsetSum _ fun j hj => ?_)
    exact ((hc i j (Finset.mem_range.mp hj)).comp continuous_fst.continuousOn hproj).mul
      (continuous_snd.continuousOn.pow j)
  have hmem (i : ι) (x : E) (z : ℝ) :
      z ∈ (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset ↔ f i (x, z) = 0 := by
    rw [Multiset.mem_toFinset, mem_roots (monic_monicWithLowerCoefficients _ _).ne_zero]
    rfl
  have hzero (i : ι) (p : E × ℝ) (hp : p.1 ∈ S) (he : f i p = 0) :
      ∃ j, p.2 = b p.1 j := by
    have hm' := hmaster i p.1 hp ((hmem i p.1 p.2).mpr he)
    rw [← Finset.mem_coe, ← (hroots p.1 hp).2] at hm'
    simpa only [mem_range, eq_comm] using hm'
  have hcard (i : ι) (x : E) (hx : x ∈ S) :
      (zeroIndicesOnCurves b (f i) x).card =
        (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset.card := by
    have he : (zeroIndicesOnCurves b (f i) x).image (b x) =
        (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset := by
      ext z
      rw [Finset.mem_image, hmem]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact (mem_zeroIndicesOnCurves _ _ _ _).mp hj
      · intro h
        obtain ⟨j, hj⟩ := hzero i (x, z) hx h
        exact ⟨j, (mem_zeroIndicesOnCurves _ _ _ _).mpr (hj ▸ h), hj.symm⟩
    rw [← he, Finset.card_image_of_injective _ (hroots x hx).1.injective]
  refine exists_finset_semianalytic_preconnected_cover_of_vertical_sign_cell_with_card_bound hS hb
    (fun x hx => (hroots x hx).1)
    (isSemianalytic_monic_root_comparison_cell_of_analyticOnNhd hT hTs hSs hST d ha hm hroots)
    f hf hzero (fun i j => ?_) P
  obtain ⟨n, hn'⟩ := hn i
  have hc' (x : E) (hx : x ∈ S) : (zeroIndicesOnCurves b (f i) x).card = n :=
    (hcard i x hx).trans (hn' x hx)
  by_cases hex : ∃ x ∈ S, f i (x, b x j) = 0
  · obtain ⟨x, hx, hxzero⟩ := hex
    refine Or.inl fun y hy => ?_
    have hEq := zeroIndicesOnCurves_eq_of_constant_card hS hb (hf i) hc' hx hy
    exact (mem_zeroIndicesOnCurves _ _ _ _).mp
      (hEq ▸ (mem_zeroIndicesOnCurves _ _ _ _).mpr hxzero)
  · exact Or.inr fun y hy h => hex ⟨y, hy, h⟩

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
