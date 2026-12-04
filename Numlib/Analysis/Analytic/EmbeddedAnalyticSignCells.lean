/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Basic.Sign.Basic
import Numlib.Analysis.Analytic.EmbeddedAnalyticCharts
import Numlib.Analysis.Analytic.RootMultiplicityContinuity

/-!
# Embedded analytic vertical comparison cells
-/

open Filter Set SignType Polynomial
open scoped Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem sign_sub_eq_of_strictMono {n : ℕ} {a b : Fin n → ℝ}
    (ha : StrictMono a) (hb : StrictMono b) (i j : Fin n) :
    sign (a i - a j) = sign (b i - b j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [sign_neg (sub_neg.mpr (ha h)), sign_neg (sub_neg.mpr (hb h))]
  · simp
  · rw [sign_pos (sub_pos.mpr (ha h)), sign_pos (sub_pos.mpr (hb h))]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A nonempty vertical comparison cell with a zero sign is the graph
of the corresponding ordered coordinate. -/
theorem vertical_comparison_cell_eq_graphOn_of_zero
    {S : Set E} {n : ℕ} {b : E → Fin n → ℝ}
    (hmono : ∀ x ∈ S, StrictMono (b x)) {σ : Fin n → SignType} {i : Fin n}
    (hi : σ i = 0) {p : E × ℝ}
    (hp : p.1 ∈ S ∧ ∀ j, sign (p.2 - b p.1 j) = σ j) :
    {z : E × ℝ | z.1 ∈ S ∧ ∀ j, sign (z.2 - b z.1 j) = σ j} =
      S.graphOn (fun x ↦ b x i) := by
  have hcoord : p.2 = b p.1 i :=
    sub_eq_zero.mp (sign_eq_zero_iff.mp ((hp.2 i).trans hi))
  ext z
  rw [mem_graphOn]
  constructor
  · intro hz
    have he := sub_eq_zero.mp (sign_eq_zero_iff.mp ((hz.2 i).trans hi))
    exact ⟨hz.1, he.symm⟩
  · rintro ⟨hz, hzi⟩
    refine ⟨hz, fun j ↦ ?_⟩
    rw [← hzi]
    exact (sign_sub_eq_of_strictMono (hmono z.1 hz) (hmono p.1 hp.1) i j).trans
      (hcoord ▸ hp.2 j)

omit [NormedSpace ℝ E] in
/-- A strict vertical comparison cell agrees locally with the open
vertical cylinder over its base. -/
theorem vertical_comparison_cell_eventually_eq_prod_univ_of_ne_zero
    {S : Set E} {n : ℕ} {b : E → Fin n → ℝ} (hb : ContinuousOn b S)
    {σ : Fin n → SignType} (h₀ : ∀ i, σ i ≠ 0) {p : E × ℝ}
    (hp : p.1 ∈ S ∧ ∀ i, sign (p.2 - b p.1 i) = σ i) :
    {z : E × ℝ | z.1 ∈ S ∧ ∀ i, sign (z.2 - b z.1 i) = σ i} =ᶠ[𝓝 p]
      S ×ˢ (univ : Set ℝ) := by
  have hsign (i : Fin n) : σ i = 1 ∨ σ i = -1 := by
    cases e : σ i with
    | zero => exact (h₀ i e).elim
    | pos => exact Or.inl rfl
    | neg => exact Or.inr rfl
  let T : Set (E × ℝ) := S ×ˢ univ
  have hTp : p ∈ T := ⟨hp.1, mem_univ _⟩
  have hproj : MapsTo (Prod.fst : E × ℝ → E) T S := fun _ hz ↦ hz.1
  have hcont (i : Fin n) : ContinuousOn (fun z : E × ℝ ↦ z.2 - b z.1 i) T :=
    continuous_snd.continuousOn.sub
      (((continuous_apply i).comp_continuousOn hb).comp continuous_fst.continuousOn hproj)
  have hnear : ∀ᶠ z in 𝓝[T] p, ∀ i, sign (z.2 - b z.1 i) = σ i := by
    apply eventually_all.mpr
    intro i
    rcases hsign i with hi | hi
    · have hp' := sign_eq_one_iff.mp ((hp.2 i).trans hi)
      exact ((hcont i p hTp).tendsto.eventually (Ioi_mem_nhds hp')).mono fun _ hz ↦
        (sign_pos hz).trans hi.symm
    · have hp' := sign_eq_neg_one_iff.mp ((hp.2 i).trans hi)
      exact ((hcont i p hTp).tendsto.eventually (Iio_mem_nhds hp')).mono fun _ hz ↦
        (sign_neg hz).trans hi.symm
  filter_upwards [eventually_nhdsWithin_iff.mp hnear] with z hz
  exact propext ⟨fun h ↦ ⟨h.1, mem_univ _⟩, fun h ↦ ⟨h.1, hz h⟩⟩

/-- Comparison cells against ordered curves with analytic germs inherit embedded
analytic charts from the base. Equality cells are graphs, and strict cells are
relatively open in the vertical cylinder. -/
theorem IsEmbeddedAnalytic.vertical_comparison_cell {S : Set E} (hS : IsEmbeddedAnalytic S)
    {n : ℕ} {b : E → Fin n → ℝ} (hb : ContinuousOn b S)
    (hmono : ∀ x ∈ S, StrictMono (b x)) (ha : ∀ i, HasAnalyticGermsOn (fun x ↦ b x i) S)
    (σ : Fin n → SignType) :
    IsEmbeddedAnalytic {p : E × ℝ | p.1 ∈ S ∧ ∀ i, sign (p.2 - b p.1 i) = σ i} := by
  intro p hp
  by_cases h₀ : ∃ i, σ i = 0
  · obtain ⟨i, hi⟩ := h₀
    have he := vertical_comparison_cell_eq_graphOn_of_zero hmono hi hp
    rw [he]
    exact hS.graphOn (ha i) p (he ▸ hp)
  · exact (hS.prod_univ p ⟨hp.1, mem_univ _⟩).congr
      (vertical_comparison_cell_eventually_eq_prod_univ_of_ne_zero hb
        (fun i hi => h₀ ⟨i, hi⟩) hp).symm

/-- On an embedded analytic base with constant total and distinct real root
counts, the comparison cells of the ordered roots of a monic analytic polynomial
family are embedded analytic. -/
theorem exists_ordered_roots_with_embedded_analytic_comparison_cells
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsEmbeddedAnalytic S)
    (d : ℕ) {a : ℕ → E → ℝ} (ha : ∀ j < d, AnalyticOnNhd ℝ (a j) S)
    {k m : ℕ} (hk : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.card = k)
    (hm : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.toFinset.card = m) :
    ∃ b : E → Fin m → ℝ, ContinuousOn b S ∧
      (∀ x ∈ S, StrictMono (b x) ∧
        range (b x) = ((monicWithLowerCoefficients d (a · x)).roots.toFinset : Set ℝ)) ∧
      ∀ σ : Fin m → SignType,
        IsEmbeddedAnalytic {p : E × ℝ | p.1 ∈ S ∧ ∀ i, sign (p.2 - b p.1 i) = σ i} := by
  obtain ⟨b, hb, hroots⟩ := exists_ordered_real_roots_with_analytic_germs d ha hk hm
  refine ⟨b, hb, fun x hx ↦ ⟨(hroots x hx).1, (hroots x hx).2.1⟩, ?_⟩
  exact hS.vertical_comparison_cell hb (fun x hx ↦ (hroots x hx).1)
    (fun i x hx ↦ (hroots x hx).2.2 i)

end RealAnalyticGeometry
