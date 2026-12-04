/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PolynomialRootCounts
import Mathlib.Order.WellFounded

/-!
# Semianalytic comparisons with ordered real roots
-/

open Polynomial Set SignType
open scoped Polynomial

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem isSemianalytic_univ_real : IsSemianalytic (univ : Set ℝ) := by
  simpa using isSemianalytic_setOf_eq
    (analyticOnNhd_const (v := (0 : ℝ)) (s := (univ : Set ℝ)))
    (analyticOnNhd_const (v := (0 : ℝ)))

/-- Comparisons against an increasing tuple of roots of an
analytic-coefficient polynomial define a semianalytic condition on the
base point and a comparison value, after hiding the root tuple. -/
theorem isSemianalytic_ordered_polynomial_root_comparisons {T : Set E}
    (hT : IsClosed T) (hTs : IsSemianalytic T)
    (p : (analyticOnNhdSubring T)[X]) (n : ℕ) (P : (Fin n → SignType) → Prop) :
    IsSemianalytic {z : E × ℝ | z.1 ∈ T ∧ ∃ b : Fin n → ℝ, StrictMono b ∧
      (∀ i, p.eval₂ (evalAnalyticOnNhdSubring T z.1) (b i) = 0) ∧
      P (fun i => sign (z.2 - b i))} := by
  let B := T ×ˢ (univ : Set ℝ)
  have hB : IsClosed B := hT.prod isClosed_univ
  have hBs : IsSemianalytic B := hTs.prod isSemianalytic_univ_real
  let a (j : ℕ) : analyticOnNhdSubring B :=
    ⟨fun z => (p.coeff j).val z.1, (p.coeff j).property.comp analyticOnNhd_fst (fun _ hz => hz.1)⟩
  let y : analyticOnNhdSubring B := ⟨Prod.snd, analyticOnNhd_snd⟩
  let q : Fin n ⊕ ((Fin n × Fin n) ⊕ Fin n) → MvPolynomial (Fin n) (analyticOnNhdSubring B) :=
    Sum.elim (fun i => ∑ j ∈ Finset.range (p.natDegree + 1),
      MvPolynomial.C (a j) * MvPolynomial.X i ^ j)
      (Sum.elim (fun ij => MvPolynomial.X ij.2 - MvPolynomial.X ij.1)
        (fun i => MvPolynomial.C y - MvPolynomial.X i))
  let Q (s : Fin n ⊕ ((Fin n × Fin n) ⊕ Fin n) → SignType) :=
    (∀ i j, i < j → s (.inr (.inl (i, j))) = 1) ∧
      (∀ i, s (.inl i) = 0) ∧ P (fun i => s (.inr (.inr i)))
  have hL (z : E × ℝ) (b : Fin n → ℝ) (i : Fin n) :
      (q (Sum.inl i)).eval₂ (evalAnalyticOnNhdSubring B z) b =
        p.eval₂ (evalAnalyticOnNhdSubring T z.1) (b i) := by
    rw [Polynomial.eval₂_eq_sum_range (p := p)]
    simp only [q, Sum.elim_inl, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C]
    rfl
  have hM (z : E × ℝ) (b : Fin n → ℝ) (i j : Fin n) :
      (q (Sum.inr (Sum.inl (i, j)))).eval₂ (evalAnalyticOnNhdSubring B z) b = b j - b i := by
    simp only [q, Sum.elim_inr, Sum.elim_inl, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X]
  have hR (z : E × ℝ) (b : Fin n → ℝ) (i : Fin n) :
      (q (Sum.inr (Sum.inr i))).eval₂ (evalAnalyticOnNhdSubring B z) b = z.2 - b i := by
    simp only [q, Sum.elim_inr, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_X]
    rfl
  convert isSemianalytic_multivariate_polynomial_projection hB hBs q Q using 1
  ext z
  simp only [B, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, Q, hL, hM, hR,
    sign_eq_zero_iff, sign_eq_one_iff, sub_pos]
  rfl

private theorem range_eq_roots_of_strictMono {p : ℝ[X]} (hp : p ≠ 0) {n : ℕ}
    (hn : p.roots.toFinset.card = n) {b : Fin n → ℝ} (hb : StrictMono b)
    (hroot : ∀ i, p.eval (b i) = 0) :
    range b = (p.roots.toFinset : Set ℝ) := by
  classical
  let F := Finset.univ.image b
  have hsub : F ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hroot i))
  have hcard : F.card = n := by
    rw [Finset.card_image_of_injective _ hb.injective, Finset.card_univ, Fintype.card_fin]
  have he := Finset.eq_of_subset_of_card_le hsub (le_of_eq (hn.trans hcard.symm))
  rw [← he]
  simp [F, Finset.coe_image]

/-- On a semianalytic sub-base with constant distinct real-root count, a
comparison cell of the ordered roots is semianalytic. The specified curves
can be any increasing enumeration of those roots. -/
theorem isSemianalytic_vertical_comparison_cell_of_polynomial_roots
    {T S : Set E} (hT : IsClosed T) (hTs : IsSemianalytic T)
    (hS : IsSemianalytic S) (hST : S ⊆ T) (p : (analyticOnNhdSubring T)[X])
    {n : ℕ} {b : E → Fin n → ℝ}
    (hnz : ∀ x ∈ S, p.map (evalAnalyticOnNhdSubring T x) ≠ 0)
    (hn : ∀ x ∈ S, (p.map (evalAnalyticOnNhdSubring T x)).roots.toFinset.card = n)
    (hb : ∀ x ∈ S, StrictMono (b x) ∧ ∀ i, p.eval₂ (evalAnalyticOnNhdSubring T x) (b x i) = 0)
    (P : (Fin n → SignType) → Prop) :
    IsSemianalytic {z : E × ℝ | z.1 ∈ S ∧ P (fun i => sign (z.2 - b z.1 i))} := by
  convert (hS.prod isSemianalytic_univ_real).inter
    (isSemianalytic_ordered_polynomial_root_comparisons hT hTs p n P) using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true]
  refine ⟨?_, ?_⟩
  · rintro ⟨hz, hP⟩
    exact ⟨hz, hST hz, b z.1, (hb z.1 hz).1, (hb z.1 hz).2, hP⟩
  · rintro ⟨hz, _, c, hc, hroot, hP⟩
    have hmono := (hb z.1 hz).1
    have he : c = b z.1 := by
      apply (hc.range_inj_of_wellFoundedLT hmono).mp
      rw [range_eq_roots_of_strictMono (hnz _ hz) (hn _ hz) hc (fun i => by
          simpa only [Polynomial.eval_map] using hroot i),
        range_eq_roots_of_strictMono (hnz _ hz) (hn _ hz) hmono (fun i => by
          simpa only [Polynomial.eval_map] using (hb _ hz).2 i)]
    exact ⟨hz, he ▸ hP⟩

private theorem map_monicWithLowerCoefficients_real {T : Set E}
    (d : ℕ) (a : ℕ → analyticOnNhdSubring T) (x : E) :
    (monicWithLowerCoefficients d a).map (evalAnalyticOnNhdSubring T x) =
      monicWithLowerCoefficients d (fun j => (a j).val x) := by
  simp only [monicWithLowerCoefficients, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_sum, Polynomial.map_monomial]
  rfl

/-- The vertical comparison cells used with the continuous ordered roots
of a monic polynomial family are semianalytic on each semianalytic
sub-base with fixed distinct real-root count. -/
theorem isSemianalytic_monic_root_comparison_cell
    {T S : Set E} (hT : IsClosed T) (hTs : IsSemianalytic T)
    (hS : IsSemianalytic S) (hST : S ⊆ T) (d : ℕ) (a : ℕ → analyticOnNhdSubring T)
    {n : ℕ} {b : E → Fin n → ℝ}
    (hn : ∀ x ∈ S, (monicWithLowerCoefficients d (fun j => (a j).val x)).roots.toFinset.card = n)
    (hb : ∀ x ∈ S, StrictMono (b x) ∧
      range (b x) = ((monicWithLowerCoefficients d (fun j => (a j).val x)).roots.toFinset : Set ℝ))
    (σ : Fin n → SignType) :
    IsSemianalytic {z : E × ℝ | z.1 ∈ S ∧ ∀ i, sign (z.2 - b z.1 i) = σ i} := by
  apply isSemianalytic_vertical_comparison_cell_of_polynomial_roots hT hTs hS hST
    (monicWithLowerCoefficients d a) (P := fun s => ∀ i, s i = σ i)
  · intro x _
    rw [map_monicWithLowerCoefficients_real]
    exact (monic_monicWithLowerCoefficients _ _).ne_zero
  · intro x hx
    rw [map_monicWithLowerCoefficients_real]
    exact hn x hx
  · intro x hx
    refine ⟨(hb x hx).1, fun i => ?_⟩
    have hi := (hb x hx).2 ▸ mem_range_self i
    rw [← Polynomial.eval_map, map_monicWithLowerCoefficients_real]
    exact (Polynomial.mem_roots (monic_monicWithLowerCoefficients _ _).ne_zero).mp
      (Multiset.mem_toFinset.mp hi)

/-- A comparison cell is semianalytic when the lower coefficients of the
monic polynomial are analytic near the closed semianalytic base. -/
theorem isSemianalytic_monic_root_comparison_cell_of_analyticOnNhd
    {T S : Set E} (hT : IsClosed T) (hTs : IsSemianalytic T)
    (hS : IsSemianalytic S) (hST : S ⊆ T)
    (d : ℕ) {a : ℕ → E → ℝ} (ha : ∀ j < d, AnalyticOnNhd ℝ (a j) T)
    {n : ℕ} {b : E → Fin n → ℝ}
    (hn : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.toFinset.card = n)
    (hb : ∀ x ∈ S, StrictMono (b x) ∧
      range (b x) = ((monicWithLowerCoefficients d (a · x)).roots.toFinset : Set ℝ))
    (σ : Fin n → SignType) :
    IsSemianalytic {z : E × ℝ | z.1 ∈ S ∧ ∀ i, sign (z.2 - b z.1 i) = σ i} := by
  let a' (j : ℕ) : analyticOnNhdSubring T := if hj : j < d then ⟨a j, ha j hj⟩ else 0
  have he (x : E) : monicWithLowerCoefficients d (fun j => (a' j).val x) =
      monicWithLowerCoefficients d (a · x) := by
    simp only [monicWithLowerCoefficients]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [a', dite_eq_left (Finset.mem_range.mp hj)]
  exact isSemianalytic_monic_root_comparison_cell hT hTs hS hST d a'
    (by simpa only [he] using hn) (by simpa only [he] using hb) σ

/-- The ordered comparisons on the exact distinct real-root-count stratum
of a monic family are semianalytic. -/
theorem isSemianalytic_ordered_comparisons_on_monic_root_count_stratum {T : Set E}
    (hT : IsClosed T) (hTs : IsSemianalytic T)
    (d n : ℕ) (a : ℕ → analyticOnNhdSubring T) (P : (Fin n → SignType) → Prop) :
    IsSemianalytic {z : E × ℝ | z.1 ∈ T ∧
      (monicWithLowerCoefficients d (fun j => (a j).val z.1)).roots.toFinset.card = n ∧
      ∃ b : Fin n → ℝ, StrictMono b ∧
        (∀ i, (monicWithLowerCoefficients d (fun j => (a j).val z.1)).eval (b i) = 0) ∧
        P (fun i => sign (z.2 - b i))} := by
  have hcount := (isSemianalytic_eq_distinct_real_root_count hT hTs d n a).prod
    isSemianalytic_univ_real
  convert hcount.inter
    (isSemianalytic_ordered_polynomial_root_comparisons hT hTs
      (monicWithLowerCoefficients d a) n P) using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true,
    ← Polynomial.eval_map, map_monicWithLowerCoefficients_real]
  tauto

end RealAnalyticGeometry
