/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.EmbeddedAnalyticCovers
import Numlib.Analysis.Analytic.EmbeddedAnalyticSignCovers
import Numlib.Analysis.Analytic.PolynomialSignStrata

/-!
# Local embedded analytic covers for prepared polynomial signs
-/

open Polynomial Set SignType
open scoped BigOperators Polynomial

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finite embedded analytic covers of the horizontal root-count strata
give finite embedded analytic covers of every prepared sign predicate on a
common vertical cylinder. -/
theorem exists_embedded_analytic_covers_of_bounded_monic_signs {T : Set E} {ι : Type*} [Finite ι]
    (hT : IsClosed T) (hTs : IsSemianalytic T) (l u : ℝ)
    (d : ι → ℕ) (a : ι → ℕ → analyticOnNhdSubring T)
    (hbase : ∀ C : Finset (Set E), (∀ V ∈ C, IsSemianalytic V) →
      ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧ W ⊆ T ∧
        ∀ V ∈ C, (V ∩ W).HasFiniteEmbeddedAnalyticCover) :
    ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧ W ⊆ T ∧
      ∀ P : (ι → SignType) → Prop,
        {z : E × ℝ | z.1 ∈ W ∧ z.2 ∈ Ioo l u ∧
          P (fun i => sign ((monicWithLowerCoefficients (d i)
            (fun j => (a i j).val z.1)).eval z.2))}.HasFiniteEmbeddedAnalyticCover := by
  classical
  let _ := Fintype.ofFinite ι
  let δ (s : Bool) : ℝ := if s then u else l
  let e : ι ⊕ Bool → ℕ := Sum.elim d (fun _ => 1)
  let c : ι ⊕ Bool → ℕ → analyticOnNhdSubring T :=
    Sum.elim a (fun s _ => ⟨fun _ => -δ s, analyticOnNhd_const⟩)
  let D := ∑ i, e i
  obtain ⟨b, hb⟩ := exists_monic_analytic_polynomial_product e c
  let g : Option (ι ⊕ Bool) → ℕ := fun i => i.elim D e
  let f : Option (ι ⊕ Bool) → ℕ → analyticOnNhdSubring T := fun i => i.elim b c
  let p (i : ι ⊕ Bool) (x : E) := monicWithLowerCoefficients (e i) (fun j => (c i j).val x)
  let q (x : E) := monicWithLowerCoefficients D (fun j => (b j).val x)
  have hmaster (i : ι ⊕ Bool) (x : E) :
      (p i x).roots.toFinset ⊆ (q x).roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots (monic_monicWithLowerCoefficients _ _).ne_zero] at hy ⊢
    change (q x).eval y = 0
    rw [show q x = ∏ j, p j x from hb x, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hy
  obtain ⟨C, hC, hCe, hcount⟩ := exists_finite_semianalytic_root_strata hT hTs g f
  obtain ⟨W, hW, hW₀, hWT, hCov⟩ := hbase C hC
  refine ⟨W, hW, hW₀, hWT, fun P => ?_⟩
  let P' (s : ι ⊕ Bool → SignType) : Prop :=
    s (Sum.inr false) = 1 ∧ s (Sum.inr true) = -1 ∧ P (fun i => s (Sum.inl i))
  let A (B : Set E) : Set (E × ℝ) :=
    {z | z.1 ∈ B ∧ P' (fun i => sign ((p i z.1).eval z.2))}
  have hlinear (s : Bool) (x : E) :
      p (Sum.inr s) x = X - Polynomial.C (δ s) := by
    simp [p, e, c, monicWithLowerCoefficients, sub_eq_add_neg]
  have heq : {z : E × ℝ | z.1 ∈ W ∧ z.2 ∈ Ioo l u ∧
      P (fun i => sign ((monicWithLowerCoefficients (d i) (fun j => (a i j).val z.1)).eval z.2))}
        = A W := by
    ext z
    simp only [A, P', hlinear, eval_sub, eval_X, eval_C, δ, Bool.false_eq_true, ite_false, ite_true,
      p, e, c, Sum.elim_inl, sign_eq_one_iff, sign_eq_neg_one_iff, sub_pos, sub_neg, mem_Ioo,
      mem_ofPred_eq, and_assoc]
  rw [heq]
  have hWU : A W = ⋃ V ∈ C, A (V ∩ W) := by
    ext z
    change (_ ∧ _) ↔ _
    simp only [A, mem_iUnion₂, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨hz, hp⟩
      obtain ⟨V, hV, hzV⟩ := mem_iUnion₂.mp (hCe ▸ hWT hz)
      exact ⟨V, hV, ⟨hzV, hz⟩, hp⟩
    · rintro ⟨V, hV, ⟨hzV, hz⟩, hp⟩
      exact ⟨hz, hp⟩
  rw [hWU]
  apply HasFiniteEmbeddedAnalyticCover.biUnion_finset
  intro V hV
  obtain ⟨F, hF, hFe⟩ := hCov V hV
  have hAB : A (V ∩ W) = ⋃ B ∈ F, A B := by
    ext z
    simp only [A, hFe, mem_iUnion₂, mem_ofPred_eq]
    tauto
  rw [hAB]
  apply HasFiniteEmbeddedAnalyticCover.biUnion_finset
  intro B hB
  have hBW : B ⊆ V ∩ W := by
    rw [hFe]
    exact subset_iUnion₂_of_subset _ hB subset_rfl
  obtain ⟨m, k, hm⟩ := hcount V hV none
  have h1 : ∀ x ∈ B, (q x).roots.card = k := fun x hx => (hm x (hBW hx).1).2
  have h2 : ∀ x ∈ B, (q x).roots.toFinset.card = m := fun x hx => (hm x (hBW hx).1).1
  have h3 (i : ι ⊕ Bool) : ∃ n, ∀ x ∈ B, (p i x).roots.toFinset.card = n := by
    obtain ⟨n, _, hn⟩ := hcount V hV (some i)
    exact ⟨n, fun x hx => (hn x (hBW hx).1).1⟩
  have hcont (r : analyticOnNhdSubring T) : ContinuousOn r.val B :=
    r.property.continuousOn.mono fun x hx => hWT (hBW hx).2
  have hPiece := hF B hB
  obtain ⟨I, _, hI, he⟩ := exists_finset_embedded_analytic_cover_of_monic_family_sign_cell
    hT hTs hPiece.1 (hBW.trans (inter_subset_right.trans hWT)) hPiece.2.1 hPiece.2.2
    D (fun j _ => (b j).property) h1 h2 e (fun i j => (c i j).val)
    (fun i j _ => hcont (c i j)) h3 (fun i x _ => hmaster i x) P'
  exact ⟨I, hI, he⟩

end RealAnalyticGeometry
