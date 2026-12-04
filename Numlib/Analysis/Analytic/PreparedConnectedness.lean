/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.ConnectedSignFamilies
import Numlib.Analysis.Analytic.PolynomialSignStrata
import Numlib.Topology.Connected.FiniteCoverBound

/-!
# Local finite covers for prepared polynomial signs
-/

open Polynomial Set SignType
open scoped BigOperators Polynomial

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform preconnected cover bounds for the inverse images of horizontal
semianalytic strata give a common bound for every prepared sign condition
on the corresponding vertical cylinders. -/
theorem exists_uniform_preconnected_covers_of_bounded_monic_signs
    {T : Set E} {ι : Type*} [Finite ι] {A B : Type*} [TopologicalSpace A]
    (hT : IsClosed T) (hTs : IsSemianalytic T) (l u : ℝ)
    (d : ι → ℕ) (a : ι → ℕ → analyticOnNhdSubring T)
    (φ : B → A → E) (hφ : ∀ t, Continuous (φ t))
    (hbase : ∀ C : Finset (Set E), (∀ V ∈ C, IsSemianalytic V) →
      ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧ W ⊆ T ∧ ∃ n : ℕ,
        ∀ t V, V ∈ C → ((φ t) ⁻¹' (V ∩ W)).HasPreconnectedCoverOfCardLE n) :
    ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧ W ⊆ T ∧ ∃ n : ℕ,
      ∀ t (P : (ι → SignType) → Prop),
        {z : A × ℝ | φ t z.1 ∈ W ∧ z.2 ∈ Ioo l u ∧
          P (fun i => sign ((monicWithLowerCoefficients (d i)
            (fun j => (a i j).val (φ t z.1))).eval z.2))}.HasPreconnectedCoverOfCardLE n := by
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
  obtain ⟨W, hW, hW₀, hWT, n, hCov⟩ := hbase C hC
  refine ⟨W, hW, hW₀, hWT, C.card * (n * 3 ^ D), fun t P => ?_⟩
  let P' (s : ι ⊕ Bool → SignType) : Prop :=
    s (Sum.inr false) = 1 ∧ s (Sum.inr true) = -1 ∧ P (fun i => s (Sum.inl i))
  let R (U : Set A) : Set (A × ℝ) :=
    {z | z.1 ∈ U ∧ P' (fun i => sign ((p i (φ t z.1)).eval z.2))}
  have hlinear (s : Bool) (x : E) :
      p (Sum.inr s) x = X - Polynomial.C (δ s) := by
    simp [p, e, c, monicWithLowerCoefficients, sub_eq_add_neg]
  have heq : {z : A × ℝ | φ t z.1 ∈ W ∧ z.2 ∈ Ioo l u ∧
      P (fun i => sign ((monicWithLowerCoefficients (d i)
        (fun j => (a i j).val (φ t z.1))).eval z.2))} = R ((φ t) ⁻¹' W) := by
    ext z
    simp only [R, P', hlinear, eval_sub, eval_X, eval_C, δ, Bool.false_eq_true, ite_false, ite_true,
      p, e, c, Sum.elim_inl, sign_eq_one_iff, sign_eq_neg_one_iff, sub_pos, sub_neg, mem_Ioo,
      mem_ofPred_eq, mem_preimage, and_assoc]
  rw [heq]
  have hWU : R ((φ t) ⁻¹' W) = ⋃ V ∈ C, R ((φ t) ⁻¹' (V ∩ W)) := by
    ext z
    simp only [R, mem_iUnion₂, mem_ofPred_eq, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hz, hp⟩
      obtain ⟨V, hV, hzV⟩ := mem_iUnion₂.mp (hCe ▸ hWT hz)
      exact ⟨V, hV, ⟨hzV, hz⟩, hp⟩
    · rintro ⟨V, hV, ⟨hzV, hz⟩, hp⟩
      exact ⟨hz, hp⟩
  rw [hWU]
  have hCV (V : Set E) (hV : V ∈ C) :
      (R ((φ t) ⁻¹' (V ∩ W))).HasPreconnectedCoverOfCardLE (n * 3 ^ D) := by
    obtain ⟨F, hFn, hF, hFe⟩ := hCov t V hV
    have hAB : R ((φ t) ⁻¹' (V ∩ W)) = ⋃ U ∈ F, R U := by
      ext z
      simp only [R, hFe, mem_iUnion₂, mem_ofPred_eq]
      tauto
    rw [hAB]
    have hFU (U : Set A) (hU : U ∈ F) : (R U).HasPreconnectedCoverOfCardLE (3 ^ D) := by
      by_cases hne : U.Nonempty
      · have hUW : U ⊆ (φ t) ⁻¹' (V ∩ W) := by
          rw [hFe]
          exact subset_iUnion₂_of_subset _ hU subset_rfl
        obtain ⟨m, k, hm⟩ := hcount V hV none
        have h1 : ∀ x ∈ U, (q (φ t x)).roots.card = k := fun x hx => (hm _ (hUW hx).1).2
        have h2 : ∀ x ∈ U, (q (φ t x)).roots.toFinset.card = m := fun x hx => (hm _ (hUW hx).1).1
        have h3 (i : ι ⊕ Bool) : ∃ j, ∀ x ∈ U, (p i (φ t x)).roots.toFinset.card = j := by
          obtain ⟨j, _, hj⟩ := hcount V hV (some i)
          exact ⟨j, fun x hx => (hj _ (hUW hx).1).1⟩
        have hcont (r : analyticOnNhdSubring T) : ContinuousOn (fun x => r.val (φ t x)) U :=
          r.property.continuousOn.comp (hφ t).continuousOn fun x hx => hWT (hUW hx).2
        have hR : (R U).HasPreconnectedCoverOfCardLE (3 ^ m) :=
          exists_finset_preconnected_cover_of_monic_family_sign_cell_with_card_bound
            (hF U hU) D (fun j _ => hcont (b j)) h1 h2 e (fun i j x => (c i j).val (φ t x))
            (fun i j _ => hcont (c i j)) h3 (fun i x _ => hmaster i (φ t x)) P'
        obtain ⟨x, hx⟩ := hne
        have hmD : m ≤ D := by
          rw [← h2 x hx]
          have h := (q (φ t x)).card_roots'
          rw [show (q (φ t x)).natDegree = D from natDegree_monicWithLowerCoefficients _ _] at h
          exact (Multiset.toFinset_card_le _).trans h
        exact hR.mono (Nat.pow_le_pow_right (by decide) hmD)
      · have he : R U = ∅ := by simp [R, not_nonempty_iff_eq_empty.mp hne]
        exact ⟨∅, by simp, by simp, by simpa using he⟩
    have h := HasPreconnectedCoverOfCardLE.biUnion_finset hFU
    have hcentral : (⋃ U ∈ F, R U).HasPreconnectedCoverOfCardLE (F.card * 3 ^ D) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using h
    exact hcentral.mono (Nat.mul_le_mul_right _ hFn)
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using
    HasPreconnectedCoverOfCardLE.biUnion_finset hCV

/-- Finite local preconnected covers of the horizontal semianalytic strata
give finite preconnected covers of every prepared sign predicate on a common
vertical cylinder. -/
theorem exists_preconnected_covers_of_bounded_monic_signs {T : Set E} {ι : Type*} [Finite ι]
    (hT : IsClosed T) (hTs : IsSemianalytic T) (l u : ℝ)
    (d : ι → ℕ) (a : ι → ℕ → analyticOnNhdSubring T)
    (hbase : ∀ C : Finset (Set E), (∀ V ∈ C, IsSemianalytic V) →
      ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧ W ⊆ T ∧
        ∀ V ∈ C, (V ∩ W).HasFinitePreconnectedCover) :
    ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧ W ⊆ T ∧
      ∀ P : (ι → SignType) → Prop,
        {z : E × ℝ | z.1 ∈ W ∧ z.2 ∈ Ioo l u ∧
          P (fun i => sign ((monicWithLowerCoefficients (d i)
            (fun j => (a i j).val z.1)).eval z.2))}.HasFinitePreconnectedCover := by
  classical
  have hbase' (C : Finset (Set E)) (hC : ∀ V ∈ C, IsSemianalytic V) :
      ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧ W ⊆ T ∧ ∃ n : ℕ,
        ∀ V ∈ C, (V ∩ W).HasPreconnectedCoverOfCardLE n := by
    obtain ⟨W, hW, hW₀, hWT, hCov⟩ := hbase C hC
    have hx (V : C) := hCov V.val V.property
    choose F hF he using hx
    refine ⟨W, hW, hW₀, hWT, ∑ V : C, (F V).card, ?_⟩
    intro V hV
    exact ⟨F ⟨V, hV⟩, Finset.single_le_sum (f := fun i : C => (F i).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨V, hV⟩ : C)),
      hF ⟨V, hV⟩, he ⟨V, hV⟩⟩
  obtain ⟨W, hW, hW₀, hWT, n, hCov⟩ :=
    exists_uniform_preconnected_covers_of_bounded_monic_signs hT hTs l u d a
      (fun _ : Unit => id) (fun _ => continuous_id) (by
        intro C hC
        obtain ⟨W, hW, hW₀, hWT, n, hCov⟩ := hbase' C hC
        exact ⟨W, hW, hW₀, hWT, n, fun _ => hCov⟩)
  refine ⟨W, hW, hW₀, hWT, fun P => ?_⟩
  obtain ⟨D, _, hD, he⟩ := hCov () P
  exact ⟨D, hD, he⟩

end RealAnalyticGeometry
