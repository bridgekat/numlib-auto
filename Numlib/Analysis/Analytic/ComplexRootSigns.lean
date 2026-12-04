/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Numlib.Analysis.Analytic.PolynomialSignStrata

/-!
# Semianalytic sign tests on ordered complex roots
-/

open Polynomial Set SignType
open scoped BigOperators Polynomial

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def evalQuadraticComplex {R : Type*} [CommRing R] (f : R →+* ℝ) :
    QuadraticAlgebra R (-1) 0 →+* ℂ where
  toFun z := ⟨f z.re, f z.im⟩
  map_zero' := by apply Complex.ext <;> simp
  map_one' := by apply Complex.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' p q := by apply Complex.ext <;> simp
  map_mul' p q := by apply Complex.ext <;> simp [sub_eq_add_neg]

private theorem product_factors_iff_roots {p : ℂ[X]} (hp : p.Monic) {d : ℕ}
    (c : Fin d → ℂ) :
    (∏ i, (X - C (c i))) = p ↔ (List.ofFn c : Multiset ℂ) = p.roots := by
  have hprod : (∏ i, (X - C (c i))) =
      ((List.ofFn c : Multiset ℂ).map fun z => X - C z).prod := by
    rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [hprod]
  constructor
  · intro he
    rw [← he, roots_multiset_prod_X_sub_C]
  · intro he
    rw [he]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp IsAlgClosed.card_roots_eq_natDegree

/-- Finite polynomial sign conditions in the real and imaginary coordinates
of all the complex roots of a monic analytic-coefficient family project to a
semianalytic locus. The roots are counted with multiplicity and ordered by
their real parts. -/
theorem isSemianalytic_signed_ordered_complex_root_projection
    {T : Set E} {ι : Type*} [Finite ι] (hT : IsClosed T) (hTs : IsSemianalytic T)
    (d : ℕ) (a : ℕ → analyticOnNhdSubring T)
    (q : ι → MvPolynomial (Fin d ⊕ Fin d) (analyticOnNhdSubring T))
    (P : (ι → SignType) → Prop) :
    IsSemianalytic (T ∩ {x | ∃ u : Fin d ⊕ Fin d → ℝ,
      Monotone (u ∘ Sum.inl) ∧
      (List.ofFn (fun i => Complex.mk (u (.inl i)) (u (.inr i))) : Multiset ℂ) =
        ((monicWithLowerCoefficients d (fun j => (a j).val x)).map Complex.ofRealHom).roots ∧
      P (fun i => sign ((q i).eval₂ (evalAnalyticOnNhdSubring T x) u))}) := by
  classical
  let R := MvPolynomial (Fin d ⊕ Fin d) (analyticOnNhdSubring T)
  let Q := QuadraticAlgebra R (-1) 0
  let M : Q[X] := monicWithLowerCoefficients d (fun j => algebraMap R Q (MvPolynomial.C (a j)))
  let L : Q[X] := ∏ i : Fin d,
    (X - C (QuadraticAlgebra.mk (MvPolynomial.X (.inl i)) (MvPolynomial.X (.inr i))))
  let p (x : E) := (monicWithLowerCoefficients d (fun j => (a j).val x)).map Complex.ofRealHom
  let φ (x : E) (u : Fin d ⊕ Fin d → ℝ) : R →+* ℝ :=
    MvPolynomial.eval₂Hom (evalAnalyticOnNhdSubring T x) u
  let ψ (x : E) (u : Fin d ⊕ Fin d → ℝ) : Q →+* ℂ := evalQuadraticComplex (φ x u)
  let c (u : Fin d ⊕ Fin d → ℝ) (i : Fin d) := Complex.mk (u (.inl i)) (u (.inr i))
  have hM (x : E) (u : Fin d ⊕ Fin d → ℝ) : M.map (ψ x u) = p x := by
    change (monicWithLowerCoefficients d (fun j => algebraMap R Q (MvPolynomial.C (a j)))).map
      (ψ x u) = (monicWithLowerCoefficients d (fun j => (a j).val x)).map Complex.ofRealHom
    rw [Polynomial.map_monicWithLowerCoefficients, Polynomial.map_monicWithLowerCoefficients]
    congr 1
    funext j
    change Complex.mk (φ x u (MvPolynomial.C (a j))) (φ x u 0) = _
    rw [map_zero]
    change Complex.mk ((MvPolynomial.C (a j)).eval₂ (evalAnalyticOnNhdSubring T x) u) 0 = _
    rw [MvPolynomial.eval₂_C]
    rfl
  have hL (x : E) (u : Fin d ⊕ Fin d → ℝ) :
      L.map (ψ x u) = ∏ i, (X - C (c u i)) := by
    simp only [L, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_congr rfl fun i _ => ?_
    change X - C (Complex.mk
      ((MvPolynomial.X (.inl i)).eval₂ (evalAnalyticOnNhdSubring T x) u)
      ((MvPolynomial.X (.inr i)).eval₂ (evalAnalyticOnNhdSubring T x) u)) = _
    rw [MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
  let r : (Fin (d + 1) × Bool) ⊕ ((Fin d × Fin d) ⊕ ι) → R :=
    Sum.elim (fun j => if j.2 then ((M - L).coeff j.1).im else ((M - L).coeff j.1).re)
      (Sum.elim (fun ij => MvPolynomial.X (.inl ij.2) - MvPolynomial.X (.inl ij.1)) q)
  let F (s : (Fin (d + 1) × Bool) ⊕ ((Fin d × Fin d) ⊕ ι) → SignType) :=
    (∀ j b, s (.inl (j, b)) = 0) ∧
      (∀ i j, i ≤ j → s (.inr (.inl (i, j))) ≠ -1) ∧
      P (fun i => s (.inr (.inr i)))
  have hcoeff (x : E) (u : Fin d ⊕ Fin d → ℝ) :
      (∀ (j : Fin (d + 1)) b, φ x u (r (.inl (j, b))) = 0) ↔ M.map (ψ x u) = L.map (ψ x u) := by
    have hdegM : (M.map (ψ x u)).natDegree ≤ d := by
      rw [hM]
      exact natDegree_map_le.trans (natDegree_monicWithLowerCoefficients _ _).le
    have hdegL : (L.map (ψ x u)).natDegree ≤ d := by
      rw [hL, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (c u i))]
      simp
    have h (j : Fin (d + 1)) :
        (∀ b, φ x u (r (.inl (j, b))) = 0) ↔
          (M.map (ψ x u)).coeff j = (L.map (ψ x u)).coeff j := by
      rw [← sub_eq_zero, ← coeff_sub, ← Polynomial.map_sub, coeff_map, Complex.ext_iff]
      change (∀ b : Bool, φ x u (if b then ((M - L).coeff j).im else ((M - L).coeff j).re)
          = 0) ↔ φ x u ((M - L).coeff j).re = 0 ∧ φ x u ((M - L).coeff j).im = 0
      exact ⟨fun h' => ⟨h' false, h' true⟩, fun h' b => by
        cases b
        · exact h'.1
        · exact h'.2⟩
    simp only [h]
    rw [ext_iff_natDegree_le hdegM hdegL]
    exact ⟨fun h' j hj => h' ⟨j, Nat.lt_succ_of_le hj⟩,
      fun h' j => h' j (Nat.le_of_lt_succ j.isLt)⟩
  have hord (x : E) (u : Fin d ⊕ Fin d → ℝ) (i j : Fin d) :
      φ x u (r (.inr (.inl (i, j)))) = u (.inl j) - u (.inl i) := by
    change MvPolynomial.eval₂ (evalAnalyticOnNhdSubring T x) u
      (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inl i)) = _
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X]
  have hf (x : E) (u : Fin d ⊕ Fin d → ℝ) :
      M.map (ψ x u) = L.map (ψ x u) ↔ (List.ofFn (c u) : Multiset ℂ) = (p x).roots := by
    rw [hM, hL, eq_comm]
    exact product_factors_iff_roots ((monic_monicWithLowerCoefficients _ _).map _) _
  convert isSemianalytic_multivariate_polynomial_projection hT hTs r F using 1
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq]
  refine and_congr_right fun _ => exists_congr fun u => ?_
  change (Monotone (u ∘ Sum.inl) ∧ (List.ofFn (c u) : Multiset ℂ) = (p x).roots ∧
     P (fun i => sign (φ x u (q i)))) ↔ F (fun j => sign (φ x u (r j)))
  have hmono : (∀ i j : Fin d, i ≤ j →
      sign (φ x u (r (.inr (.inl (i, j))))) ≠ -1) ↔ Monotone (u ∘ Sum.inl) := by
    simp only [hord, ne_eq, sign_eq_neg_one_iff, sub_neg, not_lt]
    rfl
  simp only [F, sign_eq_zero_iff, hcoeff, hf, hmono]
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ P (fun i => sign (φ x u (q i))))
  tauto

private theorem exists_tuple_with_chosen_real_parts {d : ℕ} {s : Multiset ℂ} {r : Fin d → ℝ}
    (hr : (List.ofFn r : Multiset ℝ) = s.map Complex.re) :
    ∃ c : Fin d → ℂ, (List.ofFn c : Multiset ℂ) = s ∧ (fun i => (c i).re) = r := by
  have hperm : (List.ofFn r).Perm (s.toList.map Complex.re) := by
    apply Multiset.coe_eq_coe.mp
    rw [hr, ← Multiset.map_coe, Multiset.coe_toList]
  have hc : Relation.Comp (fun L L' => L = L'.map Complex.re) List.Perm
      (List.ofFn r) s.toList := by
    rw [List.eq_map_comp_perm]
    exact hperm
  obtain ⟨L, hmap, hL⟩ := hc
  have hlen : L.length = d := by simpa using (congrArg List.length hmap).symm
  let c (i : Fin d) := L.get (Fin.cast hlen.symm i)
  have hcL : List.ofFn c = L := by
    generalize_proofs h
    cases hlen
    exact List.ofFn_get _
  refine ⟨c, ?_, ?_⟩
  · rw [hcL, ← s.coe_toList]
    exact Multiset.coe_eq_coe.mpr hL
  · apply List.ofFn_injective
    rw [hmap, ← hcL, List.map_ofFn]
    rfl

/-- Finite polynomial signs in the ordered real parts of all complex roots
of a monic analytic-coefficient family define a semianalytic locus.
The real-part tuple can be any monotone enumeration with multiplicity. -/
theorem isSemianalytic_sign_tests_ordered_real_parts
    {T : Set E} {ι : Type*} [Finite ι] (hT : IsClosed T) (hTs : IsSemianalytic T)
    (d : ℕ) (a : ℕ → analyticOnNhdSubring T) {r : E → Fin d → ℝ}
    (hr : ∀ x ∈ T, Monotone (r x) ∧ (List.ofFn (r x) : Multiset ℝ) =
      ((monicWithLowerCoefficients d (fun j => (a j).val x)).map Complex.ofRealHom).roots.map
        Complex.re)
    (q : ι → MvPolynomial (Fin d) (analyticOnNhdSubring T)) (P : (ι → SignType) → Prop) :
    IsSemianalytic (T ∩ {x |
      P (fun i => sign ((q i).eval₂ (evalAnalyticOnNhdSubring T x) (r x)))}) := by
  let q' (i : ι) := MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Fin d) (q i)
  convert isSemianalytic_signed_ordered_complex_root_projection hT hTs d a q' P using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, q', MvPolynomial.eval₂_rename]
  refine and_congr_right fun hx => ?_
  constructor
  · intro hP
    obtain ⟨c, hc, he⟩ := exists_tuple_with_chosen_real_parts (hr x hx).2
    let u : Fin d ⊕ Fin d → ℝ := Sum.elim (r x) (fun i => (c i).im)
    refine ⟨u, (hr x hx).1, ?_, hP⟩
    have hcu (i : Fin d) : Complex.mk (u (.inl i)) (u (.inr i)) = c i :=
      Complex.ext (congrFun he i).symm rfl
    simpa only [hcu] using hc
  · rintro ⟨u, hu, hroots, hP⟩
    have he : (List.ofFn (u ∘ Sum.inl) : Multiset ℝ) = List.ofFn (r x) := by
      rw [(hr x hx).2, ← hroots, Multiset.map_coe, List.map_ofFn]
      rfl
    have hsame : u ∘ Sum.inl = r x := List.ofFn_injective
      ((Multiset.coe_eq_coe.mp he).eq_of_sortedLE hu.sortedLE_ofFn (hr x hx).1.sortedLE_ofFn)
    rwa [hsame] at hP


/-- Vertical sign comparisons against the ordered real parts of all complex
roots define a semianalytic set on the base times the real line. -/
theorem isSemianalytic_ordered_real_part_comparisons
    {T : Set E} (hT : IsClosed T) (hTs : IsSemianalytic T)
    (d : ℕ) (a : ℕ → analyticOnNhdSubring T) {r : E → Fin d → ℝ}
    (hr : ∀ x ∈ T, Monotone (r x) ∧ (List.ofFn (r x) : Multiset ℝ) =
      ((monicWithLowerCoefficients d (fun j => (a j).val x)).map Complex.ofRealHom).roots.map
        Complex.re)
    (P : (Fin d → SignType) → Prop) :
    IsSemianalytic {z : E × ℝ | z.1 ∈ T ∧ P (fun i => sign (z.2 - r z.1 i))} := by
  let B := T ×ˢ (univ : Set ℝ)
  have hBs : IsSemianalytic B := hTs.prod (by
    simpa using isSemianalytic_setOf_eq (analyticOnNhd_const (v := (0 : ℝ)) (s := univ))
      (analyticOnNhd_const (v := (0 : ℝ))))
  let a' (j : ℕ) : analyticOnNhdSubring B :=
    ⟨fun z => (a j).val z.1, (a j).property.comp analyticOnNhd_fst (fun _ hz => hz.1)⟩
  let y : analyticOnNhdSubring B := ⟨Prod.snd, analyticOnNhd_snd⟩
  let q (i : Fin d) : MvPolynomial (Fin d) (analyticOnNhdSubring B) :=
    MvPolynomial.C y - MvPolynomial.X i
  have hr' (z : E × ℝ) (hz : z ∈ B) := hr z.1 hz.1
  convert isSemianalytic_sign_tests_ordered_real_parts (hT.prod isClosed_univ) hBs d a'
    (r := fun z => r z.1) hr' q P using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, B, mem_prod, mem_univ, and_true, q,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rfl

end RealAnalyticGeometry
