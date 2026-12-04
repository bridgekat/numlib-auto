/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.ComplexRootRealParts
import Numlib.Analysis.Analytic.ComplexRootSigns
import Numlib.Analysis.Analytic.PolynomialBarrierCells
import Numlib.Analysis.Analytic.PolynomialSignStrata
import Numlib.Topology.Order.FiberClosure

/-!
# Closures of bounded prepared analytic sign sets
-/

open Polynomial Set SignType
open scoped BigOperators Polynomial

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If semianalytic sets on the base have semianalytic closures, the closure
of a bounded prepared sign set over a compact base is semianalytic.
The real parts of all complex roots provide continuous barriers even
where the number of real roots changes. -/
theorem isSemianalytic_closure_of_bounded_prepared_signs {T : Set E} {ι : Type*} [Finite ι]
    (hT : IsCompact T) (hTs : IsSemianalytic T) (l u : ℝ)
    (d : ι → ℕ) (a : ι → ℕ → analyticOnNhdSubring T) (P : (ι → SignType) → Prop)
    (hbase : ∀ {B : Set E}, B ⊆ T → IsSemianalytic B → IsSemianalytic (closure B)) :
    IsSemianalytic (closure {z : E × ℝ | z.1 ∈ T ∧ z.2 ∈ Ioo l u ∧
      P (fun i => sign ((monicWithLowerCoefficients (d i)
        (fun j => (a i j).val z.1)).eval z.2))}) := by
  classical
  let _ := Fintype.ofFinite ι
  let δ (s : Bool) : ℝ := if s then u else l
  let e : ι ⊕ Bool → ℕ := Sum.elim d (fun _ => 1)
  let c : ι ⊕ Bool → ℕ → analyticOnNhdSubring T :=
    Sum.elim a (fun s _ => ⟨fun _ => -δ s, analyticOnNhd_const⟩)
  let D := ∑ i, e i
  obtain ⟨b, hb⟩ := exists_monic_analytic_polynomial_product e c
  let p (i : ι ⊕ Bool) (x : E) := monicWithLowerCoefficients (e i) (fun j => (c i j).val x)
  let q (x : E) := monicWithLowerCoefficients D (fun j => (b j).val x)
  obtain ⟨r, hc, hr⟩ := exists_continuousOn_ordered_real_parts_complex_roots D
    (fun j _ => (b j).property.continuousOn)
  have hroot (i : ι ⊕ Bool) (x : E) (hx : x ∈ T) (y : ℝ) (hy : (p i x).eval y = 0) :
      y ∈ range (r x) := by
    have hyq : (q x).IsRoot y := by
      change (q x).eval y = 0
      rw [show q x = ∏ j, p j x from hb x, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hy
    have hcomplex : (q x |>.map Complex.ofRealHom).IsRoot (y : ℂ) :=
      (isRoot_map_iff Complex.ofReal_injective).mpr hyq
    have hmonic := (monic_monicWithLowerCoefficients D (fun j => (b j).val x)).map Complex.ofRealHom
    have hm : (y : ℂ) ∈ (q x |>.map Complex.ofRealHom).roots :=
      (mem_roots hmonic.ne_zero).mpr hcomplex
    have hmem : y ∈ (List.ofFn (r x) : Multiset ℝ) := by
      rw [(hr x hx).2]
      exact Multiset.mem_map.mpr ⟨(y : ℂ), hm, Complex.ofReal_re y⟩
    simpa only [Multiset.mem_coe, List.mem_ofFn, mem_range] using hmem
  have hlinear (s : Bool) (x : E) : p (Sum.inr s) x = X - C (δ s) := by
    simp [p, e, c, monicWithLowerCoefficients, sub_eq_add_neg]
  have hend (x : E) (hx : x ∈ T) : l ∈ range (r x) ∧ u ∈ range (r x) :=
    ⟨hroot (.inr false) x hx l (by simp [hlinear, δ]),
      hroot (.inr true) x hx u (by simp [hlinear, δ])⟩
  let P' (s : ι ⊕ Bool → SignType) : Prop :=
    s (.inr false) = 1 ∧ s (.inr true) = -1 ∧ P (fun i => s (.inl i))
  let accept (x : E) (y : ℝ) := P' (fun i => sign ((p i x).eval y))
  have haccept (x : E) (y : ℝ) :
      accept x y ↔ y ∈ Ioo l u ∧
        P (fun i => sign ((monicWithLowerCoefficients (d i) (fun j => (a i j).val x)).eval y)) := by
    simp only [accept, P', hlinear, eval_sub, eval_X, eval_C, δ, Bool.false_eq_true, ite_false,
      ite_true, p, e, c, Sum.elim_inl, sign_eq_one_iff, sign_eq_neg_one_iff, sub_pos, sub_neg,
      mem_Ioo, and_assoc]
  let G (i : Fin D) := {x ∈ T | accept x (r x i)}
  let B (i j : Fin D) := {x ∈ T | r x i < r x j ∧
    (∀ k : Fin D, r x k ≤ r x i ∨ r x j ≤ r x k) ∧ accept x ((r x i + r x j) / 2)}
  have he : {z : E × ℝ | z.1 ∈ T ∧ z.2 ∈ Ioo l u ∧
      P (fun i => sign ((monicWithLowerCoefficients (d i) (fun j => (a i j).val z.1)).eval z.2))} =
      (⋃ i, (G i).graphOn (r · i)) ∪
        ⋃ ij : Fin D × Fin D, {z : E × ℝ | z.1 ∈ B ij.1 ij.2 ∧
          z.2 ∈ Ioo (r z.1 ij.1) (r z.1 ij.2)} := by
    simp_rw [← haccept]
    exact eq_sections_union_sectors_of_bounded_polynomial_signs p r l u P' hroot hend
      (fun x _ y hp => ((haccept x y).mp hp).1)
  let R := analyticOnNhdSubring T
  let evalAt (x : E) (s : MvPolynomial (Fin D) R) :=
    s.eval₂ (evalAnalyticOnNhdSubring T x) (r x)
  let polyAt (i : ι ⊕ Bool) (s : MvPolynomial (Fin D) R) :=
    s ^ e i + ∑ j ∈ Finset.range (e i), MvPolynomial.C (c i j) * s ^ j
  have heval (x : E) (i : ι ⊕ Bool) (s : MvPolynomial (Fin D) R) :
      evalAt x (polyAt i s) = (p i x).eval (evalAt x s) := by
    simp only [evalAt, polyAt, MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow,
      MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, p,
      eval_monicWithLowerCoefficients]
    rfl
  have hG (i : Fin D) : IsSemianalytic (G i) := by
    have ht := isSemianalytic_sign_tests_ordered_real_parts hT.isClosed hTs D b hr
      (fun j => polyAt j (MvPolynomial.X i)) P'
    convert ht using 1
    ext x
    simp only [G, accept, mem_inter_iff, mem_ofPred_eq]
    change (_ ∧ _) ↔ x ∈ T ∧ P' (fun j => sign (evalAt x (polyAt j (MvPolynomial.X i))))
    simp only [heval, evalAt, MvPolynomial.eval₂_X]
  have hB (i j : Fin D) : IsSemianalytic (B i j) := by
    let half : R := ⟨fun _ => 1 / 2, analyticOnNhd_const⟩
    let s (k l : Fin D) : MvPolynomial (Fin D) R := MvPolynomial.X k - MvPolynomial.X l
    let mid := (MvPolynomial.X i + MvPolynomial.X j) * MvPolynomial.C half
    let Q : (Fin D × Fin D) ⊕ (ι ⊕ Bool) → MvPolynomial (Fin D) R :=
      Sum.elim (fun kl => s kl.1 kl.2) (fun k => polyAt k mid)
    let U (v : (Fin D × Fin D) ⊕ (ι ⊕ Bool) → SignType) : Prop :=
      v (.inl (j, i)) = 1 ∧
        (∀ k, v (.inl (k, i)) ≠ 1 ∨ v (.inl (j, k)) ≠ 1) ∧ P' (v ∘ Sum.inr)
    have hs (x : E) (k l : Fin D) : evalAt x (s k l) = r x k - r x l := by
      simp only [evalAt, s, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X]
    have hm (x : E) : evalAt x mid = (r x i + r x j) / 2 := by
      simp only [evalAt, mid, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_X,
        MvPolynomial.eval₂_C, div_eq_mul_inv]
      change (r x i + r x j) * ((1 : ℝ) / 2) = _
      rw [one_div]
    have ht := isSemianalytic_sign_tests_ordered_real_parts hT.isClosed hTs D b hr Q U
    convert ht using 1
    ext x
    change (_ ∧ _) ↔ x ∈ T ∧ U (fun k => sign (evalAt x (Q k)))
    simp only [accept, U, Q, Function.comp_def, Sum.elim_inl, Sum.elim_inr, hs, heval, hm,
      ne_eq, sign_eq_one_iff, sub_pos, not_lt]
  have hcomp {A : Set E} (hA : IsSemianalytic A) (hAT : A ⊆ T) (Q : (Fin D → SignType) → Prop) :
      IsSemianalytic {z : E × ℝ | z.1 ∈ A ∧ Q (fun i => sign (z.2 - r z.1 i))} := by
    have h := isSemianalytic_ordered_real_part_comparisons hT.isClosed hTs D b hr Q
    convert (hA.preimage analyticOnNhd_fst).inter h using 1
    ext z
    exact ⟨fun hz => ⟨hz.1, hAT hz.1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩
  have hsec (i : Fin D) : IsSemianalytic (closure ((G i).graphOn (r · i))) := by
    have hsub : G i ⊆ T := fun _ h => h.1
    have hcT := closure_minimal hsub hT.isClosed
    have hcont : ContinuousOn (r · i) (closure (G i)) :=
      (continuous_apply i).comp_continuousOn (hc.mono hcT)
    rw [closure_graphOn_of_isCompact_closure (hT.of_isClosed_subset isClosed_closure hcT) hcont]
    have h := hcomp (hbase hsub (hG i)) hcT (fun s => s i = 0)
    convert h using 1
    ext z
    simp only [mem_graphOn, mem_ofPred_eq, sign_eq_zero_iff, sub_eq_zero]
    exact and_congr_right fun _ => eq_comm
  have hband (i j : Fin D) : IsSemianalytic
      (closure {z : E × ℝ | z.1 ∈ B i j ∧ z.2 ∈ Ioo (r z.1 i) (r z.1 j)}) := by
    have hsub : B i j ⊆ T := fun _ h => h.1
    have hcT := closure_minimal hsub hT.isClosed
    have hcont (k : Fin D) : ContinuousOn (r · k) (closure (B i j)) :=
      (continuous_apply k).comp_continuousOn (hc.mono hcT)
    rw [closure_open_interval_fibers_of_isCompact_closure
      (hT.of_isClosed_subset isClosed_closure hcT) (hcont i) (hcont j) (fun _ h => h.2.1)]
    have h := hcomp (hbase hsub (hB i j)) hcT (fun s => s i ≠ -1 ∧ s j ≠ 1)
    convert h using 1
    ext z
    simp only [mem_ofPred_eq, mem_Icc, ne_eq, sign_eq_neg_one_iff, sign_eq_one_iff,
      sub_neg, sub_pos, not_lt]
  rw [he, closure_union, closure_iUnion_of_finite, closure_iUnion_of_finite]
  exact (IsSemianalytic.iUnion_finite hsec).union
    (IsSemianalytic.iUnion_finite fun ij => hband ij.1 ij.2)

end RealAnalyticGeometry
