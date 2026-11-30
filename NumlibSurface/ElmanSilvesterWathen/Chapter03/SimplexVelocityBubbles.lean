/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Numlib.NumericalAnalysis.FiniteElement.Lagrange.SimplexLagrange

/-!
# Elman, Silvester and Wathen, Chapter 3: Polynomial face and interior bubbles for simplicial Stokes velocity spaces

This module accompanies Chapter 3 of [elman2014finite]. The centroid of a reference face, with equal
barycentric weights on its vertices and zero weights on the other vertices.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange MvPolynomial Set

noncomputable section

variable {d : ℕ}

/-- The centroid of a reference face, with equal barycentric weights on its
vertices and zero weights on the other vertices. -/
def stokesReferenceFaceCentroid (s : Finset (Fin (d + 1))) : Fin d → ℝ :=
  point fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0

/-- The product of the barycentric coordinates of a face, normalized to one at
its centroid. For the full simplex this is the interior bubble. -/
def stokesSimplexFaceBubble (s : Finset (Fin (d + 1))) : MvPolynomial (Fin d) ℝ :=
  C ((s.card : ℝ) ^ s.card) * ∏ i ∈ s, bary i

private theorem eval_bary_stokesReferenceFaceCentroid (s : Finset (Fin (d + 1))) (hs : s.Nonempty)
    (i : Fin (d + 1)) :
    eval (stokesReferenceFaceCentroid s) (bary i) =
      if i ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  apply eval_bary_point
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have hsum : (∑ i : Fin (d + 1), if i ∈ s then (s.card : ℝ)⁻¹ else 0) =
      ∑ _i ∈ s, (s.card : ℝ)⁻¹ := by
    rw [← Finset.sum_filter]
    simp
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]

/-- The normalized bubble has value one at its own nonempty face centroid. -/
theorem stokesSimplexFaceBubble_centroid (s : Finset (Fin (d + 1))) (hs : s.Nonempty) :
    eval (stokesReferenceFaceCentroid s) (stokesSimplexFaceBubble s) = 1 := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  rw [stokesSimplexFaceBubble, map_mul, eval_C, map_prod]
  have hprod :
      (∏ i ∈ s, eval (stokesReferenceFaceCentroid s) (bary i)) =
        ∏ _i ∈ s, (s.card : ℝ)⁻¹ := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [eval_bary_stokesReferenceFaceCentroid s hs, ite_eq_left hi]
  rw [hprod, Finset.prod_const, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hc)]

/-- A face bubble vanishes on any reference face missing one of its vertices. -/
theorem stokesSimplexFaceBubble_zero_on_face {s t : Finset (Fin (d + 1))}
    (h : ¬ s ⊆ t) {x : Fin d → ℝ} (hx : x ∈ referenceFace t) :
    eval x (stokesSimplexFaceBubble s) = 0 := by
  obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp h
  rw [stokesSimplexFaceBubble, map_mul, map_prod,
    Finset.prod_eq_zero hi (hx.2 i hit), mul_zero]

/-- The polynomial degree of a face bubble is at most the number of the face's vertices. -/
theorem stokesSimplexFaceBubble_degree (s : Finset (Fin (d + 1))) :
    (stokesSimplexFaceBubble s).totalDegree ≤ s.card := by
  unfold stokesSimplexFaceBubble
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  exact (Finset.sum_le_sum fun i _ => totalDegree_bary i).trans_eq (by simp)

/-- The equal-weight centroid lies on the reference face. -/
theorem stokesReferenceFaceCentroid_mem (s : Finset (Fin (d + 1))) (hs : s.Nonempty) :
    stokesReferenceFaceCentroid s ∈ referenceFace s := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [eval_bary_stokesReferenceFaceCentroid s hs]
    split_ifs <;> positivity
  · rw [eval_bary_stokesReferenceFaceCentroid s hs, ite_eq_right hi]

private theorem bary_nonzero (i : Fin (d + 1)) : bary i ≠ 0 := by
  intro h
  have hb := eval_bary_p1Node i i
  rw [h, map_zero, ite_eq_left rfl] at hb
  exact zero_ne_one hb

private theorem bary_totalDegree_eq_one (hd : 0 < d) (i : Fin (d + 1)) :
    (bary i).totalDegree = 1 := by
  have hn : (bary i).totalDegree ≠ 0 := by
    intro h
    have hb := totalDegree_eq_zero_iff_eq_C.mp h
    have : Nontrivial (Fin (d + 1)) := Fintype.one_lt_card_iff_nontrivial.mp
      (by simp [Fintype.card_fin]; omega)
    obtain ⟨j, hj⟩ := exists_ne i
    have h₀ := eval_bary_p1Node i j
    have h₁ := eval_bary_p1Node i i
    rw [hb, eval_C, ite_eq_right hj.symm] at h₀
    rw [hb, eval_C, ite_eq_left rfl] at h₁
    exact zero_ne_one (h₀.symm.trans h₁)
  exact le_antisymm (totalDegree_bary i) (by omega)

/-- On a positive-dimensional simplex the normalized face bubble has the
exact degree given by the number of vertices in its nonempty support. -/
theorem stokesSimplexFaceBubble_degree_eq (hd : 0 < d)
    (s : Finset (Fin (d + 1))) (hs : s.Nonempty) :
    (stokesSimplexFaceBubble s).totalDegree = s.card := by
  have hprod (t : Finset (Fin (d + 1))) : (∏ i ∈ t, bary i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => bary_nonzero i)
  have hdeg (t : Finset (Fin (d + 1))) : (∏ i ∈ t, bary i).totalDegree = t.card := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
        rw [Finset.prod_insert hi, totalDegree_mul_of_isDomain (bary_nonzero i) (hprod t),
          bary_totalDegree_eq_one hd, ih, Finset.card_insert_of_notMem hi, Nat.add_comm]
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have hc' : (C ((s.card : ℝ) ^ s.card) : MvPolynomial (Fin d) ℝ) ≠ 0 :=
    fun hz => (pow_ne_zero _ hc) (C_eq_zero.mp hz)
  rw [stokesSimplexFaceBubble, totalDegree_mul_of_isDomain hc' (hprod s),
    totalDegree_C, zero_add, hdeg]

private theorem p2NodeSupport_card_le (a : P2Index d) : (nodeSupport a).card ≤ 2 := by
  rcases a with j | e
  · simp [nodeSupport]
  · exact e.card.le

/-- Face bubbles supported on three or more vertices vanish at all standard quadratic nodes. -/
theorem stokesSimplexFaceBubble_zero_at_p2Node (s : Finset (Fin (d + 1)))
    (hs : 2 < s.card) (a : P2Index d) :
    eval (p2Node a) (stokesSimplexFaceBubble s) = 0 := by
  apply stokesSimplexFaceBubble_zero_on_face (t := nodeSupport a)
  · exact fun h => (not_le_of_gt hs) ((Finset.card_le_card h).trans (p2NodeSupport_card_le a))
  · exact (p2Node_mem_face_iff (nodeSupport a) a).2 (fun _ h => h)

/-- Bubbles supported on three or more vertices add a genuine new polynomial direction
to the quadratic velocity space. -/
theorem stokesSimplexFaceBubble_not_mem_p2 (s : Finset (Fin (d + 1))) (hs : 2 < s.card) :
    stokesSimplexFaceBubble s ∉ space d 2 := by
  intro h
  let q : space d 2 := ⟨stokesSimplexFaceBubble s, h⟩
  have hq : p2Evaluation d q = 0 := by
    funext i
    exact stokesSimplexFaceBubble_zero_at_p2Node s hs i
  have hzero : q = 0 := (p2Evaluation d).injective (hq.trans (map_zero _).symm)
  have hb : stokesSimplexFaceBubble s = 0 := congrArg Subtype.val hzero
  have hval := stokesSimplexFaceBubble_centroid s (Finset.card_pos.mp (by omega))
  rw [hb, map_zero] at hval
  exact zero_ne_one hval

/-- The quadratic triangle velocity polynomials enriched by the cubic interior bubble. -/
def stokesTriangleP2Star : Submodule ℝ (MvPolynomial (Fin 2) ℝ) :=
  space 2 2 ⊔ ℝ ∙ stokesSimplexFaceBubble (Finset.univ : Finset (Fin 3))

/-- The four cubic tetrahedron face bubbles and the quartic interior bubble. -/
def stokesTetrahedronP2StarBubble : Option (Fin 4) → MvPolynomial (Fin 3) ℝ
  | none => stokesSimplexFaceBubble Finset.univ
  | some i => stokesSimplexFaceBubble (Finset.univ.erase i)

/-- The tetrahedral quadratic velocity polynomials enriched by the face and interior bubbles. -/
def stokesTetrahedronP2Star : Submodule ℝ (MvPolynomial (Fin 3) ℝ) :=
  space 3 2 ⊔ Submodule.span ℝ (range stokesTetrahedronP2StarBubble)

/-- A tetrahedral face bubble has value one at the centroid of its face.
All other bubbles in the enrichment vanish there. -/
theorem stokesTetrahedronP2StarBubble_at_faceCentroid (i : Option (Fin 4)) (j : Fin 4) :
    eval (stokesReferenceFaceCentroid ((Finset.univ : Finset (Fin 4)).erase j))
      (stokesTetrahedronP2StarBubble i) = if i = some j then 1 else 0 := by
  let t := (Finset.univ : Finset (Fin 4)).erase j
  have ht : t.Nonempty := Finset.card_pos.mp (by simp [t])
  have hc := stokesReferenceFaceCentroid_mem t ht
  cases i with
  | none =>
      simp only [stokesTetrahedronP2StarBubble, reduceCtorEq, ite_false]
      apply stokesSimplexFaceBubble_zero_on_face (t := t) _ hc
      exact fun h => Finset.notMem_erase j _ (h (Finset.mem_univ j))
  | some i =>
      by_cases h : i = j
      · subst i
        simpa [stokesTetrahedronP2StarBubble, t] using stokesSimplexFaceBubble_centroid t ht
      · simp only [stokesTetrahedronP2StarBubble, Option.some.injEq, ite_eq_right h]
        apply stokesSimplexFaceBubble_zero_on_face (t := t) _ hc
        intro hsub
        exact Finset.notMem_erase j _ (hsub (by simp [Ne.symm h]))

/-- Evaluating the enrichment at the four face centers and the cell center
proves that its five new polynomial directions are independent. -/
theorem stokesTetrahedronP2StarBubble_independent :
    LinearIndependent ℝ stokesTetrahedronP2StarBubble := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hs (j : Fin 4) : c (some j) = 0 := by
    let x := stokesReferenceFaceCentroid ((Finset.univ : Finset (Fin 4)).erase j)
    have h := congrArg (eval x) hc
    simp only [map_sum, smul_eq_C_mul, map_mul, eval_C, map_zero, x,
      stokesTetrahedronP2StarBubble_at_faceCentroid] at h
    simpa [mul_ite] using h
  cases i with
  | some j => exact hs j
  | none =>
      let t : Finset (Fin 4) := Finset.univ
      let x := stokesReferenceFaceCentroid t
      have ht : t.Nonempty := Finset.univ_nonempty
      have hn : eval x (stokesTetrahedronP2StarBubble none) = 1 :=
        stokesSimplexFaceBubble_centroid t ht
      have h := congrArg (eval x) hc
      simpa [smul_eq_C_mul, map_mul, eval_C, Fintype.sum_option, hs, hn] using h

/-- Neither the face bubbles nor the interior bubble change the standard
tetrahedral quadratic nodal values. -/
theorem stokesTetrahedronP2StarBubble_zero_at_p2Node (i : Option (Fin 4)) (a : P2Index 3) :
    eval (p2Node a) (stokesTetrahedronP2StarBubble i) = 0 := by
  cases i with
  | none => exact stokesSimplexFaceBubble_zero_at_p2Node _ (by decide) a
  | some j => exact stokesSimplexFaceBubble_zero_at_p2Node _ (by simp) a

private theorem p2_disjoint_span_of_nodalZero {s : Set (MvPolynomial (Fin d) ℝ)}
    (hs : ∀ p ∈ s, ∀ a : P2Index d, eval (p2Node a) p = 0) :
    Disjoint (space d 2) (Submodule.span ℝ s) := by
  rw [Submodule.disjoint_def]
  have hzero (p : MvPolynomial (Fin d) ℝ) (hp : p ∈ Submodule.span ℝ s)
      (a : P2Index d) : eval (p2Node a) p = 0 := by
    refine Submodule.span_induction (p := fun q _ => eval (p2Node a) q = 0)
      (fun q hq => hs q hq a) (map_zero _) ?_ ?_ hp
    · intro q r _ _ hq hr
      rw [map_add, hq, hr, add_zero]
    · intro c q _ hq
      rw [smul_eq_C_mul, map_mul, eval_C, hq, mul_zero]
  intro p hp hspan
  let q : space d 2 := ⟨p, hp⟩
  have hz : p2Evaluation d q = 0 := funext (hzero p hspan)
  exact congrArg Subtype.val ((p2Evaluation d).injective (hz.trans (map_zero _).symm))

/-- Each triangular velocity component has six quadratic nodal
coefficients and one independent interior bubble coefficient. -/
theorem finrank_stokesTriangleP2Star : Module.finrank ℝ stokesTriangleP2Star = 7 := by
  let t : Finset (Fin 3) := Finset.univ
  let b := stokesSimplexFaceBubble t
  have hdis : Disjoint (space 2 2) (ℝ ∙ b) := by
    apply p2_disjoint_span_of_nodalZero
    rintro p (rfl : p = b) a
    exact stokesSimplexFaceBubble_zero_at_p2Node t (by decide) a
  have hb : b ≠ 0 := by
    intro hz
    have hv := stokesSimplexFaceBubble_centroid t Finset.univ_nonempty
    change eval _ b = 1 at hv
    rw [hz, map_zero] at hv
    exact zero_ne_one hv
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (space 2 2) (ℝ ∙ b)
  rw [hdis.eq_bot, finrank_bot, add_zero, finrank_space_two, finrank_span_singleton hb] at hr
  norm_num at hr
  exact hr

/-- Each enriched tetrahedral velocity component has ten quadratic nodal
coefficients, four independent face bubbles, and one interior bubble. -/
theorem finrank_stokesTetrahedronP2Star : Module.finrank ℝ stokesTetrahedronP2Star = 15 := by
  let S := Submodule.span ℝ (range stokesTetrahedronP2StarBubble)
  have hdis : Disjoint (space 3 2) S := by
    apply p2_disjoint_span_of_nodalZero
    rintro _ ⟨i, rfl⟩ a
    exact stokesTetrahedronP2StarBubble_zero_at_p2Node i a
  let : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range _)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (space 3 2) S
  rw [hdis.eq_bot, finrank_bot, add_zero, finrank_space_two] at hr
  rw [show Module.finrank ℝ S = Fintype.card (Option (Fin 4)) from
    finrank_span_eq_card stokesTetrahedronP2StarBubble_independent] at hr
  norm_num at hr
  exact hr

end
end ElmanSilvesterWathen.Chapter03
