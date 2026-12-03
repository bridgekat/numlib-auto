/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Group.Matrix
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Topology.Degree.Index
import Numlib.Topology.Degree.Translation

/-!
# Brouwer degree of real invertible matrices

A nonsingular deformation preserves the degree at zero. Transvections
reduce the calculation to diagonal sign matrices. A quadratic fold
establishes the sign change for a single diagonal reflection.
-/

open Bornology Matrix Metric Set
open scoped BigOperators

namespace BrouwerDegree

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "V" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix ι ι ℝ

private theorem eq_zero_of_matrix_apply_eq_zero {A : Mat} (hA : A.det ≠ 0) {x : V}
    (hx : A.toEuclideanLin x = 0) : x = 0 :=
  WithLp.ofLp_injective 2 (eq_zero_of_mulVec_eq_zero hA (congrArg WithLp.ofLp hx))

private theorem continuous_matrix_eval {γ : ℝ → Mat} (hγ : Continuous γ) :
    Continuous (fun p : ℝ × V => (γ p.1).toEuclideanLin p.2) := by
  apply PiLp.continuous_toLp 2 _ |>.comp
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun j _ =>
    (((continuous_apply j).comp (continuous_apply i)).comp (hγ.comp continuous_fst)).mul
      ((PiLp.continuous_apply 2 _ j).comp continuous_snd)

/-- A continuous homotopy through nonsingular matrices preserves their degree at zero. -/
theorem value_matrix_eq_of_invertible_homotopy (d : BrouwerDegree V)
    {γ : ℝ → Mat} (hγ : Continuous γ) (hγs : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0)
    {U : Set V} (ho : IsOpen U) (hb : IsBounded U) (h0 : (0 : V) ∈ U) :
    d.value (γ 0).toEuclideanLin U 0 = d.value (γ 1).toEuclideanLin U 0 := by
  apply d.homotopy_invariance (H := fun p : ℝ × V => (γ p.1).toEuclideanLin p.2)
    ho hb (continuous_matrix_eval hγ).continuousOn continuousOn_const ?_ 0 (by simp) 1 (by simp)
  intro t ht x hx he
  have hx0 : x = 0 := eq_zero_of_matrix_apply_eq_zero (hγs t ht) he
  exact hx.2 (ho.interior_eq.symm ▸ hx0.symm ▸ h0)

private theorem isIsolatingNeighborhood_matrix {A : Mat} (hA : A.det ≠ 0)
    {U : Set V} (ho : IsOpen U) (hb : IsBounded U) (h0 : (0 : V) ∈ U) :
    IsIsolatingNeighborhood A.toEuclideanLin 0 U := by
  refine ⟨⟨ho, hb, A.toEuclideanLin.continuous_of_finiteDimensional.continuousOn, ?_⟩,
    h0, fun _ _ hy => eq_zero_of_matrix_apply_eq_zero hA (hy.trans (map_zero _))⟩
  rintro ⟨x, hx, he⟩
  have hx0 := eq_zero_of_matrix_apply_eq_zero hA (he.trans (map_zero _))
  exact hx.2 (ho.interior_eq.symm ▸ hx0.symm ▸ h0)

private theorem value_matrix_eq_ball (d : BrouwerDegree V) {A : Mat} (hA : A.det ≠ 0)
    {U : Set V} (ho : IsOpen U) (hb : IsBounded U) (h0 : (0 : V) ∈ U) :
    d.value A.toEuclideanLin U 0 = d.value A.toEuclideanLin (ball 0 1) 0 := by
  have hU := d.index_eq_value (isIsolatingNeighborhood_matrix hA ho hb h0)
  have hB := d.index_eq_value (isIsolatingNeighborhood_matrix hA isOpen_ball isBounded_ball
    (mem_ball_self one_pos))
  simpa only [map_zero] using hU.symm.trans hB

private theorem exists_invertible_homotopy_diagonal_sign (A : Mat) (hA : A.det ≠ 0) :
    ∃ (γ : ℝ → Mat) (s : ι → ℝ), Continuous γ ∧ γ 0 = A ∧ γ 1 = diagonal s ∧
      (∀ i, s i = 1 ∨ s i = -1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0 := by
  let P (M : Mat) := ∃ (γ : ℝ → Mat) (s : ι → ℝ),
    Continuous γ ∧ γ 0 = M ∧ γ 1 = diagonal s ∧
      (∀ i, s i = 1 ∨ s i = -1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0
  change P A
  refine diagonal_transvection_induction_of_det_ne_zero P A hA ?_ ?_ ?_
  · intro a ha
    let s (i : ι) : ℝ := if 0 < a i then 1 else -1
    let γ (t : ℝ) : Mat := diagonal fun i => (1 - t) * a i + t * s i
    have hgc : Continuous γ := by
      apply continuous_matrix
      intro i j
      simp only [γ]
      by_cases h : i = j
      · subst j
        simp only [diagonal_apply_eq]
        fun_prop
      · simp only [diagonal_apply_ne _ h]
        exact continuous_const
    refine ⟨γ, s, hgc, by simp [γ], by simp [γ], fun i => ?_, ?_⟩
    · unfold s
      split <;> simp
    · intro t ht
      change (diagonal (fun i => (1 - t) * a i + t * s i)).det ≠ 0
      rw [det_diagonal]
      rw [det_diagonal] at ha
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      have hai := Finset.prod_ne_zero_iff.mp ha i (Finset.mem_univ i)
      have h₀ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      by_cases hh : 0 < a i
      · have hpos : 0 < (1 - t) * a i + t * 1 := by
          by_cases h : t = 1
          · simp [h]
          · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 h)) hh)
              (mul_nonneg ht.1 zero_le_one)
        simpa only [s, ite_eq_left hh] using hpos.ne'
      · have hh' := lt_of_le_of_ne (le_of_not_gt hh) hai
        have hneg : (1 - t) * a i + t * (-1) < 0 := by
          by_cases h : t = 1
          · simp [h]
          · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg
              (sub_pos.mpr (lt_of_le_of_ne ht.2 h)) hh') (mul_nonpos_of_nonneg_of_nonpos ht.1
                (by norm_num))
        simpa only [s, ite_eq_right hh] using hneg.ne
  · intro e
    let γ (t : ℝ) : Mat := transvection e.i e.j ((1 - t) * e.c)
    have hγ : Continuous γ := by
      apply continuous_matrix
      intro i j
      change Continuous (fun t : ℝ => (1 : Mat) i j +
        if e.i = i ∧ e.j = j then (1 - t) * e.c else 0)
      by_cases h : e.i = i ∧ e.j = j
      · simp only [ite_eq_left h]
        fun_prop
      · simp only [ite_eq_right h]
        exact continuous_const
    refine ⟨γ, 1, hγ, by simp [γ, TransvectionStruct.toMatrix], by simp [γ],
      fun _ => Or.inl rfl, fun t _ => ?_⟩
    change (transvection e.i e.j ((1 - t) * e.c)).det ≠ 0
    rw [det_transvection_of_ne _ _ e.hij]
    exact one_ne_zero
  · intro B C _ _ hB hC
    obtain ⟨f, a, hf, hf0, hf1, ha, hfn⟩ := hB
    obtain ⟨g, b, hg, hg0, hg1, hb, hgn⟩ := hC
    refine ⟨fun t => f t * g t, fun i => a i * b i, hf.mul hg,
      congrArg₂ (· * ·) hf0 hg0, ?_, fun i => ?_, fun t ht => ?_⟩
    · simpa only [diagonal_mul_diagonal] using congrArg₂ (· * ·) hf1 hg1
    · rcases ha i with h | h <;> rcases hb i with k | k <;> simp [h, k]
    · exact det_mul (f t) (g t) ▸ mul_ne_zero (hfn t ht) (hgn t ht)

private theorem matrix_diag_apply (a : ι → ℝ) (x : V) (i : ι) :
    (diagonal a).toEuclideanLin x i = a i * x i := by
  change ((diagonal a) *ᵥ x.ofLp) i = _
  exact mulVec_diagonal a x.ofLp i

private theorem index_diag_sign_flip (d : BrouwerDegree V) (i : ι) (a : ι → ℝ)
    (ha : ∀ j, a j ≠ 0) :
    d.value (diagonal (Function.update a i (-1))).toEuclideanLin (ball 0 1) 0 =
      -d.value (diagonal (Function.update a i 1)).toEuclideanLin (ball 0 1) 0 := by
  classical
  let e (s : ℝ) : V := PiLp.single 2 i s
  have heNorm (s : ℝ) : ‖e s‖ = |s| := by
    change ‖(PiLp.single 2 i s : V)‖ = |s|
    rw [PiLp.norm_single, Real.norm_eq_abs]
  let F (x : V) : V := WithLp.toLp 2 (fun j => if j = i then (x i) ^ 2 / 2 else a j * x j)
  have hF : Continuous F := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    by_cases h : j = i
    · simp only [h, ite_true]
      fun_prop
    · simp only [ite_eq_right h]
      fun_prop
  let U : Set V := ball 0 2
  let P (t : ℝ) := e (t - 1 / 2)
  have hP : Continuous P := by
    change Continuous (fun t : ℝ => (PiLp.single 2 i (t - 1 / 2) : V))
    simp only [PiLp.single]
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j
      simp only [Pi.single_eq_same]
      fun_prop
    · simp only [Pi.single_eq_of_ne h]
      exact continuous_const
  have hFfiber (t : ℝ) (x : V) (hx : F x = P t) :
      x = e (x i) ∧ (x i) ^ 2 / 2 = t - 1 / 2 := by
    constructor
    · apply PiLp.ext
      intro j
      by_cases h : j = i
      · subst j
        simp [e]
      · have hj := congrArg (fun y : V => y j) hx
        simp only [F, P, h, ite_false, e, PiLp.single_eq_of_ne 2 h _] at hj
        rw [show x j = 0 from (mul_eq_zero.mp hj).resolve_left (ha j)]
        simp [e, h]
    · have hi := congrArg (fun y : V => y i) hx
      simpa [F, P, e] using hi
  have havoid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : V) (hx : x ∈ frontier U) :
      F x ≠ P t := by
    intro h
    have ⟨he, hs⟩ := hFfiber t x h
    have hxs : |x i| ≤ 1 := abs_le.mpr
      ⟨by nlinarith only [hs, ht.2, sq_nonneg (x i + 1)],
        by nlinarith only [hs, ht.2, sq_nonneg (x i - 1)]⟩
    apply hx.2
    rw [isOpen_ball.interior_eq, mem_ball_zero_iff, he, heNorm]
    exact hxs.trans_lt (by norm_num)
  have hAd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Admissible F U (P t) := by
    refine ⟨isOpen_ball, isBounded_ball, hF.continuousOn, ?_⟩
    rintro ⟨x, hx, he⟩
    exact havoid t ht x hx he
  have hzero : d.value F U (P 1) = 0 := by
    rw [← d.homotopy_invariance (H := fun (p : ℝ × V) => F p.2)
      isOpen_ball isBounded_ball (hF.comp continuous_snd).continuousOn hP.continuousOn
      havoid 0 (by simp) 1 (by simp)]
    by_contra hn
    obtain ⟨x, _, hx⟩ := d.exists_preimage_of_value_ne_zero (hAd 0 (by simp)) hn
    have hs := (hFfiber 0 x hx).2
    nlinarith only [hs, sq_nonneg (x i)]
  let Uplus : Set V := ball (e 1) (1 / 2)
  let Uminus : Set V := ball (e (-1)) (1 / 2)
  have hUsub (s : ℝ) (hs : |s| = 1) : ball (e s) (1 / 2) ⊆ U := by
    intro x hx
    have h := dist_triangle x (e s) 0
    rw [dist_zero_right, dist_zero_right, heNorm, hs] at h
    rw [mem_ball_zero_iff]
    have hx' := mem_ball.mp hx
    linarith only [h, hx']
  have hDisj : Disjoint Uplus Uminus := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have he : dist (e 1) (e (-1)) = 2 := by
      rw [dist_eq_norm, show e 1 - e (-1) = e 2 by
        ext j; by_cases hj : j = i <;> norm_num [e, hj], heNorm]
      norm_num
    have ht := dist_triangle (e 1) x (e (-1))
    rw [he, dist_comm (e 1) x] at ht
    linarith only [ht, mem_ball.mp hx, mem_ball.mp hy]
  have hroot (x : V) (hx : F x = P 1) : x = e 1 ∨ x = e (-1) := by
    obtain ⟨he, hs⟩ := hFfiber 1 x hx
    have hp : (x i - 1) * (x i + 1) = 0 := by nlinarith only [hs]
    rcases mul_eq_zero.mp hp with h | h
    · left
      rw [he, show x i = 1 by linarith]
    · right
      rw [he, show x i = -1 by linarith]
  have hsum := d.additivity (hAd 1 (by simp)) (hUsub 1 (by norm_num))
    (hUsub (-1) (by norm_num)) isOpen_ball isOpen_ball hDisj (fun x _ hx => by
      rcases hroot x hx with rfl | rfl
      · exact Or.inl (mem_ball_self (by norm_num))
      · exact Or.inr (mem_ball_self (by norm_num)))
  have hLocal (s : ℝ) (hs : s = 1 ∨ s = -1) :
      d.value F (ball (e s) (1 / 2)) (P 1) =
        d.value (diagonal (Function.update a i s)).toEuclideanLin (ball 0 1) 0 := by
    let L := diagonal (Function.update a i s)
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hL : L.det ≠ 0 := by
      change (diagonal (Function.update a i s)).det ≠ 0
      rw [det_diagonal]
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      by_cases hij : j = i
      · subst j; simpa using hs0
      · simpa [Function.update_of_ne hij] using ha j
    have hlocalAd : Admissible F (ball (e s) (1 / 2)) (P 1) := by
      refine ⟨isOpen_ball, isBounded_ball, hF.continuousOn, ?_⟩
      rintro ⟨x, hx, he⟩
      rcases hroot x he with h | h <;> subst x
      · rcases hs with rfl | rfl
        · exact hx.2 ((isOpen_ball : IsOpen (ball (e 1) (1 / 2))).interior_eq.symm ▸
            mem_ball_self (by norm_num))
        · exact disjoint_left.mp (hDisj.closure_right isOpen_ball)
            (mem_ball_self (by norm_num)) hx.1
      · rcases hs with rfl | rfl
        · exact disjoint_left.mp (hDisj.symm.closure_right isOpen_ball)
            (mem_ball_self (by norm_num)) hx.1
        · exact hx.2 ((isOpen_ball : IsOpen (ball (e (-1)) (1 / 2))).interior_eq.symm ▸
            mem_ball_self (by norm_num))
    have hdom : (fun x : V => x + e s) ⁻¹' ball (e s) (1 / 2) = ball 0 (1 / 2) := by
      ext x
      simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
    let H (p : ℝ × V) := L.toEuclideanLin p.2 + p.1 • e ((p.2 i)^2 / 2)
    have hH0 (x : V) : H (0, x) = L.toEuclideanLin x := by simp [H]
    have hH1 (x : V) : H (1, x) = F (x + e s) - P 1 := by
      ext j
      by_cases h : j = i
      · subst j
        simp only [H, PiLp.add_apply, one_smul, matrix_diag_apply, L, Function.update_self,
          e, PiLp.single_eq_same, F, ite_true, PiLp.sub_apply, P]
        nlinarith only [hs2]
      · simp [H, matrix_diag_apply, L, F, h, e, P]
    have hc : Continuous H := by
      apply (L.toEuclideanLin.continuous_of_finiteDimensional.comp continuous_snd).add
      apply continuous_fst.smul
      change Continuous (fun p : ℝ × V => (PiLp.single 2 i ((p.2 i)^2 / 2) : V))
      simp only [PiLp.single]
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro j
      by_cases h : j = i
      · subst j; simp only [Pi.single_eq_same]; fun_prop
      · simp only [Pi.single_eq_of_ne h]
        exact continuous_const
    have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : V)
        (hx : x ∈ frontier (ball (0 : V) (1 / 2))) : H (t, x) ≠ 0 := by
      intro h
      have hxle : |x i| ≤ 1 / 2 := by
        have hh : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
        rw [Real.norm_eq_abs] at hh
        exact hh.trans (mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hx.1))
      have hi := congrArg (fun y : V => y i) h
      simp only [H, PiLp.add_apply, PiLp.smul_apply, L, matrix_diag_apply, Function.update_self,
        e, PiLp.single_eq_same, PiLp.zero_apply, smul_eq_mul] at hi
      have hib : |t * (x i) / 2| ≤ 1 / 4 := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, abs_of_nonneg ht.1]
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
        nlinarith only [mul_le_of_le_one_left (abs_nonneg (x i)) ht.2, hxle]
      have hf : x i * (s + t * x i / 2) = 0 := by linear_combination hi
      have hxi : x i = 0 := by
        rcases mul_eq_zero.mp hf with hz | hn
        · exact hz
        · have hn' : t * x i / 2 = -s := by linarith only [hn]
          rw [hn', abs_neg, hsabs] at hib
          norm_num at hib
      have hzero : x = 0 := by
        apply PiLp.ext
        intro j
        by_cases hij : j = i
        · subst j; simpa using hxi
        · have hj := congrArg (fun y : V => y j) h
          simp only [H, PiLp.add_apply, PiLp.smul_apply, L, matrix_diag_apply,
            Function.update_of_ne hij, e, PiLp.single_eq_of_ne 2 hij _, smul_zero, add_zero,
            PiLp.zero_apply] at hj
          simpa using (mul_eq_zero.mp hj).resolve_left (ha j)
      exact hx.2 ((isOpen_ball : IsOpen (ball (0 : V) (1 / 2))).interior_eq.symm ▸
        hzero.symm ▸ mem_ball_self (by norm_num))
    have hdeg := d.homotopy_invariance (H := H) isOpen_ball isBounded_ball
      hc.continuousOn continuousOn_const hz 0 (by simp) 1 (by simp)
    have hmap0 : (fun x => H (0, x)) = L.toEuclideanLin := funext hH0
    have hmap1 : (fun x => H (1, x)) = fun x => F (x + e s) - P 1 := funext hH1
    rw [hmap0, hmap1] at hdeg
    have htrans := d.value_translate_domain hlocalAd (e s)
    have hsub := d.value_sub_target (hlocalAd.translate_domain (e s))
    rw [hdom] at htrans hsub
    exact htrans.symm.trans (hsub.trans (hdeg.symm.trans
      (d.value_matrix_eq_ball hL isOpen_ball isBounded_ball (mem_ball_self (by norm_num)))))
  rw [hLocal 1 (Or.inl rfl), hLocal (-1) (Or.inr rfl)] at hsum
  linarith only [hzero, hsum]

/-- The Brouwer degree at zero of a nonsingular real matrix equals the sign of its determinant
on any bounded open set containing zero. -/
theorem value_matrix_eq_det_sign (d : BrouwerDegree V) {A : Mat} (hA : A.det ≠ 0)
    {U : Set V} (ho : IsOpen U) (hb : IsBounded U) (h0 : (0 : V) ∈ U) :
    d.value A.toEuclideanLin U 0 = if 0 < A.det then 1 else -1 := by
  classical
  obtain ⟨γ, a, hc, hγ0, hγ1, ha, hdet⟩ := exists_invertible_homotopy_diagonal_sign A hA
  have hD : (diagonal a).det ≠ 0 := by rw [← hγ1]; exact hdet 1 (by simp)
  have hhom := d.value_matrix_eq_of_invertible_homotopy hc hdet ho hb h0
  rw [hγ0, hγ1] at hhom
  rw [hhom, d.value_matrix_eq_ball hD ho hb h0]
  let e (s : Finset ι) (i : ι) : ℝ := if i ∈ s then -1 else 1
  have hdeg (s : Finset ι) :
      d.value (diagonal (e s)).toEuclideanLin (ball 0 1) 0 = (-1 : ℤ) ^ s.card := by
    induction s using Finset.induction_on with
    | empty =>
        have he : diagonal (e ∅) = (1 : Mat) := by simp [e]
        rw [he, Finset.card_empty, pow_zero]
        have ho : (1 : Mat).toEuclideanLin = LinearMap.id := by
          ext x i
          simp
        rw [ho]
        exact d.normalization isOpen_ball isBounded_ball (mem_ball_self one_pos)
    | @insert i s hi ih =>
        have h1 : Function.update (e s) i 1 = e s := by
          ext j
          by_cases h : j = i
          · subst j; simp [e, hi]
          · simp [Function.update_of_ne h]
        have he : Function.update (e s) i (-1) = e (insert i s) := by
          ext j
          by_cases h : j = i
          · subst j; simp [e]
          · simp [e, Finset.mem_insert, h]
        have hflip := d.index_diag_sign_flip i (e s) (fun j => by unfold e; split <;> norm_num)
        rw [he, h1, ih] at hflip
        rw [hflip, Finset.card_insert_of_notMem hi, pow_succ]
        ring
  let s := Finset.univ.filter (fun i => a i = -1)
  have he : a = e s := by
    funext i
    rcases ha i with h | h <;> simp [e, s, h]
  have hsgn : 0 < A.det ↔ 0 < (diagonal a).det := by
    have hne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (γ t).det ≠ 0 := hdet t ht
    rcases (isConnected_Icc zero_le_one).isPreconnected.mapsTo_Ioi_or_Iio
      (hc.matrix_det).continuousOn hne with h | h
    · have h0' := h (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
      have h1' := h (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
      exact iff_of_true (hγ0 ▸ h0') (hγ1 ▸ h1')
    · have h0' := h (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
      have h1' := h (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
      exact iff_of_false (not_lt_of_ge (le_of_lt (hγ0 ▸ h0')))
        (not_lt_of_ge (le_of_lt (hγ1 ▸ h1')))
  have hp : (diagonal a).det = (-1 : ℝ) ^ s.card := by
    rw [he, det_diagonal]
    simp only [e, Finset.prod_ite_mem_eq, Finset.prod_const]
  rw [he, hdeg]
  rcases Nat.even_or_odd s.card with hk | hk
  · have hpos : 0 < A.det := hsgn.mpr (by rw [hp, hk.neg_one_pow]; exact one_pos)
    rw [hk.neg_one_pow, ite_eq_left hpos]
  · have hneg : ¬ 0 < A.det := by rw [hsgn, hp, hk.neg_one_pow]; norm_num
    rw [hk.neg_one_pow, ite_eq_right hneg]

end BrouwerDegree
