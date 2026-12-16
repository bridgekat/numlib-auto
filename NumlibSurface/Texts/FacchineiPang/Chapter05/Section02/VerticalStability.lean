/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.MinStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section02.Regularity
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section02.Counterexample

/-!
# Stability of nondegenerate vertical complementarity
-/

open Complementarity Metric Set Topology

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Corollary 5.2.10** of [facchinei2003finite], with the perturbation
conclusion corrected to existence and the pairwise estimate. The printed
uniqueness under arbitrary continuous perturbations fails even in dimension one. -/
theorem corollary_5_2_10 {D U : Set E} {F G : E → E} {a : E}
    (hD : IsOpen D) (haD : a ∈ D) (hF : ContDiffOn ℝ 1 F D) (hG : ContDiffOn ℝ 1 G D)
    (ha : minResidual F G a = 0) (hND : ∀ i, F a i ≠ G a i)
    (hJ : IsUnit (minJacobian (fderiv ℝ F) (fderiv ℝ G)
      (fun i => decide (F a i < G a i)) a))
    (hU : IsEquationRootNeighborhood D (minResidual F G) a U) :
    ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
      (∀ F' G', EquationPerturbationWithin D F (closure U) ε F' →
        EquationPerturbationWithin D G (closure U) ε G' →
          ∃ x ∈ U, minResidual F' G' x = 0) ∧
      ∀ F' G' F'' G'', EquationPerturbationWithin D F (closure U) ε F' →
        EquationPerturbationWithin D G (closure U) ε G' →
        EquationPerturbationWithin D F (closure U) ε F'' →
        EquationPerturbationWithin D G (closure U) ε G'' →
        ∀ x ∈ U, ∀ y ∈ U, minResidual F' G' x = 0 → minResidual F'' G'' y = 0 →
          ‖x - y‖ ≤ c * max ‖F x - F y‖ ‖G x - G y‖ := by
  let b (i : Fin n) := decide (F a i < G a i)
  have hb (i : Fin n) : if b i then F a i < G a i else G a i < F a i := by
    rcases lt_or_gt_of_ne (hND i) with hlt | hgt
    · simp [b, hlt]
    · simpa only [b, decide_eq_true_eq, not_lt_of_ge hgt.le, ite_false] using hgt
  have hF' := (hF.contDiffAt (hD.mem_nhds haD)).hasStrictFDerivAt_fderiv one_ne_zero
  have hG' := (hG.contDiffAt (hD.mem_nhds haD)).hasStrictFDerivAt_fderiv one_ne_zero
  have hJ' : HasStrictFDerivAt (minResidual F G)
      (minJacobian (fderiv ℝ F) (fderiv ℝ G) b a) a :=
    hasStrictFDerivAt_minResidual_of_strict b hF' hG' hb
  have hC := (isFiniteSelectionOn_minResidual hF.continuousOn hG.continuousOn).1
  obtain ⟨hs, hreg, hnonsing, _⟩ := proposition_5_2_9 hD haD hC ha hJ'
  have hstrong := hs.mpr (hreg.mpr (hnonsing.mpr hJ))
  obtain ⟨δ, hδ, c, hc, hex, hpair⟩ := hstrong.2 U hU
  obtain ⟨C, hCpos, hCbound⟩ := exists_norm_minResidual_sub_le (ι := Fin n)
  have Hbound {F₁ G₁ F₂ G₂ : E → E} (x y : E) :
      ‖minResidual F₁ G₁ x - minResidual F₂ G₂ y‖ ≤ C * max ‖F₁ x - F₂ y‖ ‖G₁ x - G₂ y‖ :=
    hCbound (F₁ x) (G₁ x) (F₂ y) (G₂ y)
  have hpert (F' G' : E → E) (hF' : EquationPerturbationWithin D F (closure U) (δ / C) F')
      (hG' : EquationPerturbationWithin D G (closure U) (δ / C) G') :
      EquationPerturbationWithin D (minResidual F G) (closure U) δ (minResidual F' G') := by
    refine ⟨(isFiniteSelectionOn_minResidual hF'.1 hG'.1).1, fun x hx => ?_⟩
    exact (Hbound x x).trans_lt ((mul_lt_mul_of_pos_left
      (max_lt (hF'.2 x hx) (hG'.2 x hx)) hCpos).trans_eq (mul_div_cancel₀ _ hCpos.ne'))
  refine ⟨δ / C, div_pos hδ hCpos, c * C, mul_pos hc hCpos, ?_, ?_⟩
  · intro F' G' hF' hG'
    exact hex _ (hpert F' G' hF' hG')
  · intro F' G' F'' G'' hF' hG' hF'' hG'' x hx y hy hxs hys
    calc
      _ ≤ c * ‖minResidual F G x - minResidual F G y‖ :=
        hpair _ (hpert F' G' hF' hG') _ (hpert F'' G'' hF'' hG'') x hx y hy hxs hys
      _ ≤ c * (C * max ‖F x - F y‖ ‖G x - G y‖) :=
        mul_le_mul_of_nonneg_left (Hbound x y) hc.le
      _ = _ := by rw [mul_assoc]

/-- The scalar CP with fields `x ↦ x` and `x ↦ 1` contradicts the
uniqueness clause of **Corollary 5.2.10**. Arbitrarily small continuous
perturbations of the first field create distinct roots inside any
positive-radius ball around zero. -/
theorem counterexample_5_2_10_unique :
    ContDiff ℝ 1 (id : ℝ → ℝ) ∧ deriv (id : ℝ → ℝ) 0 = 1 ∧
      (∀ x : ℝ, min x 1 = 0 ↔ x = 0) ∧
      ∀ r ε : ℝ, 0 < r → 0 < ε →
        ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, ‖f x - x‖ < ε) ∧
          ∃ x ∈ ball (0 : ℝ) r, ∃ y ∈ ball (0 : ℝ) r,
            x ≠ y ∧ min (f x) 1 = 0 ∧ min (f y) 1 = 0 := by
  refine ⟨contDiff_id, (hasDerivAt_id (0 : ℝ)).deriv, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      rcases le_total x 1 with h | h
      · rwa [min_eq_left h] at hx
      · rw [min_eq_right h] at hx
        exact (one_ne_zero hx).elim
    · rintro rfl
      simp
  intro r ε hr hε
  obtain ⟨f, hf, hpert, h₀, y, hy, hyne, hy₀⟩ := example_5_2_5 (ball_mem_nhds 0 hr) hε
  exact ⟨f, hf, fun x => by simpa only [Real.norm_eq_abs] using hpert x,
    0, mem_ball_self hr, y, hy, hyne.symm, by simp [h₀], by simp [hy₀]⟩

end FacchineiPang.Chapter05
