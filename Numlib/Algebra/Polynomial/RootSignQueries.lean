/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Sign.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Sign-pattern counting at roots of real polynomials

Signed root counts of products of the test polynomials determine each individual
sign-pattern count. The products use exponent zero, one, or two at every index.
-/

open SignType

namespace Polynomial

/-- The number of positive evaluations of `q` minus the number of negative
evaluations at the distinct real roots of `p`. -/
noncomputable def realRootSignQuery (p q : ℝ[X]) : ℤ :=
  ∑ x ∈ p.roots.toFinset, (sign (q.eval x)).cast

private def signCastInt : SignType →* ℤ where
  toFun := SignType.cast
  map_one' := rfl
  map_mul' s t := by cases s <;> cases t <;> decide

private def indicatorCoeff (s : SignType) : Fin 3 → ℤ :=
  ![if s = 0 then 2 else 0, s.cast, if s = 0 then -2 else 1]

private theorem sum_indicatorCoeff (s t : SignType) :
    ∑ j : Fin 3, indicatorCoeff s j * (t.cast : ℤ) ^ j.val =
      if t = s then 2 else 0 := by
  cases s <;> cases t <;> rw [Fin.sum_univ_three] <;> decide

private theorem sign_cast_eval_prod_pow {ι : Type*} [Fintype ι]
    (q : ι → ℝ[X]) (e : ι → Fin 3) (x : ℝ) :
    (sign ((∏ i, (q i) ^ (e i).val).eval x)).cast =
      ∏ i, ((sign ((q i).eval x)).cast : ℤ) ^ (e i).val := by
  rw [eval_prod]
  change signCastInt (sign (∏ i, ((q i) ^ (e i).val).eval x)) = _
  rw [show sign (∏ i, ((q i) ^ (e i).val).eval x) =
    ∏ i, sign (((q i) ^ (e i).val).eval x) from map_prod (signHom : ℝ →*₀ SignType) _ _]
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_pow, show sign ((q i).eval x ^ (e i).val) = sign ((q i).eval x) ^ (e i).val
    from map_pow (signHom : ℝ →*₀ SignType) _ _, map_pow]
  rfl

private theorem prod_sign_indicator {ι : Type*} [Fintype ι] (s t : ι → SignType) :
    (∏ i, if t i = s i then (2 : ℤ) else 0) =
      if t = s then 2 ^ Fintype.card ι else 0 := by
  classical
  by_cases h : t = s
  · subst t
    simp
  · obtain ⟨i, hi⟩ : ∃ i, t i ≠ s i := by
      by_contra hn
      apply h
      exact _root_.funext fun i => not_ne_iff.mp fun hi => hn ⟨i, hi⟩
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem weighted_card_signPattern {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ[X]) (q : ι → ℝ[X]) (s : ι → SignType) :
    (2 : ℤ) ^ Fintype.card ι *
        ((p.roots.toFinset.filter fun x => (fun i => sign ((q i).eval x)) = s).card : ℤ) =
      ∑ e : ι → Fin 3, (∏ i, indicatorCoeff (s i) (e i)) *
        realRootSignQuery p (∏ i, (q i) ^ (e i).val) := by
  classical
  calc
    _ = ∑ x ∈ p.roots.toFinset,
        if (fun i => sign ((q i).eval x)) = s then (2 : ℤ) ^ Fintype.card ι else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ x ∈ p.roots.toFinset, ∏ i, ∑ j : Fin 3,
        indicatorCoeff (s i) j * ((sign ((q i).eval x)).cast : ℤ) ^ j.val := by
      simp only [sum_indicatorCoeff, prod_sign_indicator]
    _ = ∑ x ∈ p.roots.toFinset, ∑ e : ι → Fin 3,
        (∏ i, indicatorCoeff (s i) (e i)) *
          (sign ((∏ i, (q i) ^ (e i).val).eval x)).cast := by
      simp only [Fintype.prod_sum, Finset.prod_mul_distrib, sign_cast_eval_prod_pow]
    _ = _ := by
      simp only [realRootSignQuery, Finset.mul_sum]
      exact Finset.sum_comm

/-- Equality of the signed real-root queries for all products with exponents
zero, one, or two gives equal root counts for each sign pattern. -/
theorem card_filter_signPattern_eq_of_realRootSignQueries_eq {ι : Type*} [Fintype ι]
    (p r : ℝ[X]) (q w : ι → ℝ[X])
    (h : ∀ e : ι → Fin 3, realRootSignQuery p (∏ i, (q i) ^ (e i).val) =
      realRootSignQuery r (∏ i, (w i) ^ (e i).val))
    (s : ι → SignType) :
    (p.roots.toFinset.filter fun x => (fun i => sign ((q i).eval x)) = s).card =
      (r.roots.toFinset.filter fun x => (fun i => sign ((w i).eval x)) = s).card := by
  classical
  have he := calc
    _ = _ := weighted_card_signPattern p q s
    _ = _ := by simp only [h]
    _ = _ := (weighted_card_signPattern r w s).symm
  exact_mod_cast (mul_right_inj' (pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0))).mp he

/-- For two nonzero polynomials, equality of finitely many signed root
queries makes every accepted sign pattern realizable at a real root of
one polynomial exactly when it is realizable at a real root of the other. -/
theorem exists_realRoot_signPattern_iff_of_realRootSignQueries_eq {ι : Type*} [Fintype ι]
    (p r : ℝ[X]) (hp : p ≠ 0) (hr : r ≠ 0) (q w : ι → ℝ[X])
    (h : ∀ e : ι → Fin 3, realRootSignQuery p (∏ i, (q i) ^ (e i).val) =
      realRootSignQuery r (∏ i, (w i) ^ (e i).val))
    (P : (ι → SignType) → Prop) :
    (∃ x : ℝ, p.eval x = 0 ∧ P (fun i => sign ((q i).eval x))) ↔
      ∃ x : ℝ, r.eval x = 0 ∧ P (fun i => sign ((w i).eval x)) := by
  classical
  have hc := card_filter_signPattern_eq_of_realRootSignQueries_eq p r q w h
  have hpattern (p : ℝ[X]) (hp : p ≠ 0) (q : ι → ℝ[X]) (s : ι → SignType) :
      (∃ x : ℝ, p.eval x = 0 ∧ (fun i => sign ((q i).eval x)) = s) ↔
        0 < (p.roots.toFinset.filter fun x => (fun i => sign ((q i).eval x)) = s).card := by
    rw [Finset.card_pos, Finset.Nonempty]
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
  constructor
  · rintro ⟨x, hx, hPx⟩
    have hn := (hpattern p hp q _).mp ⟨x, hx, rfl⟩
    rw [hc] at hn
    obtain ⟨y, hy, hys⟩ := (hpattern r hr w _).mpr hn
    exact ⟨y, hy, hys.symm ▸ hPx⟩
  · rintro ⟨x, hx, hPx⟩
    have hn := (hpattern r hr w _).mp ⟨x, hx, rfl⟩
    rw [← hc] at hn
    obtain ⟨y, hy, hys⟩ := (hpattern p hp q _).mpr hn
    exact ⟨y, hy, hys.symm ▸ hPx⟩

end Polynomial
