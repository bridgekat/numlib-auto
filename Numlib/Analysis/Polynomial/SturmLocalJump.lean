/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Sturm.Sequence
import Mathlib.Analysis.Polynomial.SignRight
import Mathlib.Data.List.SignVariations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local jumps of the Sturm sign variation
-/

open SignType

namespace Polynomial

/-- The eventual sign of the polynomial on the left of a point, defined
by reflecting the variable and applying the right-hand sign. -/
noncomputable def signLeft (x : ℝ) (p : ℝ[X]) : SignType :=
  signRight (-x) (p.comp (-X))

private theorem signLeft_ne_zero {x : ℝ} {p : ℝ[X]} (hp : p ≠ 0) :
    signLeft x p ≠ 0 := by
  apply signRight_ne_zero
  intro h
  apply hp
  rw [← comp_neg_X_comp_neg_X p, h, zero_comp]

private theorem signLeft_zero (x : ℝ) : signLeft x 0 = 0 := by simp [signLeft]

/-- Away from a root the left-hand sign equals the sign of the value. -/
theorem signLeft_of_eval_ne_zero {x : ℝ} {p : ℝ[X]} (h : p.eval x ≠ 0) :
    signLeft x p = sign (p.eval x) := by
  have he : (p.comp (-X)).eval (-x) = p.eval x := by simp [eval_comp]
  rw [signLeft, signRight_of_eval_ne_zero (he ▸ h)]
  exact congrArg sign he

/-- Left-hand signs respect polynomial multiplication. -/
theorem signLeft_mul (x : ℝ) (p q : ℝ[X]) :
    signLeft x (p * q) = signLeft x p * signLeft x q := by
  rw [signLeft, mul_comp, signRight_mul]
  rfl

private def signPairVariation (s t : SignType) : ℤ :=
  if s = 0 ∨ t = 0 ∨ s = t then 0 else 1

private theorem signPairVariation_opposite_right (a b : SignType) (ha : a ≠ 0)
    (hb : b ≠ 0) :
    signPairVariation a b + signPairVariation b (-a) = 1 := by
  cases a <;> cases b <;> first | contradiction | decide

/-- The decrease of sign variation from the left of `x` to the right of
`x` for the two-entry polynomial list `[p, q]`. -/
noncomputable def signPairVariationJump (x : ℝ) (p q : ℝ[X]) : ℤ :=
  signPairVariation (signLeft x p) (signLeft x q) -
    signPairVariation (signRight x p) (signRight x q)

/-- The decrease in sign variation from the left of `x` to the right of
`x` for the signed Sturm remainder sequence of `p` and `q`. -/
noncomputable def sturmVariationJump (x : ℝ) (p q : ℝ[X]) : ℤ :=
  ((sturmSeq p q).map (signLeft x)).signVariations -
    (((sturmSeq p q).map (signRight x)).signVariations : ℤ)

private theorem sturmVariationJump_step (x : ℝ) {p q : ℝ[X]} (hp : p ≠ 0) :
    sturmVariationJump x p q =
      signPairVariationJump x p q + sturmVariationJump x q (-p % q) := by
  by_cases hq : q = 0
  · subst q
    simp [sturmVariationJump, signPairVariationJump, signPairVariation,
      sturmSeq_zero_right, hp, signLeft_zero]
  have hsign (s : ℝ[X] → SignType) (hs : ∀ r, r ≠ 0 → s r ≠ 0) :
      (((sturmSeq p q).map s).signVariations : ℤ) =
        (((sturmSeq q (-p % q)).map s).signVariations : ℤ) + signPairVariation (s p) (s q) := by
    have hself (t : SignType) : sign t = t := by cases t <;> decide
    rw [sturmSeq_cons hp, sturmSeq_cons hq]
    simp only [List.map_cons, List.signVariations_cons_cons_of_ne_zero _ (hs p hp) (hs q hq),
      hself, Int.natCast_add, signPairVariation, hs p hp, hs q hq, false_or]
    split_ifs <;> rfl
  unfold sturmVariationJump signPairVariationJump
  rw [hsign (signLeft x) (fun _ => signLeft_ne_zero),
    hsign (signRight x) (fun _ => signRight_ne_zero)]
  ring

/-- At a point where the first two Sturm polynomials do not share a root,
a local variation jump can occur only at a root of the first polynomial.
The jump there is determined by the leading pair. -/
theorem sturmVariationJump_eq_ite_of_no_common_root (x : ℝ) (p q : ℝ[X])
    (h : p.eval x ≠ 0 ∨ q.eval x ≠ 0) :
    sturmVariationJump x p q =
      if p.eval x = 0 then signPairVariationJump x p q else 0 := by
  induction p, q using sturmSeq.induct with
  | case1 q =>
    simp [sturmVariationJump, signPairVariationJump, signPairVariation, signLeft_zero]
  | case2 p q hp ih =>
    rw [sturmVariationJump_step x hp]
    by_cases hq : q.eval x = 0
    · have hp' : p.eval x ≠ 0 := h.resolve_right (not_not.mpr hq)
      have hr : (-p % q).eval x = -p.eval x := by
        rw [eval_mod_eq_self_of_root hq, eval_neg]
      have hr' : (-p % q).eval x ≠ 0 := hr ▸ neg_ne_zero.mpr hp'
      rw [ih (Or.inr hr'), ite_eq_left hq, ite_eq_right hp']
      by_cases hq0 : q = 0
      · simp [hq0, signPairVariationJump, signPairVariation, signLeft_zero]
      unfold signPairVariationJump
      rw [signLeft_of_eval_ne_zero hp', signRight_of_eval_ne_zero hp',
        signLeft_of_eval_ne_zero hr', signRight_of_eval_ne_zero hr', hr, Left.sign_neg]
      have hl := signPairVariation_opposite_right (sign (p.eval x)) (signLeft x q)
        (sign_ne_zero.mpr hp') (signLeft_ne_zero hq0)
      have hr := signPairVariation_opposite_right (sign (p.eval x)) (signRight x q)
        (sign_ne_zero.mpr hp') (signRight_ne_zero hq0)
      omega
    · rw [ih (Or.inl hq), ite_eq_right hq, add_zero]
      by_cases hp' : p.eval x = 0
      · rw [ite_eq_left hp']
      · rw [ite_eq_right hp']
        simp [signPairVariationJump, signLeft_of_eval_ne_zero hp',
          signRight_of_eval_ne_zero hp', signLeft_of_eval_ne_zero hq,
          signRight_of_eval_ne_zero hq]

/-- Multiplying both inputs by a common nonzero polynomial leaves the
local variation jump unchanged. -/
theorem sturmVariationJump_mul_left (x : ℝ) {r : ℝ[X]} (hr : r ≠ 0) (p q : ℝ[X]) :
    sturmVariationJump x (r * p) (r * q) = sturmVariationJump x p q := by
  have hsign (s : ℝ[X] → SignType) (hmul : ∀ f, s (r * f) = s r * s f)
      (hs : s r ≠ 0) :
      ((sturmSeq (r * p) (r * q)).map s).signVariations =
        ((sturmSeq p q).map s).signVariations := by
    rw [sturmSeq_mul_left hr, List.map_map]
    have he : s ∘ (r * ·) = (s r * ·) ∘ s := _root_.funext hmul
    rw [he, ← List.map_map]
    have hself (t : SignType) : sign t = t := by cases t <;> decide
    generalize s r = t at hs ⊢
    cases t with
    | zero => exact False.elim (hs rfl)
    | neg =>
      apply List.signVariations_map_of_sign_eq_neg
      intro a
      simp [hself]
    | pos => simp [pos_eq_one, Function.comp_def]
  unfold sturmVariationJump
  rw [hsign (signLeft x) (signLeft_mul x r) (signLeft_ne_zero hr),
    hsign (signRight x) (signRight_mul x r) (signRight_ne_zero hr)]

private theorem signLeft_X_sub_C (x : ℝ) : signLeft x (X - C x) = -1 := by
  have h : ((X : ℝ[X]) - C x).comp (-X) = -(X - C (-x)) := by
    simp [map_neg, sub_eq_add_neg, add_comm]
  have hright := signRight_X_sub_C_pow (-x) 1
  rw [pow_one] at hright
  rw [signLeft, h, signRight_neg, hright]

private theorem signRight_X_sub_C (x : ℝ) : signRight x (X - C x) = 1 := by
  simpa only [pow_one] using signRight_X_sub_C_pow x 1

private theorem jump_simple_factor (x : ℝ) {h q : ℝ[X]} (hh : h.eval x ≠ 0)
    {t u : ℝ} (ht : 0 < t) (hu : u ≠ 0)
    (hq : q.eval x = t * h.eval x * u) :
    signPairVariationJump x ((X - C x) * h) q = (sign u).cast := by
  have hq' : q.eval x ≠ 0 := hq ▸ mul_ne_zero (mul_ne_zero ht.ne' hh) hu
  unfold signPairVariationJump
  rw [signLeft_mul, signRight_mul, signLeft_X_sub_C, signRight_X_sub_C,
    signLeft_of_eval_ne_zero hh, signRight_of_eval_ne_zero hh, signLeft_of_eval_ne_zero hq',
    signRight_of_eval_ne_zero hq', hq, sign_mul, sign_mul, sign_pos ht, one_mul]
  have hhs := sign_ne_zero.mpr hh
  have hus := sign_ne_zero.mpr hu
  generalize sign (h.eval x) = hs at *
  generalize sign u = us at *
  cases hs <;> cases us <;> first | contradiction | decide

/-- The local Sturm–Tarski identity. At each distinct root of a nonzero
polynomial, the variation jump equals the sign of the test polynomial.
It is zero elsewhere, including common roots where that sign vanishes. -/
theorem sturmVariationJump_derivative_mul (x : ℝ) {p : ℝ[X]} (hp : p ≠ 0) (g : ℝ[X]) :
    sturmVariationJump x p (p.derivative * g) =
      if p.eval x = 0 then (sign (g.eval x)).cast else 0 := by
  by_cases hpx : p.eval x = 0
  · rw [ite_eq_left hpx]
    obtain ⟨h, hf, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp x
    have hh : h.eval x ≠ 0 := by
      rwa [dvd_iff_isRoot, IsRoot.def] at hndvd
    have hmpos := (rootMultiplicity_pos hp).2 hpx
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    rw [hm] at hf
    let r : ℝ[X] := X - C x
    have hr : r ≠ 0 := X_sub_C_ne_zero x
    have hrx : r.eval x = 0 := by simp [r]
    let k := C (m + 1 : ℝ) * h + r * h.derivative
    have hder : p.derivative * g = r ^ m * (k * g) := by
      rw [hf]
      change ((r ^ (m + 1) * h).derivative * g) = _
      rw [derivative_mul, derivative_pow_succ,
        show r.derivative = 1 by simp [r], mul_one, pow_succ]
      dsimp [k]
      ring
    have hp' : p = r ^ m * (r * h) := by
      rw [hf]
      change r ^ (m + 1) * h = _
      rw [pow_succ, mul_assoc]
    by_cases hg : g.eval x = 0
    · obtain ⟨w, hw⟩ : r ∣ g := dvd_iff_isRoot.mpr hg
      have hder' : p.derivative * g = r ^ (m + 1) * (k * w) := by
        rw [hder, hw, pow_succ]
        ring
      rw [hder', hf]
      change sturmVariationJump x (r ^ (m + 1) * h) (r ^ (m + 1) * (k * w)) = _
      rw [sturmVariationJump_mul_left x (pow_ne_zero _ hr),
        sturmVariationJump_eq_ite_of_no_common_root x _ _ (Or.inl hh), ite_eq_right hh, hg]
      simp
    have hq : (k * g).eval x = (m + 1 : ℝ) * h.eval x * g.eval x := by
      simp [k, hrx]
    have hmpos' : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hn : (k * g).eval x ≠ 0 := hq ▸ mul_ne_zero (mul_ne_zero hmpos'.ne' hh) hg
    have hz : (r * h).eval x = 0 := by simp [hrx]
    rw [hder, hp', sturmVariationJump_mul_left x (pow_ne_zero _ hr),
      sturmVariationJump_eq_ite_of_no_common_root x _ _ (Or.inr hn), ite_eq_left hz]
    exact jump_simple_factor x hh hmpos' hg hq
  · simp [sturmVariationJump_eq_ite_of_no_common_root x _ _ (Or.inl hpx), hpx]

end Polynomial
