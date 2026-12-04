/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Sturm.Sequence
import Mathlib.Data.List.SignVariations
import Numlib.Algebra.Polynomial.GuardedPseudoRemainder

/-!
# Signs of real Sturm polynomials at infinity
-/

open SignType

namespace Polynomial

/-- The sign of a real polynomial at positive infinity. -/
noncomputable def signAtPosInfinity (p : ℝ[X]) : SignType :=
  sign p.leadingCoeff

/-- The sign of a real polynomial at negative infinity. -/
noncomputable def signAtNegInfinity (p : ℝ[X]) : SignType :=
  sign ((-1 : ℝ) ^ p.natDegree * p.leadingCoeff)

/-- The two lists of signs of the Sturm sequence at infinity, with the
negative endpoint first. -/
noncomputable def sturmEndpointSigns (p q : ℝ[X]) : List SignType × List SignType :=
  ((sturmSeq p q).map signAtNegInfinity, (sturmSeq p q).map signAtPosInfinity)

private theorem signAtPosInfinity_C_mul {c : ℝ} (hc : 0 < c) (p : ℝ[X]) :
    signAtPosInfinity (C c * p) = signAtPosInfinity p := by
  rw [signAtPosInfinity, leadingCoeff_mul, leadingCoeff_C, sign_mul, sign_pos hc, one_mul]
  rfl

private theorem signAtNegInfinity_C_mul {c : ℝ} (hc : 0 < c) (p : ℝ[X]) :
    signAtNegInfinity (C c * p) = signAtNegInfinity p := by
  rw [signAtNegInfinity, natDegree_C_mul hc.ne', leadingCoeff_mul, leadingCoeff_C]
  rw [mul_left_comm, sign_mul, sign_pos hc, one_mul]
  rfl

private theorem C_mul_mod_C_mul {a b : ℝ} (hb : b ≠ 0) (p q : ℝ[X]) :
    (C a * p) % (C b * q) = C a * (p % q) := by
  have he (r : ℝ[X]) : C b * (C (a / b) * r) = C a * r := by
    rw [← mul_assoc, ← C_mul, mul_div_cancel₀ a hb]
  calc
    (C a * p) % (C b * q) = (C b * (C (a / b) * p)) % (C b * q) := by rw [he]
    _ = C b * ((C (a / b) * p) % q) := mul_mod_mul_left
    _ = C b * (C (a / b) * (p % q)) := by rw [C_mul_mod_eq]
    _ = C a * (p % q) := he _

/-- Independent positive scalar rescalings of the two input polynomials
leave both lists of endpoint signs unchanged. -/
theorem sturmEndpointSigns_C_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q : ℝ[X]) :
    sturmEndpointSigns (C a * p) (C b * q) = sturmEndpointSigns p q := by
  classical
  have h (e : ℝ[X] → SignType) (he : ∀ c : ℝ, 0 < c → ∀ r, e (C c * r) = e r)
      (p q : ℝ[X]) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      (sturmSeq (C a * p) (C b * q)).map e = (sturmSeq p q).map e := by
    induction p, q using sturmSeq.induct generalizing a b with
    | case1 q =>
        simp
    | case2 p q hp ih =>
        have hp' : C a * p ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha.ne') hp
        rw [sturmSeq_cons hp', sturmSeq_cons hp, List.map_cons, List.map_cons, he a ha,
          ← mul_neg, C_mul_mod_C_mul hb.ne', ih b a hb ha]
  exact Prod.ext
    (h _ (fun c hc => signAtNegInfinity_C_mul hc) p q a b ha hb)
    (h _ (fun c hc => signAtPosInfinity_C_mul hc) p q a b ha hb)

/-- The Sturm sign-variation count at negative infinity minus the count
at positive infinity. -/
noncomputable def sturmVariationDifference (p q : ℝ[X]) : ℤ :=
  ((sturmEndpointSigns p q).1.signVariations : ℤ) -
    ((sturmEndpointSigns p q).2.signVariations : ℤ)

end Polynomial
