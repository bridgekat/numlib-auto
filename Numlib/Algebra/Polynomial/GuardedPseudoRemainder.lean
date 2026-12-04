/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Division-free remainders under degree guards

The divisor degree is specified after specialization. Each cancellation
multiplies the whole dividend by the square of the guarded leading
coefficient, so a real specialization preserves the remainder's sign.
-/

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Cancel degrees `d + n - 1` through `d` using the coefficient of degree
`d` of the divisor. The coefficient ring only supplies ring operations. -/
noncomputable def guardedPseudoRemainder (d : ℕ) (q : R[X]) : ℕ → R[X] → R[X]
  | 0, p => p
  | n + 1, p => guardedPseudoRemainder d q n
    (C (q.coeff d ^ 2) * p - C (q.coeff d * p.coeff (d + n)) * (q * X ^ n))

/-- Scaling a dividend by a scalar also scales its remainder. -/
theorem C_mul_mod_eq {F : Type*} [Field F] (a : F) (p q : F[X]) :
    (C a * p) % q = C a * (p % q) := by
  simp only [mod_def, ← smul_eq_C_mul, smul_modByMonic]

private theorem degree_cancel_lt {p q : ℝ[X]} {d n : ℕ}
    (hp : p.degree < ((d + (n + 1) : ℕ) : WithBot ℕ)) (hq : q.degree = d) :
    (C (q.coeff d ^ 2) * p - C (q.coeff d * p.coeff (d + n)) * (q * X ^ n)).degree <
      ((d + n : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero] at hp ⊢
  intro i hi
  rw [coeff_sub, coeff_C_mul, coeff_C_mul]
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [coeff_mul_X_pow]
    ring
  · have hp₀ := hp i (by omega)
    have hq₀ : (q * X ^ n).coeff i = 0 := by
      rw [coeff_mul_X_pow', ite_eq_left (by omega)]
      apply coeff_eq_zero_of_degree_lt
      rw [hq]
      have hi' : d < i - n := by omega
      exact WithBot.coe_lt_coe.mpr hi'
    rw [hp₀, hq₀, mul_zero, mul_zero, sub_self]

private theorem C_mul_X_pow_mul_mod_eq_zero (a : ℝ) (q : ℝ[X]) (n : ℕ) :
    (C a * (q * X ^ n)) % q = 0 := by
  apply EuclideanDomain.mod_eq_zero.mpr
  exact ⟨C a * X ^ n, by ac_rfl⟩

/-- If the specialized divisor has degree `d`, and the specialized
dividend is below the starting degree `d + n`, the division-free
remainder specializes to a positive multiple of the true remainder. -/
theorem map_guardedPseudoRemainder_eq_positive_mul_mod (f : R →+* ℝ)
    (p q : R[X]) {d n : ℕ} (hq : (q.map f).degree = d)
    (hp : (p.map f).degree < ((d + n : ℕ) : WithBot ℕ)) :
    ∃ c : ℝ, 0 < c ∧
      (guardedPseudoRemainder d q n p).map f = C c * (p.map f % q.map f) := by
  have hq₀ : q.map f ≠ 0 := by
    intro he
    rw [he, degree_zero] at hq
    exact WithBot.bot_ne_coe hq
  have hqd : (q.map f).natDegree = d := natDegree_eq_of_degree_eq_some hq
  have hqc : (q.map f).coeff d ≠ 0 := by
    rw [← hqd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hq₀
  induction n generalizing p with
  | zero =>
      refine ⟨1, zero_lt_one, ?_⟩
      rw [guardedPseudoRemainder, C_1, one_mul, (mod_eq_self_iff hq₀).mpr ?_]
      simpa only [add_zero, ← hq] using hp
  | succ n ih =>
      let p' := C (q.coeff d ^ 2) * p - C (q.coeff d * p.coeff (d + n)) * (q * X ^ n)
      have he :
          p'.map f = C ((q.map f).coeff d ^ 2) * p.map f -
            C ((q.map f).coeff d * (p.map f).coeff (d + n)) * (q.map f * X ^ n) := by
        simp only [p', Polynomial.map_sub, Polynomial.map_mul, map_C, map_pow, Polynomial.map_pow,
          map_X, coeff_map, RingHom.map_mul]
      have hp' : (p'.map f).degree < ((d + n : ℕ) : WithBot ℕ) := by
        rw [he]
        exact degree_cancel_lt hp hq
      obtain ⟨c, hc, hr⟩ := ih p' hp'
      refine ⟨c * (q.map f).coeff d ^ 2, mul_pos hc (sq_pos_of_ne_zero hqc), ?_⟩
      change (guardedPseudoRemainder d q n p').map f = _
      rw [hr, he, sub_mod, C_mul_mod_eq, C_mul_X_pow_mul_mod_eq_zero, sub_zero, ← mul_assoc,
        ← C_mul]

end Polynomial
