/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Upstreaming candidate: general material with no numerical-analysis-specific content, written
to Mathlib conventions with a view to contributing it to Mathlib.
Natural home: `Mathlib.RingTheory.Polynomial.Chebyshev`.
Keep it free of dependencies on the rest of `Numlib` other than other upstreaming candidates.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Chebyshev polynomials of the fourth kind

The **Chebyshev polynomials of the fourth kind** are $W_n = U_n + U_{n-1}$ for $n \in \mathbb{Z}$,
where $U_n$ are the Chebyshev polynomials of the second kind (`Polynomial.Chebyshev.U`, with
$U_{-1} = 0$). They satisfy the three-term recurrence $W_{n+2} = 2X W_{n+1} - W_n$ with $W_0 = 1$
and $W_1 = 2X + 1$. For $x = \cos\varphi$,
$$W_n(\cos\varphi) \sin(\varphi/2) = \sin((n + \tfrac12)\varphi),$$
so the weighted polynomial satisfies $(1 - x) W_n(x)^2 = 2\sin^2((n + \frac12)\varphi) \le 2$ on
$[-1, 1]$, and for $x = \cosh\psi$,
$$W_n(\cosh\psi) \sinh(\psi/2) = \sinh((n + \tfrac12)\psi),$$
which grows like $e^{(n + 1/2)\psi}$. These are the extremal polynomials for the weight $1 - x$,
which give the gap-free convergence rate of the Lanczos method in [kuczynski1992estimating].

## Main definitions

* `Polynomial.Chebyshev.W`: the Chebyshev polynomial of the fourth kind $W_n = U_n + U_{n-1}$.

## Main results

* `Polynomial.Chebyshev.W_add_two`: the recurrence $W_{n+2} = 2X W_{n+1} - W_n$.
* `Polynomial.Chebyshev.natDegree_W_le`: $\deg W_n \le n$ for $n \in \mathbb{N}$.
* `Polynomial.Chebyshev.W_real_cos_mul_sin`: $W_n(\cos\varphi)\sin(\varphi/2) =
  \sin((n + \frac12)\varphi)$.
* `Polynomial.Chebyshev.one_sub_mul_W_sq_le`: $(1 - x) W_n(x)^2 \le 2$ for $x \in [-1, 1]$.
* `Polynomial.Chebyshev.W_real_cosh_mul_sinh`: $W_n(\cosh\psi)\sinh(\psi/2) =
  \sinh((n + \frac12)\psi)$.

## Implementation notes

* As for `Polynomial.Chebyshev.U`, the index runs over $\mathbb{Z}$; $W_{-n-1} = -W_n$
  (`Polynomial.Chebyshev.W_neg_sub_one`), and the trigonometric identities hold for all integers.
-/

namespace Polynomial.Chebyshev

open Polynomial Real

variable (R : Type*) [CommRing R]

/-- The **Chebyshev polynomial of the fourth kind** $W_n = U_n + U_{n-1}$ over a commutative ring
$R$, for $n \in \mathbb{Z}$, where $U_n$ is `Polynomial.Chebyshev.U`. -/
noncomputable def W (n : ℤ) : R[X] := U R n + U R (n - 1)

/-- The defining formula $W_n = U_n + U_{n-1}$. -/
theorem W_def (n : ℤ) : W R n = U R n + U R (n - 1) := rfl

/-- $W_0 = 1$. -/
@[simp]
theorem W_zero : W R 0 = 1 := by simp [W]

/-- $W_1 = 2X + 1$. -/
@[simp]
theorem W_one : W R 1 = 2 * X + 1 := by simp [W]

/-- The three-term recurrence $W_{n+2} = 2X W_{n+1} - W_n$. -/
theorem W_add_two (n : ℤ) : W R (n + 2) = 2 * X * W R (n + 1) - W R n := by
  simp only [W, show n + 2 - 1 = n + 1 by ring, show n + 1 - 1 = n by ring, U_add_two]
  rw [show n + 1 = n - 1 + 2 by ring, U_add_two, show n - 1 + 1 = n by ring]
  ring

/-- The reflection $W_{-n-1} = -W_n$. -/
theorem W_neg_sub_one (n : ℤ) : W R (-n - 1) = -W R n := by
  simp only [W, show -n - 1 - 1 = -n - 2 by ring, U_neg_sub_one, U_neg_sub_two]
  ring

/-- $W_{-1} = -1$. -/
@[simp]
theorem W_neg_one : W R (-1) = -1 := by simpa using W_neg_sub_one R 0

/-- For $n \in \mathbb{N}$, the natural degree of $W_n$ is at most $n$. -/
theorem natDegree_W_le (n : ℕ) : (W R n).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ =>
      simp only [Nat.cast_one, W_one]
      refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (natDegree_mul_le).trans (by simp [natDegree_X_le])
    | m + 2, ih =>
      have h := W_add_two R m
      push_cast
      rw [h]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ((ih m (by omega)).trans (by omega)))
      refine natDegree_mul_le.trans ?_
      have h1 := ih (m + 1) (by omega)
      push_cast at h1
      have h2 : (2 * X : R[X]).natDegree ≤ 1 :=
        natDegree_mul_le.trans (by simp [natDegree_X_le])
      omega

/-- For $n \in \mathbb{N}$, the degree of $W_n$ is less than $n + 1$. -/
theorem degree_W_lt (n : ℕ) : (W R n).degree < n + 1 := by
  refine lt_of_le_of_lt (degree_le_natDegree) ?_
  exact_mod_cast Nat.lt_succ_of_le (natDegree_W_le R n)

section Real

/-- Let $n \in \mathbb{Z}$ and $\varphi \in \mathbb{R}$. Then
$$W_n(\cos\varphi) \sin(\varphi/2) = \sin((n + \tfrac12)\varphi).$$
The proof is the two-step induction from $W_{n+2} = 2X W_{n+1} - W_n$ and
$\sin((n + \frac52)\varphi) + \sin((n + \frac12)\varphi) = 2\cos\varphi \sin((n + \frac32)
\varphi)$, which avoids dividing by $\cos(\varphi/2)$. -/
theorem W_real_cos_mul_sin (φ : ℝ) (n : ℤ) :
    (W ℝ n).eval (cos φ) * sin (φ / 2) = sin ((n + 1 / 2) * φ) := by
  have hnat : ∀ m : ℕ, (W ℝ m).eval (cos φ) * sin (φ / 2) = sin ((m + 1 / 2) * φ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      match m, ih with
      | 0, _ => simp; ring_nf
      | 1, _ =>
        simp only [Nat.cast_one, W_one, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
        obtain ⟨t, rfl⟩ : ∃ t, φ = 2 * t := ⟨φ / 2, by ring⟩
        have h2 : (1 + 1 / 2) * (2 * t) = 3 * t := by ring
        rw [h2, sin_three_mul, cos_two_mul, show 2 * t / 2 = t by ring]
        have := sin_sq_add_cos_sq t
        linear_combination (4 * sin t) * this
      | k + 2, ih =>
        have h := W_add_two ℝ k
        push_cast
        rw [h]
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
        have hk1 := ih (k + 1) (by omega)
        have hk := ih k (by omega)
        push_cast at hk1
        have e1 : ((k : ℝ) + 2 + 1 / 2) * φ = ((k : ℝ) + 1 + 1 / 2) * φ + φ := by ring
        have e2 : ((k : ℝ) + 1 / 2) * φ = ((k : ℝ) + 1 + 1 / 2) * φ - φ := by ring
        have e : sin (((k : ℝ) + 2 + 1 / 2) * φ) =
            2 * cos φ * sin (((k : ℝ) + 1 + 1 / 2) * φ) - sin (((k : ℝ) + 1 / 2) * φ) := by
          rw [e1, e2, sin_add, sin_sub]; ring
        rw [e]
        linear_combination (2 * cos φ) * hk1 - hk
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact hnat m
  · rcases m with _ | m
    · simpa using hnat 0
    · have : -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 := by push_cast; ring
      rw [this, W_neg_sub_one, eval_neg, neg_mul, hnat m]
      push_cast
      rw [← sin_neg]
      ring_nf

/-- Let $n \in \mathbb{Z}$ and $x \in [-1, 1]$. Then $(1 - x) W_n(x)^2 \le 2$.

With $x = \cos\varphi$, $(1 - x) W_n(x)^2 = 2\sin^2(\varphi/2) W_n(\cos\varphi)^2 =
2\sin^2((n + \frac12)\varphi)$ by `Polynomial.Chebyshev.W_real_cos_mul_sin`. -/
theorem one_sub_mul_W_sq_le (n : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - x) * (W ℝ n).eval x ^ 2 ≤ 2 := by
  set φ := arccos x
  have hxφ : cos φ = x := cos_arccos hx.1 hx.2
  have hhalf : 1 - x = 2 * sin (φ / 2) ^ 2 := by
    rw [← hxφ]
    conv_lhs => rw [show φ = 2 * (φ / 2) by ring, cos_two_mul]
    have := sin_sq_add_cos_sq (φ / 2)
    linarith
  have key := W_real_cos_mul_sin φ n
  rw [hxφ] at key
  rw [hhalf]
  have : 2 * sin (φ / 2) ^ 2 * eval x (W ℝ n) ^ 2 = 2 * sin ((n + 1 / 2) * φ) ^ 2 := by
    rw [← key]; ring
  rw [this]
  nlinarith [sin_sq_le_one ((n + 1 / 2) * φ)]

/-- Let $n \in \mathbb{Z}$ and $\psi \in \mathbb{R}$. Then
$$W_n(\cosh\psi) \sinh(\psi/2) = \sinh((n + \tfrac12)\psi).$$
The proof is the same two-step induction as for `Polynomial.Chebyshev.W_real_cos_mul_sin`. -/
theorem W_real_cosh_mul_sinh (ψ : ℝ) (n : ℤ) :
    (W ℝ n).eval (cosh ψ) * sinh (ψ / 2) = sinh ((n + 1 / 2) * ψ) := by
  have hnat : ∀ m : ℕ, (W ℝ m).eval (cosh ψ) * sinh (ψ / 2) = sinh ((m + 1 / 2) * ψ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      match m, ih with
      | 0, _ => simp; ring_nf
      | 1, _ =>
        simp only [Nat.cast_one, W_one, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
        obtain ⟨t, rfl⟩ : ∃ t, ψ = 2 * t := ⟨ψ / 2, by ring⟩
        have h2 : (1 + 1 / 2) * (2 * t) = 3 * t := by ring
        rw [h2, sinh_three_mul, cosh_two_mul, show 2 * t / 2 = t by ring]
        have := cosh_sq t
        linear_combination (2 * sinh t) * this
      | k + 2, ih =>
        have h := W_add_two ℝ k
        push_cast
        rw [h]
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
        have hk1 := ih (k + 1) (by omega)
        have hk := ih k (by omega)
        push_cast at hk1
        have e1 : ((k : ℝ) + 2 + 1 / 2) * ψ = ((k : ℝ) + 1 + 1 / 2) * ψ + ψ := by ring
        have e2 : ((k : ℝ) + 1 / 2) * ψ = ((k : ℝ) + 1 + 1 / 2) * ψ - ψ := by ring
        have e : sinh (((k : ℝ) + 2 + 1 / 2) * ψ) =
            2 * cosh ψ * sinh (((k : ℝ) + 1 + 1 / 2) * ψ) - sinh (((k : ℝ) + 1 / 2) * ψ) := by
          rw [e1, e2, sinh_add, sinh_sub]; ring
        rw [e]
        linear_combination (2 * cosh ψ) * hk1 - hk
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact hnat m
  · rcases m with _ | m
    · simpa using hnat 0
    · have : -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 := by push_cast; ring
      rw [this, W_neg_sub_one, eval_neg, neg_mul, hnat m]
      push_cast
      rw [← sinh_neg]
      ring_nf

end Real

end Polynomial.Chebyshev
