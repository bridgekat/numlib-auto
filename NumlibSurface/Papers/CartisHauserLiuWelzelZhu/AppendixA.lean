/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.ContDiff.Gluing
import Numlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Numlib.Approximation.Interpolation.Hermite
import Numlib.Approximation.Spline.Hermite

/-!
# Cartis, Hauser, Liu, Welzel and Zhu, Appendix A: test functions

Appendix A of [cartis2026efficient] describes the test problems of the experiments. This module
formalizes its mathematical claims: the minimizer of the multidimensional Rosenbrock function
(31); the Hermite conditions (33) at $0$ and $1$ with third derivative $z$, the polynomials $q_z$
of (34) and their members $h_1 = q_{60}$ and $h_3 = q_0$; and the smoothness of the functions
built from them for Example 1: the periodic step $h_2$ (35), the interpolating function $h_4$
(36), the building block $g(x, y) = h_2(x)\,h_4(x, 2/(1 + e^y))$ (37), the quartic barrier $b$
(38), the hairpin turn function (39) and the slalom function (40).

The smoothness proofs glue polynomial pieces with
`contDiffAt_of_eventually_eq_add_pow_mul` of `Numlib.Analysis.Calculus.ContDiff.Gluing`: two
pieces whose difference is $(x - c)^4 Q$ with $Q$ of class $C^3$ glue to a $C^3$ function across
$x = c$. The uniqueness in (34) is the uniqueness of two-point Hermite interpolation,
`Hermite.eq_of_twoPoint_jets`.

## Main definitions

* (31), `CartisHauserLiuWelzelZhu.rosenbrock`: the multidimensional Rosenbrock function.
* (33), `CartisHauserLiuWelzelZhu.eq_33`: the Hermite conditions with parameter $z$.
* (34), `CartisHauserLiuWelzelZhu.hermitePoly`: the polynomial $q_z$.
* §A.4, `CartisHauserLiuWelzelZhu.h1` and `CartisHauserLiuWelzelZhu.h3`: $h_1$ and $h_3$.
* (35), `CartisHauserLiuWelzelZhu.h2`; (36), `CartisHauserLiuWelzelZhu.h4`.
* (37)–(39), `CartisHauserLiuWelzelZhu.g`, `CartisHauserLiuWelzelZhu.b` and
  `CartisHauserLiuWelzelZhu.fHairpin`.
* (40) as printed, `CartisHauserLiuWelzelZhu.eq_40_printed`: the claim that the two printed cases
  agree on $y = 0$, which is false.
* (40), `CartisHauserLiuWelzelZhu.fSlalom`: the corrected slalom function.

## Main results

* (31), `CartisHauserLiuWelzelZhu.eq_31`: the Rosenbrock function is nonnegative and
  $(1, \dots, 1)$ is its unique global minimizer, with value $0$.
* (34), `CartisHauserLiuWelzelZhu.eq_34`: $q_z$ satisfies (33), it is the only polynomial of
  degree at most $7$ that does, and it has degree $7$ for $z \ne 60$.
* §A.4, `CartisHauserLiuWelzelZhu.h1_h3`: $h_1 = q_{60}$ and $h_3 = q_0$.
* (35), `CartisHauserLiuWelzelZhu.eq_35`: $h_2$ is of class $C^3$, with a saddle point of third
  derivative $60$ at each $n + 1/2$.
* (36), `CartisHauserLiuWelzelZhu.eq_36`: $h_4$ is of class $C^3$ on the strip
  $(-1, 1) \times \mathbb{R}$ and interpolates as claimed.
* (37)–(39), `CartisHauserLiuWelzelZhu.eq_37_39`: $b$ is of class $C^3$, and so are $g$ and
  $f_{\mathrm{hairpin}}$ on the strip.
* (40), `CartisHauserLiuWelzelZhu.eq_40_counterexample`: the printed cases disagree at the origin.
* (40), `CartisHauserLiuWelzelZhu.eq_40`: the corrected cases agree on $y = 0$, and the slalom
  function is continuous, and of class $C^3$ off the line $y = 0$.

## Proof outline

Each smoothness claim reduces to a factorization at a seam. For $h_2$, the pieces at
$c = n + 1/2$ differ by $h_1(v) + 1 - h_1(v + 1) = -30 v^4$ with $v = x - c$. For $h_4$, write
$h_3(t) = t^4 P(t)$ and use $1 - h_3(1 + t) = h_3(-t)$. For the slalom function, the copies of $g$
on the two sides of an odd seam $c$ differ, with $u = x - c + 1$ and $w = 2/(1 + e^y)$, by
$$g(u - 2, y) + 2 - g(u, y) = (1 - w)\,\big(h_2(u)\,(h_3(-2v) - h_3(2v)) + 2 h_3(2v)\big),
\qquad v = u - 1,$$
by $h_2(u - 2) = h_2(u) - 2$, and the right-hand side is $v^4$ times a $C^3$ function.

## Implementation notes

* Points of $\mathbb{R}^2$ are pairs `ℝ × ℝ`; a function of two variables is curried, and its
  smoothness is stated for the uncurried function `fun p : ℝ × ℝ ↦ f p.1 p.2`. "Three times
  continuously differentiable on an open set $U$" is `ContDiffOn ℝ 3 f U`.
* The polynomials (34) and $h_1$, $h_3$ are elements of `ℝ[X]`; the conditions (33) use the formal
  derivative `Polynomial.derivative`.
* The function $h_4$ is defined by the polynomial formulas of its outer pieces for all $x$, not
  only on $[-1, 1]$. With this extension $h_4$, $g$ and $f_{\mathrm{hairpin}}$ are of class $C^3$
  on the whole plane (`CartisHauserLiuWelzelZhu.contDiff_h4`,
  `CartisHauserLiuWelzelZhu.contDiff_g`, `CartisHauserLiuWelzelZhu.contDiff_fHairpin`), and the
  periodic copies of $g$ in the slalom function can be compared across their seams.

## Deviations from the source

* (34) (reading): "the lowest-order family" is read as uniqueness among polynomials of degree at
  most $7$; $q_{60} = h_1$ has degree $5$. See `CartisHauserLiuWelzelZhu.eq_34`.
* (36), (37)–(39) (reading): $h_4$, $g$ and $f_{\mathrm{hairpin}}$ are defined for
  $x \in [-1, 1]$; their smoothness is stated on the open strip $(-1, 1) \times \mathbb{R}$. See
  `CartisHauserLiuWelzelZhu.eq_36` and `CartisHauserLiuWelzelZhu.eq_37_39`.
* (40) (correction): the two printed cases disagree by $1$ on $y = 0$, and the first evaluates
  $g$ outside $[-1, 1]$; the first argument of $g$ misses a $-1$. See
  `CartisHauserLiuWelzelZhu.eq_40_counterexample` and `CartisHauserLiuWelzelZhu.eq_40`.

## Not formalized

* (30) and (32): random test instances, with no mathematical claim beyond their construction.
* The claim that the minimizer of $f_{\mathrm{hairpin}}$ is close to $(-0.5, 0)$: not precise.
* The claim that the first derivative of the slalom function is discontinuous along $y = 0$: a
  property of the experiment's function, not used.
* Table 3: memory requirements of the implementations.
-/

open Polynomial Set Filter
open scoped Topology

namespace CartisHauserLiuWelzelZhu

/-! ### The multidimensional Rosenbrock function (31) -/

/-- **Equation (31)** of [cartis2026efficient]. The **multidimensional Rosenbrock function** on
$\mathbb{R}^d$,
$$f(x) = \sum_{i=1}^{d-1} \big[100 (x_i^2 - x_{i+1})^2 + (x_i - 1)^2\big].$$

Coordinates are indexed from $0$: `x : Fin d → ℝ`, and the sum runs over $i < d - 1$. For
$d \le 1$ the sum is empty. -/
noncomputable def rosenbrock (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin (d - 1),
    (100 * (x ⟨i, by omega⟩ ^ 2 - x ⟨i + 1, by omega⟩) ^ 2 + (x ⟨i, by omega⟩ - 1) ^ 2)

/-- The Rosenbrock function is nonnegative. -/
theorem rosenbrock_nonneg (d : ℕ) (x : Fin d → ℝ) : 0 ≤ rosenbrock d x :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- The Rosenbrock function vanishes at $(1, \dots, 1)$. -/
theorem rosenbrock_one (d : ℕ) : rosenbrock d 1 = 0 := by
  simp [rosenbrock]

/-- For $d \ge 2$, the only zero of the Rosenbrock function is $(1, \dots, 1)$. -/
theorem eq_of_rosenbrock_eq_zero {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℝ}
    (hx : rosenbrock d x = 0) : x = 1 := by
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).1 hx
  have hi : ∀ i (hi : i + 1 < d), x ⟨i, by omega⟩ = 1 ∧ x ⟨i, by omega⟩ ^ 2 = x ⟨i + 1, hi⟩ := by
    intro i hi
    have h := hterm ⟨i, by omega⟩ (Finset.mem_univ _)
    have h₁ : (x ⟨i, by omega⟩ ^ 2 - x ⟨i + 1, hi⟩) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x ⟨i, by omega⟩ ^ 2 - x ⟨i + 1, hi⟩), sq_nonneg (x ⟨i, by omega⟩ - 1)]
    have h₂ : (x ⟨i, by omega⟩ - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x ⟨i, by omega⟩ ^ 2 - x ⟨i + 1, hi⟩), sq_nonneg (x ⟨i, by omega⟩ - 1)]
    exact ⟨by linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h₂],
      by linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h₁]⟩
  funext ⟨j, hj⟩
  simp only [Pi.one_apply]
  by_cases hj' : j + 1 < d
  · exact (hi j hj').1
  · obtain ⟨h₁, h₂⟩ := hi (j - 1) (by omega)
    have hj1 : j - 1 + 1 = j := by omega
    simp only [hj1] at h₂
    rw [← h₂, h₁, one_pow]

/-- **Equation (31)** of [cartis2026efficient]. Let $d \ge 2$. The multidimensional Rosenbrock
function $f$ on $\mathbb{R}^d$ is nonnegative, $f(x^*) = 0$ at $x^* = (1, \dots, 1)$, and $x^*$ is
its unique global minimizer: a point $x$ satisfies $f(x) \le f(y)$ for all $y$ if and only if
$x = x^*$.

The point $x^*$ is the constant function `1 : Fin d → ℝ`. -/
theorem eq_31 {d : ℕ} (hd : 2 ≤ d) :
    (∀ x, 0 ≤ rosenbrock d x) ∧ rosenbrock d 1 = 0 ∧
      ∀ x, (∀ y, rosenbrock d x ≤ rosenbrock d y) ↔ x = 1 := by
  refine ⟨rosenbrock_nonneg d, rosenbrock_one d, fun x ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · exact eq_of_rosenbrock_eq_zero hd
      (le_antisymm ((h 1).trans (rosenbrock_one d).le) (rosenbrock_nonneg d x))
  · rintro rfl y
    rw [rosenbrock_one]
    exact rosenbrock_nonneg d y

/-! ### The Hermite conditions (33) and the polynomials (34) -/

/-- **Equation (33)** of [cartis2026efficient]. A real polynomial $q$ satisfies the **conditions
(33)** with parameter $z \in \mathbb{R}$ if
$$q(0) = 0,\ q(1) = 1,\ q'(0) = q'(1) = 0,\ q''(0) = q''(1) = 0,\ q'''(0) = q'''(1) = z.$$

The derivatives are the formal derivatives `Polynomial.derivative`. -/
def eq_33 (z : ℝ) (q : ℝ[X]) : Prop :=
  q.eval 0 = 0 ∧ q.eval 1 = 1 ∧
    (derivative q).eval 0 = 0 ∧ (derivative q).eval 1 = 0 ∧
    (derivative^[2] q).eval 0 = 0 ∧ (derivative^[2] q).eval 1 = 0 ∧
    (derivative^[3] q).eval 0 = z ∧ (derivative^[3] q).eval 1 = z

/-- **Equation (34)** of [cartis2026efficient]. The polynomial
$$q_z(x) = -20x^7 + 70x^6 - 84x^5 + 35x^4 + \frac{z}{6}\big(2x^7 - 7x^6 + 9x^5 - 5x^4 + x^3\big),$$
the solution of the conditions (33) with parameter $z$. -/
noncomputable def hermitePoly (z : ℝ) : ℝ[X] :=
  -20 * X ^ 7 + 70 * X ^ 6 - 84 * X ^ 5 + 35 * X ^ 4 +
    C (z / 6) * (2 * X ^ 7 - 7 * X ^ 6 + 9 * X ^ 5 - 5 * X ^ 4 + X ^ 3)

/-- The values of $q_z$. -/
theorem eval_hermitePoly (z x : ℝ) :
    (hermitePoly z).eval x = -20 * x ^ 7 + 70 * x ^ 6 - 84 * x ^ 5 + 35 * x ^ 4 +
      z / 6 * (2 * x ^ 7 - 7 * x ^ 6 + 9 * x ^ 5 - 5 * x ^ 4 + x ^ 3) := by
  simp [hermitePoly]

/-- The values of $q_z'$. -/
theorem eval_derivative_hermitePoly (z x : ℝ) : (derivative (hermitePoly z)).eval x =
    -140 * x ^ 6 + 420 * x ^ 5 - 420 * x ^ 4 + 140 * x ^ 3 +
      z / 6 * (14 * x ^ 6 - 42 * x ^ 5 + 45 * x ^ 4 - 20 * x ^ 3 + 3 * x ^ 2) := by
  simp [hermitePoly]
  ring

/-- The values of $q_z''$. -/
theorem eval_derivative2_hermitePoly (z x : ℝ) : (derivative^[2] (hermitePoly z)).eval x =
    -840 * x ^ 5 + 2100 * x ^ 4 - 1680 * x ^ 3 + 420 * x ^ 2 +
      z / 6 * (84 * x ^ 5 - 210 * x ^ 4 + 180 * x ^ 3 - 60 * x ^ 2 + 6 * x) := by
  simp [hermitePoly]
  ring

/-- The values of $q_z'''$. -/
theorem eval_derivative3_hermitePoly (z x : ℝ) : (derivative^[3] (hermitePoly z)).eval x =
    -4200 * x ^ 4 + 8400 * x ^ 3 - 5040 * x ^ 2 + 840 * x +
      z / 6 * (420 * x ^ 4 - 840 * x ^ 3 + 540 * x ^ 2 - 120 * x + 6) := by
  simp [hermitePoly]
  ring

/-- The polynomial $q_z$ satisfies the conditions (33) with parameter $z$. -/
theorem eq_33_hermitePoly (z : ℝ) : eq_33 z (hermitePoly z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [eval_hermitePoly, eval_derivative_hermitePoly, eval_derivative2_hermitePoly,
      eval_derivative3_hermitePoly] <;> ring

/-- The polynomial $q_z$ has degree at most $7$. -/
theorem natDegree_hermitePoly_le (z : ℝ) : (hermitePoly z).natDegree ≤ 7 := by
  unfold hermitePoly
  compute_degree

/-- The leading coefficient candidate: the coefficient of $x^7$ in $q_z$ is $-20 + z/3$. -/
theorem coeff_hermitePoly_seven (z : ℝ) : (hermitePoly z).coeff 7 = -20 + z / 3 := by
  simp [hermitePoly, coeff_X_pow]
  ring

/-- **Equation (34)** of [cartis2026efficient]. Let $z \in \mathbb{R}$. The polynomial $q_z$
satisfies the conditions (33) with parameter $z$; every real polynomial of degree at most $7$ that
satisfies them equals $q_z$; and $q_z$ has degree $7$ if $z \ne 60$.

**Reading.** The source calls (34) "the lowest-order family of such polynomials". The eight
conditions (33) determine a polynomial of degree at most $7$ uniquely (two-point Hermite
interpolation), so no polynomial of smaller degree than $q_z$ satisfies them. The degree is $7$
except for $z = 60$, where $q_{60} = h_1$ has degree $5$; the reading "no solution of degree at
most $6$" would be false.

The uniqueness specializes `Hermite.eq_of_twoPoint_jets`. -/
theorem eq_34 (z : ℝ) :
    eq_33 z (hermitePoly z) ∧ (∀ p : ℝ[X], p.natDegree ≤ 7 → eq_33 z p → p = hermitePoly z) ∧
      (z ≠ 60 → (hermitePoly z).natDegree = 7) := by
  refine ⟨eq_33_hermitePoly z, fun p hp h ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := eq_33_hermitePoly z
    refine Hermite.eq_of_twoPoint_jets (p := 3) one_ne_zero hp (natDegree_hermitePoly_le z) ?_ ?_
    · intro j hj
      interval_cases j
      · simp only [Function.iterate_zero, id_eq]; rw [h0, g0]
      · simp only [Function.iterate_one]; rw [h2, g2]
      · rw [h4, g4]
      · rw [h6, g6]
    · intro j hj
      interval_cases j
      · simp only [Function.iterate_zero, id_eq]; rw [h1, g1]
      · simp only [Function.iterate_one]; rw [h3, g3]
      · rw [h5, g5]
      · rw [h7, g7]
  · refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_hermitePoly_le z) ?_
    rw [coeff_hermitePoly_seven]
    intro h
    exact hz (by linarith)

/-- **Appendix A.4** of [cartis2026efficient]. The polynomial $h_1(x) = 6x^5 - 15x^4 + 10x^3$. -/
noncomputable def h1 : ℝ[X] := 6 * X ^ 5 - 15 * X ^ 4 + 10 * X ^ 3

/-- **Appendix A.4** of [cartis2026efficient]. The polynomial
$h_3(x) = -20x^7 + 70x^6 - 84x^5 + 35x^4$. -/
noncomputable def h3 : ℝ[X] := -20 * X ^ 7 + 70 * X ^ 6 - 84 * X ^ 5 + 35 * X ^ 4

/-- The values of $h_1$. -/
@[simp]
theorem eval_h1 (x : ℝ) : h1.eval x = 6 * x ^ 5 - 15 * x ^ 4 + 10 * x ^ 3 := by
  simp [h1]

/-- The values of $h_3$. -/
@[simp]
theorem eval_h3 (x : ℝ) : h3.eval x = -20 * x ^ 7 + 70 * x ^ 6 - 84 * x ^ 5 + 35 * x ^ 4 := by
  simp [h3]

/-- **Appendix A.4** of [cartis2026efficient]. The polynomials $h_1$ and $h_3$ are the members
$h_1 = q_{60}$ and $h_3 = q_0$ of the family (34). -/
theorem h1_h3 : h1 = hermitePoly 60 ∧ h3 = hermitePoly 0 := by
  constructor
  · apply Polynomial.funext
    intro x
    rw [eval_h1, eval_hermitePoly]
    ring
  · apply Polynomial.funext
    intro x
    rw [eval_h3, eval_hermitePoly]
    ring

/-! ### The function $h_2$ of (35) -/

/-- **Equation (35)** of [cartis2026efficient]. The function
$$h_2(x) = h_1\big(x + 1/2 - \lfloor x + 1/2 \rfloor\big) + \lfloor x + 1/2 \rfloor - 1/2,$$
which follows $h_1$ shifted between consecutive points of $\mathbb{Z} + 1/2$. -/
noncomputable def h2 (x : ℝ) : ℝ := h1.eval (x + 1 / 2 - ⌊x + 1 / 2⌋) + ⌊x + 1 / 2⌋ - 1 / 2

/-- For $n \in \mathbb{Z}$, $h_2(x + n) = h_2(x) + n$. -/
theorem h2_add_intCast (x : ℝ) (n : ℤ) : h2 (x + n) = h2 x + n := by
  have hf : ⌊x + n + 1 / 2⌋ = ⌊x + 1 / 2⌋ + n := by
    rw [add_right_comm, Int.floor_add_intCast]
  simp only [h2, hf, Int.cast_add, eval_h1]
  ring

/-- Let $a = n - 1/2$ with $n \in \mathbb{Z}$. On $[a, a + 1]$, $h_2(x) = h_1(x - a) + a$. -/
theorem h2_eq_of_mem_Icc {a : ℝ} {n : ℤ} (ha : a = n - 1 / 2) {x : ℝ} (hx : a ≤ x)
    (hx' : x ≤ a + 1) : h2 x = h1.eval (x - a) + a := by
  subst ha
  rcases hx'.lt_or_eq with hlt | rfl
  · have hf : ⌊x + 1 / 2⌋ = n := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    simp only [h2, hf]
    ring_nf
  · have hf : ⌊(n : ℝ) - 1 / 2 + 1 + 1 / 2⌋ = n + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [h2, hf, eval_h1]
    push_cast
    ring

/-- The function $x \mapsto h_1(x - a)$ is of class $C^3$. -/
theorem contDiff_eval_h1_sub (a : ℝ) : ContDiff ℝ 3 (fun x ↦ h1.eval (x - a)) := by
  simp only [eval_h1]
  fun_prop

/-- The function $h_2$ is of class $C^3$ on $\mathbb{R}$. -/
theorem contDiff_h2 : ContDiff ℝ 3 h2 := by
  refine contDiff_iff_contDiffAt.2 fun x₀ ↦ ?_
  set n := ⌊x₀⌋
  set c : ℝ := n + 1 / 2
  have hn := Int.floor_le x₀
  have hn' := Int.lt_floor_add_one x₀
  have hc : c = n + 1 / 2 := rfl
  refine contDiffAt_of_eventually_eq_add_pow_mul (n := 3) (s := fun x ↦ x - c)
    (L := fun x ↦ h1.eval (x - (c - 1)) + (c - 1)) (Q := fun _ ↦ -30)
    (by fun_prop) ((contDiff_eval_h1_sub _).add contDiff_const).contDiffAt contDiffAt_const ?_ ?_
  · filter_upwards [lt_mem_nhds (show c - 1 < x₀ by linarith)] with x hx hs
    exact h2_eq_of_mem_Icc (n := n) (by ring) hx.le (by linarith)
  · filter_upwards [gt_mem_nhds (show x₀ < c + 1 by linarith)] with x hx hs
    rw [h2_eq_of_mem_Icc (n := n + 1) (a := c) (by push_cast; ring) (by linarith) hx.le]
    simp only [eval_h1]
    ring

/-- At $c = n + 1/2$ the derivatives of $h_2$ of order at most $3$ are those of the right piece
$x \mapsto c + h_1(x - c)$. -/
theorem iteratedDeriv_h2_eq (n : ℤ) {k : ℕ} (hk : k ≤ 3) :
    iteratedDeriv k h2 (n + 1 / 2) = iteratedDeriv k
      (fun x ↦ ((n : ℝ) + 1 / 2) + h1.eval (x - ((n : ℝ) + 1 / 2))) (n + 1 / 2) := by
  set c : ℝ := n + 1 / 2
  have hk' : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici c)
      (contDiff_h2.contDiffAt.of_le hk') (Set.mem_Ici.2 le_rfl),
    ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici c)
      ((contDiff_const.add (contDiff_eval_h1_sub c)).contDiffAt.of_le hk') (Set.mem_Ici.2 le_rfl)]
  have hpiece : ∀ x, c ≤ x → x ≤ c + 1 → h2 x = c + h1.eval (x - c) := fun x hx hx' ↦ by
    rw [h2_eq_of_mem_Icc (n := n + 1) (by push_cast; ring) hx hx', add_comm]
  refine Filter.EventuallyEq.iteratedDerivWithin_eq ?_ (hpiece c le_rfl (by linarith))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (show c < c + 1 by linarith))] with x hx hx'
  exact hpiece x hx hx'.le

/-- For $1 \le k \le 3$ and $n \in \mathbb{Z}$, $h_2^{(k)}(n + 1/2) = h_1^{(k)}(0)$. -/
theorem iteratedDeriv_h2 (n : ℤ) {k : ℕ} (hk₀ : 0 < k) (hk : k ≤ 3) :
    iteratedDeriv k h2 (n + 1 / 2) = (derivative^[k] h1).eval 0 := by
  rw [iteratedDeriv_h2_eq n hk, iteratedDeriv_const_add hk₀, Hermite.iteratedDeriv_eval_sub]
  simp only [sub_self]

/-- **Equation (35)** of [cartis2026efficient]. The function $h_2$ is of class $C^3$ on
$\mathbb{R}$, and for every $n \in \mathbb{Z}$ it has a saddle point at $n + 1/2$ with nonzero
third derivative:
$$h_2'(n + 1/2) = h_2''(n + 1/2) = 0, \qquad h_2'''(n + 1/2) = 60.$$

The pieces of $h_2$ meet at the points $n + 1/2$, where they agree to third order because $h_1$
satisfies (33) with $z = 60$ at both ends. -/
theorem eq_35 : ContDiff ℝ 3 h2 ∧ ∀ n : ℤ, deriv h2 (n + 1 / 2) = 0 ∧
    iteratedDeriv 2 h2 (n + 1 / 2) = 0 ∧ iteratedDeriv 3 h2 (n + 1 / 2) = 60 := by
  refine ⟨contDiff_h2, fun n ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [← iteratedDeriv_one, iteratedDeriv_h2 n one_pos (by norm_num), Function.iterate_one,
      h1_h3.1, eval_derivative_hermitePoly]
    ring
  · rw [iteratedDeriv_h2 n two_pos (by norm_num), h1_h3.1, eval_derivative2_hermitePoly]
    ring
  · rw [iteratedDeriv_h2 n three_pos le_rfl, h1_h3.1, eval_derivative3_hermitePoly]
    ring

/-! ### The function $h_4$ of (36) -/

/-- **Equation (36)** of [cartis2026efficient]. The function
$$h_4(x, y) = \begin{cases} -h_3(2x + 2)(1 - y) + 1, & x < -1/2, \\ y, & -1/2 \le x \le 1/2, \\
h_3(2x - 1)(1 - y) + y, & x > 1/2. \end{cases}$$

The source defines $h_4$ for $x \in [-1, 1]$; here the formulas of the outer pieces are used for
all $x$. -/
noncomputable def h4 (x y : ℝ) : ℝ :=
  if x < -1 / 2 then -h3.eval (2 * x + 2) * (1 - y) + 1
  else if x ≤ 1 / 2 then y else h3.eval (2 * x - 1) * (1 - y) + y

/-- For $|x| \le 1/2$, $h_4(x, y) = y$. -/
theorem h4_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) (y : ℝ) : h4 x y = y := by
  rw [abs_le] at hx
  simp only [h4]
  split_ifs <;> first | rfl | linarith

/-- $h_4(-1, y) = 1$. -/
theorem h4_neg_one (y : ℝ) : h4 (-1) y = 1 := by
  simp only [h4]
  split_ifs <;> norm_num at *

/-- $h_4(1, y) = 1$. -/
theorem h4_one (y : ℝ) : h4 1 y = 1 := by
  simp only [h4]
  split_ifs <;> norm_num at *

/-- $h_4(x, 1) = 1$ for every $x$. -/
theorem h4_apply_one (x : ℝ) : h4 x 1 = 1 := by
  simp only [h4]
  split_ifs <;> ring

/-- The function $h_4$, extended by its polynomial formulas, is of class $C^3$ on
$\mathbb{R}^2$. -/
theorem contDiff_h4 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ h4 p.1 p.2) := by
  refine contDiff_iff_contDiffAt.2 fun p₀ ↦ ?_
  rcases lt_or_ge p₀.1 0 with h₀ | h₀
  · refine contDiffAt_of_eventually_eq_add_pow_mul (n := 3) (s := fun p ↦ p.1 + 1 / 2)
      (L := fun p ↦ -h3.eval (2 * p.1 + 2) * (1 - p.2) + 1)
      (Q := fun p ↦ -16 * (1 - p.2) *
        (35 + 168 * (p.1 + 1 / 2) + 280 * (p.1 + 1 / 2) ^ 2 + 160 * (p.1 + 1 / 2) ^ 3))
      (by fun_prop) (by simp only [eval_h3]; fun_prop) (by fun_prop) ?_ ?_
    · filter_upwards with p hs
      simp only [h4]
      split_ifs with h₁ h₂
      · rfl
      · have : p.1 = -1 / 2 := by linarith
        rw [this, eval_h3]
        ring
      · linarith
    · filter_upwards [(continuous_fst.tendsto p₀).eventually (gt_mem_nhds h₀)] with p hp hs
      simp only [h4]
      split_ifs with h₁ h₂
      · linarith
      · rw [eval_h3]
        ring
      · linarith
  · refine contDiffAt_of_eventually_eq_add_pow_mul (n := 3) (s := fun p ↦ p.1 - 1 / 2)
      (L := fun p ↦ p.2)
      (Q := fun p ↦ 16 * (1 - p.2) *
        (35 - 168 * (p.1 - 1 / 2) + 280 * (p.1 - 1 / 2) ^ 2 - 160 * (p.1 - 1 / 2) ^ 3))
      (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_
    · filter_upwards [(continuous_fst.tendsto p₀).eventually
        (lt_mem_nhds (show (-1 / 2 : ℝ) < p₀.1 by linarith))] with p hp hs
      simp only [h4]
      split_ifs with h₁ h₂
      · linarith
      · rfl
      · linarith
    · filter_upwards with p hs
      simp only [h4]
      split_ifs with h₁ h₂
      · linarith
      · have : p.1 = 1 / 2 := by linarith
        rw [this]
        ring
      · rw [eval_h3]
        ring

/-- **Equation (36)** of [cartis2026efficient]. The function $h_4$ is of class $C^3$ on the strip
$(-1, 1) \times \mathbb{R}$; it interpolates between $h_4(x, y) = y$ for $|x| \le 1/2$ and
$h_4(\pm 1, y) = 1$.

**Reading.** The source defines $h_4$ on $[-1, 1] \times \mathbb{R}$ and calls it three times
continuously differentiable; this is read on the open strip. With the polynomial extension of the
outer pieces, $h_4$ is of class $C^3$ on the whole plane (`CartisHauserLiuWelzelZhu.contDiff_h4`).
-/
theorem eq_36 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ h4 p.1 p.2) (Ioo (-1) 1 ×ˢ univ) ∧
    (∀ x y, |x| ≤ 1 / 2 → h4 x y = y) ∧ ∀ y, h4 (-1) y = 1 ∧ h4 1 y = 1 :=
  ⟨contDiff_h4.contDiffOn, fun _ y hx ↦ h4_of_abs_le hx y, fun y ↦ ⟨h4_neg_one y, h4_one y⟩⟩

/-! ### The functions $g$, $b$ and $f_{\mathrm{hairpin}}$ of (37)–(39) -/

/-- **Equation (37)** of [cartis2026efficient]. The building block
$$g(x, y) = h_2(x)\, h_4\Big(x, \frac{2}{1 + e^y}\Big).$$

The source defines $g$ for $x \in [-1, 1]$; here it is defined for all $x$, with the extended
$h_4$. -/
noncomputable def g (x y : ℝ) : ℝ := h2 x * h4 x (2 / (1 + Real.exp y))

/-- **Equation (38)** of [cartis2026efficient]. The barrier
$$b(x, x_{\min}, x_{\max}) = \begin{cases} (x - x_{\min})^4, & x \le x_{\min}, \\ 0, &
x_{\min} < x < x_{\max}, \\ (x - x_{\max})^4, & x \ge x_{\max}. \end{cases}$$ -/
noncomputable def b (x xmin xmax : ℝ) : ℝ :=
  if x ≤ xmin then (x - xmin) ^ 4 else if x < xmax then 0 else (x - xmax) ^ 4

/-- **Equation (39)** of [cartis2026efficient]. The **hairpin turn function** with slope
$r$,
$$f_{\mathrm{hairpin}}(x, y) = g(x, y) + rx + 50\, b(x, -0.4, 0.5) + 50\, b(y, 0, 5).$$ -/
noncomputable def fHairpin (r x y : ℝ) : ℝ :=
  g x y + r * x + 50 * b x (-0.4) 0.5 + 50 * b y 0 5

/-- The function $g$, with the extended $h_4$, is of class $C^3$ on $\mathbb{R}^2$. -/
theorem contDiff_g : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ g p.1 p.2) := by
  have hw : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ 2 / (1 + Real.exp p.2)) :=
    contDiff_const.div (contDiff_const.add (Real.contDiff_exp.comp contDiff_snd))
      fun p ↦ by positivity
  exact (contDiff_h2.comp contDiff_fst).mul (contDiff_h4.comp (contDiff_fst.prodMk hw))

/-- For $x_{\min} \le x_{\max}$,
$b(x, x_{\min}, x_{\max}) = \max(x_{\min} - x, 0)^4 + \max(x - x_{\max}, 0)^4$. -/
theorem b_eq {xmin xmax : ℝ} (h : xmin ≤ xmax) (x : ℝ) :
    b x xmin xmax = max (xmin - x) 0 ^ 4 + max (x - xmax) 0 ^ 4 := by
  simp only [b]
  split_ifs with h₁ h₂
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

/-- For $x_{\min} \le x_{\max}$, the barrier $x \mapsto b(x, x_{\min}, x_{\max})$ is of class
$C^3$. -/
theorem contDiff_b {xmin xmax : ℝ} (h : xmin ≤ xmax) :
    ContDiff ℝ 3 (fun x ↦ b x xmin xmax) := by
  simp only [b_eq h]
  exact ((contDiff_max_zero_pow 3).comp (contDiff_const.sub contDiff_id)).add
    ((contDiff_max_zero_pow 3).comp (contDiff_id.sub contDiff_const))

/-- The hairpin turn function, with the extended $h_4$, is of class $C^3$ on $\mathbb{R}^2$. -/
theorem contDiff_fHairpin (r : ℝ) : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ fHairpin r p.1 p.2) := by
  have hb₁ := (contDiff_b (xmin := -0.4) (xmax := 0.5) (by norm_num)).comp
    (contDiff_fst (E := ℝ) (F := ℝ))
  have hb₂ := (contDiff_b (xmin := 0) (xmax := 5) (by norm_num)).comp
    (contDiff_snd (E := ℝ) (F := ℝ))
  exact ((contDiff_g.add (contDiff_const.mul contDiff_fst)).add (contDiff_const.mul hb₁)).add
    (contDiff_const.mul hb₂)

/-- **Equations (37)–(39)** of [cartis2026efficient]. For $x_{\min} \le x_{\max}$ the barrier
$x \mapsto b(x, x_{\min}, x_{\max})$ of (38) is of class $C^3$ on $\mathbb{R}$; the function $g$ of
(37) and, for every $r \in \mathbb{R}$, the hairpin turn function $f_{\mathrm{hairpin}}$ of (39)
are of class $C^3$ on the strip $(-1, 1) \times \mathbb{R}$.

**Reading.** The source defines $g$ and $f_{\mathrm{hairpin}}$ for $x \in [-1, 1]$, the domain of
$h_4$; their smoothness is read on the open strip. With the extended $h_4$ both are of class $C^3$
on the whole plane (`CartisHauserLiuWelzelZhu.contDiff_g`,
`CartisHauserLiuWelzelZhu.contDiff_fHairpin`). The source's claim that the minimizer of
$f_{\mathrm{hairpin}}$ is close to $(-0.5, 0)$ is not precise and is not formalized. -/
theorem eq_37_39 :
    (∀ xmin xmax : ℝ, xmin ≤ xmax → ContDiff ℝ 3 (fun x ↦ b x xmin xmax)) ∧
      ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ g p.1 p.2) (Ioo (-1) 1 ×ˢ univ) ∧
      ∀ r, ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ fHairpin r p.1 p.2) (Ioo (-1) 1 ×ˢ univ) :=
  ⟨fun _ _ h ↦ contDiff_b h, contDiff_g.contDiffOn, fun r ↦ (contDiff_fHairpin r).contDiffOn⟩

/-! ### The slalom function (40) -/

/-- On the line $y = 0$, $g(u, 0) = h_2(u)$. -/
theorem g_apply_zero (u : ℝ) : g u 0 = h2 u := by
  simp only [g, Real.exp_zero]
  norm_num [h4_apply_one]

/-- $h_2(1) = 1$. -/
theorem h2_one : h2 1 = 1 := by
  rw [h2_eq_of_mem_Icc (n := 1) (a := 1 / 2) (by norm_num) (by norm_num) (by norm_num), eval_h1]
  norm_num

/-- $h_2(-1) = -1$. -/
theorem h2_neg_one : h2 (-1) = -1 := by
  rw [h2_eq_of_mem_Icc (n := -1) (a := -3 / 2) (by norm_num) (by norm_num) (by norm_num), eval_h1]
  norm_num

/-- **Equation (40)** of [cartis2026efficient] as printed: the claim that the printed slalom
function is well defined, that is, that its two cases agree on the line $y = 0$ where they
overlap: for all $r, x \in \mathbb{R}$,
$$rx + g\Big(x + 1 - 2\Big\lfloor \frac{x+1}{2} \Big\rfloor, 0\Big) +
2\Big\lfloor \frac{x+1}{2} \Big\rfloor = rx + g\Big(x - 2\Big\lfloor \frac{x}{2} \Big\rfloor - 1,
0\Big) + 2\Big\lfloor \frac{x}{2} \Big\rfloor + 1.$$

This proposition is false (`CartisHauserLiuWelzelZhu.eq_40_counterexample`); the corrected slalom
function is `CartisHauserLiuWelzelZhu.fSlalom`. -/
def eq_40_printed : Prop :=
  ∀ r x : ℝ, r * x + (g (x + 1 - 2 * ⌊(x + 1) / 2⌋) 0 + 2 * ⌊(x + 1) / 2⌋) =
    r * x + (g (x - 2 * ⌊x / 2⌋ - 1) 0 + 2 * ⌊x / 2⌋ + 1)

/-- **Equation (40)** of [cartis2026efficient]: the printed cases disagree. At $x = 0$, $y = 0$
the first case is $g(1, 0) = h_2(1) = 1$ and the second is $g(-1, 0) + 1 = h_2(-1) + 1 = 0$, so
`CartisHauserLiuWelzelZhu.eq_40_printed` is false. In general, $h_4(u, 1) = 1$ gives
$g(u, 0) = h_2(u)$, and $h_2(u + 1) = h_2(u) + 1$ makes the first case $rx + h_2(x) + 1$ and the
second $rx + h_2(x)$. -/
theorem eq_40_counterexample : ¬ eq_40_printed := by
  intro h
  have h0 := h 0 0
  have hf₁ : ⌊((0 : ℝ) + 1) / 2⌋ = 0 := by norm_num [Int.floor_eq_iff]
  have hf₂ : ⌊(0 : ℝ) / 2⌋ = 0 := by norm_num
  rw [hf₁, hf₂] at h0
  norm_num [g_apply_zero, h2_one, h2_neg_one] at h0

/-- The periodic continuation of $g$ in $x$ used by the slalom function: the copy of $g$ centred
at the even integers,
$$G(x, y) = g\Big(x - 2\Big\lfloor \frac{x+1}{2} \Big\rfloor, y\Big) +
2\Big\lfloor \frac{x+1}{2} \Big\rfloor,$$
whose first argument lies in $[-1, 1)$. -/
noncomputable def slalomCopy (x y : ℝ) : ℝ := g (x - 2 * ⌊(x + 1) / 2⌋) y + 2 * ⌊(x + 1) / 2⌋

/-- **Equation (40)** of [cartis2026efficient], corrected. The **slalom function** with slope $r$,
$$f_{\mathrm{slalom}}(x, y) = rx + \begin{cases} g\big(x - 2\lfloor \frac{x+1}{2} \rfloor, y\big)
+ 2\lfloor \frac{x+1}{2} \rfloor, & y \le 0, \\ g\big(x - 2\lfloor \frac{x}{2} \rfloor - 1, y\big)
+ 2\lfloor \frac{x}{2} \rfloor + 1, & y > 0. \end{cases}$$

**Correction.** The source prints $x + 1 - 2\lfloor (x+1)/2 \rfloor$ as the first argument of $g$
in the case $y \le 0$. That argument lies in $[0, 2)$, outside the domain $[-1, 1]$ of $g$, and the
printed cases disagree on $y = 0$ (`CartisHauserLiuWelzelZhu.eq_40_counterexample`). The case
$y \le 0$ here is the copy of $g$ centred at the even integers, as the case $y > 0$ is the copy
centred at the odd integers; both arguments of $g$ lie in $[-1, 1)$
(`CartisHauserLiuWelzelZhu.slalom_arg_mem`). The source writes the second case for $y \ge 0$;
the two cases agree on $y = 0$ (`CartisHauserLiuWelzelZhu.eq_40`). -/
noncomputable def fSlalom (r x y : ℝ) : ℝ :=
  r * x + if y ≤ 0 then g (x - 2 * ⌊(x + 1) / 2⌋) y + 2 * ⌊(x + 1) / 2⌋
    else g (x - 2 * ⌊x / 2⌋ - 1) y + 2 * ⌊x / 2⌋ + 1

/-- The slalom function is $rx + G(x, y)$ for $y \le 0$ and $rx + G(x - 1, y) + 1$ for $y > 0$,
with $G$ the periodic continuation `CartisHauserLiuWelzelZhu.slalomCopy`. -/
theorem fSlalom_eq (r x y : ℝ) :
    fSlalom r x y = r * x + if y ≤ 0 then slalomCopy x y else slalomCopy (x - 1) y + 1 := by
  simp only [fSlalom, slalomCopy, sub_add_cancel]
  split_ifs
  · rfl
  · rw [sub_right_comm]

/-- On the line $y = 0$, the periodic continuation of $g$ is $h_2$. -/
theorem slalomCopy_apply_zero (x : ℝ) : slalomCopy x 0 = h2 x := by
  have h := h2_add_intCast x (-(2 * ⌊(x + 1) / 2⌋))
  push_cast at h
  rw [slalomCopy, g_apply_zero, ← sub_eq_add_neg] at *
  linarith

/-- $g(1, y) = 1$. -/
theorem g_one (y : ℝ) : g 1 y = 1 := by
  rw [g, h2_one, h4_one, one_mul]

/-- $g(-1, y) = -1$. -/
theorem g_neg_one (y : ℝ) : g (-1) y = -1 := by
  rw [g, h2_neg_one, h4_neg_one, mul_one]

/-- Let $m \in \mathbb{Z}$. On $[2m - 1, 2m + 1]$ the periodic continuation of $g$ is
$G(x, y) = g(x - 2m, y) + 2m$. -/
theorem slalomCopy_eq_of_mem_Icc (m : ℤ) {x : ℝ} (hx : 2 * m - 1 ≤ x) (hx' : x ≤ 2 * m + 1)
    (y : ℝ) : slalomCopy x y = g (x - 2 * m) y + 2 * m := by
  rcases hx'.lt_or_eq with hlt | rfl
  · have hf : ⌊(x + 1) / 2⌋ = m := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    rw [slalomCopy, hf]
  · have hf : ⌊(2 * (m : ℝ) + 1 + 1) / 2⌋ = m + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [slalomCopy, hf]
    push_cast
    rw [show 2 * (m : ℝ) + 1 - 2 * (m + 1) = -1 by ring, show 2 * (m : ℝ) + 1 - 2 * m = 1 by ring,
      g_one, g_neg_one]
    ring

/-- The factorization at the seams of the slalom function. For $1/2 < u < 3/2$, with
$w = 2/(1 + e^y)$ and $v = u - 1$,
$$g(u - 2, y) + 2 = g(u, y) + v^4 (1 - w)\big(16 h_2(u)(336 v + 320 v^3) + 32(35 - 168 v + 280 v^2
- 160 v^3)\big).$$ -/
theorem g_sub_two_add_two {u : ℝ} (hu : 1 / 2 < u) (hu' : u < 3 / 2) (y : ℝ) :
    g (u - 2) y + 2 = g u y + (u - 1) ^ 4 * ((1 - 2 / (1 + Real.exp y)) *
      (16 * h2 u * (336 * (u - 1) + 320 * (u - 1) ^ 3) +
        32 * (35 - 168 * (u - 1) + 280 * (u - 1) ^ 2 - 160 * (u - 1) ^ 3))) := by
  have h := h2_add_intCast u (-2)
  push_cast at h
  rw [← sub_eq_add_neg] at h
  simp only [g, h, h4]
  split_ifs <;> first | linarith | simp only [eval_h3]; ring

/-- The periodic continuation of $g$ is of class $C^3$ on $\mathbb{R}^2$. -/
theorem contDiff_slalomCopy : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ slalomCopy p.1 p.2) := by
  refine contDiff_iff_contDiffAt.2 fun p₀ ↦ ?_
  set m := ⌊p₀.1 / 2⌋
  set c : ℝ := 2 * m + 1
  have hc : c = 2 * m + 1 := rfl
  have hm := Int.floor_le (p₀.1 / 2)
  have hm' := Int.lt_floor_add_one (p₀.1 / 2)
  have hfst : Continuous (fun p : ℝ × ℝ ↦ p.1) := continuous_fst
  have hL : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ g (p.1 - 2 * m) p.2 + 2 * m) :=
    (contDiff_g.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)).add contDiff_const
  have hR : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ g (p.1 - 2 * (m + 1 : ℤ)) p.2 + 2 * (m + 1 : ℤ)) :=
    (contDiff_g.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)).add contDiff_const
  rcases lt_trichotomy p₀.1 c with h | h | h
  · refine hL.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(hfst.tendsto p₀).eventually (gt_mem_nhds h),
      (hfst.tendsto p₀).eventually (lt_mem_nhds (show c - 2 < p₀.1 by linarith))] with p hp hp'
    exact slalomCopy_eq_of_mem_Icc m (by linarith) hp.le p.2
  · refine contDiffAt_of_eventually_eq_add_pow_mul (n := 3) (s := fun p ↦ p.1 - c)
      (L := fun p ↦ g (p.1 - 2 * m) p.2 + 2 * m)
      (Q := fun p ↦ (1 - 2 / (1 + Real.exp p.2)) *
        (16 * h2 (p.1 - 2 * m) * (336 * (p.1 - c) + 320 * (p.1 - c) ^ 3) +
          32 * (35 - 168 * (p.1 - c) + 280 * (p.1 - c) ^ 2 - 160 * (p.1 - c) ^ 3)))
      (by fun_prop) hL.contDiffAt ?_ ?_ ?_
    · have hw : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ 2 / (1 + Real.exp p.2)) :=
        contDiff_const.div (contDiff_const.add (Real.contDiff_exp.comp contDiff_snd))
          fun p ↦ by positivity
      have hh : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ h2 (p.1 - 2 * m)) :=
        contDiff_h2.comp (contDiff_fst.sub contDiff_const)
      exact ((contDiff_const.sub hw).mul
        ((contDiff_const.mul hh).mul (by fun_prop) |>.add (by fun_prop))).contDiffAt
    · filter_upwards [(hfst.tendsto p₀).eventually
        (lt_mem_nhds (show c - 2 < p₀.1 by linarith))] with p hp hs
      exact slalomCopy_eq_of_mem_Icc m (by linarith) (by linarith) p.2
    · filter_upwards [(hfst.tendsto p₀).eventually
        (lt_mem_nhds (show c - 1 / 2 < p₀.1 by linarith)),
        (hfst.tendsto p₀).eventually (gt_mem_nhds (show p₀.1 < c + 1 / 2 by linarith))]
        with p hp hp' hs
      rw [slalomCopy_eq_of_mem_Icc (m + 1) (by push_cast; linarith) (by push_cast; linarith) p.2]
      have h := g_sub_two_add_two (u := p.1 - 2 * m) (by linarith) (by linarith) p.2
      rw [show p.1 - 2 * m - 1 = p.1 - c by rw [hc]; ring] at h
      push_cast
      rw [show p.1 - 2 * ((m : ℝ) + 1) = p.1 - 2 * m - 2 by ring]
      linarith
  · refine hR.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(hfst.tendsto p₀).eventually (lt_mem_nhds h),
      (hfst.tendsto p₀).eventually (gt_mem_nhds (show p₀.1 < c + 2 by linarith))] with p hp hp'
    exact slalomCopy_eq_of_mem_Icc (m + 1) (by push_cast; linarith) (by push_cast; linarith) p.2

/-- Both arguments of $g$ in the slalom function lie in $[-1, 1)$:
$x - 2\lfloor (x+1)/2 \rfloor \in [-1, 1)$ and $x - 2\lfloor x/2 \rfloor - 1 \in [-1, 1)$. -/
theorem slalom_arg_mem (x : ℝ) :
    x - 2 * ⌊(x + 1) / 2⌋ ∈ Ico (-1 : ℝ) 1 ∧ x - 2 * ⌊x / 2⌋ - 1 ∈ Ico (-1 : ℝ) 1 := by
  have h₁ := Int.floor_le ((x + 1) / 2)
  have h₂ := Int.lt_floor_add_one ((x + 1) / 2)
  have h₃ := Int.floor_le (x / 2)
  have h₄ := Int.lt_floor_add_one (x / 2)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **Equation (40)** of [cartis2026efficient], corrected. Let $r \in \mathbb{R}$. The two cases of
the corrected slalom function agree on the line $y = 0$, where both equal $rx + h_2(x)$; the slalom
function is continuous on $\mathbb{R}^2$; and it is of class $C^3$ on the open set
$\{(x, y) : y \ne 0\}$.

**Correction.** The printed (40) is not well defined: its cases disagree by $1$ on $y = 0$
(`CartisHauserLiuWelzelZhu.eq_40_counterexample`). The statement is about the corrected function
`CartisHauserLiuWelzelZhu.fSlalom`. The source's remark that the first derivative is
discontinuous along $y = 0$ is not formalized.

Away from $y = 0$ the function is $rx$ plus a periodic continuation of $g$. Its pieces meet at
$x \in 2\mathbb{Z} - 1$ for $y < 0$ and at $x \in 2\mathbb{Z}$ for $y > 0$; they agree to third
order there because $h_2(u + 2) = h_2(u) + 2$ and $h_3$ is flat to third order at $0$ and $1$
(`CartisHauserLiuWelzelZhu.g_sub_two_add_two`). -/
theorem eq_40 (r : ℝ) :
    (∀ x : ℝ, r * x + (g (x - 2 * ⌊(x + 1) / 2⌋) 0 + 2 * ⌊(x + 1) / 2⌋) = r * x + h2 x ∧
      r * x + (g (x - 2 * ⌊x / 2⌋ - 1) 0 + 2 * ⌊x / 2⌋ + 1) = r * x + h2 x) ∧
    Continuous (fun p : ℝ × ℝ ↦ fSlalom r p.1 p.2) ∧
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ fSlalom r p.1 p.2) {p | p.2 ≠ 0} := by
  have hC := contDiff_slalomCopy
  have hC' : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ slalomCopy (p.1 - 1) p.2 + 1) :=
    (hC.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)).add contDiff_const
  have h0 : ∀ x, slalomCopy (x - 1) 0 + 1 = h2 x := fun x ↦ by
    have h := h2_add_intCast (x - 1) 1
    push_cast at h
    rw [sub_add_cancel] at h
    rw [slalomCopy_apply_zero, h]
  refine ⟨fun x ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← slalomCopy_apply_zero, slalomCopy]
  · rw [← h0, slalomCopy, sub_add_cancel]
    ring_nf
  · simp only [fSlalom_eq]
    refine continuous_const.mul continuous_fst |>.add ?_
    refine Continuous.if_le hC.continuous hC'.continuous continuous_snd continuous_const ?_
    intro p hp
    rw [hp, slalomCopy_apply_zero, h0]
  · intro p hp
    refine ContDiffAt.contDiffWithinAt ?_
    simp only [fSlalom_eq]
    have hr : ContDiff ℝ 3 (fun q : ℝ × ℝ ↦ r * q.1) := contDiff_const.mul contDiff_fst
    rcases lt_or_gt_of_ne (show p.2 ≠ 0 from hp) with h | h
    · refine (hr.add hC).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto p).eventually (gt_mem_nhds h)] with q hq
      simp [hq.le]
    · refine (hr.add hC').contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto p).eventually (lt_mem_nhds h)] with q hq
      simp [not_le.2 hq]

end CartisHauserLiuWelzelZhu
