/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Monotonicity
import NumlibSurface.Papers.LiuRoostaMINRES.Section03.NonpositiveCurvature

/-!
# Liu and Roosta, Section 3.2: Monotonicity properties

This module formalizes §3.2 of [liu2022minres]. For a real symmetric $A$ and $b \in \mathbb{R}^d$
with grade $g$, as long as the NPC condition (3.3) has not been detected, MINRES has
monotonicity properties like those of CG on positive definite systems: the quantity
$x_k^\top b - x_k^\top A x_k = x_k^\top r_k$ is positive (Theorem 3.8), the quadratic model
$m(x) = \frac12\langle x, Ax\rangle - \langle b, x\rangle$ and the quadratic form
$(x^\star - x)^\top A(x^\star - x)$ of the error decrease, and $\|x_k\|$ and $x_k^\top b$
increase, also along each update segment $x_{k-1} + \omega\tau_k d_k$ (Theorem 3.11). Remarks
3.10 and 3.12 treat the last iteration $k = g$, which depends on whether
$b \in \operatorname{range} A$. The proofs specialize
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Monotonicity`, which rests on the technical lemmas
of Appendix A (`NumlibSurface.Papers.LiuRoostaMINRES.AppendixA`).

## Main definitions

* Remark 3.10, `LiuRoostaMINRES.remark_3_10_ii_printed`: Remark 3.10 (ii) as printed, a false
  proposition.

## Main results

* Theorem 3.8, `LiuRoostaMINRES.theorem_3_8_a`: $x_k^\top b - x_k^\top A x_k > 0$ (3.8a).
* Theorem 3.8, `LiuRoostaMINRES.theorem_3_8_b`: $x_k^\top r_k > x_{k-1}^\top r_k \ge 0$, with
  equality only at $k = 1$ (3.8b).
* Theorem 3.8, `LiuRoostaMINRES.theorem_3_8_c`: $x_k^\top r_{k-1} > x_k^\top r_k > 0$ (3.8c).
* Remark 3.9, `LiuRoostaMINRES.remark_3_9`: for $A \succ 0$,
  $\langle x_k, b\rangle \ge \langle x_k, Ax_k\rangle \ge \frac12\langle x_k, Ax_k\rangle$.
* Remark 3.10, `LiuRoostaMINRES.remark_3_10_i`: for $b \in \operatorname{range} A$,
  $x_g^\top r_{g-1} > x_g^\top r_g = x_{g-1}^\top r_g = 0$.
* Remark 3.10, `LiuRoostaMINRES.remark_3_10_ii_counterexample`: Remark 3.10 (ii) fails as
  printed.
* Remark 3.10, `LiuRoostaMINRES.remark_3_10_ii`: for $b \notin \operatorname{range} A$, MINRES
  stagnates at $g$, and the chain of equal quantities is positive if $g \ge 2$.
* Theorem 3.11, `LiuRoostaMINRES.theorem_3_11_a`, …, `LiuRoostaMINRES.theorem_3_11_g`: the
  monotonicity properties (a)–(g).
* Remark 3.12, `LiuRoostaMINRES.remark_3_12_i`: for $b \in \operatorname{range} A$,
  $\gamma^{(2)}_g \ne 0$, and (a)–(g) hold at $k = g$.
* Remark 3.12, `LiuRoostaMINRES.remark_3_12_ii`: for $b \notin \operatorname{range} A$,
  $m(x_g) = m(x_{g-1})$, $\|x_g\| = \|x_{g-1}\|$ and $\langle x_g, b\rangle =
  \langle x_{g-1}, b\rangle$.

## Conventions

* $m$ is `energyFunctional (Matrix.toEuclideanLin A) b`, with
  $m(x) = \frac12\langle Ax, x\rangle - \langle b, x\rangle$.
* "The NPC condition (3.3) has not been detected in iterations $1, \dots, k$" is
  `MINRES.PosCurvaturePrefix _ b k`.

## Deviations from the source

* **Theorems 3.8, 3.11** (reading). The hypothesis "not detected for $1 \le k < g$" is read as
  "not detected in iterations $1, \dots, k$".
* **Theorem 3.11** (generalization). The statements hold for $1 \le k \le g$; the case $k = g$
  is Remark 3.12 (i).
* **Theorem 3.11 (a)–(b)** (reading). $\|x^\star - x\|_A^2$ is stated as the quadratic form
  $(x^\star - x)^\top A(x^\star - x)$, which can be negative.
* **Remark 3.9** (reading). It is stated for $1 \le k < g$; the cases $k = 0$ and $k = g$ are
  trivial.
* **Remark 3.10 (ii)** (correction). The chain is positive only for $g \ge 2$; see
  `LiuRoostaMINRES.remark_3_10_ii_counterexample`.
* **Remark 3.10 (ii), Remark 3.12 (ii)** (generalization). The detection of (3.3) at $g$ and the
  stagnation $x_g = x_{g-1}$ need no hypothesis on the iterations $1, \dots, g - 1$.

## Not formalized

* **Remark 3.9, the comparison of MINRES and CG directions for $\min_w f(w)$.** It is
  informal.
-/

open scoped RealInnerProductSpace

namespace LiuRoostaMINRES

variable {d : ℕ}

/-! ### Theorem 3.8 -/

/-- **Theorem 3.8, (3.8a)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric,
let $b \in \mathbb{R}^d$ with grade $g$, and let $1 \le k < g$. If the NPC condition (3.3) has not
been detected in iterations $1, \dots, k$, then
$$x_k^\top b - x_k^\top A x_k > 0.$$

**Reading.** The source assumes that (3.3) is not detected for $1 \le k < g$; the hypothesis here
is `MINRES.PosCurvaturePrefix _ b k`, the iterations up to $k$. The same reading applies to (3.8b),
(3.8c) and to Theorem 3.11.

The left side is $x_k^\top r_k$. The proof specializes
`MINRES.PosCurvaturePrefix.inner_iterate_residual_pos`. -/
theorem theorem_3_8_a {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) (hk1 : 1 ≤ k)
    (hk : k < Krylov.grade (Matrix.toEuclideanLin A) b) :
    0 < ⟪MINRES.iterate (Matrix.toEuclideanLin A) b k, b⟫ -
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b k,
        Matrix.toEuclideanLin A (MINRES.iterate (Matrix.toEuclideanLin A) b k)⟫ := by
  have := h.inner_iterate_residual_pos (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hk1 hk
  simpa [inner_sub_right] using this

/-- **Theorem 3.8, (3.8b)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric,
let $b \in \mathbb{R}^d$ with grade $g$, and let $1 \le k < g$. If the NPC condition (3.3) has not
been detected in iterations $1, \dots, k$, then
$$x_k^\top r_k > x_{k-1}^\top r_k \ge 0,$$
and $x_{k-1}^\top r_k = 0$ if and only if $k = 1$.

**Reading.** As in `LiuRoostaMINRES.theorem_3_8_a`, the hypothesis concerns the iterations up to
$k$.

The proof specializes `MINRES.PosCurvaturePrefix.inner_prev_iterate_residual_lt` and
`MINRES.PosCurvaturePrefix.inner_prev_iterate_residual_pos`; at $k = 1$, $x_0 = 0$. -/
theorem theorem_3_8_b {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) (hk1 : 1 ≤ k)
    (hk : k < Krylov.grade (Matrix.toEuclideanLin A) b) :
    ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (k - 1),
        MINRES.residual (Matrix.toEuclideanLin A) b k⟫ <
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b k,
        MINRES.residual (Matrix.toEuclideanLin A) b k⟫ ∧
    0 ≤ ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (k - 1),
        MINRES.residual (Matrix.toEuclideanLin A) b k⟫ ∧
    (⟪MINRES.iterate (Matrix.toEuclideanLin A) b (k - 1),
        MINRES.residual (Matrix.toEuclideanLin A) b k⟫ = 0 ↔ k = 1) := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  have hlt := h.inner_prev_iterate_residual_lt hT hk1 hk
  simp only [RCLike.re_to_real] at hlt
  rcases hk1.eq_or_lt with rfl | hk2
  · have h0 : MINRES.iterate (Matrix.toEuclideanLin A) b (1 - 1) = 0 := by simp [MINRES.iterate]
    rw [h0, inner_zero_left] at hlt ⊢
    exact ⟨hlt, le_rfl, by simp⟩
  · have hpos := h.inner_prev_iterate_residual_pos hT hk2 hk
    simp only [RCLike.re_to_real] at hpos
    exact ⟨hlt, hpos.le, by simp [hpos.ne', show k ≠ 1 by omega]⟩

/-- **Theorem 3.8, (3.8c)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric,
let $b \in \mathbb{R}^d$ with grade $g$, and let $1 \le k < g$. If the NPC condition (3.3) has not
been detected in iterations $1, \dots, k$, then
$$x_k^\top r_{k-1} > x_k^\top r_k > 0.$$

**Reading.** As in `LiuRoostaMINRES.theorem_3_8_a`, the hypothesis concerns the iterations up to
$k$.

The proof specializes `MINRES.PosCurvaturePrefix.inner_iterate_residual_lt` and
`MINRES.PosCurvaturePrefix.inner_iterate_residual_pos`. -/
theorem theorem_3_8_c {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) (hk1 : 1 ≤ k)
    (hk : k < Krylov.grade (Matrix.toEuclideanLin A) b) :
    ⟪MINRES.iterate (Matrix.toEuclideanLin A) b k,
        MINRES.residual (Matrix.toEuclideanLin A) b k⟫ <
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b k,
        MINRES.residual (Matrix.toEuclideanLin A) b (k - 1)⟫ ∧
    0 < ⟪MINRES.iterate (Matrix.toEuclideanLin A) b k,
        MINRES.residual (Matrix.toEuclideanLin A) b k⟫ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  have h1 := h.inner_iterate_residual_lt hT hk1
  have h2 := h.inner_iterate_residual_pos hT hk1 hk
  simp only [RCLike.re_to_real] at h1 h2
  exact ⟨h1, h2⟩

/-- **Remark 3.9** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric positive
definite, let $b \in \mathbb{R}^d$ with grade $g$, and let $1 \le k < g$. Then the MINRES
iterate satisfies
$$\langle x_k, b\rangle \ge \langle x_k, Ax_k\rangle \ge \tfrac12\langle x_k, Ax_k\rangle,$$
which is stronger than the property $\langle x_k, b\rangle \ge \frac12\langle x_k, Ax_k\rangle$
of the CG iterates (`LiuRoostaMINRES.remark_1_4`).

For $A \succ 0$ the NPC condition (3.3) is never detected
(`MINRES.posCurvaturePrefix_iff_inner_apply_pos`), so (3.8a)
(`LiuRoostaMINRES.theorem_3_8_a`) applies; it even gives the strict inequality.

**Reading.** The source speaks of all MINRES iterates; the statement is restricted to
$1 \le k < g$. At $k = 0$ both sides vanish, and at $k = g$ the residual is $0$ because
$b \in \operatorname{range} A$, so $\langle x_g, b\rangle = \langle x_g, Ax_g\rangle$. The second
inequality is the trivial encoding of "stronger". -/
theorem remark_3_9 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k < Krylov.grade (Matrix.toEuclideanLin A) b) :
    ⟪MINRES.iterate (Matrix.toEuclideanLin A) b k,
        Matrix.toEuclideanLin A (MINRES.iterate (Matrix.toEuclideanLin A) b k)⟫ ≤
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b k, b⟫ ∧
    ⟪MINRES.iterate (Matrix.toEuclideanLin A) b k,
        Matrix.toEuclideanLin A (MINRES.iterate (Matrix.toEuclideanLin A) b k)⟫ / 2 ≤
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b k,
        Matrix.toEuclideanLin A (MINRES.iterate (Matrix.toEuclideanLin A) b k)⟫ := by
  have hc := ((Matrix.posDef_iff_isSymmetricCoercive A).1 hA)
  have hpos : ∀ z, 0 ≤ ⟪z, Matrix.toEuclideanLin A z⟫ := fun z => by
    by_cases hz : z = 0
    · simp [hz]
    · have := (LinearMap.isCoercive_iff_forall_pos _).1 hc.isCoercive z hz
      rw [real_inner_comm]
      simpa using this.le
  have hpre : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k :=
    (MINRES.posCurvaturePrefix_iff_inner_apply_pos hc.isSymmetric hk.le).2 fun z _ hz => by
      have := (LinearMap.isCoercive_iff_forall_pos _).1 hc.isCoercive z hz
      rw [real_inner_comm]
      simpa using this
  have := theorem_3_8_a hA.isHermitian hpre hk1 hk
  have h0 := hpos (MINRES.iterate (Matrix.toEuclideanLin A) b k)
  constructor <;> linarith

/-- **Remark 3.10 (i)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric and
let $b \in \operatorname{range} A$, $b \ne 0$, with grade $g$. If the NPC condition (3.3) has not
been detected in all $g$ iterations, then
$$x_g^\top r_{g-1} > x_g^\top r_g = x_{g-1}^\top r_g = 0.$$

Here $r_g = 0$ (`MINRES.residual_grade_eq_zero_iff_mem_range`). The proof specializes
`MINRES.PosCurvaturePrefix.inner_iterate_residual_lt`, which is (3.8c) for $1 \le k \le g$. -/
theorem remark_3_10_i {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} (hb0 : b ≠ 0)
    (hb : b ∈ LinearMap.range (Matrix.toEuclideanLin A))
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b
      (Krylov.grade (Matrix.toEuclideanLin A) b)) :
    ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b),
        MINRES.residual (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b)⟫ <
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b),
        MINRES.residual (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b - 1)⟫ ∧
    ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b),
        MINRES.residual (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b)⟫ =
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b - 1),
        MINRES.residual (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b)⟫ ∧
    ⟪MINRES.iterate (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b - 1),
        MINRES.residual (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b)⟫ = 0 := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  have hr := (MINRES.residual_grade_eq_zero_iff_mem_range hT).2 hb
  have hlt := h.inner_iterate_residual_lt hT (Krylov.grade_pos_of_ne_zero _ b hb0)
  simp only [RCLike.re_to_real] at hlt
  rw [hr] at hlt ⊢
  simpa using hlt

/-- **Remark 3.10 (ii)** of [liu2022minres] as printed, as a proposition: for every $d$, every
symmetric $A \in \mathbb{R}^{d \times d}$ and every $b \notin \operatorname{range} A$ with grade
$g$, if the NPC condition (3.3) has not been detected in iterations $1, \dots, g - 1$, then it
holds at $g$, $\gamma^{(2)}_g = 0$, $\tau_g = 0$, $x_g = x_{g-1}$, $r_g = r_{g-1}$, and
$$x_g^\top b - x_g^\top A x_g = x_g^\top r_g = x_{g-1}^\top r_g = x_g^\top r_{g-1}
= x_{g-1}^\top r_{g-1} > 0.$$

**Correction.** The proposition is false: for $g = 1$ the chain ends with
$x_0^\top r_0 = 0$, since $x_0 = 0$. See `LiuRoostaMINRES.remark_3_10_ii_counterexample`; the
corrected statement is `LiuRoostaMINRES.remark_3_10_ii`. -/
def remark_3_10_ii_printed : Prop :=
  ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)),
    A.IsHermitian → b ∉ LinearMap.range (Matrix.toEuclideanLin A) →
    MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b
      (Krylov.grade (Matrix.toEuclideanLin A) b - 1) →
    MINRES.NonposCurvatureCondition (Matrix.toEuclideanLin A) b
        (Krylov.grade (Matrix.toEuclideanLin A) b) ∧
      MINRES.gamma2 (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b) = 0 ∧
      MINRES.tau (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b) = 0 ∧
      MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b) =
        MINRES.iterate (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b - 1) ∧
      MINRES.residual (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b) =
        MINRES.residual (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b - 1) ∧
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b), b⟫ -
          ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b),
            Matrix.toEuclideanLin A (MINRES.iterate (Matrix.toEuclideanLin A) b
              (Krylov.grade (Matrix.toEuclideanLin A) b))⟫ =
        ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b),
          MINRES.residual (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b)⟫ ∧
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b),
          MINRES.residual (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b)⟫ =
        ⟪MINRES.iterate (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1),
          MINRES.residual (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b)⟫ ∧
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1),
          MINRES.residual (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b)⟫ =
        ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b),
          MINRES.residual (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1)⟫ ∧
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b),
          MINRES.residual (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1)⟫ =
        ⟪MINRES.iterate (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1),
          MINRES.residual (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1)⟫ ∧
      0 < ⟪MINRES.iterate (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1),
          MINRES.residual (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1)⟫

/-- **Remark 3.10 (ii)** of [liu2022minres], counterexample:
`LiuRoostaMINRES.remark_3_10_ii_printed` is false. For $d = 1$, $A = 0$ and $b = 1$, the grade is
$g = 1$ and $b \notin \operatorname{range} A$, but $x_{g-1}^\top r_{g-1} = x_0^\top r_0 = 0$. -/
theorem remark_3_10_ii_counterexample : ¬ remark_3_10_ii_printed := by
  intro h
  set A : Matrix (Fin 1) (Fin 1) ℝ := 0
  set b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hb0 : b ≠ 0 := by simp [b]
  have hb : b ∉ LinearMap.range (Matrix.toEuclideanLin A) := by
    simpa [A] using hb0
  have hg : Krylov.grade (Matrix.toEuclideanLin A) b = 1 :=
    le_antisymm (by simpa using Krylov.grade_le_finrank (Matrix.toEuclideanLin A) b)
      (Krylov.grade_pos_of_ne_zero (Matrix.toEuclideanLin A) b hb0)
  have := (h 1 A b (by simp [A]) hb
    fun i hi1 hi => absurd hi (by rw [hg]; omega)).2.2.2.2.2.2.2.2.2
  simp [hg, MINRES.iterate] at this

/-- **Remark 3.10 (ii)** of [liu2022minres], corrected. Let $A \in \mathbb{R}^{d \times d}$ be
symmetric and let $b \notin \operatorname{range} A$ with grade $g$. Then the NPC condition (3.3)
holds at $g$, $\gamma^{(2)}_g = 0$, $\tau_g = 0$, $x_g = x_{g-1}$, $r_g = r_{g-1}$, and
$$x_g^\top b - x_g^\top A x_g = x_g^\top r_g = x_{g-1}^\top r_g = x_g^\top r_{g-1}
= x_{g-1}^\top r_{g-1}.$$
If moreover $g \ge 2$ and the NPC condition has not been detected in iterations
$1, \dots, g - 1$, these quantities are positive.

**Correction.** The source states the positivity for every $g$; it fails for $g = 1$, where
$x_0 = 0$ (`LiuRoostaMINRES.remark_3_10_ii_counterexample`).

**Generalization.** The source assumes for the whole remark that (3.3) has not been detected in
iterations $1, \dots, g - 1$; only the positivity needs it.

The proof specializes `MINRES.nonposCurvatureCondition_grade_of_not_mem_range`,
`MINRES.gamma2_grade_eq_zero_of_not_mem_range`, `MINRES.tau_grade_eq_zero_of_not_mem_range`,
`MINRES.iterate_grade_eq_of_not_mem_range` and, for $k = g - 1$,
`MINRES.PosCurvaturePrefix.inner_iterate_residual_pos`. -/
theorem remark_3_10_ii {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} (hb : b ∉ LinearMap.range (Matrix.toEuclideanLin A)) :
    MINRES.NonposCurvatureCondition (Matrix.toEuclideanLin A) b
        (Krylov.grade (Matrix.toEuclideanLin A) b) ∧
      MINRES.gamma2 (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b) = 0 ∧
      MINRES.tau (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b) = 0 ∧
      MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b) =
        MINRES.iterate (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b - 1) ∧
      MINRES.residual (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b) =
        MINRES.residual (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b - 1) ∧
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b), b⟫ -
          ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b),
            Matrix.toEuclideanLin A (MINRES.iterate (Matrix.toEuclideanLin A) b
              (Krylov.grade (Matrix.toEuclideanLin A) b))⟫ =
        ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b),
          MINRES.residual (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b)⟫ ∧
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b),
          MINRES.residual (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b)⟫ =
        ⟪MINRES.iterate (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1),
          MINRES.residual (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b)⟫ ∧
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1),
          MINRES.residual (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b)⟫ =
        ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b),
          MINRES.residual (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1)⟫ ∧
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b),
          MINRES.residual (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1)⟫ =
        ⟪MINRES.iterate (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1),
          MINRES.residual (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1)⟫ ∧
      (2 ≤ Krylov.grade (Matrix.toEuclideanLin A) b →
        MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b - 1) →
        0 < ⟪MINRES.iterate (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1),
          MINRES.residual (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1)⟫) := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  have hx := MINRES.iterate_grade_eq_of_not_mem_range hT hb
  have hr := MINRES.residual_grade_eq_of_not_mem_range hT hb
  refine ⟨MINRES.nonposCurvatureCondition_grade_of_not_mem_range hT hb,
    MINRES.gamma2_grade_eq_zero_of_not_mem_range hT hb,
    MINRES.tau_grade_eq_zero_of_not_mem_range hT hb, hx, hr, by simp [inner_sub_right],
    by rw [hx], by rw [hx, hr], by rw [hx], fun hg h => ?_⟩
  simpa using h.inner_iterate_residual_pos hT (by omega) (by omega)

/-! ### Theorem 3.11 -/

/-- **Theorem 3.11 (a)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric,
let $b \in \mathbb{R}^d$ with grade $g$, let $Ax^\star = b$, and let $k \ge 1$. If the NPC
condition (3.3) has not been detected in iterations $1, \dots, k$, then
$$(x^\star - x_k)^\top A(x^\star - x_k) < (x^\star - x_{k-1})^\top A(x^\star - x_{k-1}),$$
that is, $\|x^\star - x_k\|_A$ decreases strictly.

**Reading.** The source writes $\|x\|_A^2 = x^\top Ax$. Since $A$ may be indefinite, the
quadratic form itself is stated. It does not depend on the choice of $x^\star$, but it can be
negative: for $A = \operatorname{diag}(1, -1)$ and $b = (1, 0.9)$ it is $0.19$ at $x_0$ and about
$-0.19$ at $x_1$. Where $A \succeq 0$, strict decrease of the form is strict decrease of
$\|\cdot\|_A$. The hypothesis is read as in `LiuRoostaMINRES.theorem_3_8_a`.

**Generalization.** The source states Theorem 3.11 for $k < g$. The hypothesis implies $k \le g$,
and the case $k = g$ is Remark 3.12 (i). The same applies to (b)–(g).

The proof specializes `MINRES.PosCurvaturePrefix.inner_error_apply_error_lt`. -/
theorem theorem_3_11_a {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) (hk1 : 1 ≤ k)
    {xs : EuclideanSpace ℝ (Fin d)} (hxs : Matrix.toEuclideanLin A xs = b) :
    ⟪xs - MINRES.iterate (Matrix.toEuclideanLin A) b k,
        Matrix.toEuclideanLin A (xs - MINRES.iterate (Matrix.toEuclideanLin A) b k)⟫ <
      ⟪xs - MINRES.iterate (Matrix.toEuclideanLin A) b (k - 1),
        Matrix.toEuclideanLin A (xs - MINRES.iterate (Matrix.toEuclideanLin A) b (k - 1))⟫ := by
  simpa using h.inner_error_apply_error_lt (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hk1 hxs

/-- **Theorem 3.11 (b)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric,
let $b \in \mathbb{R}^d$ with grade $g$, let $Ax^\star = b$, and let $k \ge 1$. If the NPC
condition (3.3) has not been detected in iterations $1, \dots, k$, then
$$\omega \mapsto (x^\star - y(\omega))^\top A(x^\star - y(\omega)), \qquad
y(\omega) = x_{k-1} + \omega\tau_k d_k,$$
is strictly decreasing on $(-\infty, 1]$.

**Reading.** As in `LiuRoostaMINRES.theorem_3_11_a`, $\|x\|_A^2$ is the quadratic form
$x^\top Ax$.

**Generalization.** As in `LiuRoostaMINRES.theorem_3_11_a`, the case $k = g$ is included.

The proof specializes `MINRES.PosCurvaturePrefix.strictAntiOn_inner_error_apply_error`. -/
theorem theorem_3_11_b {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) (hk1 : 1 ≤ k)
    {xs : EuclideanSpace ℝ (Fin d)} (hxs : Matrix.toEuclideanLin A xs = b) :
    StrictAntiOn (fun ω : ℝ =>
      ⟪xs - (MINRES.iterate (Matrix.toEuclideanLin A) b (k - 1) +
          (ω * MINRES.tau (Matrix.toEuclideanLin A) b k) • MINRES.d (Matrix.toEuclideanLin A) b k),
        Matrix.toEuclideanLin A (xs - (MINRES.iterate (Matrix.toEuclideanLin A) b (k - 1) +
          (ω * MINRES.tau (Matrix.toEuclideanLin A) b k) •
            MINRES.d (Matrix.toEuclideanLin A) b k))⟫) (Set.Iic 1) := by
  simpa using h.strictAntiOn_inner_error_apply_error (Matrix.isSymmetric_toEuclideanLin_iff.2 hA)
    hk1 hxs

/-- **Theorem 3.11 (c)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric,
$b \in \mathbb{R}^d$ and $k \ge 1$. If the NPC condition (3.3) has not been detected in
iterations $1, \dots, k$, then
$$m(x_k) < m(x_{k-1}), \qquad m(x) = \tfrac12\langle x, Ax\rangle - \langle b, x\rangle.$$

**Reading.** The hypothesis is read as in `LiuRoostaMINRES.theorem_3_8_a`.

**Generalization.** As in `LiuRoostaMINRES.theorem_3_11_a`, the case $k = g$ is included.

$m$ is `energyFunctional (Matrix.toEuclideanLin A) b`. The proof specializes
`MINRES.PosCurvaturePrefix.energyFunctional_iterate_lt`. -/
theorem theorem_3_11_c {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) (hk1 : 1 ≤ k) :
    energyFunctional (Matrix.toEuclideanLin A) b (MINRES.iterate (Matrix.toEuclideanLin A) b k) <
      energyFunctional (Matrix.toEuclideanLin A) b
        (MINRES.iterate (Matrix.toEuclideanLin A) b (k - 1)) :=
  h.energyFunctional_iterate_lt (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hk1

/-- **Theorem 3.11 (d)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric,
$b \in \mathbb{R}^d$ and $k \ge 1$. If the NPC condition (3.3) has not been detected in
iterations $1, \dots, k$, then
$$\omega \mapsto m(x_{k-1} + \omega\tau_k d_k)$$
is strictly decreasing on $(-\infty, 1]$, where
$m(x) = \frac12\langle x, Ax\rangle - \langle b, x\rangle$.

**Reading.** The hypothesis is read as in `LiuRoostaMINRES.theorem_3_8_a`.

**Generalization.** As in `LiuRoostaMINRES.theorem_3_11_a`, the case $k = g$ is included.

$m$ is `energyFunctional (Matrix.toEuclideanLin A) b`. The proof specializes
`MINRES.PosCurvaturePrefix.strictAntiOn_energyFunctional`. -/
theorem theorem_3_11_d {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) (hk1 : 1 ≤ k) :
    StrictAntiOn (fun ω : ℝ => energyFunctional (Matrix.toEuclideanLin A) b
      (MINRES.iterate (Matrix.toEuclideanLin A) b (k - 1) +
        (ω * MINRES.tau (Matrix.toEuclideanLin A) b k) • MINRES.d (Matrix.toEuclideanLin A) b k))
      (Set.Iic 1) := by
  simpa using h.strictAntiOn_energyFunctional (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hk1

/-- **Theorem 3.11 (e)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric,
$b \in \mathbb{R}^d$ and $k \ge 1$. If the NPC condition (3.3) has not been detected in
iterations $1, \dots, k$, then
$$\|x_k\| > \|x_{k-1}\|.$$

**Reading.** The hypothesis is read as in `LiuRoostaMINRES.theorem_3_8_a`.

**Generalization.** As in `LiuRoostaMINRES.theorem_3_11_a`, the case $k = g$ is included.

The proof specializes `MINRES.PosCurvaturePrefix.norm_iterate_lt`. -/
theorem theorem_3_11_e {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) (hk1 : 1 ≤ k) :
    ‖MINRES.iterate (Matrix.toEuclideanLin A) b (k - 1)‖ <
      ‖MINRES.iterate (Matrix.toEuclideanLin A) b k‖ :=
  h.norm_iterate_lt (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hk1

/-- **Theorem 3.11 (f)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric,
$b \in \mathbb{R}^d$ and $k \ge 1$. If the NPC condition (3.3) has not been detected in
iterations $1, \dots, k$, then
$$\omega \mapsto \|x_{k-1} + \omega\tau_k d_k\|$$
is strictly increasing on $[0, \infty)$.

**Reading.** The hypothesis is read as in `LiuRoostaMINRES.theorem_3_8_a`.

**Generalization.** As in `LiuRoostaMINRES.theorem_3_11_a`, the case $k = g$ is included.

The proof specializes `MINRES.PosCurvaturePrefix.strictMonoOn_norm`. -/
theorem theorem_3_11_f {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) (hk1 : 1 ≤ k) :
    StrictMonoOn (fun ω : ℝ => ‖MINRES.iterate (Matrix.toEuclideanLin A) b (k - 1) +
        (ω * MINRES.tau (Matrix.toEuclideanLin A) b k) • MINRES.d (Matrix.toEuclideanLin A) b k‖)
      (Set.Ici 0) := by
  simpa using h.strictMonoOn_norm (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hk1

/-- **Theorem 3.11 (g)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric,
$b \in \mathbb{R}^d$ and $k \ge 1$. If the NPC condition (3.3) has not been detected in
iterations $1, \dots, k$, then
$$x_k^\top b > x_{k-1}^\top b.$$

**Reading.** The hypothesis is read as in `LiuRoostaMINRES.theorem_3_8_a`.

**Generalization.** As in `LiuRoostaMINRES.theorem_3_11_a`, the case $k = g$ is included.

The proof specializes `MINRES.PosCurvaturePrefix.inner_iterate_rhs_lt`. -/
theorem theorem_3_11_g {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) (hk1 : 1 ≤ k) :
    ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (k - 1), b⟫ <
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b k, b⟫ := by
  simpa using h.inner_iterate_rhs_lt (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hk1

/-- **Remark 3.12 (i)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric and
let $b \in \operatorname{range} A$, $b \ne 0$, with grade $g$. Then $\gamma^{(2)}_g \ne 0$; and if
the NPC condition (3.3) has not been detected in all $g$ iterations, the conclusions of
Theorem 3.11 hold for $k = g$:
* (a) if $Ax^\star = b$, then $(x^\star - x_g)^\top A(x^\star - x_g) <
  (x^\star - x_{g-1})^\top A(x^\star - x_{g-1})$;
* (b) if $Ax^\star = b$, then $\omega \mapsto (x^\star - y(\omega))^\top A(x^\star - y(\omega))$,
  $y(\omega) = x_{g-1} + \omega\tau_g d_g$, is strictly decreasing on $(-\infty, 1]$;
* (c) $m(x_g) < m(x_{g-1})$;
* (d) $\omega \mapsto m(x_{g-1} + \omega\tau_g d_g)$ is strictly decreasing on $(-\infty, 1]$;
* (e) $\|x_g\| > \|x_{g-1}\|$;
* (f) $\omega \mapsto \|x_{g-1} + \omega\tau_g d_g\|$ is strictly increasing on $[0, \infty)$;
* (g) $x_g^\top b > x_{g-1}^\top b$.

$m$ is `energyFunctional (Matrix.toEuclideanLin A) b`. The first claim specializes
`MINRES.residual_grade_eq`; the others are `LiuRoostaMINRES.theorem_3_11_a`, …,
`LiuRoostaMINRES.theorem_3_11_g` at $k = g$. -/
theorem remark_3_12_i {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} (hb0 : b ≠ 0)
    (hb : b ∈ LinearMap.range (Matrix.toEuclideanLin A)) :
    MINRES.gamma2 (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b) ≠ 0 ∧
    (MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b
        (Krylov.grade (Matrix.toEuclideanLin A) b) →
      (∀ xs, Matrix.toEuclideanLin A xs = b →
        ⟪xs - MINRES.iterate (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b),
          Matrix.toEuclideanLin A (xs - MINRES.iterate (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b))⟫ <
        ⟪xs - MINRES.iterate (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1),
          Matrix.toEuclideanLin A (xs - MINRES.iterate (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1))⟫) ∧
      (∀ xs, Matrix.toEuclideanLin A xs = b →
        StrictAntiOn (fun ω : ℝ =>
          ⟪xs - (MINRES.iterate (Matrix.toEuclideanLin A) b
              (Krylov.grade (Matrix.toEuclideanLin A) b - 1) +
            (ω * MINRES.tau (Matrix.toEuclideanLin A) b
              (Krylov.grade (Matrix.toEuclideanLin A) b)) •
              MINRES.d (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b)),
          Matrix.toEuclideanLin A (xs - (MINRES.iterate (Matrix.toEuclideanLin A) b
              (Krylov.grade (Matrix.toEuclideanLin A) b - 1) +
            (ω * MINRES.tau (Matrix.toEuclideanLin A) b
              (Krylov.grade (Matrix.toEuclideanLin A) b)) •
              MINRES.d (Matrix.toEuclideanLin A) b
                (Krylov.grade (Matrix.toEuclideanLin A) b)))⟫) (Set.Iic 1)) ∧
      energyFunctional (Matrix.toEuclideanLin A) b
          (MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b)) <
        energyFunctional (Matrix.toEuclideanLin A) b
          (MINRES.iterate (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1)) ∧
      StrictAntiOn (fun ω : ℝ => energyFunctional (Matrix.toEuclideanLin A) b
        (MINRES.iterate (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1) +
          (ω * MINRES.tau (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b)) •
            MINRES.d (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b)))
        (Set.Iic 1) ∧
      ‖MINRES.iterate (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b - 1)‖ <
        ‖MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b)‖ ∧
      StrictMonoOn (fun ω : ℝ => ‖MINRES.iterate (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1) +
          (ω * MINRES.tau (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b)) •
            MINRES.d (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b)‖)
        (Set.Ici 0) ∧
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b - 1), b⟫ <
        ⟪MINRES.iterate (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b), b⟫) := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  have hg := Krylov.grade_pos_of_ne_zero (Matrix.toEuclideanLin A) b hb0
  refine ⟨(MINRES.residual_grade_eq hT hb0).2 hb, fun h => ⟨fun xs hxs => ?_, fun xs hxs => ?_,
    theorem_3_11_c hA h hg, theorem_3_11_d hA h hg, theorem_3_11_e hA h hg,
    theorem_3_11_f hA h hg, theorem_3_11_g hA h hg⟩⟩
  · exact theorem_3_11_a hA h hg hxs
  · exact theorem_3_11_b hA h hg hxs

/-- **Remark 3.12 (ii)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric and
let $b \notin \operatorname{range} A$ with grade $g$. Then $\gamma^{(2)}_g = 0$, $\tau_g = 0$,
$x_g = x_{g-1}$, the NPC condition (3.3) holds at $g$, and
$$m(x_g) = m(x_{g-1}), \qquad \|x_g\| = \|x_{g-1}\|, \qquad
\langle x_g, b\rangle = \langle x_{g-1}, b\rangle,$$
where $m(x) = \frac12\langle x, Ax\rangle - \langle b, x\rangle$.

**Generalization.** The source assumes that (3.3) has not been detected in iterations
$1, \dots, g - 1$; no such hypothesis is needed.

$m$ is `energyFunctional (Matrix.toEuclideanLin A) b`. The proof specializes
`MINRES.gamma2_grade_eq_zero_of_not_mem_range`, `MINRES.tau_grade_eq_zero_of_not_mem_range`,
`MINRES.iterate_grade_eq_of_not_mem_range` and
`MINRES.nonposCurvatureCondition_grade_of_not_mem_range`. -/
theorem remark_3_12_ii {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} (hb : b ∉ LinearMap.range (Matrix.toEuclideanLin A)) :
    MINRES.gamma2 (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b) = 0 ∧
      MINRES.tau (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b) = 0 ∧
      MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b) =
        MINRES.iterate (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b - 1) ∧
      MINRES.NonposCurvatureCondition (Matrix.toEuclideanLin A) b
        (Krylov.grade (Matrix.toEuclideanLin A) b) ∧
      energyFunctional (Matrix.toEuclideanLin A) b
          (MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b)) =
        energyFunctional (Matrix.toEuclideanLin A) b
          (MINRES.iterate (Matrix.toEuclideanLin A) b
            (Krylov.grade (Matrix.toEuclideanLin A) b - 1)) ∧
      ‖MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b)‖ =
        ‖MINRES.iterate (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b - 1)‖ ∧
      ⟪MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b), b⟫ =
        ⟪MINRES.iterate (Matrix.toEuclideanLin A) b
          (Krylov.grade (Matrix.toEuclideanLin A) b - 1), b⟫ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  have hx := MINRES.iterate_grade_eq_of_not_mem_range hT hb
  exact ⟨MINRES.gamma2_grade_eq_zero_of_not_mem_range hT hb,
    MINRES.tau_grade_eq_zero_of_not_mem_range hT hb, hx,
    MINRES.nonposCurvatureCondition_grade_of_not_mem_range hT hb, by rw [hx], by rw [hx],
    by rw [hx]⟩

end LiuRoostaMINRES
