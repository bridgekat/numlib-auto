/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Monotonicity
import NumlibSurface.Papers.LiuRoostaMINRES.Section03.NonpositiveCurvature

/-!
# Liu and Roosta, Appendix A: Technical lemmas

This module formalizes Appendix A of [liu2022minres]. Lemma A.1 collects the signs of the MINRES
scalars as long as the NPC condition (3.3) has not been detected: $\alpha_k, \beta_k > 0$,
$0 \le s_k < 1$, $c_k \ne 0$, the alternating signs of $c_i$, $\gamma^{(1)}_k$ and $\tau_k$, the
positivity of $\gamma^{(2)}_k$, $\delta^{(2)}_k$, $\epsilon_k$, and
$\operatorname{span}\{r_0, \dots, r_{k-1}\} = \mathcal{K}_k(A, b)$. Remark A.2 characterizes
$\gamma^{(2)}_g \ne 0$ by $b \in \operatorname{range} A$. Lemma A.4 expands the direction $d_k$ in
the Lanczos basis with the minors $q_{(k,l)}$ of Theorem 3.7, and Lemmas A.3 and A.5–A.8 give
the signs of the inner products of $v_{k-i}$, $d_k$, $r_{k-j}$, $x_{k-j}$ and $b$ that the proofs
of Theorems 3.8 and 3.11 use. The proofs specialize
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.NonpositiveCurvature`,
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Hermitian`,
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Minors` and
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Monotonicity`.

## Main definitions

* Lemma A.1, `LiuRoostaMINRES.lemma_A_1_d_printed`: (A.1d) as printed, a false proposition.

## Main results

* Lemma A.1, `LiuRoostaMINRES.lemma_A_1_a`: $\alpha_k > 0$ and $\beta_k > 0$.
* Lemma A.1, `LiuRoostaMINRES.lemma_A_1_b`: $1 > s_k \ge 0$ and $1 \ge |c_k| > 0$.
* Lemma A.1, `LiuRoostaMINRES.lemma_A_1_c`: the alternating signs (A.1c).
* Lemma A.1, `LiuRoostaMINRES.lemma_A_1_d_counterexample`: (A.1d) fails as printed.
* Lemma A.1, `LiuRoostaMINRES.lemma_A_1_d`: $\gamma^{(2)}_k > 0$, $\delta^{(2)}_k > 0$ for
  $k \ge 2$, $\epsilon_k > 0$ for $k \ge 3$.
* Lemma A.1, `LiuRoostaMINRES.lemma_A_1_e`: the residuals span the Krylov space.
* Remark A.2, `LiuRoostaMINRES.remark_A_2`: $\gamma^{(2)}_g \ne 0 \iff r_g = 0 \iff
  b \in \operatorname{range} A$.
* Lemma A.3, `LiuRoostaMINRES.lemma_A_3`: $(-1)^i\tau_k v_{k-i}^\top r_{k-j} > 0$.
* Lemma A.4, `LiuRoostaMINRES.lemma_A_4`: $d_k = \sum_l (-1)^l q_{(k,l)} v_{k-l} /
  \prod_m \gamma^{(2)}_{k-l+m}$.
* Lemma A.5, `LiuRoostaMINRES.lemma_A_5`: $\tau_k d_k^\top r_{k-j} > 0$.
* Lemma A.6, `LiuRoostaMINRES.lemma_A_6`: $(-1)^i\tau_k\tau_{k-j}d_{k-j}^\top v_{k-i} > 0$.
* Lemma A.7, `LiuRoostaMINRES.lemma_A_7`: $\tau_k d_k^\top x_{k-j} > 0$.
* Lemma A.8, `LiuRoostaMINRES.lemma_A_8`: $\tau_k d_k^\top b > 0$.

## Conventions

* "The NPC condition (3.3) has not been detected in iterations $1, \dots, k$" is
  `MINRES.PosCurvaturePrefix _ b k`.

## Deviations from the source

* **Lemma A.1** (reading). The hypothesis "not detected for $1 \le k \le g$" is read as "not
  detected in iterations $1, \dots, k$".
* **Lemma A.1, (A.1b), (A.1e)** (generalization). The case $k = 0$ is included.
* **Lemma A.1, (A.1b)** (typo). $|c_t|$ is read as $|c_k|$.
* **Lemma A.1, (A.1d)** (correction). $\delta^{(2)}_k > 0$ only for $k \ge 2$ and
  $\epsilon_k > 0$ only for $k \ge 3$; see `LiuRoostaMINRES.lemma_A_1_d_counterexample`.
* **Lemmas A.3, A.5–A.8** (reading). The hypothesis "not detected for $1 \le k < g$", and for
  $k = g$ "not detected in all $g$ iterations and $\gamma^{(2)}_g \ne 0$", is read as "not
  detected in iterations $1, \dots, k$"; one statement covers $1 \le k \le g$.

## Not formalized

* **Displays (A.2)–(A.9).** They are steps of the proof of (3.7) in the proof of Theorem 3.7;
  (3.7) itself is `LiuRoostaMINRES.eq_3_7`.
-/

open scoped RealInnerProductSpace

namespace LiuRoostaMINRES

variable {d : ℕ}

/-- **Lemma A.1, (A.1a)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric
and $b \in \mathbb{R}^d$, and let $k \ge 1$. If the NPC condition (3.3) has not been detected in
iterations $1, \dots, k$, then
$$\alpha_k > 0, \qquad \beta_k > 0.$$

**Reading.** The source assumes that (3.3) is not detected for $1 \le k \le g$; the hypothesis
here is `MINRES.PosCurvaturePrefix _ b k`, which implies $k \le g$. The same reading applies to
(A.1b)–(A.1e).

The proof specializes `MINRES.PosCurvaturePrefix.alpha_pos`. -/
theorem lemma_A_1_a {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) (hk1 : 1 ≤ k) :
    0 < MINRES.alpha (Matrix.toEuclideanLin A) b k ∧
      0 < MINRES.beta (Matrix.toEuclideanLin A) b k :=
  h.alpha_pos (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hk1 le_rfl

/-- **Lemma A.1, (A.1b)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ and
$b \in \mathbb{R}^d$. If the NPC condition (3.3) has not been detected in iterations
$1, \dots, k$, then
$$1 > s_k \ge 0, \qquad 1 \ge |c_k| > 0.$$

**Typo.** The source prints $|c_t|$; it is read as $|c_k|$.

**Generalization.** The source states Lemma A.1 for $1 \le k \le g$; the case $k = 0$
($s_0 = 0$, $c_0 = -1$) is included.

No symmetry of $A$ is used. The proof
specializes `MINRES.PosCurvaturePrefix.s_lt_one`, `MINRES.PosCurvaturePrefix.c_ne_zero`,
`MINRES.qr.s_nonneg` and `MINRES.qr.norm_c_le_one`. -/
theorem lemma_A_1_b {A : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) :
    MINRES.s (Matrix.toEuclideanLin A) b k < 1 ∧ 0 ≤ MINRES.s (Matrix.toEuclideanLin A) b k ∧
      |MINRES.c (Matrix.toEuclideanLin A) b k| ≤ 1 ∧ 0 < |MINRES.c (Matrix.toEuclideanLin A) b k| :=
  ⟨h.s_lt_one le_rfl, MINRES.qr.s_nonneg _ _ k (MINRES.beta_nonneg _ b _),
    by simpa using MINRES.qr.norm_c_le_one (𝕜 := ℝ) _ _ k,
    abs_pos.2 (h.c_ne_zero le_rfl)⟩

/-- **Lemma A.1, (A.1c)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$,
$b \in \mathbb{R}^d$ and $k \ge 1$. If the NPC condition (3.3) has not been detected in
iterations $1, \dots, k$, then for $0 \le i \le k$,
$$(-1)^{k-i}c_i\gamma^{(1)}_k > 0, \qquad (-1)^{k-i}c_i\tau_k > 0, \qquad
(-1)^{k-i}c_ic_k > 0.$$

No symmetry of $A$ is used. The proof specializes `MINRES.PosCurvaturePrefix.sign_pattern_mul`. -/
theorem lemma_A_1_c {A : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) (hk1 : 1 ≤ k) {i : ℕ}
    (hik : i ≤ k) :
    0 < (-1) ^ (k - i) * MINRES.c (Matrix.toEuclideanLin A) b i *
        MINRES.gamma1 (Matrix.toEuclideanLin A) b k ∧
      0 < (-1) ^ (k - i) * MINRES.c (Matrix.toEuclideanLin A) b i *
        MINRES.tau (Matrix.toEuclideanLin A) b k ∧
      0 < (-1) ^ (k - i) * MINRES.c (Matrix.toEuclideanLin A) b i *
        MINRES.c (Matrix.toEuclideanLin A) b k :=
  h.sign_pattern_mul hik hk1 le_rfl

/-- **Lemma A.1, (A.1d)** of [liu2022minres] as printed, as a proposition: for every $d$, every
symmetric $A \in \mathbb{R}^{d \times d}$ and every $b \ne 0$ with grade $g$, if the NPC condition
(3.3) has not been detected in iterations $1, \dots, g$, then for every $1 \le k \le g$
$$\gamma^{(2)}_k > 0, \qquad \delta^{(2)}_k > 0, \qquad \epsilon_k > 0.$$

**Correction.** The proposition is false: $\delta^{(2)}_1 = 0$ and $\epsilon_1 = \epsilon_2 = 0$
always. See `LiuRoostaMINRES.lemma_A_1_d_counterexample`; the corrected statement is
`LiuRoostaMINRES.lemma_A_1_d`. -/
def lemma_A_1_d_printed : Prop :=
  ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (k : ℕ),
    A.IsHermitian → b ≠ 0 →
    MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b
      (Krylov.grade (Matrix.toEuclideanLin A) b) →
    1 ≤ k → k ≤ Krylov.grade (Matrix.toEuclideanLin A) b →
      0 < MINRES.gamma2 (Matrix.toEuclideanLin A) b k ∧
        0 < MINRES.delta2 (Matrix.toEuclideanLin A) b k ∧
        0 < MINRES.epsilon (Matrix.toEuclideanLin A) b k

/-- **Lemma A.1, (A.1d)** of [liu2022minres], counterexample:
`LiuRoostaMINRES.lemma_A_1_d_printed` is false. For $d = 1$, $A = 1$, $b = 1$ and $k = 1$, the
grade is $g = 1$ and the NPC condition is not detected at $k = g = 1$
($c_0\gamma^{(1)}_1 = -\alpha_1 = -1 < 0$), but $\delta^{(2)}_1 = 0$. -/
theorem lemma_A_1_d_counterexample : ¬ lemma_A_1_d_printed := by
  intro h
  set A : Matrix (Fin 1) (Fin 1) ℝ := 1
  set b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hb : b ≠ 0 := by simp [b]
  have hT : (Matrix.toEuclideanLin A).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.2 Matrix.isHermitian_one
  have hg : Krylov.grade (Matrix.toEuclideanLin A) b = 1 :=
    le_antisymm (by simpa using Krylov.grade_le_finrank (Matrix.toEuclideanLin A) b)
      (Krylov.grade_pos_of_ne_zero (Matrix.toEuclideanLin A) b hb)
  have hpre : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b
      (Krylov.grade (Matrix.toEuclideanLin A) b) :=
    (MINRES.posCurvaturePrefix_iff_inner_apply_pos hT le_rfl).2 fun z _ hz => by
      simpa [A] using real_inner_self_pos.2 hz
  have := (h 1 A b 1 Matrix.isHermitian_one hb hpre le_rfl hg.ge).2.1
  simp [MINRES.qr.delta2_one] at this

/-- **Lemma A.1, (A.1d)** of [liu2022minres], corrected. Let $A \in \mathbb{R}^{d \times d}$ be
symmetric, $b \in \mathbb{R}^d$ and $k \ge 1$. If the NPC condition (3.3) has not been detected
in iterations $1, \dots, k$, then
$$\gamma^{(2)}_k > 0; \qquad \delta^{(2)}_k > 0 \text{ if } k \ge 2; \qquad
\epsilon_k > 0 \text{ if } k \ge 3.$$

**Correction.** The source states all three inequalities for every $1 \le k \le g$. But
$\delta^{(2)}_1 = 0$ and $\epsilon_1 = \epsilon_2 = 0$ always
(`LiuRoostaMINRES.lemma_A_1_d_counterexample`). The ranges here are those of the proof in the
source.

The proof specializes `MINRES.PosCurvaturePrefix.gamma2_pos`,
`MINRES.PosCurvaturePrefix.delta2_pos` and `MINRES.PosCurvaturePrefix.epsilon_pos`. -/
theorem lemma_A_1_d {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) (hk1 : 1 ≤ k) :
    0 < MINRES.gamma2 (Matrix.toEuclideanLin A) b k ∧
      (2 ≤ k → 0 < MINRES.delta2 (Matrix.toEuclideanLin A) b k) ∧
      (3 ≤ k → 0 < MINRES.epsilon (Matrix.toEuclideanLin A) b k) :=
  ⟨h.gamma2_pos hk1 le_rfl,
    fun hk2 => h.delta2_pos (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hk2 le_rfl,
    fun hk3 => h.epsilon_pos hk3 le_rfl⟩

/-- **Lemma A.1, (A.1e)** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric
and $b \in \mathbb{R}^d$. If the NPC condition (3.3) has not been detected in iterations
$1, \dots, k$, then
$$\operatorname{span}\{r_0, \dots, r_{k-1}\} = \mathcal{K}_k(A, b).$$

**Generalization.** The source states Lemma A.1 for $1 \le k \le g$; the case $k = 0$, where
both sides are $\{0\}$, is included.

The proof specializes `MINRES.PosCurvaturePrefix.span_residual_eq`. -/
theorem lemma_A_1_e {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) :
    Submodule.span ℝ (Set.range fun i : Fin k => MINRES.residual (Matrix.toEuclideanLin A) b i) =
      Krylov.subspace (Matrix.toEuclideanLin A) b k :=
  h.span_residual_eq (Matrix.isSymmetric_toEuclideanLin_iff.2 hA)

/-- **Remark A.2** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric and
$b \in \mathbb{R}^d$ with $b \ne 0$ and grade $g$. Then $\beta_{g+1} = 0$, and
$$\gamma^{(2)}_g \ne 0 \iff r_g = 0 \iff b \in \operatorname{range} A.$$

The proof specializes `MINRES.beta_grade_add_one`, `MINRES.residual_grade_eq` and
`MINRES.residual_grade_eq_zero_iff_mem_range`. -/
theorem remark_A_2 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} (hb : b ≠ 0) :
    MINRES.beta (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b + 1) = 0 ∧
      (MINRES.gamma2 (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b) ≠ 0 ↔
        MINRES.residual (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b) =
          0) ∧
      (MINRES.residual (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b) = 0 ↔
        b ∈ LinearMap.range (Matrix.toEuclideanLin A)) := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  have h1 := MINRES.residual_grade_eq hT hb
  have h2 := MINRES.residual_grade_eq_zero_iff_mem_range (b := b) hT
  exact ⟨MINRES.beta_grade_add_one _ b, h1.trans h2.symm, h2⟩

/-- **Lemma A.3** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric and
$b \in \mathbb{R}^d$ with grade $g$. If the NPC condition (3.3) has not been detected in iterations
$1, \dots, k$, then for $0 \le i < k$ and $0 \le j \le i + 1$, with $j \ge 1$ if $k = g$,
$$(-1)^i\tau_k v_{k-i}^\top r_{k-j} > 0.$$

**Reading.** The source assumes that (3.3) is not detected for $1 \le k < g$ and states the
inequality for $k < g$; it adds ("Furthermore") the case $k = g$, $1 \le j \le i + 1$, if
$\gamma^{(2)}_g \ne 0$ and (3.3) is not detected in all $g$ iterations. Here the hypothesis is
`MINRES.PosCurvaturePrefix _ b k`, which implies $k \le g$ and, at $k = g$, $\gamma^{(2)}_g \ne 0$
(`LiuRoostaMINRES.lemma_A_1_d`); one statement covers both cases. The same reading applies to
Lemmas A.5–A.8.

The proof specializes `MINRES.PosCurvaturePrefix.inner_v_residual_pos`. -/
theorem lemma_A_3 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) {i j : ℕ} (hi : i < k)
    (hj : j ≤ i + 1) (hjg : k = Krylov.grade (Matrix.toEuclideanLin A) b → 1 ≤ j) :
    0 < (-1) ^ i * MINRES.tau (Matrix.toEuclideanLin A) b k *
      ⟪MINRES.v (Matrix.toEuclideanLin A) b (k - i),
        MINRES.residual (Matrix.toEuclideanLin A) b (k - j)⟫ := by
  simpa using h.inner_v_residual_pos (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hi hj hjg

/-- **Lemma A.4** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ and $b \in \mathbb{R}^d$
with grade $g$, and let $1 \le k \le g$, with $\gamma^{(2)}_g \ne 0$ if $k = g$. Then
$$d_k = \sum_{l=0}^{k-1}\frac{(-1)^l q_{(k,l)}}{\prod_{m=0}^{l}\gamma^{(2)}_{k-l+m}}\,v_{k-l},$$
with $q_{(k,0)} = 1$.

The direction $d_k$ is `MINRES.d`, and the minor
$q_{(k,l)}$ is `MINRES.q`. The denominators are positive for $k < g$
(`MINRES.gamma2_pos_of_lt_grade`). No symmetry of $A$ is used. The proof specializes
`MINRES.d_eq_sum`, which needs only $\gamma^{(2)}_j \ne 0$ for $1 \le j \le k$. -/
theorem lemma_A_4 (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Krylov.grade (Matrix.toEuclideanLin A) b)
    (hg : k = Krylov.grade (Matrix.toEuclideanLin A) b →
      MINRES.gamma2 (Matrix.toEuclideanLin A) b k ≠ 0) :
    MINRES.d (Matrix.toEuclideanLin A) b k =
      ∑ l ∈ Finset.range k, ((-1) ^ l * MINRES.q (Matrix.toEuclideanLin A) b k l /
        ∏ m ∈ Finset.range (l + 1), MINRES.gamma2 (Matrix.toEuclideanLin A) b (k - l + m)) •
          MINRES.v (Matrix.toEuclideanLin A) b (k - l) := by
  have h := MINRES.d_eq_sum (Matrix.toEuclideanLin A) b (k := k) fun j hj1 hj => by
    rcases hj.lt_or_eq with hj | rfl
    · exact (MINRES.gamma2_pos_of_lt_grade hj1 (hj.trans_le hk)).ne'
    · rcases hk.lt_or_eq with hk' | hk'
      · exact (MINRES.gamma2_pos_of_lt_grade hj1 hk').ne'
      · exact hg hk'
  simpa using h

/-- **Lemma A.5** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric and
$b \in \mathbb{R}^d$ with grade $g$. If the NPC condition (3.3) has not been detected in iterations
$1, \dots, k$, then for $0 \le j < k$, with $j \ge 1$ if $k = g$,
$$\tau_k d_k^\top r_{k-j} > 0.$$

**Reading.** As in `LiuRoostaMINRES.lemma_A_3`, the hypothesis is
`MINRES.PosCurvaturePrefix _ b k`, and one statement covers $k < g$ and the case $k = g$ of the
source.

The proof specializes `MINRES.PosCurvaturePrefix.inner_d_residual_pos`. -/
theorem lemma_A_5 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) {j : ℕ} (hj : j < k)
    (hjg : k = Krylov.grade (Matrix.toEuclideanLin A) b → 1 ≤ j) :
    0 < MINRES.tau (Matrix.toEuclideanLin A) b k *
      ⟪MINRES.d (Matrix.toEuclideanLin A) b k,
        MINRES.residual (Matrix.toEuclideanLin A) b (k - j)⟫ := by
  simpa using h.inner_d_residual_pos (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) (by omega)
    hj.le hjg

/-- **Lemma A.6** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric and
$b \in \mathbb{R}^d$. If the NPC condition (3.3) has not been detected in iterations
$1, \dots, k$, then for $0 \le j \le i < k$,
$$(-1)^i\tau_k\tau_{k-j}d_{k-j}^\top v_{k-i} > 0.$$

**Reading.** As in `LiuRoostaMINRES.lemma_A_3`, the hypothesis is
`MINRES.PosCurvaturePrefix _ b k`, and one statement covers $k < g$ and the case $k = g$ of the
source.

The proof specializes `MINRES.PosCurvaturePrefix.inner_d_v_pos`. -/
theorem lemma_A_6 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) {i j : ℕ} (hji : j ≤ i)
    (hi : i < k) :
    0 < (-1) ^ i * MINRES.tau (Matrix.toEuclideanLin A) b k *
      MINRES.tau (Matrix.toEuclideanLin A) b (k - j) *
      ⟪MINRES.d (Matrix.toEuclideanLin A) b (k - j),
        MINRES.v (Matrix.toEuclideanLin A) b (k - i)⟫ := by
  simpa using h.inner_d_v_pos (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hji hi

/-- **Lemma A.7** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric and
$b \in \mathbb{R}^d$. If the NPC condition (3.3) has not been detected in iterations
$1, \dots, k$, then for $0 \le j < k$,
$$\tau_k d_k^\top x_{k-j} > 0.$$

**Reading.** As in `LiuRoostaMINRES.lemma_A_3`, the hypothesis is
`MINRES.PosCurvaturePrefix _ b k`, and one statement covers $k < g$ and the case $k = g$ of the
source.

The proof specializes `MINRES.PosCurvaturePrefix.inner_d_iterate_pos`. -/
theorem lemma_A_7 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) {j : ℕ} (hj : j < k) :
    0 < MINRES.tau (Matrix.toEuclideanLin A) b k *
      ⟪MINRES.d (Matrix.toEuclideanLin A) b k,
        MINRES.iterate (Matrix.toEuclideanLin A) b (k - j)⟫ := by
  simpa using h.inner_d_iterate_pos (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hj

/-- **Lemma A.8** of [liu2022minres]. Let $A \in \mathbb{R}^{d \times d}$ be symmetric,
$b \in \mathbb{R}^d$ and $k \ge 1$. If the NPC condition (3.3) has not been detected in iterations
$1, \dots, k$, then
$$\tau_k d_k^\top b > 0.$$

**Reading.** As in `LiuRoostaMINRES.lemma_A_3`, the hypothesis is
`MINRES.PosCurvaturePrefix _ b k`, and one statement covers $k < g$ and the case $k = g$ of the
source.

The proof in the source also gives the value
$\tau_k d_k^\top b = (-1)^{k-1}\tau_k\beta_1 q_{(k,k-1)} / \prod_{l=1}^{k}\gamma^{(2)}_l$; only the
sign is stated. The proof specializes `MINRES.PosCurvaturePrefix.inner_d_rhs_pos`. -/
theorem lemma_A_8 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (h : MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k) (hk1 : 1 ≤ k) :
    0 < MINRES.tau (Matrix.toEuclideanLin A) b k *
      ⟪MINRES.d (Matrix.toEuclideanLin A) b k, b⟫ := by
  simpa using h.inner_d_rhs_pos (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hk1

end LiuRoostaMINRES
