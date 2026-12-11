/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Residual
import Numlib.NumericalLinearAlgebra.Krylov.GalerkinMinRes
import Numlib.NumericalLinearAlgebra.Krylov.Singular

/-!
# MINRES for symmetric operators

This file is the Lanczos instance of the MINRES recurrences of
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Basic`. Let $A$ be a symmetric operator on an inner
product space $E$ over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, let $b \in E$ have a
finite-dimensional full Krylov space, and let $g$ be the grade of $b$. With the 1-based indexing
of [liu2022minres], the Lanczos vectors $v_k$ and coefficients $\alpha_k$, $\beta_k$ satisfy
$$A v_k = \beta_k v_{k-1} + \alpha_k v_k + \beta_{k+1} v_{k+1}, \qquad v_0 = 0,\ b = \beta_1 v_1.$$
The file defines the quantities of Algorithm 2.1 of [liu2022minres] (and of the Hermitian column of
Algorithm 2.1 of [liu2025obtaining]) as total functions of $(A, b)$ and the iteration counter $k$:
the real scalars $c_k, s_k, \delta^{(1)}_k, \gamma^{(1)}_k, \delta^{(2)}_k, \epsilon_k,
\gamma^{(2)}_k, \tau_k, \phi_k$, the directions $d_k$, the iterates $x_k$ and the residuals
$r_k = b - Ax_k$. It proves that $x_k$ is the minimal-residual iterate over
$\mathcal{K}_k(A, b)$ for $k \le g$, with $\|r_k\| = \phi_k$, the residual formulas (3.2) of
[liu2022minres]
$$r_k = s_k^2 r_{k-1} - \phi_k c_k v_{k+1}, \qquad
A r_k = \phi_k\left(\gamma^{(1)}_{k+1} v_{k+1} + \delta^{(1)}_{k+2} v_{k+2}\right),$$
and the behaviour at the grade (Remark A.2 of [liu2022minres]):
$\gamma^{(2)}_g \ne 0$ if and only if $b \in \operatorname{range} A$, and otherwise
$x_g = x_{g-1}$.

## Main definitions

* `MINRES.v`, `MINRES.alpha`, `MINRES.beta`: the Lanczos vectors and coefficients in 1-based
  indexing.
* `MINRES.c`, `MINRES.s`, `MINRES.delta1`, `MINRES.gamma1`, `MINRES.delta2`, `MINRES.epsilon`,
  `MINRES.gamma2`, `MINRES.tau`, `MINRES.phi`: the real scalars of Algorithm 2.1.
* `MINRES.d`, `MINRES.iterate`, `MINRES.residual`: the directions $d_k$, the iterates $x_k$ and
  the residuals $r_k = b - Ax_k$.

## Main results

* `MINRES.apply_v`: the three-term recurrence; `MINRES.tridiagRelation` bundles it with the
  orthonormality of $v_1, \dots, v_g$ as `MINRES.TridiagRelation`.
* `MINRES.d_mem_subspace`: $d_k \in \mathcal{K}_k(A, b)$, and likewise for $v_k$, $x_k$, and
  $r_k \in \mathcal{K}_{k+1}(A, b)$.
* `MINRES.beta_pos_of_le_grade`, `MINRES.gamma2_pos_of_lt_grade`: $\beta_k > 0$ for
  $1 \le k \le g$, and $\gamma^{(2)}_k > 0$ for $1 \le k < g$.
* `MINRES.isMinResidualIterate`: for $k \le g$, $x_k$ is the minimal-residual iterate.
* `MINRES.norm_residual`: $\|r_k\| = \phi_k$ for $k \le g$.
* `MINRES.residual_recurrence`, `MINRES.apply_residual`: the two halves of (3.2).
* `MINRES.norm_apply_residual`: $\|A r_k\| = \phi_k \sqrt{(\gamma^{(1)}_{k+1})^2 +
  (\delta^{(1)}_{k+2})^2}$ for $k < g$.
* `MINRES.residual_grade_eq`: $\gamma^{(2)}_g \ne 0 \iff b \in \operatorname{range} A$ for
  $b \ne 0$.

## Implementation notes

* Indices follow the papers: $v_0 = 0$ and $v_{k+1}$ = `Arnoldi.vec A b k`; $\alpha_0 = 0$ and
  $\alpha_{k+1}$ = `Lanczos.alpha A b k`; $\beta_0 = 0$, $\beta_1 = \|b\|$ and $\beta_{k+2}$ =
  `Lanczos.beta A b k`.
* The Lanczos coefficients of a symmetric operator are real, so the scalars are the fields of
  `MINRES.qr (MINRES.alpha A b) (MINRES.beta A b) k` over $\mathbb{R}$, as abbreviations. The
  vectors use the recurrences over $\mathbb{K}$ with the coerced coefficients; `MINRES.qr_coe`
  relates the two. Real scalars act on $E$ through their coercions to $\mathbb{K}$.
* All definitions are total and are given for every operator $A$; the theorems assume that $A$ is
  symmetric (`LinearMap.IsSymmetric`) and that `Krylov.fullSubspace A b` is finite-dimensional.
  The early returns of Algorithm 2.1 (detection of nonpositive curvature, $\beta_{k+1} = 0$,
  $\gamma^{(2)}_k = 0$) are not part of the definitions; beyond the grade the recurrences keep
  producing well-defined values.
* The residual formula for $A r_k$ is stated for $k \le g$, which includes the case $k = g$, where
  both sides are $0$.
-/

open Finset Krylov
open scoped InnerProductSpace

namespace MINRES

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (A : E →ₗ[𝕜] E) (b : E)

/-! ### The Lanczos quantities in paper indexing -/

/-- The **Lanczos vectors** in the 1-based indexing of [liu2022minres]: for a linear operator $A$
on $E$ and $b \in E$, $v_0 = 0$ and $v_{k+1}$ = `Arnoldi.vec A b k`. So $v_1 = b / \|b\|$ (for
$b \ne 0$), $v_1, \dots, v_g$ are orthonormal and $v_k = 0$ for $k > g$, where $g$ is the grade of
$b$. -/
noncomputable def v : ℕ → E
  | 0 => 0
  | k + 1 => Arnoldi.vec A b k

/-- The **diagonal Lanczos coefficients** in 1-based indexing, as real numbers: $\alpha_0 = 0$ and
$\alpha_{k+1}$ = `Lanczos.alpha A b k` $= \operatorname{Re}\langle v_{k+1}, A v_{k+1}\rangle$. This
is (2.2) of [liu2022minres]. -/
noncomputable def alpha : ℕ → ℝ
  | 0 => 0
  | k + 1 => Lanczos.alpha A b k

/-- The **off-diagonal Lanczos coefficients** in 1-based indexing: $\beta_0 = 0$,
$\beta_1 = \|b\|$ and $\beta_{k+2}$ = `Lanczos.beta A b k`, so that $\beta_{k+1}$ couples $v_k$ and
$v_{k+1}$. This is (2.2) and the initialization of Algorithm 2.1 of [liu2022minres]. -/
noncomputable def beta : ℕ → ℝ
  | 0 => 0
  | 1 => ‖b‖
  | k + 2 => Lanczos.beta A b k

/-- $v_0 = 0$. -/
@[simp] theorem v_zero : v A b 0 = 0 := rfl
/-- $v_{k+1}$ is the Arnoldi vector of index $k$. -/
@[simp] theorem v_succ (k : ℕ) : v A b (k + 1) = Arnoldi.vec A b k := rfl
/-- $\alpha_0 = 0$. -/
@[simp] theorem alpha_zero : alpha A b 0 = 0 := rfl
/-- $\alpha_{k+1}$ is the Lanczos coefficient of index $k$. -/
@[simp] theorem alpha_succ (k : ℕ) : alpha A b (k + 1) = Lanczos.alpha A b k := rfl
/-- $\beta_0 = 0$. -/
@[simp] theorem beta_zero : beta A b 0 = 0 := rfl
/-- $\beta_1 = \|b\|$. -/
@[simp] theorem beta_one : beta A b 1 = ‖b‖ := rfl
/-- $\beta_{k+2}$ is the Lanczos coefficient of index $k$. -/
@[simp] theorem beta_add_two (k : ℕ) : beta A b (k + 2) = Lanczos.beta A b k := rfl

/-- $\beta_k \ge 0$. -/
theorem beta_nonneg (k : ℕ) : 0 ≤ beta A b k := by
  match k with
  | 0 => exact le_rfl
  | 1 => exact norm_nonneg b
  | k + 2 => exact Lanczos.beta_nonneg A b k

/-- The diagonal Lanczos coefficient in paper indexing is $\alpha_t = \operatorname{Re}
\langle v_t, A v_t \rangle$, for every $t$ (both sides are $0$ at $t = 0$). -/
theorem alpha_eq_re_inner (t : ℕ) : alpha A b t = RCLike.re ⟪v A b t, A (v A b t)⟫_𝕜 := by
  rcases t with _ | t
  · simp
  · rfl

/-- The reflection parameter $c_k$ (the "cosine") of MINRES ((2.4) and Algorithm 2.1 of
[liu2022minres]): $c_0 = -1$, and for $k \ge 1$, $c_k = \gamma^{(1)}_k / \gamma^{(2)}_k$ if
$\gamma^{(2)}_k \ne 0$ and $c_k = 0$ otherwise.

It is the field `c` of `MINRES.qr (MINRES.alpha A b) (MINRES.beta A b) k`, over $\mathbb{R}$. -/
noncomputable abbrev c (k : ℕ) : ℝ := (qr (alpha A b) (beta A b) k).c

/-- The reflection parameter $s_k$ (the "sine") of MINRES ((2.4) and Algorithm 2.1 of
[liu2022minres]): $s_0 = 0$, and for $k \ge 1$, $s_k = \beta_{k+1} / \gamma^{(2)}_k$ if
$\gamma^{(2)}_k \ne 0$ and $s_k = 1$ otherwise.

It is the field `s` of `MINRES.qr (MINRES.alpha A b) (MINRES.beta A b) k`, over $\mathbb{R}$. -/
noncomputable abbrev s (k : ℕ) : ℝ := (qr (alpha A b) (beta A b) k).s

/-- The entry $\delta^{(1)}_k$ of Algorithm 2.1 of [liu2022minres]: $\delta^{(1)}_0 = \delta^{(1)}_1
= 0$ and $\delta^{(1)}_{k+1} = -c_{k-1}\beta_{k+1}$ for $k \ge 1$.

It is the field `delta1` of `MINRES.qr (MINRES.alpha A b) (MINRES.beta A b) k`, over $\mathbb{R}$.
-/
noncomputable abbrev delta1 (k : ℕ) : ℝ := (qr (alpha A b) (beta A b) k).delta1

/-- The entry $\gamma^{(1)}_k$ of Algorithm 2.1 of [liu2022minres]: $\gamma^{(1)}_0 = 0$ and
$\gamma^{(1)}_k = s_{k-1}\delta^{(1)}_k - c_{k-1}\alpha_k$ for $k \ge 1$.

It is the field `gamma1` of `MINRES.qr (MINRES.alpha A b) (MINRES.beta A b) k`, over $\mathbb{R}$.
-/
noncomputable abbrev gamma1 (k : ℕ) : ℝ := (qr (alpha A b) (beta A b) k).gamma1

/-- The entry $\delta^{(2)}_k$ of Algorithm 2.1 and (2.5a) of [liu2022minres]: $\delta^{(2)}_0 = 0$
and $\delta^{(2)}_k = c_{k-1}\delta^{(1)}_k + s_{k-1}\alpha_k$ for $k \ge 1$, so $\delta^{(2)}_1 =
0$.

It is the field `delta2` of `MINRES.qr (MINRES.alpha A b) (MINRES.beta A b) k`, over $\mathbb{R}$.
-/
noncomputable abbrev delta2 (k : ℕ) : ℝ := (qr (alpha A b) (beta A b) k).delta2

/-- The entry $\epsilon_k$ of Algorithm 2.1 and (2.5a) of [liu2022minres]: $\epsilon_0 = \epsilon_1
= \epsilon_2 = 0$ and $\epsilon_{k+1} = s_{k-1}\beta_{k+1}$ for $k \ge 1$.

It is the field `epsilon` of `MINRES.qr (MINRES.alpha A b) (MINRES.beta A b) k`, over $\mathbb{R}$.
-/
noncomputable abbrev epsilon (k : ℕ) : ℝ := (qr (alpha A b) (beta A b) k).epsilon

/-- The diagonal entry $\gamma^{(2)}_k$ of the triangular factor ((2.4) of [liu2022minres]):
$\gamma^{(2)}_0 = 0$ and $\gamma^{(2)}_k = \sqrt{(\gamma^{(1)}_k)^2 + \beta_{k+1}^2}$ for $k \ge 1$.

It is the field `gamma2` of `MINRES.qr (MINRES.alpha A b) (MINRES.beta A b) k`, over $\mathbb{R}$.
-/
noncomputable abbrev gamma2 (k : ℕ) : ℝ := (qr (alpha A b) (beta A b) k).gamma2

/-- The entry $\tau_k$ of the rotated right-hand side (§2 and Algorithm 2.1 of [liu2022minres]):
$\tau_0 = \beta_1$ and $\tau_k = c_k\phi_{k-1}$ for $k \ge 1$.

It is the field `tau` of `MINRES.qr (MINRES.alpha A b) (MINRES.beta A b) k`, over $\mathbb{R}$. -/
noncomputable abbrev tau (k : ℕ) : ℝ := (qr (alpha A b) (beta A b) k).tau

/-- The entry $\phi_k$ of the rotated right-hand side (§2 and Algorithm 2.1 of [liu2022minres]):
$\phi_0 = \beta_1 = \|b\|$ and $\phi_k = s_k\phi_{k-1}$ for $k \ge 1$. It is the residual norm
$\|r_k\|$ for $k \le g$ (`MINRES.norm_residual`).

It is the field `phi` of `MINRES.qr (MINRES.alpha A b) (MINRES.beta A b) k`, over $\mathbb{R}$. -/
noncomputable abbrev phi (k : ℕ) : ℝ := (qr (alpha A b) (beta A b) k).phi

/-- The **MINRES directions** $d_k \in E$ (§2 and Algorithm 2.1 of [liu2022minres]): $d_0 = 0$ and
$$d_k = \frac{1}{\gamma^{(2)}_k}\left(v_k - \delta^{(2)}_k d_{k-1} - \epsilon_k d_{k-2}\right)
\qquad (k \ge 1,\ d_{-1} = 0),$$
with $d_k = 0$ when $\gamma^{(2)}_k = 0$.

It is `MINRES.qrDirection` for the coefficients $\alpha_t$ coerced to $\mathbb{K}$, the
coefficients $\beta_t$ and $u = v$. -/
noncomputable def d (k : ℕ) : E :=
  qrDirection (fun t => (alpha A b t : 𝕜)) (beta A b) (v A b) k

/-- The **MINRES iterates** from $x_0 = 0$ (§2 and Algorithm 2.1 of [liu2022minres], Algorithm 2.1
of [liu2025obtaining] for Hermitian $A$): $x_0 = 0$ and $x_k = x_{k-1} + \tau_k d_k$.

It is `MINRES.qrIterate` for the coefficients $\alpha_t$ coerced to $\mathbb{K}$, the coefficients
$\beta_t$ and $u = v$. -/
noncomputable def iterate (k : ℕ) : E :=
  qrIterate (fun t => (alpha A b t : 𝕜)) (beta A b) (v A b) k

/-- The **residual** $r_k = b - A x_k$ of the MINRES iterate (§1 and Algorithm 2.1 of
[liu2022minres]). The algorithm updates $r_k$ by a recurrence; that recurrence is
`MINRES.residual_recurrence`.

It is an abbreviation, so lemmas about $b - Ax$ apply to it directly. -/
noncomputable abbrev residual (k : ℕ) : E := b - A (iterate A b k)

/-- The scalars of the recurrence over $\mathbb{K}$, with the coerced coefficients $\alpha_t$, are
the coerced real scalars. -/
theorem qr_coe (k : ℕ) :
    qr (fun t => (alpha A b t : 𝕜)) (beta A b) k = (qr (alpha A b) (beta A b) k).ofReal :=
  qr_ofReal (beta A b) k (alpha A b)

/-! ### Scalar identities of the Lanczos instance -/

/-- For every $A$, $b$ and $t$ with $\gamma^{(2)}_{t+1} \ne 0$,
$c_{t+1}\gamma^{(2)}_{t+1} = \gamma^{(1)}_{t+1}$. -/
theorem c_mul_gamma2 {t : ℕ} (h : gamma2 A b (t + 1) ≠ 0) :
    c A b (t + 1) * gamma2 A b (t + 1) = gamma1 A b (t + 1) := by
  simpa using qr.c_mul_gamma2 (alpha A b) (beta A b) t h

/-- For every $A$, $b$ and $t$ with $\gamma^{(2)}_{t+1} \ne 0$,
$s_{t+1}\gamma^{(2)}_{t+1} = \beta_{t+2}$. -/
theorem s_mul_gamma2 {t : ℕ} (h : gamma2 A b (t + 1) ≠ 0) :
    s A b (t + 1) * gamma2 A b (t + 1) = beta A b (t + 2) :=
  qr.s_mul_gamma2 (alpha A b) (beta A b) t h

/-- For every $A$, $b$ and $t$,
$(\gamma^{(2)}_{t+1})^2 = (\gamma^{(1)}_{t+1})^2 + \beta_{t+2}^2$. -/
theorem gamma2_sq (t : ℕ) :
    gamma2 A b (t + 1) ^ 2 = gamma1 A b (t + 1) ^ 2 + beta A b (t + 2) ^ 2 := by
  simpa using qr.gamma2_sq (alpha A b) (beta A b) t

/-- For every $A$, $b$ and $t$,
$\delta^{(2)}_{t+2} = -c_{t+1}c_t\beta_{t+2} + s_{t+1}\alpha_{t+2}$. -/
theorem delta2_add_two (t : ℕ) :
    delta2 A b (t + 2) = -c A b (t + 1) * c A b t * beta A b (t + 2) +
      s A b (t + 1) * alpha A b (t + 2) := by
  simpa using delta2_eq_of_two_le (alpha A b) (beta A b) (t + 2) (by omega)

/-- For every $A$, $b$ and $t$,
$\gamma^{(1)}_{t+2} = -s_{t+1}c_t\beta_{t+2} - c_{t+1}\alpha_{t+2}$. -/
theorem gamma1_add_two (t : ℕ) :
    gamma1 A b (t + 2) = -s A b (t + 1) * c A b t * beta A b (t + 2) -
      c A b (t + 1) * alpha A b (t + 2) := by
  simpa using qr.gamma1_eq_of_two_le (alpha A b) (beta A b) (t + 2) (by omega)

/-- For every $A$, $b$ and $t$, $\epsilon_{t+2} = s_t\beta_{t+2}$. -/
theorem epsilon_add_two (t : ℕ) : epsilon A b (t + 2) = s A b t * beta A b (t + 2) :=
  qr.epsilon_add_two (alpha A b) (beta A b) t

/-! ### The Lanczos relation -/

variable {A b}

/-- The **three-term recurrence** of the Lanczos process in paper indexing ((2.1)–(2.2) of
[liu2022minres]). Let $A$ be a symmetric operator on $E$ and $b \in E$. For every $k \in
\mathbb{N}$,
$$A v_{k+1} = \beta_{k+1} v_k + \alpha_{k+1} v_{k+1} + \beta_{k+2} v_{k+2}.$$

At $k = 0$ the first term is $0$ because $v_0 = 0$; beyond the grade both sides are $0$. The
companion lemmas `MINRES.orthonormal_v`, `MINRES.v_grade_add_one`,
`MINRES.eq_beta_one_smul_v_one` and `MINRES.span_v` give the orthonormality of
$v_1, \dots, v_g$, $v_{g+1} = 0$, $b = \beta_1 v_1$ and
$\operatorname{span}\{v_1, \dots, v_k\} = \mathcal{K}_k(A, b)$; `MINRES.tridiagRelation` bundles
them as `MINRES.TridiagRelation`. -/
theorem apply_v (hA : A.IsSymmetric) (k : ℕ) :
    A (v A b (k + 1)) = (beta A b (k + 1) : 𝕜) • v A b k + (alpha A b (k + 1) : 𝕜) • v A b (k + 1) +
      (beta A b (k + 2) : 𝕜) • v A b (k + 2) := by
  rcases k with _ | j
  · simpa using Lanczos.apply_vec_zero b hA
  · simpa using Lanczos.apply_vec b hA j

variable (A b) in
/-- The vectors $v_1, \dots, v_k$ span $\mathcal{K}_k(A, b)$. -/
theorem span_v (k : ℕ) : Submodule.span 𝕜 (v A b '' Set.Icc 1 k) = subspace A b k := by
  rw [← image_add_one_Iio, ← Arnoldi.span_vec]
  rfl

variable (A b) in
/-- $b = \beta_1 v_1$. -/
theorem eq_beta_one_smul_v_one : b = (beta A b 1 : 𝕜) • v A b 1 := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [beta_one, v_succ, Arnoldi.vec_zero A b hb, smul_smul,
      mul_inv_cancel₀ (RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb)), one_smul]

variable (b) in
/-- Let $A$ be a symmetric operator on $E$ and $b \in E$. For every $k$, the $(k+1) \times k$
Arnoldi Hessenberg matrix $\bar H_k$ of $(A, b)$ equals the matrix $\hat T_k$ =
`Krylov.hessenbergOf (MINRES.tridiagCoeff α β) k` of the Lanczos coefficients $\alpha_j$,
$\beta_j$ in the 1-based indexing of [liu2022minres]: its top $k \times k$ block is the symmetric
tridiagonal matrix $T_k$, and its last row is $\beta_{k+1} e_k^\top$. This is $\bar T_k$ of (2.2)
of [liu2022minres]. -/
theorem hessenberg_eq_hessenbergOf_tridiagCoeff (hA : A.IsSymmetric) (k : ℕ) :
    Arnoldi.hessenberg A b k =
      hessenbergOf (tridiagCoeff (fun t => (alpha A b t : 𝕜)) (beta A b)) k := by
  rw [Lanczos.hessenberg_eq_map_tridiagExt b hA k]
  ext i j
  simp only [Matrix.map_apply, Lanczos.tridiagExt, Matrix.of_apply, hessenbergOf, tridiagCoeff]
  by_cases h1 : (i : ℕ) = j
  · simp [h1]
  by_cases h2 : (i : ℕ) + 1 = j
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left (Or.inr h2.symm),
      max_eq_right (by omega), ← h2]
    simp
  by_cases h3 : (j : ℕ) + 1 = i
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h1,
      ite_eq_left (Or.inl h3.symm), max_eq_left (by omega), ← h3]
    simp
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h1, ite_eq_right (by omega),
    map_zero]

variable [FiniteDimensional 𝕜 (fullSubspace A b)]

/-- $v_1, \dots, v_g$ are orthonormal. -/
theorem orthonormal_v : Orthonormal 𝕜 fun i : Fin (grade A b) => v A b (i + 1) :=
  Arnoldi.orthonormal A b

variable (A b) in
/-- $v_{g+1} = 0$. -/
theorem v_grade_add_one : v A b (grade A b + 1) = 0 :=
  (Arnoldi.vec_eq_zero_iff A b _).2 le_rfl

variable (A b) in
/-- $\beta_{g+1} = 0$. -/
theorem beta_grade_add_one : beta A b (grade A b + 1) = 0 := by
  rcases h : grade A b with _ | n
  · rw [zero_add, beta_one, norm_eq_zero]
    exact ((grade_eq_zero_iff A b).1 h).resolve_right (not_not.2 inferInstance)
  · rw [beta_add_two, Lanczos.beta_eq_zero_iff, h]

/-- Let $b \in E$ have a finite-dimensional full Krylov space with grade $g$. For $1 \le k \le g$,
$$\beta_k > 0.$$
The process breaks down exactly after $g$ steps: $\beta_{g+1} = 0$ (`MINRES.beta_grade_add_one`).
This is the "lucky breakdown" of §2 of [liu2022minres]. No hypothesis $b \ne 0$ is needed,
because $k \le g$ with $k \ge 1$ forces $b \ne 0$. -/
theorem beta_pos_of_le_grade {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ grade A b) : 0 < beta A b k := by
  refine (beta_nonneg A b k).lt_of_ne' ?_
  match k, hk1 with
  | 1, _ =>
    rw [beta_one, norm_ne_zero_iff]
    rintro rfl
    rw [grade_zero] at hk
    omega
  | k + 2, _ =>
    rw [beta_add_two, Ne, Lanczos.beta_eq_zero_iff]
    omega

variable (b) in
/-- For a symmetric operator $A$ and $b$ with a finite-dimensional full Krylov space of grade $g$,
the Lanczos quantities satisfy `MINRES.TridiagRelation` with $z = v$: the three-term recurrence,
orthonormality of $v_1, \dots, v_g$, $v_{g+1} = 0$, $b = \beta_1 v_1$, $\beta_k > 0$ for
$1 \le k \le g$ and $\beta_{g+1} = 0$. -/
theorem tridiagRelation (hA : A.IsSymmetric) :
    TridiagRelation A b (fun t => (alpha A b t : 𝕜)) (beta A b) (v A b) (v A b) (grade A b) where
  hessenbergRelation₂ := hessenbergRelation₂_tridiagCoeff _ _ (v_zero A b) (apply_v hA)
  orthonormal := orthonormal_v
  v_grade_add_one := v_grade_add_one A b
  eq_smul_v_one := eq_beta_one_smul_v_one A b
  beta_pos _ := beta_pos_of_le_grade
  beta_grade_add_one := beta_grade_add_one A b

/-- Let $b \in E$ have a finite-dimensional full Krylov space with grade $g$. For $1 \le k < g$,
$$\gamma^{(2)}_k > 0,$$
since $\gamma^{(2)}_k \ge \beta_{k+1} > 0$. The companion lemmas `MINRES.s_pos_of_lt_grade` and
`MINRES.phi_pos_of_lt_grade` give $s_k > 0$ for $1 \le k < g$ and $\phi_k > 0$ for $k < g$. This is
used in the proof of Lemma A.3 of [liu2022minres]. -/
theorem gamma2_pos_of_lt_grade {k : ℕ} (hk1 : 1 ≤ k) (hk : k < grade A b) :
    0 < gamma2 A b k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [gamma2, qr.gamma2_succ]
  have := beta_pos_of_le_grade (A := A) (b := b) (k := n + 2) (by omega) (by omega)
  positivity

/-- $s_k > 0$ for $1 \le k < g$. -/
theorem s_pos_of_lt_grade {k : ℕ} (hk1 : 1 ≤ k) (hk : k < grade A b) : 0 < s A b k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hγ := gamma2_pos_of_lt_grade hk1 hk
  rw [s, qr.s_succ, ite_eq_right hγ.ne']
  exact div_pos (beta_pos_of_le_grade (by omega) (by omega)) hγ

/-- $\phi_k > 0$ for $k < g$. -/
theorem phi_pos_of_lt_grade {k : ℕ} (hk : k < grade A b) : 0 < phi A b k := by
  rw [phi, qr.phi_eq_prod]
  refine mul_pos (beta_pos_of_le_grade le_rfl (by omega)) (prod_pos fun j hj => ?_)
  rw [mem_Icc] at hj
  exact s_pos_of_lt_grade hj.1 (by omega)

variable (A b) in
/-- $\gamma^{(2)}_g = |\gamma^{(1)}_g|$. -/
theorem gamma2_grade_eq_abs : gamma2 A b (grade A b) = |gamma1 A b (grade A b)| := by
  have h := beta_grade_add_one A b
  rcases hg : grade A b with _ | n
  · simp [gamma2, gamma1]
  · rw [hg] at h
    rw [gamma2, gamma1, qr.gamma2_succ, h, Real.norm_eq_abs]
    simp [Real.sqrt_sq_eq_abs]

variable (A b) in
/-- For $t \ge 1$, $\beta_t = 0$ if and only if $t > g$, the grade. -/
theorem beta_eq_zero_iff_grade_lt {t : ℕ} (ht : 1 ≤ t) : beta A b t = 0 ↔ Krylov.grade A b < t := by
  match t, ht with
  | 1, _ =>
    rw [beta_one, norm_eq_zero, Nat.lt_one_iff, Krylov.grade_eq_zero_iff,
      or_iff_left (not_not.2 ‹_›)]
  | k + 2, _ =>
    rw [beta_add_two, Lanczos.beta_eq_zero_iff]
    omega

variable (A b) in
/-- $v_t = 0$ if and only if $t = 0$ or $t > g$, the grade. -/
theorem v_eq_zero_iff (t : ℕ) : v A b t = 0 ↔ t = 0 ∨ Krylov.grade A b < t := by
  rcases t with _ | t
  · simp
  · rw [v_succ, Arnoldi.vec_eq_zero_iff]
    omega

variable (A b) in
/-- $\beta_t = 0$ if and only if $v_t = 0$. -/
theorem beta_eq_zero_iff_v_eq_zero (t : ℕ) : beta A b t = 0 ↔ v A b t = 0 := by
  rcases t with _ | t
  · simp
  · rw [beta_eq_zero_iff_grade_lt A b (by omega), v_eq_zero_iff]
    omega

variable (A b) in
/-- $\|\beta_t v_t\| = \beta_t$: either $v_t$ is a unit vector or both vanish. -/
theorem norm_beta_smul_v (t : ℕ) : ‖(beta A b t : 𝕜) • v A b t‖ = beta A b t := by
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (beta_nonneg A b t)]
  by_cases h : v A b t = 0
  · rw [(beta_eq_zero_iff_v_eq_zero A b t).2 h, zero_mul]
  · rcases t with _ | t
    · exact absurd rfl h
    · rw [v_succ] at h ⊢
      rw [Arnoldi.norm_vec_eq_one_of_ne_zero A b h, mul_one]

/-! ### The iterates and residuals -/

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
variable (A b) in
/-- $v_k \in \mathcal{K}_k(A, b)$. -/
theorem v_mem_subspace (k : ℕ) : v A b k ∈ subspace A b k := by
  rcases k with _ | k
  · exact Submodule.zero_mem _
  · exact Arnoldi.vec_mem_subspace A b k

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
variable (A b) in
/-- For every operator $A$, every $b$ and every $k$, the MINRES direction lies in the Krylov space:
$$d_k \in \mathcal{K}_k(A, b).$$

The companion lemmas are `MINRES.v_mem_subspace` ($v_k \in \mathcal{K}_k(A, b)$),
`MINRES.iterate_mem_subspace` ($x_k \in \mathcal{K}_k(A, b)$) and
`MINRES.residual_mem_subspace` ($r_k \in \mathcal{K}_{k+1}(A, b)$). These are used in the proof
of Lemma 3.1 of [liu2022minres]. -/
theorem d_mem_subspace (k : ℕ) : d A b k ∈ subspace A b k := by
  rw [← span_v]
  exact qrDirection_mem_span _ _ _ _

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
variable (A b) in
/-- $x_k \in \mathcal{K}_k(A, b)$. -/
theorem iterate_mem_subspace (k : ℕ) : iterate A b k ∈ subspace A b k := by
  rw [← span_v]
  exact qrIterate_mem_span _ _ _ _

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
variable (A b) in
/-- $r_k \in \mathcal{K}_{k+1}(A, b)$. -/
theorem residual_mem_subspace (k : ℕ) : residual A b k ∈ subspace A b (k + 1) := by
  have h := residual_mem_subspace_succ (A := A) (b := b) (x₀ := 0) (x := iterate A b k)
    (m := k) (by rw [map_zero, sub_zero, sub_zero]; exact iterate_mem_subspace A b k)
  rwa [map_zero, sub_zero] at h

/-- **MINRES computes the minimal-residual iterates.** Let $A$ be a symmetric operator on $E$, let
$b \in E$ have a finite-dimensional full Krylov space with grade $g$, and let $k \le g$. Then
the MINRES iterate $x_k$ = `MINRES.iterate A b k` satisfies
`Krylov.IsMinResidualIterate A b 0 k`: $x_k \in \mathcal{K}_k(A, b)$ and
$$\|b - A x_k\| \le \|b - A y\| \quad \text{for every } y \in \mathcal{K}_k(A, b).$$
This is (2.3) of [liu2022minres] and (2.1) of [liu2025obtaining].

For $k < g$ the minimal-residual iterate is unique (`MINRES.eq_iterate_of_isMinResidualIterate`),
which transfers the spec-level results to the algorithm. The proof is
`MINRES.isMinResidual_qrIterate` for `MINRES.tridiagRelation`. -/
theorem isMinResidualIterate (hA : A.IsSymmetric) {k : ℕ} (hk : k ≤ grade A b) :
    IsMinResidualIterate A b 0 k (iterate A b k) := by
  have h := isMinResidual_qrIterate (tridiagRelation b hA) hk
  rw [span_v] at h
  rw [IsMinResidualIterate, map_zero, sub_zero]
  exact h

/-- For $k < g$, the minimal-residual iterate is unique, so it is the MINRES iterate. -/
theorem eq_iterate_of_isMinResidualIterate (hA : A.IsSymmetric) {k : ℕ} (hk : k < grade A b)
    {x : E} (hx : IsMinResidualIterate A b 0 k x) : x = iterate A b k := by
  have hinj : Set.InjOn A (subspace A (b - A 0) k : Set E) := by
    rw [map_zero, sub_zero]
    exact injOn_subspace_of_lt_grade hk
  exact (existsUnique_isMinResidual_of_injOn b 0 _ hinj).unique hx
    (isMinResidualIterate hA hk.le)

/-- The residual is the residual recurrence with $\rho_0 = b$ and $u' = v$, for $k \le g$. -/
theorem residual_eq_qrResidual (hA : A.IsSymmetric) {k : ℕ} (hk : k ≤ grade A b) :
    residual A b k = qrResidual (fun t => (alpha A b t : 𝕜)) (beta A b) b (v A b) k :=
  sub_apply_qrIterate_eq (tridiagRelation b hA) hk

/-- Let $A$ be a symmetric operator on $E$ and let $b \in E$ have a finite-dimensional full Krylov
space with grade $g$. For $k \le g$, the residual norm is
$$\|r_k\| = \phi_k.$$
In particular $\|r_0\| = \phi_0 = \|b\|$, and $r_k \ne 0$ for $k < g$
(`MINRES.residual_ne_zero_of_lt_grade`). This is the residual norm of §2 of [liu2022minres]. -/
theorem norm_residual (hA : A.IsSymmetric) {k : ℕ} (hk : k ≤ grade A b) :
    ‖residual A b k‖ = phi A b k := by
  rw [residual, iterate, norm_sub_apply_qrIterate (tridiagRelation b hA) hk, qr_coe]
  rfl

/-- $r_k \ne 0$ for $k < g$. -/
theorem residual_ne_zero_of_lt_grade (hA : A.IsSymmetric) {k : ℕ} (hk : k < grade A b) :
    residual A b k ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_residual hA hk.le]
  exact (phi_pos_of_lt_grade hk).ne'

/-- The **residual recurrence**, the first half of (3.2) of [liu2022minres] (Lemma 2.18 of
[choi2006iterative]; Lemma 2.6 of [liu2025obtaining] with $\bar c_k = c_k$). Let $A$ be a
symmetric operator on $E$ and let $b \in E$ have a finite-dimensional full Krylov space with
grade $g$. For $k + 1 \le g$,
$$r_{k+1} = s_{k+1}^2\, r_k - \phi_{k+1} c_{k+1}\, v_{k+2}.$$

At $k + 1 = g$: if $b \in \operatorname{range} A$, both sides are $0$, since $s_g = 0$ and
$v_{g+1} = 0$; otherwise $c_g = 0$, $s_g = 1$ and $r_g = r_{g-1}$. The paper states the
recurrence as $r_k = s_k^2 r_{k-1} - \phi_k c_k v_{k+1}$ for $1 \le k \le g$; the index here is
shifted by one. The real scalars act on $E$ through their coercions to $\mathbb{K}$. -/
theorem residual_recurrence (hA : A.IsSymmetric) {k : ℕ} (hk : k + 1 ≤ grade A b) :
    residual A b (k + 1) = (s A b (k + 1) : 𝕜) ^ 2 • residual A b k -
      ((phi A b (k + 1) : 𝕜) * (c A b (k + 1) : 𝕜)) • v A b (k + 2) := by
  rw [residual_eq_qrResidual hA hk, residual_eq_qrResidual hA (by omega), qrResidual_succ, qr_coe]
  simp [QRCoeffs.ofReal]

/-- The second half of (3.2) of [liu2022minres] (Lemma 2.19 of [choi2006iterative]). Let $A$ be a
symmetric operator on $E$ and let $b \in E$ have a finite-dimensional full Krylov space with
grade $g$. For $k \le g$,
$$A r_k = \phi_k\left(\gamma^{(1)}_{k+1} v_{k+1} + \delta^{(1)}_{k+2} v_{k+2}\right).$$

The paper states it for $k < g$; at $k = g$ both sides are $0$, since $v_{g+1} = v_{g+2} = 0$. For
real coefficients the conjugate residual of `MINRES.apply_qrConjResidual_eq` is the residual. -/
theorem apply_residual (hA : A.IsSymmetric) {k : ℕ} (hk : k ≤ grade A b) :
    A (residual A b k) = (phi A b k : 𝕜) •
      ((gamma1 A b (k + 1) : 𝕜) • v A b (k + 1) + (delta1 A b (k + 2) : 𝕜) • v A b (k + 2)) := by
  rw [residual_eq_qrResidual hA hk, qrResidual_ofReal_eq_qrConjResidual]
  rw [show qrConjResidual (fun t => (alpha A b t : 𝕜)) (beta A b) b (v A b) k =
      qrConjResidual _ (beta A b) ((beta A b 1 : 𝕜) • v A b 1) (v A b) k by
    rw [← eq_beta_one_smul_v_one]]
  rw [apply_qrConjResidual_eq _ _ (tridiagRelation b hA).hessenbergRelation₂, qr_coe, qr_coe,
    qr_coe]
  rfl

private theorem norm_smul_v_add_smul_v {k : ℕ} (hk : k < grade A b) (x y : ℝ)
    (hy : grade A b = k + 1 → y = 0) :
    ‖(x : 𝕜) • v A b (k + 1) + (y : 𝕜) • v A b (k + 2)‖ = √(x ^ 2 + y ^ 2) := by
  have horth : inner 𝕜 ((x : 𝕜) • v A b (k + 1)) ((y : 𝕜) • v A b (k + 2)) = 0 := by
    rw [inner_smul_left, inner_smul_right, v_succ, v_succ,
      Arnoldi.inner_vec_eq_zero A b (by omega : k ≠ k + 1), mul_zero, mul_zero]
  have h1 : ‖(x : 𝕜) • v A b (k + 1)‖ = |x| := by
    rw [norm_smul, v_succ, Arnoldi.norm_vec_eq_one_of_lt_grade A b hk, mul_one,
      RCLike.norm_ofReal]
  have h2 : ‖(y : 𝕜) • v A b (k + 2)‖ = |y| := by
    rcases (Nat.succ_le_of_lt hk).lt_or_eq with hk' | hk'
    · rw [norm_smul, v_succ, Arnoldi.norm_vec_eq_one_of_lt_grade A b hk', mul_one,
        RCLike.norm_ofReal]
    · simp [hy hk'.symm]
  rw [← Real.sqrt_sq (norm_nonneg _), sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, h1, h2, abs_mul_abs_self,
    abs_mul_abs_self, sq, sq]

/-- Let $A$ be a symmetric operator on $E$ and let $b \in E$ have a finite-dimensional full Krylov
space with grade $g$. For $k < g$,
$$\|A r_k\| = \phi_k\sqrt{(\gamma^{(1)}_{k+1})^2 + (\delta^{(1)}_{k+2})^2}.$$
At $k = g - 1$ the second term vanishes, as $\delta^{(1)}_{g+1} = -c_{g-1}\beta_{g+1} = 0$.
Compare `Lanczos.norm_apply_residual_minRes_eq` in the Givens convention. -/
theorem norm_apply_residual (hA : A.IsSymmetric) {k : ℕ} (hk : k < grade A b) :
    ‖A (residual A b k)‖ =
      phi A b k * √(gamma1 A b (k + 1) ^ 2 + delta1 A b (k + 2) ^ 2) := by
  rw [apply_residual hA hk.le, norm_smul, RCLike.norm_ofReal,
    abs_of_pos (phi_pos_of_lt_grade hk), norm_smul_v_add_smul_v hk]
  intro hg
  rw [delta1, qr.delta1_add_two, show k + 2 = grade A b + 1 by omega, beta_grade_add_one,
    RCLike.ofReal_zero, mul_zero]

/-! ### Behaviour at the grade -/

/-- $r_g = 0$ if and only if $b \in \operatorname{range} A$. -/
theorem residual_grade_eq_zero_iff_mem_range (hA : A.IsSymmetric) :
    residual A b (grade A b) = 0 ↔ b ∈ LinearMap.range A := by
  constructor
  · intro h
    exact ⟨iterate A b (grade A b), (sub_eq_zero.1 h).symm⟩
  · intro hb
    have hx := isMinResidualIterate (b := b) hA le_rfl
    have h0 : b - A 0 = b := by rw [map_zero, sub_zero]
    have : FiniteDimensional 𝕜 (fullSubspace A (b - A 0)) := by rw [h0]; infer_instance
    have hAx := hx.apply_eq_of_grade_le (by rw [h0])
      (by rw [h0]; exact injOn_subspace_of_mem_range hA hb _)
    rw [residual, hAx, sub_self]

/-- **MINRES at the grade** (Remark A.2 of [liu2022minres] and the end of Algorithm 2.1). Let $A$
be a symmetric operator on $E$, let $b \ne 0$ have a finite-dimensional full Krylov space, and let
$g$ be its grade. Then
$$\gamma^{(2)}_g \ne 0 \iff b \in \operatorname{range} A.$$

Since $\beta_{g+1} = 0$ (`MINRES.beta_grade_add_one`), $\gamma^{(2)}_g = |\gamma^{(1)}_g|$
(`MINRES.gamma2_grade_eq_abs`). The companion lemmas are
`MINRES.residual_grade_eq_zero_iff_mem_range` ($r_g = 0 \iff b \in \operatorname{range} A$),
`MINRES.iterate_grade_eq_of_not_mem_range` and `MINRES.residual_grade_eq_of_not_mem_range`
($x_g = x_{g-1}$ and $r_g = r_{g-1}$ if $b \notin \operatorname{range} A$, where
$\gamma^{(2)}_g = 0$, $c_g = 0$, $s_g = 1$ and $\tau_g = 0$). -/
theorem residual_grade_eq (hA : A.IsSymmetric) (hb : b ≠ 0) :
    gamma2 A b (grade A b) ≠ 0 ↔ b ∈ LinearMap.range A := by
  rw [← residual_grade_eq_zero_iff_mem_range hA, ← norm_eq_zero, norm_residual hA le_rfl]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (grade_pos_of_ne_zero A b hb)
  rw [zero_add] at hn
  have hφ := phi_pos_of_lt_grade (A := A) (b := b) (k := n) (by omega)
  have hβ := beta_grade_add_one A b
  rw [hn] at hβ ⊢
  rw [phi, qr.phi_succ, mul_eq_zero, or_iff_left hφ.ne', gamma2, qr.s_succ]
  split_ifs with h
  · simp [h]
  · simpa [h] using hβ

/-- If $b \notin \operatorname{range} A$, then $\gamma^{(2)}_g = 0$: MINRES stagnates at the
grade. -/
theorem gamma2_grade_eq_zero_of_not_mem_range (hA : A.IsSymmetric) (hb : b ∉ LinearMap.range A) :
    gamma2 A b (grade A b) = 0 := by
  have hb0 : b ≠ 0 := fun h => hb (h ▸ Submodule.zero_mem _)
  by_contra h
  exact hb ((residual_grade_eq hA hb0).1 h)

/-- If $b \notin \operatorname{range} A$, then $c_g = 0$. -/
theorem c_grade_eq_zero_of_not_mem_range (hA : A.IsSymmetric) (hb : b ∉ LinearMap.range A) :
    c A b (grade A b) = 0 := by
  have hb0 : b ≠ 0 := fun h => hb (h ▸ Submodule.zero_mem _)
  have hγ := gamma2_grade_eq_zero_of_not_mem_range hA hb
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (grade_pos_of_ne_zero A b hb0)
  rw [zero_add] at hn
  rw [hn] at hγ ⊢
  exact qr.c_eq_zero_of_gamma2_eq_zero _ _ _ hγ

/-- If $b \notin \operatorname{range} A$, then $\tau_g = 0$. -/
theorem tau_grade_eq_zero_of_not_mem_range (hA : A.IsSymmetric) (hb : b ∉ LinearMap.range A) :
    tau A b (grade A b) = 0 := by
  have hb0 : b ≠ 0 := fun h => hb (h ▸ Submodule.zero_mem _)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (grade_pos_of_ne_zero A b hb0)
  have hc := c_grade_eq_zero_of_not_mem_range hA hb
  rw [zero_add] at hn
  rw [hn] at hc ⊢
  rw [tau, qr.tau_succ]
  simp [c] at hc
  simp [hc]

/-- If $b \notin \operatorname{range} A$, then $x_g = x_{g-1}$ (here $\gamma^{(2)}_g = 0$ and
$\tau_g = 0$). -/
theorem iterate_grade_eq_of_not_mem_range (hA : A.IsSymmetric) (hb : b ∉ LinearMap.range A) :
    iterate A b (grade A b) = iterate A b (grade A b - 1) := by
  have hb0 : b ≠ 0 := fun h => hb (h ▸ Submodule.zero_mem _)
  have hγ := gamma2_grade_eq_zero_of_not_mem_range hA hb
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (grade_pos_of_ne_zero A b hb0)
  rw [zero_add] at hn
  rw [hn] at hγ ⊢
  rw [Nat.add_sub_cancel, iterate, iterate, qrIterate_succ, qr_coe]
  simp [QRCoeffs.ofReal, qr.tau_succ, qr.c_eq_zero_of_gamma2_eq_zero _ _ _ hγ]

/-- If $b \notin \operatorname{range} A$, then $r_g = r_{g-1}$. -/
theorem residual_grade_eq_of_not_mem_range (hA : A.IsSymmetric) (hb : b ∉ LinearMap.range A) :
    residual A b (grade A b) = residual A b (grade A b - 1) := by
  rw [residual, residual, iterate_grade_eq_of_not_mem_range hA hb]

end MINRES
