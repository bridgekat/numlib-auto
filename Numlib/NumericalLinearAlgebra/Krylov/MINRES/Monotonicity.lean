/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Minors

/-!
# Monotonicity of MINRES before nonpositive curvature

Let $A$ be a symmetric, possibly indefinite or singular operator on an inner product space $E$
over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, let $b \in E$ have a finite-dimensional full
Krylov space with grade $g$, and let $v_k$, $d_k$, $x_k$, $r_k = b - Ax_k$, $\tau_k$ be the
quantities of MINRES (`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Hermitian`). Write
$\langle x, y\rangle$ for the real part $\operatorname{Re}\langle x, y\rangle$ of the inner
product. As long as MINRES has not detected nonpositive curvature in its first $k$ iterations
(`MINRES.PosCurvaturePrefix A b k`), it has monotonicity properties like those of the conjugate
gradient method on positive definite systems ([liu2022minres] §3.2 and Appendix A).

The proofs follow the source. The inner products of the Lanczos vectors with the residuals are
$$\langle v_{m+1}, r_n\rangle = -\phi_m c_m \prod_{t=m+1}^{n} s_t^2 \qquad (m \le n),$$
by the residual recurrence $r_n = s_n^2 r_{n-1} - \phi_n c_n v_{n+1}$, and they vanish for
$m \ge n + 1$. With the sign pattern (A.1c) this gives the signs of Lemma A.3. Expanding $d_k$ in
the Lanczos basis (`MINRES.d_eq_sum`, Lemma A.4) and using $q_{(k,l)} > 0$
(`MINRES.PosCurvaturePrefix.q_pos`, Theorem 3.7) gives $\tau_k\langle d_k, r_{k-j}\rangle > 0$
(Lemma A.5), and then $\langle x_k, r_k\rangle > 0$ by induction on $k$ (Theorem 3.8). The
coefficients of $d_{k-j}$ in the Lanczos basis give the signs of $\langle d_{k-j}, v_{k-i}\rangle$
(Lemma A.6) and of $\langle d_k, x_{k-j}\rangle$ (Lemma A.7). Along the segment
$x_{k-1} + \omega\tau_k d_k$ the quadratic form $(x^* - x)^\top A(x^* - x)$ of the error, the
energy functional and the squared norm are quadratics in $\omega$ whose coefficients have the
signs given by these lemmas and by the positive definiteness of $A$ on $\mathcal{K}_k(A, b)$
(Theorem 3.11).

## Main results

* `MINRES.inner_residual_v`: the inner products $\langle r_n, v_{m+1}\rangle$.
* `MINRES.PosCurvaturePrefix.inner_v_residual_pos`: Lemma A.3 of [liu2022minres].
* `MINRES.PosCurvaturePrefix.inner_d_residual_pos`: Lemma A.5 of [liu2022minres].
* `MINRES.PosCurvaturePrefix.inner_d_residual_nonneg`: $\tau_k\langle d_k, r_k\rangle \ge 0$ for
  $1 \le k \le g$.
* `MINRES.PosCurvaturePrefix.inner_iterate_residual_pos`: $\langle x_k, r_k\rangle > 0$ for
  $1 \le k < g$, part of Theorem 3.8 of [liu2022minres].
* `MINRES.PosCurvaturePrefix.inner_iterate_residual_nonneg`: $\langle x_k, b\rangle -
  \langle x_k, Ax_k\rangle = \langle x_k, r_k\rangle \ge 0$ for every $k$ before nonpositive
  curvature.
* `MINRES.PosCurvaturePrefix.residual_grade_eq_zero`: $r_g = 0$ if nonpositive curvature is not
  detected in the first $g$ iterations.
* `MINRES.inner_v_d`: the coefficients $\langle v_m, d_n\rangle$ of the directions in the Lanczos
  basis.
* `MINRES.PosCurvaturePrefix.inner_d_d_pos`: $\tau_k\tau_n\langle d_k, d_n\rangle > 0$ for
  $1 \le n \le k$.
* `MINRES.PosCurvaturePrefix.inner_d_v_pos`, `MINRES.PosCurvaturePrefix.inner_d_iterate_pos`,
  `MINRES.PosCurvaturePrefix.inner_d_rhs_pos`: Lemmas A.6, A.7 and A.8 of [liu2022minres].
* `MINRES.PosCurvaturePrefix.inner_prev_iterate_residual_lt`,
  `MINRES.PosCurvaturePrefix.inner_prev_iterate_residual_pos`: $\langle x_k, r_k\rangle >
  \langle x_{k-1}, r_k\rangle$ for $1 \le k < g$, and $\langle x_{k-1}, r_k\rangle > 0$ for
  $2 \le k < g$, (3.8b).
* `MINRES.PosCurvaturePrefix.inner_iterate_residual_lt`: $\langle x_k, r_{k-1}\rangle >
  \langle x_k, r_k\rangle$ for $1 \le k \le g$, (3.8c) and Remark 3.10(i).
* `MINRES.PosCurvaturePrefix.inner_error_apply_error_lt`,
  `MINRES.PosCurvaturePrefix.energyFunctional_iterate_lt`: the quadratic form
  $(x^* - x_k)^\top A(x^* - x_k)$ of the error (if $Ax^* = b$) and the energy functional
  decrease strictly, Theorem 3.11(a), (c).
* `MINRES.PosCurvaturePrefix.norm_iterate_lt`, `MINRES.PosCurvaturePrefix.inner_iterate_rhs_lt`:
  $\|x_k\|$ and $\langle x_k, b\rangle$ increase strictly, Theorem 3.11(e), (g).
* `MINRES.PosCurvaturePrefix.strictAntiOn_inner_error_apply_error`,
  `MINRES.PosCurvaturePrefix.strictAntiOn_energyFunctional`,
  `MINRES.PosCurvaturePrefix.strictMonoOn_norm`: the same along the segment
  $x_{k-1} + \omega\tau_k d_k$, Theorem 3.11(b), (d), (f).

## Implementation notes

* The hypothesis `MINRES.PosCurvaturePrefix A b k` concerns only the first $k$ iterations, as the
  source's "as long as the NPC condition has not been detected". It implies $k \le g$, and at
  $k = g$ it implies $\gamma^{(2)}_g \ne 0$, that is $b \in \operatorname{range} A$ and
  $r_g = 0$. Lemmas A.3 and A.5 at $k = g$ exclude the terms with $r_g$, as in the source;
  Theorem 3.8 is stated for $k < g$, except (3.8c), which holds at $k = g$ with $r_g = 0$
  (Remark 3.10(i) of the source).
* Inner products are stated as `RCLike.re (inner 𝕜 x y)`; all inner products of the MINRES
  vectors are real, and for $\mathbb{K} = \mathbb{R}$ this is the inner product itself.
-/

open Finset Krylov

namespace MINRES

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : E →ₗ[𝕜] E} {b : E}

/-! ### Inner products of the Lanczos vectors with residuals and directions -/

variable (A b) in
/-- The Lanczos vectors are orthogonal: $\langle v_i, v_j\rangle = 0$ for $i \ne j$. -/
theorem inner_v_v_eq_zero {i j : ℕ} (h : i ≠ j) : inner 𝕜 (v A b i) (v A b j) = 0 := by
  rcases i with _ | i
  · simp
  rcases j with _ | j
  · simp
  exact Arnoldi.inner_vec_eq_zero A b (by omega)

variable (A b) in
/-- $v_m$ is orthogonal to $\mathcal{K}_n(A, b)$ for $n < m$. -/
theorem inner_v_eq_zero_of_mem_subspace {m n : ℕ} (hnm : n < m) {x : E}
    (hx : x ∈ subspace A b n) : inner 𝕜 (v A b m) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnm
  rw [show n + m + 1 = (n + m) + 1 from rfl, v_succ]
  exact Submodule.inner_left_of_mem_orthogonal (subspace_mono A b (by omega : n ≤ n + m) hx)
    (Arnoldi.vec_mem_orthogonal A b (n + m))

variable (A b) in
/-- $\langle v_m, r_n\rangle = 0$ for $m \ge n + 2$, since $r_n \in \mathcal{K}_{n+1}(A, b)$. -/
theorem inner_v_residual_eq_zero {m n : ℕ} (h : n + 2 ≤ m) :
    inner 𝕜 (v A b m) (residual A b n) = 0 :=
  inner_v_eq_zero_of_mem_subspace A b (by omega) (residual_mem_subspace A b n)

variable [FiniteDimensional 𝕜 (fullSubspace A b)]

/-- The inner products of the Lanczos vectors with the residuals, from the proof of Lemma A.3 of
[liu2022minres]. Let $A$ be symmetric and let $b$ have a finite-dimensional full Krylov space
with grade $g$. For $m < g$ and $m \le n \le g$,
$$\langle r_n, v_{m+1}\rangle = -\phi_m c_m \prod_{t=m+1}^{n} s_t^2.$$ -/
theorem inner_residual_v (hA : A.IsSymmetric) {m n : ℕ} (hm : m < grade A b) (hmn : m ≤ n)
    (hn : n ≤ grade A b) :
    inner 𝕜 (residual A b n) (v A b (m + 1)) =
      ((-(phi A b m * c A b m * ∏ t ∈ Icc (m + 1) n, s A b t ^ 2)) : ℝ) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [inner_residual_v_succ hA hm, Icc_eq_empty (by omega), prod_empty, mul_one]
  | succ n hmn ih =>
    rw [residual_recurrence hA hn, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_v_v_eq_zero A b (by omega), mul_zero, sub_zero, ih (by omega),
      prod_Icc_succ_top (by omega)]
    simp only [map_pow, RCLike.conj_ofReal]
    push_cast
    ring

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
/-- The MINRES iterates satisfy $x_{k+1} = x_k + \tau_{k+1} d_{k+1}$. -/
theorem iterate_succ (k : ℕ) :
    iterate A b (k + 1) = iterate A b k + (tau A b (k + 1) : 𝕜) • d A b (k + 1) := by
  rw [iterate, iterate, qrIterate_succ, qr_coe]
  rfl

/-- $\langle v_{m+1}, r_n\rangle = -\phi_m c_m \prod_{t=m+1}^{n} s_t^2$ for $m < g$ and
$m \le n \le g$ (`MINRES.inner_residual_v` with the arguments swapped). -/
theorem inner_v_residual (hA : A.IsSymmetric) {m n : ℕ} (hm : m < grade A b) (hmn : m ≤ n)
    (hn : n ≤ grade A b) :
    inner 𝕜 (v A b (m + 1)) (residual A b n) =
      ((-(phi A b m * c A b m * ∏ t ∈ Icc (m + 1) n, s A b t ^ 2)) : ℝ) := by
  rw [← inner_conj_symm, inner_residual_v hA hm hmn hn, RCLike.conj_ofReal]

/-- **Lemma A.3** of [liu2022minres]. Let $A$ be a symmetric operator on $E$, let $b \in E$ have a
finite-dimensional full Krylov space with grade $g$, and suppose that MINRES has not detected
nonpositive curvature in its first $k$ iterations (`MINRES.PosCurvaturePrefix A b k`). For
$0 \le i < k$ and $0 \le j \le i + 1$, with $j \ge 1$ if $k = g$,
$$(-1)^i\,\tau_k\,\operatorname{Re}\langle v_{k-i}, r_{k-j}\rangle > 0.$$

**Generalization.** The source states the lemma for $k < g$ under the hypothesis that nonpositive
curvature is not detected for $1 \le k < g$, and separately for $k = g$; here one statement covers
$1 \le k \le g$ under the hypothesis on the first $k$ iterations only.

The inner product is $-\phi_{k-i-1}c_{k-i-1}\prod_{t=k-i}^{k-j}s_t^2$ (`MINRES.inner_v_residual`),
whose sign is given by (A.1c). -/
theorem PosCurvaturePrefix.inner_v_residual_pos (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) {i j : ℕ} (hi : i < k) (hj : j ≤ i + 1)
    (hjg : k = grade A b → 1 ≤ j) :
    0 < (-1) ^ i * tau A b k * RCLike.re (inner 𝕜 (v A b (k - i)) (residual A b (k - j))) := by
  have hk := h.le_grade
  obtain ⟨m, hm⟩ : ∃ m, k = i + m + 1 := ⟨k - i - 1, by omega⟩
  rw [show k - i = m + 1 by omega, inner_v_residual hA (by omega) (by omega) (by omega),
    RCLike.ofReal_re]
  have hP : 0 < ∏ t ∈ Icc (m + 1) (k - j), s A b t ^ 2 := prod_pos fun t ht => by
    rw [mem_Icc] at ht
    have : t < grade A b := by
      rcases hk.lt_or_eq with hk | hk
      · omega
      · have := hjg hk; omega
    exact pow_pos (s_pos_of_lt_grade (by omega) this) 2
  have hφ := phi_pos_of_lt_grade (A := A) (b := b) (k := m) (by omega)
  have hτ := (h.sign_pattern (i := k) (by omega) le_rfl).2.2
  have hc := h.neg_one_pow_mul_c_pos (i := m) (by omega)
  have e : (-1 : ℝ) ^ (k + 1) * (-1) ^ (m + 1) = -(-1) ^ i := by
    rw [← pow_add, show k + 1 + (m + 1) = i + 2 * (m + 1) + 1 by omega, pow_add, pow_add,
      pow_mul]
    norm_num
  have : (-1) ^ i * tau A b k * -(phi A b m * c A b m * ∏ t ∈ Icc (m + 1) (k - j), s A b t ^ 2)
      = ((-1) ^ (k + 1) * tau A b k) * ((-1) ^ (m + 1) * c A b m) * phi A b m *
        ∏ t ∈ Icc (m + 1) (k - j), s A b t ^ 2 := by
    linear_combination (-(tau A b k * c A b m * phi A b m *
      ∏ t ∈ Icc (m + 1) (k - j), s A b t ^ 2)) * e
  rw [this]
  positivity

/-- The terms of the expansion of $\tau_k\langle d_k, r_{k-j}\rangle$. -/
private theorem PosCurvaturePrefix.term_nonneg (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) {j l : ℕ} (hl : l < k) (hj : j ≤ k)
    (hjg : k = grade A b → 1 ≤ j) :
    0 ≤ tau A b k * RCLike.re (inner 𝕜 ((((-1) ^ l * q A b k l /
      ∏ m ∈ range (l + 1), gamma2 A b (k - l + m) : ℝ) : 𝕜) • v A b (k - l))
        (residual A b (k - j))) ∧
    (j ≤ l + 1 → 0 < tau A b k * RCLike.re (inner 𝕜 ((((-1) ^ l * q A b k l /
      ∏ m ∈ range (l + 1), gamma2 A b (k - l + m) : ℝ) : 𝕜) • v A b (k - l))
        (residual A b (k - j)))) := by
  have hq := h.q_pos hA hl
  have hprod : 0 < ∏ m ∈ range (l + 1), gamma2 A b (k - l + m) := prod_pos fun m hm => by
    rw [mem_range] at hm
    exact h.gamma2_pos (by omega) (by omega)
  rw [inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
  have e : ∀ x : ℝ, tau A b k * ((-1) ^ l * q A b k l /
      (∏ m ∈ range (l + 1), gamma2 A b (k - l + m)) * x) =
        q A b k l / (∏ m ∈ range (l + 1), gamma2 A b (k - l + m)) *
          ((-1) ^ l * tau A b k * x) := fun x => by ring
  rw [e]
  have hpos : j ≤ l + 1 → 0 < q A b k l / (∏ m ∈ range (l + 1), gamma2 A b (k - l + m)) *
      ((-1) ^ l * tau A b k *
        RCLike.re (inner 𝕜 (v A b (k - l)) (residual A b (k - j)))) := fun hj =>
    mul_pos (div_pos hq hprod) (h.inner_v_residual_pos hA hl hj hjg)
  refine ⟨?_, hpos⟩
  by_cases hjl : j ≤ l + 1
  · exact (hpos hjl).le
  · rw [inner_v_residual_eq_zero A b (by omega)]
    simp

/-- **Lemma A.5** of [liu2022minres]. Let $A$ be a symmetric operator on $E$, let $b \in E$ have a
finite-dimensional full Krylov space with grade $g$, let $k \ge 1$, and suppose that MINRES has
not detected nonpositive curvature in its first $k$ iterations (`MINRES.PosCurvaturePrefix A b k`).
For $0 \le j \le k$, with $j \ge 1$ if $k = g$,
$$\tau_k\,\operatorname{Re}\langle d_k, r_{k-j}\rangle > 0.$$

**Generalization.** As in `MINRES.PosCurvaturePrefix.inner_v_residual_pos`, one statement covers
$1 \le k \le g$ under the hypothesis on the first $k$ iterations only. The source states
$0 \le j < k$; the case $j = k$, where $r_0 = b$, is Lemma A.8
(`MINRES.PosCurvaturePrefix.inner_d_rhs_pos`).

The proof expands $d_k$ by Lemma A.4 (`MINRES.d_eq_sum`): the terms with $v_{k-l}$,
$l + 1 < j$, vanish, and the others are positive by Theorem 3.7
(`MINRES.PosCurvaturePrefix.q_pos`) and Lemma A.3. -/
theorem PosCurvaturePrefix.inner_d_residual_pos (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) {j : ℕ} (hk1 : 1 ≤ k) (hj : j ≤ k)
    (hjg : k = grade A b → 1 ≤ j) :
    0 < tau A b k * RCLike.re (inner 𝕜 (d A b k) (residual A b (k - j))) := by
  rw [d_eq_sum A b fun i hi1 hi => (h.gamma2_pos hi1 hi).ne', sum_inner, map_sum, mul_sum]
  exact sum_pos' (fun l hl => (h.term_nonneg hA (mem_range.1 hl) hj hjg).1)
    ⟨k - 1, mem_range.2 (by omega), (h.term_nonneg hA (by omega) hj hjg).2 (by omega)⟩

/-- One step of the recurrence of $\langle x_k, r_k\rangle$: for $k + 1 \le g$,
$$\langle x_{k+1}, r_{k+1}\rangle = s_{k+1}^2\langle x_k, r_k\rangle +
\tau_{k+1}\langle d_{k+1}, r_{k+1}\rangle,$$
with real parts of the inner products. -/
theorem re_inner_iterate_residual_succ (hA : A.IsSymmetric) {k : ℕ} (hk : k + 1 ≤ grade A b) :
    RCLike.re (inner 𝕜 (iterate A b (k + 1)) (residual A b (k + 1))) =
      s A b (k + 1) ^ 2 * RCLike.re (inner 𝕜 (iterate A b k) (residual A b k)) +
        tau A b (k + 1) * RCLike.re (inner 𝕜 (d A b (k + 1)) (residual A b (k + 1))) := by
  have hx : inner 𝕜 (iterate A b k) (v A b (k + 2)) = 0 := by
    rw [inner_eq_zero_symm]
    exact inner_v_eq_zero_of_mem_subspace A b (by omega) (iterate_mem_subspace A b k)
  rw [iterate_succ, inner_add_left, inner_smul_left, RCLike.conj_ofReal, map_add,
    RCLike.re_ofReal_mul, residual_recurrence hA hk, inner_sub_right, inner_smul_right,
    inner_smul_right, hx, mul_zero, sub_zero, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]

/-- Part (3.8a) of **Theorem 3.8** of [liu2022minres]. Let $A$ be a symmetric operator on $E$, let
$b \in E$ have a finite-dimensional full Krylov space with grade $g$, and let $1 \le k < g$. If
MINRES has not detected nonpositive curvature in its first $k$ iterations
(`MINRES.PosCurvaturePrefix A b k`), then
$$\operatorname{Re}\langle x_k, r_k\rangle > 0,$$
that is $\langle x_k, b\rangle - \langle x_k, Ax_k\rangle > 0$ for real inner products.

The proof is by induction on $k$ with `MINRES.re_inner_iterate_residual_succ` and Lemma A.5
(`MINRES.PosCurvaturePrefix.inner_d_residual_pos`) for $j = 0$. -/
theorem PosCurvaturePrefix.inner_iterate_residual_pos (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) (hk1 : 1 ≤ k) (hk : k < grade A b) :
    0 < RCLike.re (inner 𝕜 (iterate A b k) (residual A b k)) := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    have := h.inner_d_residual_pos hA (j := 0) (by omega) (by omega) (by omega)
    rw [re_inner_iterate_residual_succ hA hk.le]
    simpa [iterate] using this
  | succ k hk1 ih =>
    have := h.inner_d_residual_pos hA (j := 0) (by omega) (by omega) (by omega)
    rw [re_inner_iterate_residual_succ hA hk.le]
    have := ih (h.mono (by omega)) (by omega)
    simp only [Nat.sub_zero] at *
    positivity

/-- If MINRES has not detected nonpositive curvature in its first $g$ iterations, then
$r_g = 0$: the hypothesis forces $\gamma^{(2)}_g \ne 0$, that is $b \in \operatorname{range} A$. -/
theorem PosCurvaturePrefix.residual_grade_eq_zero (hA : A.IsSymmetric)
    (h : PosCurvaturePrefix A b (grade A b)) : residual A b (grade A b) = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp [residual, iterate]
  have hg : 1 ≤ grade A b := grade_pos_of_ne_zero A b hb
  exact (residual_grade_eq_zero_iff_mem_range hA).2
    ((residual_grade_eq hA hb).1 (h.gamma2_pos hg le_rfl).ne')

/-- Let $A$ be a symmetric operator on $E$ and let $b \in E$ have a finite-dimensional full Krylov
space. If MINRES has not detected nonpositive curvature in its first $k$ iterations
(`MINRES.PosCurvaturePrefix A b k`), then
$$\operatorname{Re}\langle x_k, r_k\rangle \ge 0,$$
that is $\langle x_k, b\rangle - \langle x_k, Ax_k\rangle \ge 0$ for real inner products. This
is the form of Theorem 3.8 and Remark 3.10(i) of [liu2022minres] used in Lemma 13 of the Newton-MR
analysis of Liu and Roosta, with $b = -g$.

The inequality is strict for $1 \le k < g$
(`MINRES.PosCurvaturePrefix.inner_iterate_residual_pos`). At $k = 0$, $x_0 = 0$; at $k = g$ the
hypothesis forces $\gamma^{(2)}_g \ne 0$, so $b \in \operatorname{range} A$ and $r_g = 0$. -/
theorem PosCurvaturePrefix.inner_iterate_residual_nonneg (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) :
    0 ≤ RCLike.re (inner 𝕜 (iterate A b k) (residual A b k)) := by
  have hk := h.le_grade
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [iterate]
  rcases hk.lt_or_eq with hk | rfl
  · exact (h.inner_iterate_residual_pos hA hk1 hk).le
  · rw [PosCurvaturePrefix.residual_grade_eq_zero hA h, inner_zero_right, map_zero]

/-! ### Inner products of the directions -/

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
variable (A b) in
/-- $x_n = \sum_{h=1}^{n} \tau_h d_h$. -/
theorem iterate_eq_sum (n : ℕ) :
    iterate A b n = ∑ h ∈ Icc 1 n, (tau A b h : 𝕜) • d A b h := by
  rw [iterate, qrIterate_eq_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [qr_coe]
  rfl

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
variable (A b) in
/-- $\langle v_m, d_n\rangle = 0$ for $m > n$, since $d_n \in \mathcal{K}_n(A, b)$. -/
theorem inner_v_d_eq_zero {m n : ℕ} (h : n < m) : inner 𝕜 (v A b m) (d A b n) = 0 :=
  inner_v_eq_zero_of_mem_subspace A b h (d_mem_subspace A b n)

/-- The coefficients of the directions in the Lanczos basis, the companion of Lemma A.4 of
[liu2022minres] (`MINRES.d_eq_sum`). If $\gamma^{(2)}_j \ne 0$ for $1 \le j \le n$ and
$1 \le m \le n \le g$, then
$$\langle v_m, d_n\rangle = \frac{(-1)^{n-m} q_{(n,n-m)}}{\prod_{t=0}^{n-m}\gamma^{(2)}_{m+t}}.$$
For $m > n$ the inner product is $0$ (`MINRES.inner_v_d_eq_zero`). -/
theorem inner_v_d {m n : ℕ} (hg : ∀ j, 1 ≤ j → j ≤ n → gamma2 A b j ≠ 0) (hm1 : 1 ≤ m)
    (hmn : m ≤ n) (hn : n ≤ grade A b) :
    inner 𝕜 (v A b m) (d A b n) = (((-1) ^ (n - m) * q A b n (n - m) /
      ∏ t ∈ range (n - m + 1), gamma2 A b (m + t) : ℝ) : 𝕜) := by
  rw [d_eq_sum A b hg, inner_sum, sum_eq_single (n - m)]
  · rw [inner_smul_right, show n - (n - m) = m by omega]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    rw [inner_self_eq_norm_sq_to_K, v_succ, Arnoldi.norm_vec_eq_one_of_lt_grade A b (by omega)]
    simp
  · intro l hl hne
    rw [mem_range] at hl
    rw [inner_smul_right, inner_v_v_eq_zero A b (by omega), mul_zero]
  · intro hmem
    exact absurd (mem_range.2 (by omega)) hmem

/-- **Lemma A.6** of [liu2022minres]. Let $A$ be a symmetric operator on $E$, let $b \in E$ have a
finite-dimensional full Krylov space with grade $g$, and suppose that MINRES has not detected
nonpositive curvature in its first $k$ iterations (`MINRES.PosCurvaturePrefix A b k`). For
$0 \le j \le i < k$,
$$(-1)^i\,\tau_k\tau_{k-j}\operatorname{Re}\langle d_{k-j}, v_{k-i}\rangle > 0.$$

**Generalization.** The source assumes the absence of nonpositive curvature for $1 \le k < g$,
and separately treats $k = g$; here one statement covers $1 \le k \le g$ under the hypothesis on
the first $k$ iterations.

The inner product is the coefficient of $v_{k-i}$ in $d_{k-j}$ (`MINRES.inner_v_d`), which is
positive up to the sign $(-1)^{i-j}$ by Theorem 3.7 for the shorter prefix $k - j$; the signs of
$\tau_k$ and $\tau_{k-j}$ are given by (A.1c). -/
theorem PosCurvaturePrefix.inner_d_v_pos (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) {i j : ℕ} (hji : j ≤ i) (hi : i < k) :
    0 < (-1) ^ i * tau A b k * tau A b (k - j) *
      RCLike.re (inner 𝕜 (d A b (k - j)) (v A b (k - i))) := by
  have hk := h.le_grade
  rw [inner_re_symm, inner_v_d (fun t ht1 ht => (h.gamma2_pos ht1 (by omega)).ne') (by omega)
    (by omega) (by omega), RCLike.ofReal_re, show k - j - (k - i) = i - j by omega]
  have hq := (h.mono (show k - j ≤ k by omega)).q_pos hA (l := i - j) (by omega)
  have hprod : 0 < ∏ t ∈ range (i - j + 1), gamma2 A b (k - i + t) := prod_pos fun t ht => by
    rw [mem_range] at ht
    exact h.gamma2_pos (by omega) (by omega)
  have hτ := (h.sign_pattern (i := k) (by omega) le_rfl).2.2
  have hτ' := (h.sign_pattern (i := k - j) (by omega) (by omega)).2.2
  have e : (-1 : ℝ) ^ i * (-1) ^ (i - j) = (-1) ^ (k + 1) * (-1) ^ (k - j + 1) := by
    rw [← pow_add, ← pow_add, show i + (i - j) = j + 2 * (i - j) by omega,
      show k + 1 + (k - j + 1) = j + 2 * (k - j + 1) by omega, pow_add, pow_add, pow_mul,
      pow_mul]
    norm_num
  have : (-1) ^ i * tau A b k * tau A b (k - j) * ((-1) ^ (i - j) * q A b (k - j) (i - j) /
      ∏ t ∈ range (i - j + 1), gamma2 A b (k - i + t)) =
        ((-1) ^ (k + 1) * tau A b k) * ((-1) ^ (k - j + 1) * tau A b (k - j)) *
          (q A b (k - j) (i - j) / ∏ t ∈ range (i - j + 1), gamma2 A b (k - i + t)) := by
    linear_combination (tau A b k * tau A b (k - j) * (q A b (k - j) (i - j) /
      ∏ t ∈ range (i - j + 1), gamma2 A b (k - i + t))) * e
  rw [this]
  exact mul_pos (mul_pos hτ hτ') (div_pos hq hprod)

/-- Let $A$ be symmetric, let $b$ have a finite-dimensional full Krylov space, and suppose that
MINRES has not detected nonpositive curvature in its first $k$ iterations. For $1 \le n \le k$,
$$\tau_k\tau_n\operatorname{Re}\langle d_k, d_n\rangle > 0.$$ -/
theorem PosCurvaturePrefix.inner_d_d_pos (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ k) :
    0 < tau A b k * tau A b n * RCLike.re (inner 𝕜 (d A b k) (d A b n)) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = k - j := ⟨k - n, by omega⟩
  rw [d_eq_sum A b (k := k) fun i hi1 hi => (h.gamma2_pos hi1 hi).ne', sum_inner, map_sum,
    mul_sum]
  have key : ∀ l ∈ range k, tau A b k * tau A b (k - j) * RCLike.re (inner 𝕜
      ((((-1) ^ l * q A b k l / ∏ m ∈ range (l + 1), gamma2 A b (k - l + m) : ℝ) : 𝕜) •
        v A b (k - l)) (d A b (k - j))) =
      q A b k l / (∏ m ∈ range (l + 1), gamma2 A b (k - l + m)) * ((-1) ^ l * tau A b k *
        tau A b (k - j) * RCLike.re (inner 𝕜 (d A b (k - j)) (v A b (k - l)))) := by
    intro l _
    rw [inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_re_symm]
    ring
  have hpos : ∀ l, j ≤ l → l < k → 0 < q A b k l / (∏ m ∈ range (l + 1),
      gamma2 A b (k - l + m)) * ((-1) ^ l * tau A b k * tau A b (k - j) *
        RCLike.re (inner 𝕜 (d A b (k - j)) (v A b (k - l)))) := fun l hjl hl =>
    mul_pos (div_pos (h.q_pos hA hl) (prod_pos fun m hm => by
      rw [mem_range] at hm
      exact h.gamma2_pos (by omega) (by omega))) (h.inner_d_v_pos hA hjl hl)
  rw [sum_congr rfl key]
  refine sum_pos' (fun l hl => ?_) ⟨k - 1, mem_range.2 (by omega), hpos _ (by omega) (by omega)⟩
  rw [mem_range] at hl
  by_cases hjl : j ≤ l
  · exact (hpos l hjl hl).le
  · rw [inner_eq_zero_symm.1 (inner_v_d_eq_zero A b (by omega))]
    simp

/-- **Lemma A.7** of [liu2022minres]. Let $A$ be a symmetric operator on $E$, let $b \in E$ have a
finite-dimensional full Krylov space with grade $g$, and suppose that MINRES has not detected
nonpositive curvature in its first $k$ iterations (`MINRES.PosCurvaturePrefix A b k`). For
$0 \le j < k$,
$$\tau_k\operatorname{Re}\langle d_k, x_{k-j}\rangle > 0.$$

**Generalization.** As in `MINRES.PosCurvaturePrefix.inner_d_v_pos`, one statement covers
$1 \le k \le g$.

Since $x_{k-j} = \sum_{h=1}^{k-j}\tau_h d_h$ (`MINRES.iterate_eq_sum`), the claim follows from
$\tau_k\tau_h\operatorname{Re}\langle d_k, d_h\rangle > 0$ for $1 \le h \le k$
(`MINRES.PosCurvaturePrefix.inner_d_d_pos`), which expands $d_k$ by Lemma A.4 and uses
Lemma A.6. -/
theorem PosCurvaturePrefix.inner_d_iterate_pos (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) {j : ℕ} (hj : j < k) :
    0 < tau A b k * RCLike.re (inner 𝕜 (d A b k) (iterate A b (k - j))) := by
  rw [iterate_eq_sum, inner_sum, map_sum, mul_sum]
  refine sum_pos (fun n hn => ?_) ⟨1, mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  rw [mem_Icc] at hn
  rw [inner_smul_right, RCLike.re_ofReal_mul, ← mul_assoc]
  exact h.inner_d_d_pos hA hn.1 (by omega)

/-- **Lemma A.8** of [liu2022minres]. Let $A$ be a symmetric operator on $E$, let $b \in E$ have a
finite-dimensional full Krylov space with grade $g$, and suppose that MINRES has not detected
nonpositive curvature in its first $k$ iterations (`MINRES.PosCurvaturePrefix A b k`), with
$k \ge 1$. Then
$$\tau_k\operatorname{Re}\langle d_k, b\rangle > 0.$$

**Generalization.** As in `MINRES.PosCurvaturePrefix.inner_d_v_pos`, one statement covers
$1 \le k \le g$. The source also gives the value $\tau_k\langle d_k, b\rangle =
(-1)^{k-1}\tau_k\beta_1 q_{(k,k-1)} / \prod_{l=1}^{k}\gamma^{(2)}_l$; only the sign is stated
here.

It is Lemma A.5 (`MINRES.PosCurvaturePrefix.inner_d_residual_pos`) for $j = k$, since $r_0 = b$. -/
theorem PosCurvaturePrefix.inner_d_rhs_pos (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) (hk1 : 1 ≤ k) :
    0 < tau A b k * RCLike.re (inner 𝕜 (d A b k) b) := by
  have := h.inner_d_residual_pos hA (j := k) hk1 le_rfl fun _ => hk1
  simpa [residual, iterate] using this

/-! ### Theorem 3.8 -/

/-- For $m \le n + 1 \le g$, $\langle x_m, r_{n+1}\rangle = s_{n+1}^2\langle x_m, r_n\rangle$ (real
parts), since $x_m \in \mathcal{K}_m(A, b)$ is orthogonal to $v_{n+2}$. -/
theorem re_inner_iterate_residual_succ_right (hA : A.IsSymmetric) {m n : ℕ} (hmn : m ≤ n + 1)
    (hn : n + 1 ≤ grade A b) :
    RCLike.re (inner 𝕜 (iterate A b m) (residual A b (n + 1))) =
      s A b (n + 1) ^ 2 * RCLike.re (inner 𝕜 (iterate A b m) (residual A b n)) := by
  have hx : inner 𝕜 (iterate A b m) (v A b (n + 2)) = 0 := by
    rw [inner_eq_zero_symm]
    exact inner_v_eq_zero_of_mem_subspace A b (by omega) (iterate_mem_subspace A b m)
  rw [residual_recurrence hA hn, inner_sub_right, inner_smul_right, inner_smul_right, hx,
    mul_zero, sub_zero, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]

/-- Part (3.8b) of Theorem 3.8 of [liu2022minres]: under `MINRES.PosCurvaturePrefix A b k` with
$1 \le k < g$, $\operatorname{Re}\langle x_{k-1}, r_k\rangle < \operatorname{Re}\langle x_k,
r_k\rangle$. -/
theorem PosCurvaturePrefix.inner_prev_iterate_residual_lt (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) (hk1 : 1 ≤ k) (hk : k < grade A b) :
    RCLike.re (inner 𝕜 (iterate A b (k - 1)) (residual A b k)) <
      RCLike.re (inner 𝕜 (iterate A b k) (residual A b k)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have := h.inner_d_residual_pos hA (j := 0) hk1 (by omega) (by omega)
  rw [Nat.sub_zero] at this
  rw [Nat.add_sub_cancel, iterate_succ, inner_add_left, inner_smul_left, RCLike.conj_ofReal,
    map_add, RCLike.re_ofReal_mul]
  linarith

/-- Part (3.8b) of Theorem 3.8 of [liu2022minres]: under `MINRES.PosCurvaturePrefix A b k` with
$2 \le k < g$, $\operatorname{Re}\langle x_{k-1}, r_k\rangle > 0$. (For $k = 1$ it is $0$, since
$x_0 = 0$.) -/
theorem PosCurvaturePrefix.inner_prev_iterate_residual_pos (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) (hk2 : 2 ≤ k) (hk : k < grade A b) :
    0 < RCLike.re (inner 𝕜 (iterate A b (k - 1)) (residual A b k)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  rw [Nat.add_sub_cancel, re_inner_iterate_residual_succ_right hA (by omega) hk.le]
  exact mul_pos (pow_pos (s_pos_of_lt_grade (by omega) hk) 2)
    ((h.mono (by omega)).inner_iterate_residual_pos hA (by omega) (by omega))

/-- Part (3.8c) of **Theorem 3.8** of [liu2022minres], with Remark 3.10(i). Let $A$ be a
symmetric operator on $E$, let $b \in E$ have a finite-dimensional full Krylov space with grade
$g$, and suppose that MINRES has not detected nonpositive curvature in its first $k$ iterations
(`MINRES.PosCurvaturePrefix A b k`), with $k \ge 1$. Then
$$\operatorname{Re}\langle x_k, r_k\rangle < \operatorname{Re}\langle x_k, r_{k-1}\rangle.$$

For $k < g$, together with `MINRES.PosCurvaturePrefix.inner_iterate_residual_pos` this is
$\langle x_k, r_{k-1}\rangle > \langle x_k, r_k\rangle > 0$; the proof uses
$\langle x_k, r_k\rangle = s_k^2\langle x_k, r_{k-1}\rangle$
(`MINRES.re_inner_iterate_residual_succ_right`) with $0 < s_k < 1$. For $k = g$ the hypothesis
forces $r_g = 0$, and $\langle x_g, r_{g-1}\rangle = \langle x_{g-1}, r_{g-1}\rangle +
\tau_g\langle d_g, r_{g-1}\rangle > 0$ by Lemma A.5 with $j = 1$. -/
theorem PosCurvaturePrefix.inner_iterate_residual_lt (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) (hk1 : 1 ≤ k) :
    RCLike.re (inner 𝕜 (iterate A b k) (residual A b k)) <
      RCLike.re (inner 𝕜 (iterate A b k) (residual A b (k - 1))) := by
  rcases h.le_grade.lt_or_eq with hk | hk
  · have hpos := h.inner_iterate_residual_pos hA hk1 hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [Nat.add_sub_cancel]
    rw [re_inner_iterate_residual_succ_right hA le_rfl hk.le] at hpos ⊢
    have hs := s_pos_of_lt_grade (A := A) (b := b) hk1 hk
    have hs1 := h.s_lt_one (i := n + 1) le_rfl
    have hX : 0 < RCLike.re (inner 𝕜 (iterate A b (n + 1)) (residual A b n)) :=
      pos_of_mul_pos_right hpos (by positivity)
    have : s A b (n + 1) ^ 2 < 1 := by nlinarith
    nlinarith
  · have hd := h.inner_d_residual_pos hA (j := 1) hk1 hk1 fun _ => le_rfl
    have hx := (h.mono (Nat.sub_le k 1)).inner_iterate_residual_nonneg hA
    subst hk
    rw [PosCurvaturePrefix.residual_grade_eq_zero hA h, inner_zero_right, map_zero]
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hk1
    rw [hn] at hd hx ⊢
    rw [Nat.add_sub_cancel, iterate_succ, inner_add_left, inner_smul_left, RCLike.conj_ofReal,
      map_add, RCLike.re_ofReal_mul]
    rw [Nat.add_sub_cancel] at hd hx
    linarith

/-! ### Theorem 3.11 -/

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
/-- A quadratic $\omega \mapsto c - 2B\omega + a\omega^2$ with $0 < a \le B$ is strictly
decreasing on $(-\infty, 1]$. -/
private theorem strictAntiOn_quadratic {a B c : ℝ} (ha : 0 < a) (hB : a ≤ B) :
    StrictAntiOn (fun ω : ℝ => c - 2 * B * ω + a * ω ^ 2) (Set.Iic 1) := by
  intro x hx y hy hxy
  simp only [Set.mem_Iic] at hx hy
  have e : (c - 2 * B * x + a * x ^ 2) - (c - 2 * B * y + a * y ^ 2) =
      (y - x) * (2 * B - a * (x + y)) := by ring
  have : a * (x + y) < 2 * B := by nlinarith
  change c - 2 * B * y + a * y ^ 2 < c - 2 * B * x + a * x ^ 2
  nlinarith [mul_pos (sub_pos.2 hxy) (sub_pos.2 this)]

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
/-- A quadratic $\omega \mapsto c + 2B\omega + a\omega^2$ with $a > 0$ and $B \ge 0$ is strictly
increasing on $[0, \infty)$. -/
private theorem strictMonoOn_quadratic {a B c : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    StrictMonoOn (fun ω : ℝ => c + 2 * B * ω + a * ω ^ 2) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have e : (c + 2 * B * y + a * y ^ 2) - (c + 2 * B * x + a * x ^ 2) =
      (y - x) * (2 * B + a * (x + y)) := by ring
  have : 0 < 2 * B + a * (x + y) := by nlinarith
  change c + 2 * B * x + a * x ^ 2 < c + 2 * B * y + a * y ^ 2
  nlinarith [mul_pos (sub_pos.2 hxy) this]

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
/-- $r_{k+1} = r_k - \tau_{k+1} A d_{k+1}$. -/
theorem residual_succ (k : ℕ) :
    residual A b (k + 1) = residual A b k - (tau A b (k + 1) : 𝕜) • A (d A b (k + 1)) := by
  rw [residual, residual, iterate_succ, map_add, map_smul]
  abel

/-- Under `MINRES.PosCurvaturePrefix A b k` with $k \ge 1$,
$\tau_k\operatorname{Re}\langle d_k, r_k\rangle \ge 0$: it is positive for $k < g$ (Lemma A.5)
and $0$ for $k = g$, where $r_g = 0$. -/
theorem PosCurvaturePrefix.inner_d_residual_nonneg (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) (hk1 : 1 ≤ k) :
    0 ≤ tau A b k * RCLike.re (inner 𝕜 (d A b k) (residual A b k)) := by
  rcases h.le_grade.lt_or_eq with hk | rfl
  · simpa using (h.inner_d_residual_pos hA (j := 0) hk1 (by omega) (by omega)).le
  · rw [PosCurvaturePrefix.residual_grade_eq_zero hA h, inner_zero_right, map_zero, mul_zero]

/-- The curvature of the update: under `MINRES.PosCurvaturePrefix A b k` with $k \ge 1$,
$\tau_k^2\operatorname{Re}\langle d_k, Ad_k\rangle > 0$ and
$\tau_k^2\operatorname{Re}\langle d_k, Ad_k\rangle \le \tau_k\operatorname{Re}\langle d_k,
r_{k-1}\rangle$. -/
private theorem PosCurvaturePrefix.curvature (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) (hk1 : 1 ≤ k) :
    0 < tau A b k ^ 2 * RCLike.re (inner 𝕜 (d A b k) (A (d A b k))) ∧
      tau A b k ^ 2 * RCLike.re (inner 𝕜 (d A b k) (A (d A b k))) ≤
        tau A b k * RCLike.re (inner 𝕜 (d A b k) (residual A b (k - 1))) := by
  have hpos := h.inner_d_residual_pos hA (j := 1) hk1 hk1 fun _ => le_rfl
  have hτ : tau A b k ≠ 0 := fun h0 => by simp [h0] at hpos
  have hd : d A b k ≠ 0 := fun h0 => by simp [h0] at hpos
  have hAd := (posCurvaturePrefix_iff_inner_apply_pos hA h.le_grade).1 h _
    (d_mem_subspace A b k) hd
  refine ⟨by positivity, ?_⟩
  have hnn := h.inner_d_residual_nonneg hA hk1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [residual_succ, inner_sub_right, inner_smul_right, map_sub, RCLike.re_ofReal_mul] at hnn
  rw [Nat.add_sub_cancel]
  nlinarith

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
/-- For a symmetric operator $A$, $e, y \in E$ and $t \in \mathbb{R}$,
$\operatorname{Re}\langle e - ty, A(e - ty)\rangle = \operatorname{Re}\langle e, Ae\rangle -
2t\operatorname{Re}\langle y, Ae\rangle + t^2\operatorname{Re}\langle y, Ay\rangle$. -/
private theorem re_inner_sub_smul_apply (hA : A.IsSymmetric) (e y : E) (t : ℝ) :
    RCLike.re (inner 𝕜 (e - (t : 𝕜) • y) (A (e - (t : 𝕜) • y))) =
      RCLike.re (inner 𝕜 e (A e)) - 2 * t * RCLike.re (inner 𝕜 y (A e)) +
        t ^ 2 * RCLike.re (inner 𝕜 y (A y)) := by
  have hsym : RCLike.re (inner 𝕜 e (A y)) = RCLike.re (inner 𝕜 y (A e)) := by
    rw [← hA, inner_re_symm]
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
    inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [map_sub, RCLike.conj_ofReal, ← mul_assoc, ← RCLike.ofReal_mul,
    RCLike.re_ofReal_mul, hsym]
  ring

/-- **Theorem 3.11(b)** of [liu2022minres]. Let $A$ be a symmetric operator on $E$, let $b \in E$
have a finite-dimensional full Krylov space with grade $g$, and suppose that MINRES has not
detected nonpositive curvature in its first $k$ iterations (`MINRES.PosCurvaturePrefix A b k`),
with $k \ge 1$, and let $Ax^* = b$. Then
$$\omega \mapsto \operatorname{Re}\langle x^* - y(\omega), A(x^* - y(\omega))\rangle,
\qquad y(\omega) = x_{k-1} + \omega\tau_k d_k,$$
is strictly decreasing on $(-\infty, 1]$.

**Generalization.** The source assumes the absence of nonpositive curvature for $1 \le k < g$
and treats $k = g$ in Remark 3.12(i); here one statement covers $1 \le k \le g$ under the
hypothesis on the first $k$ iterations.

The function is the quadratic $(x^* - x_{k-1})^\top A(x^* - x_{k-1}) - 2\omega\tau_k\langle d_k,
r_{k-1}\rangle + \omega^2\tau_k^2\langle d_k, Ad_k\rangle$, with positive leading coefficient
because $d_k \in \mathcal{K}_k(A, b)$ and $A$ is positive definite on $\mathcal{K}_k(A, b)$
(`MINRES.posCurvaturePrefix_iff_inner_apply_pos`), and with slope
$-2\tau_k\langle d_k, r_k\rangle \le 0$ at $\omega = 1$. The source writes
$\|x\|_A^2 = x^\top Ax$; since $A$ may be indefinite, the quadratic form itself is stated; where
$A \succeq 0$, strict decrease of the form is strict decrease of $\|\cdot\|_A$. -/
theorem PosCurvaturePrefix.strictAntiOn_inner_error_apply_error (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) (hk1 : 1 ≤ k) {xs : E} (hxs : A xs = b) :
    StrictAntiOn (fun ω : ℝ => RCLike.re (inner 𝕜
      (xs - (iterate A b (k - 1) + ((ω * tau A b k : ℝ) : 𝕜) • d A b k))
      (A (xs - (iterate A b (k - 1) + ((ω * tau A b k : ℝ) : 𝕜) • d A b k))))) (Set.Iic 1) := by
  obtain ⟨ha, hB⟩ := h.curvature hA hk1
  have hAe : A (xs - iterate A b (k - 1)) = residual A b (k - 1) := by rw [map_sub, hxs]
  have key : ∀ ω : ℝ, RCLike.re (inner 𝕜
      (xs - (iterate A b (k - 1) + ((ω * tau A b k : ℝ) : 𝕜) • d A b k))
      (A (xs - (iterate A b (k - 1) + ((ω * tau A b k : ℝ) : 𝕜) • d A b k)))) =
      RCLike.re (inner 𝕜 (xs - iterate A b (k - 1)) (A (xs - iterate A b (k - 1)))) -
        2 * (tau A b k * RCLike.re (inner 𝕜 (d A b k) (residual A b (k - 1)))) * ω +
        tau A b k ^ 2 * RCLike.re (inner 𝕜 (d A b k) (A (d A b k))) * ω ^ 2 := fun ω => by
    rw [← sub_sub, re_inner_sub_smul_apply hA, hAe]
    ring
  simp only [key]
  exact strictAntiOn_quadratic ha hB

/-- **Theorem 3.11(a)** of [liu2022minres]. Let $A$ be a symmetric operator on $E$, let $b \in E$
have a finite-dimensional full Krylov space with grade $g$, and suppose that MINRES has not
detected nonpositive curvature in its first $k$ iterations (`MINRES.PosCurvaturePrefix A b k`),
with $k \ge 1$, and let $Ax^* = b$. Then
$$\operatorname{Re}\langle x^* - x_k, A(x^* - x_k)\rangle <
\operatorname{Re}\langle x^* - x_{k-1}, A(x^* - x_{k-1})\rangle.$$

**Generalization.** One statement covers $1 \le k \le g$, including Remark 3.12(i) for $k = g$,
under the hypothesis on the first $k$ iterations.

It is `MINRES.PosCurvaturePrefix.strictAntiOn_inner_error_apply_error` at $\omega = 0$ and
$\omega = 1$. The source writes $\|x\|_A^2 = x^\top Ax$; since $A$ may be indefinite, the
quadratic form itself is stated; where $A \succeq 0$, strict decrease of the form is strict
decrease of $\|\cdot\|_A$. -/
theorem PosCurvaturePrefix.inner_error_apply_error_lt (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) (hk1 : 1 ≤ k) {xs : E} (hxs : A xs = b) :
    RCLike.re (inner 𝕜 (xs - iterate A b k) (A (xs - iterate A b k))) <
      RCLike.re (inner 𝕜 (xs - iterate A b (k - 1)) (A (xs - iterate A b (k - 1)))) := by
  have := h.strictAntiOn_inner_error_apply_error hA hk1 hxs
    (show (0 : ℝ) ∈ Set.Iic 1 by norm_num) (show (1 : ℝ) ∈ Set.Iic 1 by norm_num) zero_lt_one
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  simp only [zero_mul, one_mul, RCLike.ofReal_zero, zero_smul, add_zero, Nat.add_sub_cancel]
    at this
  rwa [Nat.add_sub_cancel, iterate_succ]

/-- **Theorem 3.11(d)** of [liu2022minres]. Let $A$ be a symmetric operator on $E$, let $b \in E$
have a finite-dimensional full Krylov space with grade $g$, and suppose that MINRES has not
detected nonpositive curvature in its first $k$ iterations (`MINRES.PosCurvaturePrefix A b k`),
with $k \ge 1$. Then, with the energy functional $m(x) = \frac12\operatorname{Re}\langle Ax,
x\rangle - \operatorname{Re}\langle b, x\rangle$ (`energyFunctional A b`),
$$\omega \mapsto m(x_{k-1} + \omega\tau_k d_k)$$
is strictly decreasing on $(-\infty, 1]$.

**Generalization.** One statement covers $1 \le k \le g$ under the hypothesis on the first $k$
iterations; no solution of $Ax = b$ is needed.

The function is the quadratic $m(x_{k-1}) - \omega\tau_k\langle d_k, r_{k-1}\rangle +
\frac12\omega^2\tau_k^2\langle d_k, Ad_k\rangle$, as in
`MINRES.PosCurvaturePrefix.strictAntiOn_inner_error_apply_error`. -/
theorem PosCurvaturePrefix.strictAntiOn_energyFunctional (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) (hk1 : 1 ≤ k) :
    StrictAntiOn (fun ω : ℝ => energyFunctional A b
      (iterate A b (k - 1) + ((ω * tau A b k : ℝ) : 𝕜) • d A b k)) (Set.Iic 1) := by
  obtain ⟨ha, hB⟩ := h.curvature hA hk1
  have hr : A (iterate A b (k - 1)) - b = -residual A b (k - 1) := by
    rw [residual]
    abel
  have key : ∀ ω : ℝ, energyFunctional A b
      (iterate A b (k - 1) + ((ω * tau A b k : ℝ) : 𝕜) • d A b k) =
      energyFunctional A b (iterate A b (k - 1)) -
        2 * (tau A b k * RCLike.re (inner 𝕜 (d A b k) (residual A b (k - 1))) / 2) * ω +
        tau A b k ^ 2 * RCLike.re (inner 𝕜 (d A b k) (A (d A b k))) / 2 * ω ^ 2 := fun ω => by
    rw [hA.energyFunctional_add, hr, map_smul, inner_neg_left, inner_smul_right,
      inner_smul_left, inner_smul_right, RCLike.conj_ofReal, map_neg, RCLike.re_ofReal_mul,
      ← mul_assoc, ← RCLike.ofReal_mul, RCLike.re_ofReal_mul,
      inner_re_symm (residual A b (k - 1)), inner_re_symm (A (d A b k))]
    ring
  simp only [key]
  exact strictAntiOn_quadratic (by linarith) (by linarith)

/-- **Theorem 3.11(c)** of [liu2022minres]. Let $A$ be a symmetric operator on $E$, let $b \in E$
have a finite-dimensional full Krylov space with grade $g$, and suppose that MINRES has not
detected nonpositive curvature in its first $k$ iterations (`MINRES.PosCurvaturePrefix A b k`),
with $k \ge 1$. Then $m(x_k) < m(x_{k-1})$ for the energy functional $m(x) =
\frac12\operatorname{Re}\langle Ax, x\rangle - \operatorname{Re}\langle b, x\rangle$
(`energyFunctional A b`).

**Generalization.** One statement covers $1 \le k \le g$ under the hypothesis on the first $k$
iterations.

It is `MINRES.PosCurvaturePrefix.strictAntiOn_energyFunctional` at $\omega = 0$ and
$\omega = 1$. -/
theorem PosCurvaturePrefix.energyFunctional_iterate_lt (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) (hk1 : 1 ≤ k) :
    energyFunctional A b (iterate A b k) < energyFunctional A b (iterate A b (k - 1)) := by
  have := h.strictAntiOn_energyFunctional hA hk1
    (show (0 : ℝ) ∈ Set.Iic 1 by norm_num) (show (1 : ℝ) ∈ Set.Iic 1 by norm_num) zero_lt_one
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  simp only [zero_mul, one_mul, RCLike.ofReal_zero, zero_smul, add_zero, Nat.add_sub_cancel]
    at this
  rwa [Nat.add_sub_cancel, iterate_succ]

/-- **Theorem 3.11(f)** of [liu2022minres]. Let $A$ be a symmetric operator on $E$, let $b \in E$
have a finite-dimensional full Krylov space with grade $g$, and suppose that MINRES has not
detected nonpositive curvature in its first $k$ iterations (`MINRES.PosCurvaturePrefix A b k`),
with $k \ge 1$. Then
$$\omega \mapsto \|x_{k-1} + \omega\tau_k d_k\|$$
is strictly increasing on $[0, \infty)$.

**Generalization.** One statement covers $1 \le k \le g$ under the hypothesis on the first $k$
iterations.

The square of the norm is a quadratic in $\omega$ with leading coefficient
$\tau_k^2\|d_k\|^2 > 0$ and linear coefficient $2\tau_k\langle d_k, x_{k-1}\rangle \ge 0$, by
Lemma A.7 (`MINRES.PosCurvaturePrefix.inner_d_iterate_pos`) for $k \ge 2$ and $x_0 = 0$. -/
theorem PosCurvaturePrefix.strictMonoOn_norm (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) (hk1 : 1 ≤ k) :
    StrictMonoOn (fun ω : ℝ => ‖iterate A b (k - 1) + ((ω * tau A b k : ℝ) : 𝕜) • d A b k‖)
      (Set.Ici 0) := by
  have hpos := h.inner_d_residual_pos hA (j := 1) hk1 hk1 fun _ => le_rfl
  have hτ : tau A b k ≠ 0 := fun h0 => by simp [h0] at hpos
  have hd : d A b k ≠ 0 := fun h0 => by simp [h0] at hpos
  have hB : 0 ≤ tau A b k * RCLike.re (inner 𝕜 (d A b k) (iterate A b (k - 1))) := by
    rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
    · simp [iterate]
    · exact (h.inner_d_iterate_pos hA (j := 1) (by omega)).le
  have key : ∀ ω : ℝ, ‖iterate A b (k - 1) + ((ω * tau A b k : ℝ) : 𝕜) • d A b k‖ ^ 2 =
      ‖iterate A b (k - 1)‖ ^ 2 +
        2 * (tau A b k * RCLike.re (inner 𝕜 (d A b k) (iterate A b (k - 1)))) * ω +
        (tau A b k ^ 2 * ‖d A b k‖ ^ 2) * ω ^ 2 := fun ω => by
    rw [norm_add_sq (𝕜 := 𝕜), inner_smul_right, RCLike.re_ofReal_mul, norm_smul, RCLike.norm_ofReal,
      inner_re_symm, mul_pow, sq_abs]
    ring
  have hq := strictMonoOn_quadratic (c := ‖iterate A b (k - 1)‖ ^ 2)
    (by positivity : 0 < tau A b k ^ 2 * ‖d A b k‖ ^ 2) hB
  intro x hx y hy hxy
  have := hq hx hy hxy
  simp only [← key] at this
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this

/-- **Theorem 3.11(e)** of [liu2022minres]. Let $A$ be a symmetric operator on $E$, let $b \in E$
have a finite-dimensional full Krylov space with grade $g$, and suppose that MINRES has not
detected nonpositive curvature in its first $k$ iterations (`MINRES.PosCurvaturePrefix A b k`),
with $k \ge 1$. Then
$$\|x_{k-1}\| < \|x_k\|.$$

**Generalization.** One statement covers $1 \le k \le g$ under the hypothesis on the first $k$
iterations.

It is `MINRES.PosCurvaturePrefix.strictMonoOn_norm` at $\omega = 0$ and $\omega = 1$. Compare
`CR.norm_iterate_lt_of_pos`, which assumes positivity up to termination. -/
theorem PosCurvaturePrefix.norm_iterate_lt (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) (hk1 : 1 ≤ k) :
    ‖iterate A b (k - 1)‖ < ‖iterate A b k‖ := by
  have := h.strictMonoOn_norm hA hk1
    (show (0 : ℝ) ∈ Set.Ici 0 by norm_num) (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) zero_lt_one
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  simp only [zero_mul, one_mul, RCLike.ofReal_zero, zero_smul, add_zero, Nat.add_sub_cancel]
    at this
  rwa [Nat.add_sub_cancel, iterate_succ]

/-- **Theorem 3.11(g)** of [liu2022minres]. Let $A$ be a symmetric operator on $E$, let $b \in E$
have a finite-dimensional full Krylov space with grade $g$, and suppose that MINRES has not
detected nonpositive curvature in its first $k$ iterations (`MINRES.PosCurvaturePrefix A b k`),
with $k \ge 1$. Then
$$\operatorname{Re}\langle x_{k-1}, b\rangle < \operatorname{Re}\langle x_k, b\rangle.$$

**Generalization.** One statement covers $1 \le k \le g$ under the hypothesis on the first $k$
iterations.

The difference is $\tau_k\operatorname{Re}\langle d_k, b\rangle > 0$, Lemma A.8
(`MINRES.PosCurvaturePrefix.inner_d_rhs_pos`). -/
theorem PosCurvaturePrefix.inner_iterate_rhs_lt (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) (hk1 : 1 ≤ k) :
    RCLike.re (inner 𝕜 (iterate A b (k - 1)) b) < RCLike.re (inner 𝕜 (iterate A b k) b) := by
  have := h.inner_d_rhs_pos hA hk1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [Nat.add_sub_cancel, iterate_succ, inner_add_left, inner_smul_left, RCLike.conj_ofReal,
    map_add, RCLike.re_ofReal_mul]
  linarith

end MINRES
