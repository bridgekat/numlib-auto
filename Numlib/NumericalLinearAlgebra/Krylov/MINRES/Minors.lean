/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.NonpositiveCurvature
import Numlib.LinearAlgebra.Matrix.Special.Continuant

/-!
# Trailing minors of the MINRES matrices

Let $A$ be an operator on an inner product space $E$ over $\mathbb{K} = \mathbb{R}$ or
$\mathbb{C}$, $b \in E$, and let $\alpha_k, \beta_k, c_k, s_k, \gamma^{(1)}_k, \delta^{(2)}_k,
\epsilon_k, \gamma^{(2)}_k$ and $v_k, d_k$ be the Lanczos and MINRES quantities of
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Hermitian`, with the 1-based indexing of
[liu2022minres]. This file studies the determinants of the trailing $l \times l$ blocks
$$p_{(k,l)} = \det\begin{bmatrix}\alpha_{k-l+1} & \beta_{k-l+2} \\ \beta_{k-l+2} & \ddots &
\ddots \\ & \ddots & \alpha_k\end{bmatrix},\qquad
q_{(k,l)} = \det\begin{bmatrix}\delta^{(2)}_{k-l+1} & \epsilon_{k-l+2} \\
\gamma^{(2)}_{k-l+1} & \ddots & \ddots \\ & \gamma^{(2)}_{k-1} & \delta^{(2)}_k\end{bmatrix}$$
of the Lanczos matrix $T_k$ ((3.4) of [liu2022minres]) and of the top-right
$(k-1) \times (k-1)$ block $S_k$ of the triangular factor $R_k$ ((3.5)), with
$p_{(k,0)} = q_{(k,0)} = 1$.

The minors satisfy the three-term recurrence (3.6) of the trailing minors of a tridiagonal matrix.
Combined with the recurrences of the MINRES scalars it gives the closed form (3.7) of $q_{(k,l)}$
in terms of $p_{(k,i)}$, which holds whenever the $\gamma^{(2)}_j$ involved are nonzero. As long
as MINRES has not detected nonpositive curvature, $T_k$ is positive definite, so $p_{(k,l)} > 0$,
and every term of (3.7) is positive by the sign pattern (A.1c): $q_{(k,l)} > 0$ (Theorem 3.7). The
direction $d_k$ is the combination
$$d_k = \sum_{l=0}^{k-1}\frac{(-1)^l q_{(k,l)}}{\prod_{m=0}^{l}\gamma^{(2)}_{k-l+m}}\,v_{k-l}$$
of the Lanczos vectors (Lemma A.4); its coefficients form the last column of $R_k^{-1}$.

## Main definitions

* `MINRES.p`: the trailing minor $p_{(k,l)}$ of $T_k$.
* `MINRES.q`: the trailing minor $q_{(k,l)}$ of $S_k$.

## Main results

* `MINRES.p_eq_det_submatrix`, `MINRES.q_eq_det_submatrix_rMatrix`: $p_{(k,l)}$ and $q_{(k,l)}$
  are determinants of submatrices of `Lanczos.tridiag A b k` and `MINRES.rMatrix`.
* `MINRES.q_add_two`: the recurrence (3.6); `MINRES.p_add_two` is its analogue for $p$, and
  `MINRES.q_add_two_add_two` is the recurrence along the last row.
* `MINRES.q_eq`: the closed form (3.7).
* `MINRES.PosCurvaturePrefix.p_pos`, `MINRES.PosCurvaturePrefix.q_pos`: positivity before
  nonpositive curvature, Theorem 3.7 of [liu2022minres].
* `MINRES.d_eq_sum`: the expansion of $d_k$, Lemma A.4 of [liu2022minres].

## Proof outline

The closed form (3.7) is proved by two-step induction on $l$, as in the computation
(A.2)–(A.9) of [liu2022minres]: substitute (3.7) for $q_{(k,l-1)}$ and $q_{(k,l-2)}$ into (3.6)
and simplify with $c_t\gamma^{(2)}_t = \gamma^{(1)}_t$, $s_t\gamma^{(2)}_t = \beta_{t+1}$,
$(\gamma^{(2)}_t)^2 = (\gamma^{(1)}_t)^2 + \beta_{t+1}^2$ and the recurrences of
$\gamma^{(1)}_t$, $\delta^{(2)}_t$ and $\epsilon_t$. Lemma A.4 is proved by induction on $k$
from $\gamma^{(2)}_k d_k = v_k - \delta^{(2)}_k d_{k-1} - \epsilon_k d_{k-2}$ and the recurrence of
$q_{(k,l)}$ along the last row of the block, instead of the repeated expansion of the source.

## Implementation notes

* The minors are total functions of $k$ and $l$: `MINRES.p A b k l` and `MINRES.q A b k l` are
  determinants of `Matrix.tridiagonalOfNat` matrices of order $l$, with indices written with
  natural-number subtraction; they are the intended minors for $l \le k$.
* The closed form and the expansion of $d_k$ assume only that the relevant $\gamma^{(2)}_j$ are
  nonzero, not the absence of nonpositive curvature. For $1 \le j < g$ this holds automatically
  (`MINRES.gamma2_pos_of_lt_grade`), and at $j = g$ it holds iff $b \in \operatorname{range} A$.
* Index ranges are a little wider than in the source: (3.7) is stated for $0 \le l < k$ and
  $q_{(k,l)} > 0$ for $0 \le l < k$.
-/

open Finset

namespace MINRES

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (A : E →ₗ[𝕜] E) (b : E)

/-! ### The trailing minors -/

/-- The **trailing principal minor** $p_{(k,l)}$ of the Lanczos matrix $T_k$ ((3.4) of
[liu2022minres]): the determinant of the $l \times l$ tridiagonal matrix with diagonal
$\alpha_{k-l+1}, \dots, \alpha_k$ and off-diagonal entries $\beta_{k-l+2}, \dots, \beta_k$,
$$p_{(k,l)} = \det\begin{bmatrix}\alpha_{k-l+1} & \beta_{k-l+2} \\ \beta_{k-l+2} & \ddots &
\ddots \\ & \ddots & \ddots & \beta_k \\ && \beta_k & \alpha_k\end{bmatrix},$$
so $p_{(k,0)} = 1$.

It is the determinant of `Matrix.tridiagonalOfNat` of order $l$ with diagonal
$i \mapsto \alpha_{k-l+1+i}$, subdiagonal $i \mapsto \beta_{k-l+1+i}$ and superdiagonal
$i \mapsto \beta_{k-l+2+i}$, with natural-number subtraction; it is the trailing minor of $T_k$
for $l \le k$ (`MINRES.p_eq_det_submatrix`). -/
noncomputable def p (k l : ℕ) : ℝ :=
  (Matrix.tridiagonalOfNat (fun i => alpha A b (k - l + 1 + i)) (fun i => beta A b (k - l + 1 + i))
    (fun i => beta A b (k - l + 2 + i)) l).det

/-- The **trailing minor** $q_{(k,l)}$ of the top-right $(k-1) \times (k-1)$ block $S_k$ of the
MINRES triangular factor $R_k$ ((3.5) of [liu2022minres]): the determinant
$$q_{(k,l)} = \det\begin{bmatrix}\delta^{(2)}_{k-l+1} & \epsilon_{k-l+2} \\
\gamma^{(2)}_{k-l+1} & \ddots & \ddots \\ & \ddots & \ddots & \epsilon_k \\
&& \gamma^{(2)}_{k-1} & \delta^{(2)}_k\end{bmatrix}$$
of order $l$, so $q_{(k,0)} = 1$.

It is the determinant of `Matrix.tridiagonalOfNat` of order $l$ with diagonal
$i \mapsto \delta^{(2)}_{k-l+1+i}$, subdiagonal $i \mapsto \gamma^{(2)}_{k-l+i}$ and superdiagonal
$i \mapsto \epsilon_{k-l+2+i}$, with natural-number subtraction; it is the trailing block of $S_k$
for $l < k$ (`MINRES.q_eq_det_submatrix_rMatrix`). -/
noncomputable def q (k l : ℕ) : ℝ :=
  (Matrix.tridiagonalOfNat (fun i => delta2 A b (k - l + 1 + i)) (fun i => gamma2 A b (k - l + i))
    (fun i => epsilon A b (k - l + 2 + i)) l).det

/-- $p_{(k,0)} = 1$. -/
@[simp] theorem p_zero (k : ℕ) : p A b k 0 = 1 := Matrix.det_tridiagonalOfNat_zero _ _ _

/-- $q_{(k,0)} = 1$. -/
@[simp] theorem q_zero (k : ℕ) : q A b k 0 = 1 := Matrix.det_tridiagonalOfNat_zero _ _ _

/-- $p_{(k,1)} = \alpha_k$ for $k \ge 1$. -/
theorem p_one {k : ℕ} (hk : 1 ≤ k) : p A b k 1 = alpha A b k := by
  rw [p, Matrix.det_tridiagonalOfNat_one]
  congr 1
  omega

/-- $q_{(k,1)} = \delta^{(2)}_k$ for $k \ge 1$. -/
theorem q_one {k : ℕ} (hk : 1 ≤ k) : q A b k 1 = delta2 A b k := by
  rw [q, Matrix.det_tridiagonalOfNat_one]
  congr 2
  omega

/-- For every $A$, $b$ and $l \le k$, $p_{(k,l)}$ is the determinant of the trailing principal
$l \times l$ submatrix of the Lanczos matrix $T_k$ = `Lanczos.tridiag A b k`:
$$p_{(k,l)} = \det (T_k)_{[k-l, k), [k-l, k)},$$
with 0-based row and column indices $k - l, \dots, k - 1$. This is the definition (3.4) of
[liu2022minres]. -/
theorem p_eq_det_submatrix {k l : ℕ} (hl : l ≤ k) :
    p A b k l = ((Lanczos.tridiag A b k).submatrix
      (fun i : Fin l => (⟨k - l + i, by omega⟩ : Fin k))
      (fun j : Fin l => (⟨k - l + j, by omega⟩ : Fin k))).det := by
  rw [p]
  congr 1
  ext i j
  simp only [Matrix.tridiagonalOfNat, Matrix.submatrix_apply, Lanczos.tridiag_apply,
    Matrix.of_apply]
  split_ifs <;> first | omega | rfl | (rw [← alpha_succ]; congr 1; omega) |
    (rw [← beta_add_two]; congr 1; omega)

/-- For every $A$, $b$ and $l < k$, $q_{(k,l)}$ is the determinant of the $l \times l$ submatrix of
$R_k$ = `MINRES.rMatrix (MINRES.alpha A b) (MINRES.beta A b) k` with the 0-based rows
$k - l - 1, \dots, k - 2$ and columns $k - l, \dots, k - 1$. These rows and columns form the
trailing principal $l \times l$ block of $S_k$, the submatrix of $R_k$ on the rows
$0, \dots, k - 2$ and the columns $1, \dots, k - 1$. This is the definition (3.5) of
[liu2022minres]. -/
theorem q_eq_det_submatrix_rMatrix {k l : ℕ} (hl : l < k) :
    q A b k l = ((rMatrix (alpha A b) (beta A b) k).submatrix
      (fun i : Fin l => (⟨k - l - 1 + i, by omega⟩ : Fin k))
      (fun j : Fin l => (⟨k - l + j, by omega⟩ : Fin k))).det := by
  rw [q]
  congr 1
  ext i j
  simp only [Matrix.tridiagonalOfNat, Matrix.submatrix_apply, rMatrix_apply, Matrix.of_apply,
    RCLike.ofReal_real_eq_id, id]
  split_ifs <;> first | omega | rfl | (dsimp only [delta2, gamma2, epsilon]; congr 2; omega)

/-- The three-term recurrence of the trailing minors of $T_k$: for $l + 2 \le k$,
$$p_{(k,l+2)} = \alpha_{k-l-1}p_{(k,l+1)} - \beta_{k-l}^2 p_{(k,l)}.$$ -/
theorem p_add_two {k l : ℕ} (hl : l + 2 ≤ k) :
    p A b k (l + 2) =
      alpha A b (k - l - 1) * p A b k (l + 1) - beta A b (k - l) ^ 2 * p A b k l := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + (l + 2) := ⟨k - (l + 2), by omega⟩
  have e1 : m + (l + 2) - (l + 1) = m + 1 := by omega
  have e2 : m + (l + 2) - l = m + 2 := by omega
  rw [p, Matrix.det_tridiagonalOfNat_add_two_shift, p, p]
  simp only [Nat.add_sub_cancel, e1, e2, show m + 2 - 1 = m + 1 by omega]
  ring_nf

/-- The recurrence (3.6) of [liu2022minres]. For every $A$, $b$ and $l + 2 \le k$,
$$q_{(k,l+2)} = \delta^{(2)}_{k-l-1}q_{(k,l+1)} - \gamma^{(2)}_{k-l-1}\epsilon_{k-l}q_{(k,l)},$$
the expansion of the determinant along its first row. With $q_{(k,0)} = 1$ and
$q_{(k,1)} = \delta^{(2)}_k$ (`MINRES.q_zero`, `MINRES.q_one`) it determines every $q_{(k,l)}$.

The source writes the recurrence as $q_{(k,l)} = \delta^{(2)}_{k-l+1}q_{(k,l-1)} -
\gamma^{(2)}_{k-l+1}\epsilon_{k-l+2}q_{(k,l-2)}$ for $2 \le l \le k - 1$; it holds here also for
$l = k$. The analogue for $p$ is `MINRES.p_add_two`, and the expansion along the last row is
`MINRES.q_add_two_add_two`. -/
theorem q_add_two {k l : ℕ} (hl : l + 2 ≤ k) :
    q A b k (l + 2) = delta2 A b (k - l - 1) * q A b k (l + 1) -
      gamma2 A b (k - l - 1) * epsilon A b (k - l) * q A b k l := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + (l + 2) := ⟨k - (l + 2), by omega⟩
  have e1 : m + (l + 2) - (l + 1) = m + 1 := by omega
  have e2 : m + (l + 2) - l = m + 2 := by omega
  rw [q, Matrix.det_tridiagonalOfNat_add_two_shift, q, q]
  simp only [Nat.add_sub_cancel, e1, e2, show m + 2 - 1 = m + 1 by omega]
  ring_nf

/-- The recurrence of $q$ along the last row: for $l \le k$,
$$q_{(k+2,l+2)} = \delta^{(2)}_{k+2}q_{(k+1,l+1)} - \gamma^{(2)}_{k+1}\epsilon_{k+2}q_{(k,l)}.$$ -/
theorem q_add_two_add_two {k l : ℕ} (hl : l ≤ k) :
    q A b (k + 2) (l + 2) = delta2 A b (k + 2) * q A b (k + 1) (l + 1) -
      gamma2 A b (k + 1) * epsilon A b (k + 2) * q A b k l := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + l := ⟨k - l, by omega⟩
  have e1 : m + l + 2 - (l + 2) = m := by omega
  have e2 : m + l + 1 - (l + 1) = m := by omega
  rw [q, Matrix.det_tridiagonalOfNat_add_two, q, q]
  simp only [Nat.add_sub_cancel, e1, e2]
  ring_nf

/-! ### The closed form of $q_{(k,l)}$ -/

/-- The product $\prod_{i=1}^{l}\gamma^{(2)}_{k-i}$ of (3.7). -/
private noncomputable def gprod (k l : ℕ) : ℝ := ∏ i ∈ Icc 1 l, gamma2 A b (k - i)

/-- The product $\prod_{i=1}^{l}\beta_{k-i+1}$ of (3.7). -/
private noncomputable def bprod (k l : ℕ) : ℝ := ∏ i ∈ Icc 1 l, beta A b (k - i + 1)

/-- The sum of (3.7). -/
private noncomputable def qsum (k l : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 l, (-1) ^ (l - i + 1) * gamma1 A b (k - i) * p A b k (i - 1) / gprod A b k i

private theorem gprod_succ (k l : ℕ) :
    gprod A b k (l + 1) = gprod A b k l * gamma2 A b (k - (l + 1)) :=
  prod_Icc_succ_top (by omega) _

private theorem bprod_succ (k l : ℕ) :
    bprod A b k (l + 1) = bprod A b k l * beta A b (k - (l + 1) + 1) :=
  prod_Icc_succ_top (by omega) _

private theorem qsum_succ (k l : ℕ) :
    qsum A b k (l + 1) =
      -qsum A b k l - gamma1 A b (k - (l + 1)) * p A b k l / gprod A b k (l + 1) := by
  rw [qsum, sum_Icc_succ_top (by omega), qsum, ← sum_neg_distrib, Nat.sub_self, zero_add,
    pow_one, Nat.add_sub_cancel, sub_eq_add_neg]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_Icc] at hi
    rw [show l + 1 - i + 1 = l - i + 1 + 1 by omega, pow_succ]
    ring
  · ring

private theorem gprod_ne_zero {k l : ℕ} (hl : l ≤ k)
    (hg : ∀ j, k - l ≤ j → j < k → gamma2 A b j ≠ 0) : gprod A b k l ≠ 0 :=
  prod_ne_zero_iff.2 fun i hi => by
    rw [mem_Icc] at hi
    exact hg _ (by omega) (by omega)

private theorem q_eq_step {α β1 β2 g G h H c0 c1 c2 s p0 p1 P0 S0 B0 : ℝ} (hG : G ≠ 0)
    (hH : H ≠ 0) (hP : P0 ≠ 0) (hG2 : G ^ 2 = g ^ 2 + β1 ^ 2) (hH2 : H ^ 2 = h ^ 2 + β2 ^ 2)
    (hc1 : c1 * G = g) (hs : s * G = β1) (hc2 : c2 * H = h)
    (hh : h = -s * c0 * β1 - c1 * α) :
    (-c1 * c0 * β1 + s * α) * ((p1 / (P0 * H) + c1 * (-S0 - h * p0 / (P0 * H))) * (B0 * β2)) -
        H * (s * β2) * ((p0 / P0 + c2 * S0) * B0) =
      ((α * p1 - β2 ^ 2 * p0) / (P0 * H * G) +
          c0 * (-(-S0 - h * p0 / (P0 * H)) - g * p1 / (P0 * H * G))) * (B0 * β2 * β1) := by
  have hX : c0 * G ^ 2 + (α - c0 * g) * g + h * G = 0 := by
    rw [hh]
    linear_combination c0 * hG2 - c0 * β1 * hs - α * hc1
  obtain rfl : c1 = g / G := by rw [← hc1, mul_div_cancel_right₀ _ hG]
  obtain rfl : s = β1 / G := by rw [← hs, mul_div_cancel_right₀ _ hG]
  obtain rfl : c2 = h / H := by rw [← hc2, mul_div_cancel_right₀ _ hH]
  field_simp
  linear_combination β1 * B0 * β2 * (-(P0 * H * S0 + h * p0) * hX - G * p0 * hH2)

private theorem q_eq_aux {k l : ℕ} (hl : l < k) (hg : ∀ j, k - l ≤ j → j < k → gamma2 A b j ≠ 0) :
    q A b k l = (p A b k l / gprod A b k l + c A b (k - l - 1) * qsum A b k l) * bprod A b k l := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  match l, hl, hg, ih with
  | 0, _, _, _ => simp [gprod, bprod, qsum]
  | 1, hl, hg, _ =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hG : gamma2 A b (m + 1) ≠ 0 := hg _ (by omega) (by omega)
    have hc1 := c_mul_gamma2 A b hG
    have hs := s_mul_gamma2 A b hG
    rw [q_one A b (by omega), p_one A b (by omega), qsum_succ, gprod_succ, bprod_succ,
      delta2_add_two, show m + 2 - (0 + 1) = m + 1 by omega, Nat.add_sub_cancel,
      show m + 1 + 1 = m + 2 by omega]
    obtain ⟨c1, hc1'⟩ : ∃ x, x = c A b (m + 1) := ⟨_, rfl⟩
    rw [← hc1'] at hc1 ⊢
    obtain ⟨s1, hs'⟩ : ∃ x, x = s A b (m + 1) := ⟨_, rfl⟩
    rw [← hs'] at hs ⊢
    obtain rfl : c1 = gamma1 A b (m + 1) / gamma2 A b (m + 1) := by
      rw [← hc1, mul_div_cancel_right₀ _ hG]
    obtain rfl : s1 = beta A b (m + 2) / gamma2 A b (m + 1) := by
      rw [← hs, mul_div_cancel_right₀ _ hG]
    simp only [neg_mul, beta_add_two, alpha_succ, gprod, Order.lt_one_iff, Icc_eq_empty_of_lt,
      prod_empty, one_mul, qsum, zero_tsub, zero_add, pow_one, sum_empty, neg_zero, p_zero, mul_one,
      zero_sub, mul_neg, bprod]
    field_simp
    ring
  | l + 2, hl, hg, ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + l + 3 := ⟨k - l - 3, by omega⟩
    have IH0 := ih l (by omega) (by omega) fun j hj hj' => hg j (by omega) hj'
    have IH1 := ih (l + 1) (by omega) (by omega) fun j hj hj' => hg j (by omega) hj'
    have hG : gamma2 A b (m + 1) ≠ 0 := hg _ (by omega) (by omega)
    have hH : gamma2 A b (m + 2) ≠ 0 := hg _ (by omega) (by omega)
    have hP := gprod_ne_zero A b (k := m + l + 3) (l := l) (by omega)
      fun j hj hj' => hg j (by omega) hj'
    rw [q_add_two A b (by omega), IH0, IH1, p_add_two A b (by omega), qsum_succ A b _ (l + 1),
      qsum_succ A b _ l, gprod_succ A b _ (l + 1), gprod_succ A b _ l, bprod_succ A b _ (l + 1),
      bprod_succ A b _ l]
    rw [show m + l + 3 - (l + 2) - 1 = m by omega, show m + l + 3 - (l + 1) - 1 = m + 1 by omega,
      show m + l + 3 - l - 1 = m + 2 by omega, show m + l + 3 - (l + 2) = m + 1 by omega,
      show m + l + 3 - (l + 1) = m + 2 by omega, show m + l + 3 - l = m + 3 by omega,
      show m + 2 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
    have hd : delta2 A b (m + 2) = _ := delta2_add_two A b m
    have he : epsilon A b (m + 3) = s A b (m + 1) * beta A b (m + 3) := epsilon_add_two A b (m + 1)
    have hH2 : gamma2 A b (m + 2) ^ 2 = gamma1 A b (m + 2) ^ 2 + beta A b (m + 3) ^ 2 :=
      gamma2_sq A b (m + 1)
    have hc2 : c A b (m + 2) * gamma2 A b (m + 2) = gamma1 A b (m + 2) := c_mul_gamma2 A b hH
    rw [hd, he]
    linear_combination q_eq_step (p0 := p A b (m + l + 3) l) (p1 := p A b (m + l + 3) (l + 1))
      (S0 := qsum A b (m + l + 3) l) (B0 := bprod A b (m + l + 3) l)
      (hG := hG) (hH := hH) (hP := hP) (gamma2_sq A b m) hH2
      (c_mul_gamma2 A b hG) (s_mul_gamma2 A b hG) hc2 (gamma1_add_two A b m)

/-- The closed form (3.7) of [liu2022minres]. Let $A$ be an operator on $E$, $b \in E$, and
$l < k$, and suppose that $\gamma^{(2)}_j \ne 0$ for $k - l \le j < k$. Then
$$q_{(k,l)} = \Bigl(\frac{p_{(k,l)}}{\prod_{i=1}^{l}\gamma^{(2)}_{k-i}} + c_{k-l-1}\sum_{i=1}^{l}
\frac{(-1)^{l-i+1}\gamma^{(1)}_{k-i}\,p_{(k,i-1)}}{\prod_{j=1}^{i}\gamma^{(2)}_{k-j}}\Bigr)
\prod_{i=1}^{l}\beta_{k-i+1}.$$

**Generalization.** The source states the formula for $1 \le l < k \le g$ under the hypothesis that
nonpositive curvature has not been detected. The identity needs neither: only the nonvanishing of
the $\gamma^{(2)}_j$ in the denominators, which holds for $1 \le j < g$
(`MINRES.gamma2_pos_of_lt_grade`). At $l = 0$ both sides are $1$.

The proof is the computation (A.2)–(A.9) of [liu2022minres], by two-step induction on $l$ with
`MINRES.q_add_two` and `MINRES.p_add_two`. -/
theorem q_eq {k l : ℕ} (hl : l < k) (hg : ∀ j, k - l ≤ j → j < k → gamma2 A b j ≠ 0) :
    q A b k l = (p A b k l / ∏ i ∈ Icc 1 l, gamma2 A b (k - i) +
      c A b (k - l - 1) * ∑ i ∈ Icc 1 l, (-1) ^ (l - i + 1) * gamma1 A b (k - i) *
        p A b k (i - 1) / ∏ j ∈ Icc 1 i, gamma2 A b (k - j)) *
      ∏ i ∈ Icc 1 l, beta A b (k - i + 1) :=
  q_eq_aux A b hl hg

/-! ### The expansion of the directions -/

/-- The coefficient $(-1)^l q_{(k,l)} / \prod_{m=0}^{l}\gamma^{(2)}_{k-l+m}$ of Lemma A.4. -/
private noncomputable def dcoeff (k l : ℕ) : ℝ :=
  (-1) ^ l * q A b k l / ∏ m ∈ range (l + 1), gamma2 A b (k - l + m)

private theorem prod_gamma2_ne_zero {k l : ℕ} (hl : l < k)
    (hg : ∀ j, 1 ≤ j → j ≤ k → gamma2 A b j ≠ 0) :
    ∏ m ∈ range (l + 1), gamma2 A b (k - l + m) ≠ 0 :=
  prod_ne_zero_iff.2 fun m hm => by
    rw [mem_range] at hm
    exact hg _ (by omega) (by omega)

private theorem dcoeff_add_two {k l : ℕ} (hl : l < k)
    (hg : ∀ j, 1 ≤ j → j ≤ k + 2 → gamma2 A b j ≠ 0) :
    gamma2 A b (k + 2) * dcoeff A b (k + 2) (l + 2) =
      -delta2 A b (k + 2) * dcoeff A b (k + 1) (l + 1) - epsilon A b (k + 2) * dcoeff A b k l := by
  have hP := prod_gamma2_ne_zero A b hl fun j hj hj' => hg j hj (by omega)
  have h1 := hg (k + 1) (by omega) (by omega)
  have h2 := hg (k + 2) (by omega) (by omega)
  have e1 : ∏ m ∈ range (l + 2 + 1), gamma2 A b (k + 2 - (l + 2) + m) =
      (∏ m ∈ range (l + 1), gamma2 A b (k - l + m)) * gamma2 A b (k + 1) * gamma2 A b (k + 2) := by
    rw [prod_range_succ, prod_range_succ, Nat.add_sub_add_right,
      show k - l + (l + 1) = k + 1 by omega, show k - l + (l + 1 + 1) = k + 2 by omega]
  have e2 : ∏ m ∈ range (l + 1 + 1), gamma2 A b (k + 1 - (l + 1) + m) =
      (∏ m ∈ range (l + 1), gamma2 A b (k - l + m)) * gamma2 A b (k + 1) := by
    rw [prod_range_succ, Nat.add_sub_add_right, show k - l + (l + 1) = k + 1 by omega]
  rw [dcoeff, dcoeff, dcoeff, e1, e2, q_add_two_add_two A b hl.le]
  field_simp
  ring

/-- **Lemma A.4** of [liu2022minres]. Let $A$ be an operator on $E$ and $b \in E$, and suppose that
$\gamma^{(2)}_j \ne 0$ for $1 \le j \le k$. Then the MINRES direction is
$$d_k = \sum_{l=0}^{k-1}\frac{(-1)^l q_{(k,l)}}{\prod_{m=0}^{l}\gamma^{(2)}_{k-l+m}}\,v_{k-l}.$$

**Generalization.** The source states the lemma for $1 \le k < g$, and for $k = g$ if
$\gamma^{(2)}_g \ne 0$. Only the nonvanishing of $\gamma^{(2)}_1, \dots, \gamma^{(2)}_k$ is
used; it holds for $k < g$ by `MINRES.gamma2_pos_of_lt_grade`, and at $k = g$ it is the condition
$b \in \operatorname{range} A$ (`MINRES.residual_grade_eq`). At $k = 0$ both sides are $0$.

The real coefficients act on $E$ through their coercions to $\mathbb{K}$. The proof is by
induction on $k$, with `MINRES.q_add_two_add_two` in place of the repeated expansion of the
source. -/
theorem d_eq_sum {k : ℕ} (hg : ∀ j, 1 ≤ j → j ≤ k → gamma2 A b j ≠ 0) :
    d A b k = ∑ l ∈ range k, (((-1) ^ l * q A b k l /
      ∏ m ∈ range (l + 1), gamma2 A b (k - l + m) : ℝ) : 𝕜) • v A b (k - l) := by
  change d A b k = ∑ l ∈ range k, (dcoeff A b k l : 𝕜) • v A b (k - l)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k, hg, ih with
  | 0, _, _ => simp [d]
  | 1, hg, _ =>
    have h1 := hg 1 le_rfl le_rfl
    rw [d, qrDirection_succ, qr_coe]
    simp [QRCoeffs.ofReal, dcoeff, qr.delta2_one, qr.epsilon_one, q_zero]
  | k + 2, hg, ih =>
    have hγ : (gamma2 A b (k + 2) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (hg _ (by omega) le_rfl)
    have hrec : (gamma2 A b (k + 2) : 𝕜) • d A b (k + 2) = v A b (k + 2) -
        (delta2 A b (k + 2) : 𝕜) • d A b (k + 1) - (epsilon A b (k + 2) : 𝕜) • d A b k := by
      have := eq_add_qrDirection (fun t => (alpha A b t : 𝕜)) (beta A b) (k + 1) (v A b)
        (by rw [qr_coe]; exact hg _ (by omega) le_rfl)
      rw [qr_coe] at this
      simp only [QRCoeffs.ofReal, Nat.add_sub_cancel] at this
      rw [d, d, d, this]
      abel
    refine smul_right_injective E hγ ?_
    simp only
    rw [hrec, ih (k + 1) (by omega) fun j hj hj' => hg j hj (by omega),
      ih k (by omega) fun j hj hj' => hg j hj (by omega)]
    have hc : ∀ l ∈ range k, (gamma2 A b (k + 2) : 𝕜) • (dcoeff A b (k + 2) (l + 1 + 1) : 𝕜) •
        v A b (k + 2 - (l + 1 + 1)) = -((delta2 A b (k + 2) : 𝕜) •
          (dcoeff A b (k + 1) (l + 1) : 𝕜) • v A b (k + 1 - (l + 1))) -
            (epsilon A b (k + 2) : 𝕜) • (dcoeff A b k l : 𝕜) • v A b (k - l) := by
      intro l hl
      rw [mem_range] at hl
      rw [smul_smul, smul_smul, smul_smul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul,
        ← RCLike.ofReal_mul, show l + 1 + 1 = l + 2 from rfl, dcoeff_add_two A b hl hg]
      simp only [Nat.add_sub_add_right]
      push_cast
      rw [sub_smul, neg_mul, neg_smul]
    have h0 : (gamma2 A b (k + 2) : 𝕜) • (dcoeff A b (k + 2) 0 : 𝕜) • v A b (k + 2 - 0) =
        v A b (k + 2) := by
      rw [smul_smul, ← RCLike.ofReal_mul]
      simp [dcoeff, mul_inv_cancel₀ (hg (k + 2) (by omega) le_rfl)]
    have h1 : (gamma2 A b (k + 2) : 𝕜) • (dcoeff A b (k + 2) (0 + 1) : 𝕜) •
        v A b (k + 2 - (0 + 1)) =
          -((delta2 A b (k + 2) : 𝕜) • (dcoeff A b (k + 1) 0 : 𝕜) • v A b (k + 1 - 0)) := by
      rw [smul_smul, smul_smul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← neg_smul,
        show k + 2 - (0 + 1) = k + 1 - 0 by omega, ← RCLike.ofReal_neg]
      congr 2
      have h1 := hg (k + 1) (by omega) (by omega)
      have h2 := hg (k + 2) (by omega) le_rfl
      simp only [dcoeff, zero_add, pow_one, q_one A b (show 1 ≤ k + 2 by omega), neg_mul, one_mul,
        Nat.reduceAdd, Nat.add_one_sub_one, prod_range_succ, range_one, prod_singleton, add_zero,
        pow_zero, q_zero, mul_one, tsub_zero, one_div]
      field_simp
    simp only [sum_range_succ' _ (k + 1), sum_range_succ' _ k, smul_add, smul_sum]
    rw [sum_congr rfl hc, sum_sub_distrib, sum_neg_distrib, h0, h1]
    abel

/-! ### Positivity before nonpositive curvature -/

section Positivity

variable {A b} [FiniteDimensional 𝕜 (Krylov.fullSubspace A b)]

/-- Positivity of the trailing minors of $T_k$ (the discussion after (3.4) of [liu2022minres]). Let
$A$ be a symmetric operator on $E$, let $b \in E$ have a finite-dimensional full Krylov space, and
suppose that MINRES has not detected nonpositive curvature in its first $k$ iterations
(`MINRES.PosCurvaturePrefix A b k`). Then for $0 \le l \le k$,
$$p_{(k,l)} > 0.$$

By `MINRES.posCurvaturePrefix_iff_posDef` the matrix $T_k$ is positive definite, so its trailing
principal submatrices are positive definite and have positive determinants. -/
theorem PosCurvaturePrefix.p_pos (hA : A.IsSymmetric) {k : ℕ} (h : PosCurvaturePrefix A b k)
    {l : ℕ} (hl : l ≤ k) : 0 < p A b k l := by
  rw [p_eq_det_submatrix A b hl]
  refine (((posCurvaturePrefix_iff_posDef hA h.le_grade).1 h).submatrix ?_).det_pos
  intro i j hij
  simp only [Fin.mk.injEq] at hij
  exact Fin.ext (by omega)

/-- **Theorem 3.7** of [liu2022minres]. Let $A$ be a symmetric operator on $E$, let $b \in E$ have a
finite-dimensional full Krylov space, and suppose that MINRES has not detected nonpositive
curvature in its first $k$ iterations (`MINRES.PosCurvaturePrefix A b k`). Then for $0 \le l < k$,
$$q_{(k,l)} > 0.$$

**Generalization.** The source assumes that the nonpositive curvature condition is not detected
for $2 \le k \le g$ and states $1 \le l < k$; here the hypothesis concerns only the first $k$
iterations, it implies $k \le g$, and $l = 0$ is included.

Every term of the closed form `MINRES.q_eq` is positive: $p_{(k,i)} > 0$
(`MINRES.PosCurvaturePrefix.p_pos`), $\gamma^{(2)}_j > 0$, $\beta_j > 0$, and
$(-1)^{l-i+1}c_{k-l-1}\gamma^{(1)}_{k-i} > 0$ by the sign pattern (A.1c)
(`MINRES.PosCurvaturePrefix.sign_pattern_mul`). -/
theorem PosCurvaturePrefix.q_pos (hA : A.IsSymmetric) {k : ℕ} (h : PosCurvaturePrefix A b k)
    {l : ℕ} (hl : l < k) : 0 < q A b k l := by
  have hk := h.le_grade
  rw [q_eq A b hl fun j hj hj' => (h.gamma2_pos (by omega) hj'.le).ne']
  have hP : ∀ i, i ≤ l → 0 < ∏ j ∈ Icc 1 i, gamma2 A b (k - j) := fun i hi =>
    prod_pos fun j hj => by
      rw [mem_Icc] at hj
      exact h.gamma2_pos (by omega) (by omega)
  refine mul_pos (add_pos_of_pos_of_nonneg (div_pos (h.p_pos hA hl.le) (hP l le_rfl))
    ?_) (prod_pos fun i hi => ?_)
  · rw [mul_sum]
    refine sum_nonneg fun i hi => ?_
    rw [mem_Icc] at hi
    have hs := (h.sign_pattern_mul (i := k - l - 1) (j := k - i) (by omega) (by omega)
      (by omega)).1
    rw [show k - i - (k - l - 1) = l - i + 1 by omega] at hs
    rw [show ∀ x y z w : ℝ, c A b (k - l - 1) * (x * y * z / w) =
      x * c A b (k - l - 1) * y * z / w from fun _ _ _ _ => by ring]
    exact (div_pos (mul_pos hs (h.p_pos hA (by omega))) (hP i hi.2)).le
  · rw [mem_Icc] at hi
    exact beta_pos_of_le_grade (by omega) (by omega)

end Positivity

end MINRES
