/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.Hessenberg
import Numlib.LinearAlgebra.Matrix.Special.Bidiagonal

/-!
# The MINRES recurrences

The MINRES method of [paige1975solution], in the form of [choi2006iterative] §2.2–2.3,
[choi2013minimal], Algorithm 2.1 of [liu2022minres] and Algorithm 2.1 of [liu2025obtaining], splits
into a **scalar** part, which depends only on the coefficients of a tridiagonal matrix, and a
**vector** part, which is linear in its input sequences. This file defines both for abstract inputs
and proves their algebraic identities, including the QR factorization of the tridiagonal matrix by
symmetric $2 \times 2$ reflectors. It uses no inner product and no operator; the correctness of
MINRES for an orthonormal three-term relation builds on these identities.

The inputs are coefficients $\alpha_t \in \mathbb{K}$ and $\beta_t \in \mathbb{R}$, for
$\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, read with the 1-based indexing of the papers: $\alpha_t$
and $\beta_{t+1}$ for $t \ge 1$ are the diagonal and subdiagonal entries of the $(t+1) \times t$
tridiagonal matrix
$$\hat T_t = \begin{bmatrix}\alpha_1 & \beta_2 \\ \beta_2 & \alpha_2 & \ddots \\ & \ddots &
\ddots & \beta_t \\ && \beta_t & \alpha_t \\ &&& \beta_{t+1}\end{bmatrix},$$
whose top $t \times t$ block is complex symmetric; $\beta_1$ is the norm of the right-hand side.

**The scalar recurrence** ((2.4)–(2.5) of [liu2022minres], (A.4) of [liu2025obtaining]). With
$c_0 = -1$, $s_0 = 0$, $\delta^{(1)}_1 = 0$ and $\phi_0 = \tau_0 = \beta_1$, for $t \ge 1$:
$$\begin{bmatrix}\delta^{(2)}_t & \epsilon_{t+1} \\ \gamma^{(1)}_t & \delta^{(1)}_{t+1}
\end{bmatrix} = \begin{bmatrix}\bar c_{t-1} & s_{t-1} \\ s_{t-1} & -c_{t-1}\end{bmatrix}
\begin{bmatrix}\delta^{(1)}_t & 0 \\ \alpha_t & \beta_{t+1}\end{bmatrix},\qquad
\gamma^{(2)}_t = \sqrt{|\gamma^{(1)}_t|^2 + \beta_{t+1}^2};$$
if $\gamma^{(2)}_t \ne 0$ then $c_t = \gamma^{(1)}_t / \gamma^{(2)}_t$ and
$s_t = \beta_{t+1} / \gamma^{(2)}_t$, otherwise $c_t = 0$ and $s_t = 1$; then
$\tau_t = \bar c_t \phi_{t-1}$ and $\phi_t = s_t \phi_{t-1}$. The reflector $\begin{bmatrix}\bar c_t
& s_t \\ s_t & -c_t\end{bmatrix}$ is unitary, and it maps $(\gamma^{(1)}_t, \beta_{t+1})$ to
$(\gamma^{(2)}_t, 0)$. For real inputs every scalar is real and the reflector is the $2 \times 2$
Householder reflector of [liu2022minres]. The field names follow [liu2022minres]; [liu2025obtaining]
writes $\delta_t, \gamma_t, \delta^{[2]}_t, \gamma^{[2]}_t$ for $\delta^{(1)}_t, \gamma^{(1)}_t,
\delta^{(2)}_t, \gamma^{(2)}_t$, and sets $\tau_0 = 0$ instead of $\tau_0 = \beta_1$; the value
$\tau_0$ is never used.

**The QR factorization.** The product $Q_t$ of the first $t$ reflectors is a unitary
$(t+1) \times (t+1)$ matrix with
$$Q_t \hat T_t = \begin{bmatrix} R_t \\ 0 \end{bmatrix}, \qquad
Q_t (\beta_1 e_1) = (\tau_1, \dots, \tau_t, \phi_t),$$
where $R_t$ is upper triangular with $\gamma^{(2)}_i$ on the diagonal, $\delta^{(2)}_{i+1}$ on the
first and $\epsilon_{i+2}$ on the second superdiagonal.

**The vector recurrences.** For a sequence $u_t$ in a $\mathbb{K}$-module: $d_{-1} = d_0 = 0$ and
$d_t = (u_t - \delta^{(2)}_t d_{t-1} - \epsilon_t d_{t-2}) / \gamma^{(2)}_t$; $x_0 = 0$ and
$x_t = x_{t-1} + \tau_t d_t$; and, for an initial vector $\rho_0$ and a sequence $u'_t$, $\rho_t =
s_t^2 \rho_{t-1} - \phi_t \bar c_t u'_{t+1}$ and $\tilde\rho_t = s_t^2 \tilde\rho_{t-1} - \phi_t c_t
u'_{t+1}$. They are linear in the input sequences, which gives every "multiply by $S$" step of the
preconditioned MINRES of [liu2025obtaining], §3 and Appendix B.

## Main definitions

* `MINRES.QRCoeffs`: the record of the scalars $c_t, s_t, \delta^{(1)}_t, \gamma^{(1)}_t,
  \delta^{(2)}_t, \epsilon_t, \gamma^{(2)}_t, \tau_t, \phi_t$ of one step.
* `MINRES.qr`: the scalar recurrence.
* `MINRES.tridiagCoeff`: the coefficient array of the tridiagonal matrices $\hat T_t$.
* `MINRES.rMatrix`, `MINRES.reflectorQ`: the triangular factor $R_t$ and the product $Q_t$ of the
  reflectors.
* `MINRES.qrDirection`, `MINRES.qrIterate`, `MINRES.qrResidual`, `MINRES.qrConjResidual`: the vector
  recurrences $d_t$, $x_t$, $\rho_t$, $\tilde\rho_t$.

## Main results

* `MINRES.norm_c_sq_add_s_sq`: $|c_t|^2 + s_t^2 = 1$.
* `MINRES.gamma2_eq`: $\gamma^{(2)}_t = \bar c_t \gamma^{(1)}_t + s_t \beta_{t+1}$.
* `MINRES.delta2_eq_of_two_le`: the closed form of $\delta^{(2)}_t$ used in Lemma A.1 of
  [liu2022minres].
* `MINRES.qr_ofReal`: real inputs give real scalars.
* `MINRES.reflectorQ_mul_hessenbergOf`: $Q_t$ is unitary, $Q_t \hat T_t = [R_t; 0]$ and $Q_t \beta_1
  e_1 = (\tau_1, \dots, \tau_t, \phi_t)$.
* `MINRES.reflectorQ_apply_last_row`: the last row of $Q_t$ is
  $(-c_j s_{j+1} \cdots s_t)_{0 \le j \le t}$.
* `MINRES.map_qrDirection`: the vector recurrences commute with linear maps.
* `MINRES.eq_add_qrDirection`: $u_t = \epsilon_t d_{t-2} + \delta^{(2)}_t d_{t-1} + \gamma^{(2)}_t
  d_t$ when $\gamma^{(2)}_t \ne 0$.
* `MINRES.qrIterate_eq_sum`: $x_t = \sum_{j=1}^t \tau_j d_j$.
* `MINRES.qrResidual_eq_sum`: if $\rho_0 = \beta_1 u'_1$, then $\rho_t = \phi_t \sum_j
  \overline{(Q_t)_{t,j}} u'_{j+1}$, that is $\rho_t = \phi_t V_{t+1} Q_t^* e_{t+1}$ for
  $V_{t+1} = (u'_1, \dots, u'_{t+1})$.

## Proof outline

The factorization is proved by induction on $t$, for the square matrix $T_{t+1}$ with one more
column than $\hat T_t$ (unit vectors $e_i$ are 1-based here): after the first $t$ reflectors,
$Q_t T_{t+1}$ is upper triangular with the entries of $R_{t+1}$, except that the last diagonal entry
is $\gamma^{(1)}_{t+1}$. The last column of $Q_t$ is $s_t e_t - c_t e_{t+1}$, so $Q_t$ maps the new
column $\beta_{t+2} e_{t+1}$ of $T_{t+2}$ to $\epsilon_{t+2} e_t + \delta^{(1)}_{t+2} e_{t+1}$, and
reflector $t + 1$ is the $2 \times 2$ step of the scalar recurrence on the last two rows.

## Implementation notes

* The scalars are the fields of `MINRES.qr α β t : MINRES.QRCoeffs 𝕜` for `α : ℕ → 𝕜` and
  `β : ℕ → ℝ`. The fields `s`, `epsilon`, `gamma2` and `phi` are real, the others are in `𝕜`. The
  lemmas about single fields are in the namespace `MINRES.qr` (`MINRES.qr.c_succ`,
  `MINRES.qr.phi_eq_prod`, …), which keeps names such as `MINRES.c_succ` free for the Lanczos
  instance.
* All definitions are total: beyond a breakdown they keep producing well-defined values. At $t = 0$
  the record is $c_0 = -1$, $s_0 = 0$, $\tau_0 = \phi_0 = \beta_1$ and all other fields $0$. In the
  degenerate branch $\gamma^{(2)}_t = 0$ the formula $c_t = \gamma^{(1)}_t / \gamma^{(2)}_t$ gives
  $c_t = 0$ by the convention $x / 0 = 0$, and $d_t = 0$ for the same reason, so $\tau_t = 0$,
  $x_t = x_{t-1}$ and $\rho_t = \rho_{t-1}$, as in Algorithm 2.1 of [liu2022minres].
* The recurrence carries the records of steps $t - 1$ and $t$, since $\delta^{(1)}_{t+1}$ and
  $\epsilon_{t+1}$ use $c_{t-1}$ and $s_{t-1}$. The directions carry the pair $(d_{t-1}, d_t)$.
* `MINRES.reflectorQ` is defined by $Q_0 = (1)$ and $Q_{t+1} = P_{t+1} \operatorname{diag}(Q_t, 1)$,
  with `Matrix.planeEmbed` of `MINRES.reflectorBlock` on the last two coordinates for $P_{t+1}$ and
  `Matrix.padOne` for $\operatorname{diag}(Q_t, 1)$. The reflectors are never compared with the
  Givens rotations `Krylov.givensQ` of `Numlib.NumericalLinearAlgebra.Krylov.Hessenberg`, which use
  another convention: any unitary triangularization serves the minimal-residual property.
* Matrices are indexed from $0$: row $i$ of `Fin (t + 1)` is row $i + 1$ of the papers. The last row
  is `Fin.last t`, and the first $t$ rows are `Fin.castSucc i`.
-/

open Finset ComplexConjugate
open scoped Matrix

namespace MINRES

/-- The scalars of one step $t$ of the MINRES recurrence over $\mathbb{K}$: the reflector parameters
$c_t \in \mathbb{K}$ and $s_t \in \mathbb{R}$, the entries $\delta^{(1)}_t, \gamma^{(1)}_t,
\delta^{(2)}_t \in \mathbb{K}$ and $\epsilon_t, \gamma^{(2)}_t \in \mathbb{R}$ of the rotated
tridiagonal matrix, and the entries $\tau_t \in \mathbb{K}$ and $\phi_t \in \mathbb{R}$ of the
rotated right-hand side. -/
structure QRCoeffs (𝕜 : Type*) where
  /-- The reflector parameter $c_t$ (the "cosine"). -/
  c : 𝕜
  /-- The reflector parameter $s_t$ (the "sine"). -/
  s : ℝ
  /-- The entry $\delta^{(1)}_t$, the entry of column $t$ in row $t - 1$ after reflector $t - 2$. -/
  delta1 : 𝕜
  /-- The entry $\gamma^{(1)}_t$, the diagonal entry of column $t$ before reflector $t$. -/
  gamma1 : 𝕜
  /-- The entry $\delta^{(2)}_t$ of the first superdiagonal of $R$. -/
  delta2 : 𝕜
  /-- The entry $\epsilon_t$ of the second superdiagonal of $R$. -/
  epsilon : ℝ
  /-- The diagonal entry $\gamma^{(2)}_t$ of $R$. -/
  gamma2 : ℝ
  /-- The entry $\tau_t$ of the rotated right-hand side. -/
  tau : 𝕜
  /-- The last entry $\phi_t$ of the rotated right-hand side, the residual norm. -/
  phi : ℝ

variable {𝕜 : Type*} [RCLike 𝕜]

/-- One step of the scalar recurrence: the record of step $t + 1$ from the records `P` and `Q` of
steps $t - 1$ and $t$. -/
private noncomputable def qrStep (α : ℕ → 𝕜) (β : ℕ → ℝ) (t : ℕ) (P Q : QRCoeffs 𝕜) : QRCoeffs 𝕜 :=
  let δ1 : 𝕜 := -P.c * (β (t + 1) : 𝕜)
  let γ1 : 𝕜 := (Q.s : 𝕜) * δ1 - Q.c * α (t + 1)
  let γ2 : ℝ := √(‖γ1‖ ^ 2 + β (t + 2) ^ 2)
  let c : 𝕜 := γ1 / (γ2 : 𝕜)
  let s : ℝ := if γ2 = 0 then 1 else β (t + 2) / γ2
  { c := c, s := s, delta1 := δ1, gamma1 := γ1,
    delta2 := conj Q.c * δ1 + (Q.s : 𝕜) * α (t + 1), epsilon := P.s * β (t + 1),
    gamma2 := γ2, tau := conj c * (Q.phi : 𝕜), phi := s * Q.phi }

/-- The records of steps $t - 1$ and $t$ of the scalar recurrence; at $t = 0$ the first component is
the zero record, which gives $\delta^{(1)}_1 = \epsilon_1 = 0$. -/
private noncomputable def qrPair (α : ℕ → 𝕜) (β : ℕ → ℝ) : ℕ → QRCoeffs 𝕜 × QRCoeffs 𝕜
  | 0 => (⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨-1, 0, 0, 0, 0, 0, 0, (β 1 : 𝕜), β 1⟩)
  | t + 1 => ((qrPair α β t).2, qrStep α β t (qrPair α β t).1 (qrPair α β t).2)

/-- The **scalar MINRES recurrence** ((2.4) and Algorithm 2.1 of [liu2022minres], Algorithm 2.1 and
(A.4) of [liu2025obtaining]). For $\alpha : \mathbb{N} \to \mathbb{K}$,
$\beta : \mathbb{N} \to \mathbb{R}$ and $t \in \mathbb{N}$, `MINRES.qr α β t` is the record of
$c_t, s_t, \delta^{(1)}_t, \gamma^{(1)}_t, \delta^{(2)}_t, \epsilon_t, \gamma^{(2)}_t, \tau_t,
\phi_t$. At $t = 0$: $c_0 = -1$, $s_0 = 0$, $\tau_0 = \phi_0 = \beta_1$, and the other fields
are $0$. For $t \ge 1$, with $c_{-1} = s_{-1} = 0$:
$$\delta^{(1)}_t = -c_{t-2}\beta_t, \quad \epsilon_t = s_{t-2}\beta_t, \quad
\gamma^{(1)}_t = s_{t-1}\delta^{(1)}_t - c_{t-1}\alpha_t, \quad
\delta^{(2)}_t = \bar c_{t-1}\delta^{(1)}_t + s_{t-1}\alpha_t,$$
$$\gamma^{(2)}_t = \sqrt{|\gamma^{(1)}_t|^2 + \beta_{t+1}^2}, \quad
c_t = \gamma^{(1)}_t / \gamma^{(2)}_t, \quad
s_t = \begin{cases} \beta_{t+1} / \gamma^{(2)}_t & \text{if } \gamma^{(2)}_t \ne 0, \\ 1 &
\text{otherwise}, \end{cases} \quad \tau_t = \bar c_t \phi_{t-1}, \quad
\phi_t = s_t \phi_{t-1}.$$

In the degenerate branch $\gamma^{(2)}_t = 0$ the formula gives $c_t = 0$, by the convention
$x / 0 = 0$, as in the papers. The characterizing lemmas are `MINRES.qr_zero` and
`MINRES.qr.gamma1_succ`, `MINRES.qr.delta1_add_two`, `MINRES.qr.c_succ`, … in the namespace
`MINRES.qr`. -/
noncomputable def qr (α : ℕ → 𝕜) (β : ℕ → ℝ) (t : ℕ) : QRCoeffs 𝕜 := (qrPair α β t).2

variable (α : ℕ → 𝕜) (β : ℕ → ℝ) (t : ℕ)

/-- The record at $t = 0$: $c_0 = -1$, $s_0 = 0$, $\tau_0 = \phi_0 = \beta_1$, and all other fields
are $0$. -/
@[simp]
theorem qr_zero : qr α β 0 = ⟨-1, 0, 0, 0, 0, 0, 0, (β 1 : 𝕜), β 1⟩ := rfl

/-- $\delta^{(1)}_1 = 0$. -/
theorem qr.delta1_one : (qr α β 1).delta1 = 0 := by simp [qr, qrPair, qrStep]

/-- $\delta^{(1)}_{t+2} = -c_t \beta_{t+2}$. -/
theorem qr.delta1_add_two : (qr α β (t + 2)).delta1 = -(qr α β t).c * (β (t + 2) : 𝕜) := rfl

/-- $\epsilon_1 = 0$. -/
theorem qr.epsilon_one : (qr α β 1).epsilon = 0 := by simp [qr, qrPair, qrStep]

/-- $\epsilon_{t+2} = s_t \beta_{t+2}$; in particular $\epsilon_2 = 0$. -/
theorem qr.epsilon_add_two : (qr α β (t + 2)).epsilon = (qr α β t).s * β (t + 2) := rfl

/-- $\gamma^{(1)}_{t+1} = s_t \delta^{(1)}_{t+1} - c_t \alpha_{t+1}$. -/
theorem qr.gamma1_succ : (qr α β (t + 1)).gamma1 =
    ((qr α β t).s : 𝕜) * (qr α β (t + 1)).delta1 - (qr α β t).c * α (t + 1) := rfl

/-- $\delta^{(2)}_{t+1} = \bar c_t \delta^{(1)}_{t+1} + s_t \alpha_{t+1}$. -/
theorem qr.delta2_succ : (qr α β (t + 1)).delta2 =
    conj (qr α β t).c * (qr α β (t + 1)).delta1 + ((qr α β t).s : 𝕜) * α (t + 1) := rfl

/-- $\gamma^{(2)}_{t+1} = \sqrt{|\gamma^{(1)}_{t+1}|^2 + \beta_{t+2}^2}$. -/
theorem qr.gamma2_succ : (qr α β (t + 1)).gamma2 =
    √(‖(qr α β (t + 1)).gamma1‖ ^ 2 + β (t + 2) ^ 2) := rfl

/-- $c_{t+1} = \gamma^{(1)}_{t+1} / \gamma^{(2)}_{t+1}$ (which is $0$ when
$\gamma^{(2)}_{t+1} = 0$). -/
theorem qr.c_succ : (qr α β (t + 1)).c =
    (qr α β (t + 1)).gamma1 / ((qr α β (t + 1)).gamma2 : 𝕜) := rfl

/-- $s_{t+1} = \beta_{t+2} / \gamma^{(2)}_{t+1}$ if $\gamma^{(2)}_{t+1} \ne 0$, and $s_{t+1} = 1$
otherwise. -/
theorem qr.s_succ : (qr α β (t + 1)).s =
    if (qr α β (t + 1)).gamma2 = 0 then 1 else β (t + 2) / (qr α β (t + 1)).gamma2 := rfl

/-- $\tau_{t+1} = \bar c_{t+1} \phi_t$. -/
theorem qr.tau_succ : (qr α β (t + 1)).tau = conj (qr α β (t + 1)).c * ((qr α β t).phi : 𝕜) := rfl

/-- $\phi_{t+1} = s_{t+1} \phi_t$. -/
theorem qr.phi_succ : (qr α β (t + 1)).phi = (qr α β (t + 1)).s * (qr α β t).phi := rfl


/-- $\gamma^{(2)}_t \ge 0$. -/
theorem qr.gamma2_nonneg : 0 ≤ (qr α β t).gamma2 := by
  cases t with
  | zero => exact le_rfl
  | succ t => exact Real.sqrt_nonneg _

/-- $(\gamma^{(2)}_{t+1})^2 = |\gamma^{(1)}_{t+1}|^2 + \beta_{t+2}^2$. -/
theorem qr.gamma2_sq :
    (qr α β (t + 1)).gamma2 ^ 2 = ‖(qr α β (t + 1)).gamma1‖ ^ 2 + β (t + 2) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- $\gamma^{(2)}_{t+1} = 0$ if and only if $\gamma^{(1)}_{t+1} = 0$ and $\beta_{t+2} = 0$. -/
theorem qr.gamma2_eq_zero_iff :
    (qr α β (t + 1)).gamma2 = 0 ↔ (qr α β (t + 1)).gamma1 = 0 ∧ β (t + 2) = 0 := by
  rw [qr.gamma2_succ, Real.sqrt_eq_zero (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity), pow_eq_zero_iff two_ne_zero,
    pow_eq_zero_iff two_ne_zero, norm_eq_zero]

/-- If $\gamma^{(2)}_{t+1} \ne 0$, then $c_{t+1} \gamma^{(2)}_{t+1} = \gamma^{(1)}_{t+1}$. -/
theorem qr.c_mul_gamma2 (h : (qr α β (t + 1)).gamma2 ≠ 0) :
    (qr α β (t + 1)).c * ((qr α β (t + 1)).gamma2 : 𝕜) = (qr α β (t + 1)).gamma1 := by
  rw [qr.c_succ, div_mul_cancel₀ _ (RCLike.ofReal_ne_zero.2 h)]

/-- If $\gamma^{(2)}_{t+1} \ne 0$, then $s_{t+1} \gamma^{(2)}_{t+1} = \beta_{t+2}$. -/
theorem qr.s_mul_gamma2 (h : (qr α β (t + 1)).gamma2 ≠ 0) :
    (qr α β (t + 1)).s * (qr α β (t + 1)).gamma2 = β (t + 2) := by
  rw [qr.s_succ, ite_eq_right h, div_mul_cancel₀ _ h]

/-- In the degenerate branch $\gamma^{(2)}_{t+1} = 0$, $c_{t+1} = 0$. -/
theorem qr.c_eq_zero_of_gamma2_eq_zero (h : (qr α β (t + 1)).gamma2 = 0) :
    (qr α β (t + 1)).c = 0 := by
  rw [qr.c_succ, h, RCLike.ofReal_zero, div_zero]

/-- In the degenerate branch $\gamma^{(2)}_{t+1} = 0$, $s_{t+1} = 1$. -/
theorem qr.s_eq_one_of_gamma2_eq_zero (h : (qr α β (t + 1)).gamma2 = 0) :
    (qr α β (t + 1)).s = 1 := by
  rw [qr.s_succ, ite_eq_left h]

/-- For all $\alpha$, $\beta$ and every $t \in \mathbb{N}$, the reflector parameters of
`MINRES.qr α β t` satisfy
$$|c_t|^2 + s_t^2 = 1,$$
in both branches of the definition and at $t = 0$. So the reflector $\begin{bmatrix}\bar c_t &
s_t \\ s_t & -c_t\end{bmatrix}$ is unitary (`MINRES.reflectorBlock_mem_unitaryGroup`). This is
the normalization of (2.4) of [liu2022minres] and (A.4) of [liu2025obtaining].

The companion lemmas are `MINRES.qr.gamma2_nonneg` ($\gamma^{(2)}_t \ge 0$),
`MINRES.qr.norm_c_le_one`, `MINRES.qr.abs_s_le_one`, `MINRES.qr.s_le_one`, `MINRES.qr.s_nonneg`
($s_t \ge 0$ if $\beta_{t+1} \ge 0$), `MINRES.qr.epsilon_nonneg`, `MINRES.qr.phi_nonneg` (for
nonnegative $\beta_j$) and `MINRES.qr.phi_eq_prod` ($\phi_t = \beta_1 s_1 \cdots s_t$). -/
theorem norm_c_sq_add_s_sq : ‖(qr α β t).c‖ ^ 2 + (qr α β t).s ^ 2 = 1 := by
  cases t with
  | zero => simp
  | succ t =>
    by_cases h : (qr α β (t + 1)).gamma2 = 0
    · simp [qr.c_eq_zero_of_gamma2_eq_zero α β t h, qr.s_eq_one_of_gamma2_eq_zero α β t h]
    · have hpos : 0 < (qr α β (t + 1)).gamma2 :=
        lt_of_le_of_ne (qr.gamma2_nonneg α β _) (Ne.symm h)
      rw [qr.c_succ, qr.s_succ, ite_eq_right h, norm_div, RCLike.norm_ofReal, abs_of_pos hpos,
        div_pow, div_pow, ← add_div, ← qr.gamma2_sq, div_self (pow_ne_zero 2 h)]

/-- For all $\alpha$, $\beta$ and every $t \in \mathbb{N}$,
$$\gamma^{(2)}_{t+1} = \bar c_{t+1}\gamma^{(1)}_{t+1} + s_{t+1}\beta_{t+2},$$
which is (2.4) of [liu2022minres] and (A.4) of [liu2025obtaining]. In the degenerate branch both
sides are $0$, since then $\gamma^{(1)}_{t+1} = \beta_{t+2} = 0$.

The companion lemmas are `MINRES.qr.c_mul_gamma2` and `MINRES.qr.s_mul_gamma2`
($c_{t+1}\gamma^{(2)}_{t+1} = \gamma^{(1)}_{t+1}$ and $s_{t+1}\gamma^{(2)}_{t+1} = \beta_{t+2}$
if $\gamma^{(2)}_{t+1} \ne 0$), `MINRES.qr.gamma2_eq_zero_iff`, `MINRES.qr.s_sq_lt_one_iff`
($s_t^2 < 1 \iff c_t \ne 0$) and `MINRES.qr.s_mul_gamma1_sub_c_mul` (the second row of the
reflector annihilates $\beta_{t+2}$). -/
theorem gamma2_eq : ((qr α β (t + 1)).gamma2 : 𝕜) =
    conj (qr α β (t + 1)).c * (qr α β (t + 1)).gamma1 + ((qr α β (t + 1)).s : 𝕜) * β (t + 2) := by
  by_cases h : (qr α β (t + 1)).gamma2 = 0
  · obtain ⟨h1, h2⟩ := (qr.gamma2_eq_zero_iff α β t).1 h
    simp [h, h1, h2]
  · have hsq := qr.gamma2_sq α β t
    have hk : ((qr α β (t + 1)).gamma2 : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 h
    rw [qr.c_succ, qr.s_succ, ite_eq_right h, map_div₀, RCLike.conj_ofReal, div_mul_eq_mul_div,
      RCLike.conj_mul, RCLike.ofReal_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hk]
    have : ((qr α β (t + 1)).gamma2 : 𝕜) ^ 2 =
        ((‖(qr α β (t + 1)).gamma1‖ : 𝕜)) ^ 2 + (β (t + 2) : 𝕜) ^ 2 := by
      exact_mod_cast hsq
    rw [← sq, this]
    ring

/-- The second row of reflector $t + 1$ annihilates the subdiagonal entry:
$s_{t+1}\gamma^{(1)}_{t+1} - c_{t+1}\beta_{t+2} = 0$, also in the degenerate branch. -/
theorem qr.s_mul_gamma1_sub_c_mul :
    ((qr α β (t + 1)).s : 𝕜) * (qr α β (t + 1)).gamma1 - (qr α β (t + 1)).c * β (t + 2) = 0 := by
  by_cases h : (qr α β (t + 1)).gamma2 = 0
  · obtain ⟨h1, h2⟩ := (qr.gamma2_eq_zero_iff α β t).1 h
    simp [h1, h2]
  · rw [qr.c_succ, qr.s_succ, ite_eq_right h, RCLike.ofReal_div]
    ring


/-- $|c_t| \le 1$. -/
theorem qr.norm_c_le_one : ‖(qr α β t).c‖ ≤ 1 := by
  have h := norm_c_sq_add_s_sq α β t
  nlinarith [norm_nonneg (qr α β t).c, sq_nonneg (qr α β t).s]

/-- $|s_t| \le 1$. -/
theorem qr.abs_s_le_one : |(qr α β t).s| ≤ 1 := by
  have h := norm_c_sq_add_s_sq α β t
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg ‖(qr α β t).c‖])

/-- $s_t \le 1$. -/
theorem qr.s_le_one : (qr α β t).s ≤ 1 := (le_abs_self _).trans (qr.abs_s_le_one α β t)

/-- If $\beta_{t+1} \ge 0$, then $s_t \ge 0$. -/
theorem qr.s_nonneg (hβ : 0 ≤ β (t + 1)) : 0 ≤ (qr α β t).s := by
  cases t with
  | zero => exact le_rfl
  | succ t =>
    rw [qr.s_succ]
    split_ifs
    · exact zero_le_one
    · exact div_nonneg hβ (qr.gamma2_nonneg α β _)

/-- $s_t^2 < 1$ if and only if $c_t \ne 0$. -/
theorem qr.s_sq_lt_one_iff : (qr α β t).s ^ 2 < 1 ↔ (qr α β t).c ≠ 0 := by
  have h := norm_c_sq_add_s_sq α β t
  rw [Ne, ← norm_eq_zero]
  constructor
  · intro hs hc
    rw [hc] at h
    linarith
  · intro hc
    have := pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc)) 2
    linarith

/-- $\phi_t = \beta_1 s_1 s_2 \cdots s_t$. -/
theorem qr.phi_eq_prod : (qr α β t).phi = β 1 * ∏ j ∈ Icc 1 t, (qr α β j).s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [qr.phi_succ, ih, prod_Icc_succ_top (by omega)]
    ring

/-- If $\beta_j \ge 0$ for $1 \le j \le t + 1$, then $\phi_t \ge 0$. -/
theorem qr.phi_nonneg (hβ : ∀ j, 1 ≤ j → j ≤ t + 1 → 0 ≤ β j) : 0 ≤ (qr α β t).phi := by
  rw [qr.phi_eq_prod]
  refine mul_nonneg (hβ 1 le_rfl (by omega)) (prod_nonneg fun j hj => ?_)
  rw [mem_Icc] at hj
  exact qr.s_nonneg α β j (hβ _ (by omega) (by omega))

/-- If $\beta_j \ge 0$ for $1 \le j \le t$, then $\epsilon_t \ge 0$. -/
theorem qr.epsilon_nonneg (hβ : ∀ j, 1 ≤ j → j ≤ t → 0 ≤ β j) : 0 ≤ (qr α β t).epsilon := by
  match t with
  | 0 => exact le_rfl
  | 1 => rw [qr.epsilon_one]
  | t + 2 =>
    rw [qr.epsilon_add_two]
    rcases t with _ | t
    · simp
    · exact mul_nonneg (qr.s_nonneg α β _ (hβ _ (by omega) (by omega)))
        (hβ _ (by omega) le_rfl)

/-- $\gamma^{(1)}_1 = \alpha_1$. -/
theorem qr.gamma1_one : (qr α β 1).gamma1 = α 1 := by
  simp [qr.gamma1_succ, qr.delta1_one]

/-- $\delta^{(2)}_1 = 0$. -/
theorem qr.delta2_one : (qr α β 1).delta2 = 0 := by
  simp [qr.delta2_succ, qr.delta1_one]

/-- For $t \ge 2$, $\gamma^{(1)}_t = -s_{t-1}c_{t-2}\beta_t - c_{t-1}\alpha_t$. -/
theorem qr.gamma1_eq_of_two_le (ht : 2 ≤ t) : (qr α β t).gamma1 =
    -((qr α β (t - 1)).s : 𝕜) * (qr α β (t - 2)).c * β t - (qr α β (t - 1)).c * α t := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [qr.gamma1_succ, qr.delta1_add_two]
  simp only [show t + 2 - 1 = t + 1 by omega, show t + 2 - 2 = t by omega]
  ring

/-- Closed forms used in Lemma A.1 and in the proof of Theorem 3.7 of [liu2022minres]. For all
$\alpha$, $\beta$ and $t \ge 2$,
$$\delta^{(2)}_t = -\bar c_{t-1}c_{t-2}\beta_t + s_{t-1}\alpha_t.$$

The companion lemmas are `MINRES.qr.gamma1_eq_of_two_le` ($\gamma^{(1)}_t =
-s_{t-1}c_{t-2}\beta_t - c_{t-1}\alpha_t$ for $t \ge 2$), `MINRES.qr.epsilon_add_two`
($\epsilon_{t+2} = s_t\beta_{t+2}$, so $\epsilon_2 = 0$), `MINRES.qr.epsilon_one`,
`MINRES.qr.delta2_one` and `MINRES.qr.gamma1_one` ($\epsilon_1 = \delta^{(2)}_1 = 0$,
$\gamma^{(1)}_1 = \alpha_1$). -/
theorem delta2_eq_of_two_le (ht : 2 ≤ t) : (qr α β t).delta2 =
    -conj (qr α β (t - 1)).c * (qr α β (t - 2)).c * β t + ((qr α β (t - 1)).s : 𝕜) * α t := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [qr.delta2_succ, qr.delta1_add_two]
  simp only [show t + 2 - 1 = t + 1 by omega, show t + 2 - 2 = t by omega]
  ring

/-- The record over $\mathbb{K}$ whose fields are the coercions of the fields of a real record. -/
@[simps]
def QRCoeffs.ofReal (q : QRCoeffs ℝ) : QRCoeffs 𝕜 :=
  ⟨q.c, q.s, q.delta1, q.gamma1, q.delta2, q.epsilon, q.gamma2, q.tau, q.phi⟩

omit α in
private theorem qrStep_ofReal (α : ℕ → ℝ) (P Q : QRCoeffs ℝ) :
    qrStep (fun j => (α j : 𝕜)) β t P.ofReal Q.ofReal = (qrStep α β t P Q).ofReal := by
  have h1 : ((Q.s : 𝕜) * (-(P.c : 𝕜) * (β (t + 1) : 𝕜)) - (Q.c : 𝕜) * (α (t + 1) : 𝕜)) =
      ((Q.s * (-P.c * β (t + 1)) - Q.c * α (t + 1) : ℝ) : 𝕜) := by
    push_cast
    ring
  simp only [qrStep, QRCoeffs.ofReal, RCLike.conj_ofReal, h1, RCLike.norm_ofReal,
    Real.norm_eq_abs, QRCoeffs.mk.injEq]
  push_cast
  simp

omit α in
/-- **Real inputs give real scalars.** For $\alpha : \mathbb{N} \to \mathbb{R}$,
$\beta : \mathbb{N} \to \mathbb{R}$ and every $t$, the recurrence over $\mathbb{K}$ with the
coerced inputs $t \mapsto (\alpha_t : \mathbb{K})$ gives the coercion of the recurrence over
$\mathbb{R}$: the fields $c_t, \delta^{(1)}_t, \gamma^{(1)}_t, \delta^{(2)}_t, \tau_t$ are the
coercions of the real ones, and the real fields $s_t, \epsilon_t, \gamma^{(2)}_t, \phi_t$ agree.
This is Remark A.2 of [liu2025obtaining]: for Hermitian $A$ the Lanczos coefficients are real,
and so are all scalars of Algorithm 2.1. -/
theorem qr_ofReal (α : ℕ → ℝ) : qr (fun j => (α j : 𝕜)) β t = (qr α β t).ofReal := by
  suffices h : qrPair (fun j => (α j : 𝕜)) β t =
      ((qrPair α β t).1.ofReal, (qrPair α β t).2.ofReal) from congrArg Prod.snd h
  induction t with
  | zero => simp [qrPair, QRCoeffs.ofReal]
  | succ t ih => rw [qrPair, qrPair, ih, qrStep_ofReal]


/-! ### The tridiagonal matrix, the triangular factor and the reflectors -/

/-- The **tridiagonal coefficient array** of $\hat T_t$, 0-based: the entry $(i, j)$ is
$\alpha_{i+1}$ if $i = j$, $\beta_{\max(i, j) + 1}$ if $|i - j| = 1$, and $0$ otherwise. So
`Krylov.hessenbergOf (MINRES.tridiagCoeff α β) t` is the $(t+1) \times t$ matrix $\hat T_t$ of
(A.1) of [liu2025obtaining] ($\bar T_k$ of (2.2) of [liu2022minres]), and the three-term
relation $A z_t = \beta_t v_{t-1} + \alpha_t v_t + \beta_{t+1} v_{t+1}$ ($t \ge 1$, $v_0 = 0$)
is `Krylov.HessenbergRelation₂ A (z ∘ succ) (v ∘ succ) (MINRES.tridiagCoeff α β)`. -/
def tridiagCoeff (α : ℕ → 𝕜) (β : ℕ → ℝ) (i j : ℕ) : 𝕜 :=
  if i = j then α (i + 1) else if i = j + 1 ∨ j = i + 1 then (β (max i j + 1) : 𝕜) else 0

omit t in
/-- The diagonal entries of the tridiagonal array: $(\hat T)_{ii} = \alpha_{i+1}$. -/
theorem tridiagCoeff_self (i : ℕ) : tridiagCoeff α β i i = α (i + 1) := by
  simp [tridiagCoeff]

omit t in
/-- The subdiagonal entries of the tridiagonal array: $(\hat T)_{i+1,i} = \beta_{i+2}$. -/
theorem tridiagCoeff_succ_self (i : ℕ) : tridiagCoeff α β (i + 1) i = β (i + 2) := by
  simp [tridiagCoeff]

omit t in
/-- The superdiagonal entries of the tridiagonal array: $(\hat T)_{i,i+1} = \beta_{i+2}$. -/
theorem tridiagCoeff_self_succ (i : ℕ) : tridiagCoeff α β i (i + 1) = β (i + 2) := by
  simp [tridiagCoeff]

omit t in
/-- The tridiagonal array vanishes outside the three central diagonals. -/
theorem tridiagCoeff_eq_zero {i j : ℕ} (h : i + 1 < j ∨ j + 1 < i) : tridiagCoeff α β i j = 0 := by
  rw [tridiagCoeff, ite_eq_right (by omega), ite_eq_right (by omega)]

omit t in
/-- The tridiagonal array is symmetric (not Hermitian): $(\hat T)_{ij} = (\hat T)_{ji}$. -/
theorem tridiagCoeff_comm (i j : ℕ) : tridiagCoeff α β i j = tridiagCoeff α β j i := by
  unfold tridiagCoeff
  split_ifs <;> first | rfl | (subst_vars; rfl) | omega | (rw [max_comm])

/-- The entry $(i, j)$ of the triangular factor $R$, 0-based. -/
private noncomputable def rEntry (α : ℕ → 𝕜) (β : ℕ → ℝ) (i j : ℕ) : 𝕜 :=
  if j = i then ((qr α β (i + 1)).gamma2 : 𝕜)
  else if j = i + 1 then (qr α β (i + 2)).delta2
  else if j = i + 2 then ((qr α β (i + 3)).epsilon : 𝕜) else 0

/-- The **triangular factor** $R_t \in \mathbb{K}^{t \times t}$ of (2.5a) of [liu2022minres] and
(A.4) of [liu2025obtaining]: for 0-based indices $i, j$, the entry $(i, j)$ is
$\gamma^{(2)}_{i+1}$ if $j = i$, $\delta^{(2)}_{i+2}$ if $j = i + 1$, $\epsilon_{i+3}$ if
$j = i + 2$, and $0$ otherwise, with the fields of `MINRES.qr α β`:
$$R_t = \begin{bmatrix} \gamma^{(2)}_1 & \delta^{(2)}_2 & \epsilon_3 \\ & \gamma^{(2)}_2 &
  \ddots & \ddots \\ && \ddots & \ddots & \epsilon_t \\ &&& \gamma^{(2)}_{t-1} & \delta^{(2)}_t
  \\ &&&& \gamma^{(2)}_t \end{bmatrix}.$$
-/
noncomputable def rMatrix (α : ℕ → 𝕜) (β : ℕ → ℝ) (t : ℕ) : Matrix (Fin t) (Fin t) 𝕜 :=
  Matrix.of fun i j => rEntry α β i j

/-- The entries of $R_t$: $\gamma^{(2)}_{i+1}$ at $(i, i)$, $\delta^{(2)}_{i+2}$ at $(i, i + 1)$,
$\epsilon_{i+3}$ at $(i, i + 2)$ and $0$ elsewhere. -/
theorem rMatrix_apply (i j : Fin t) : rMatrix α β t i j =
    if (j : ℕ) = i then ((qr α β (i + 1)).gamma2 : 𝕜)
    else if (j : ℕ) = i + 1 then (qr α β (i + 2)).delta2
    else if (j : ℕ) = i + 2 then ((qr α β (i + 3)).epsilon : 𝕜) else 0 := rfl

/-- $R_t$ is upper triangular. -/
theorem rMatrix_apply_of_lt {i j : Fin t} (h : j < i) : rMatrix α β t i j = 0 := by
  rw [rMatrix_apply, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The $2 \times 2$ **symmetric reflector** $\begin{bmatrix}\bar c & s \\ s & -c\end{bmatrix}$ of
the MINRES recurrence, for $c \in \mathbb{K}$ and $s \in \mathbb{R}$. -/
def reflectorBlock (c : 𝕜) (s : ℝ) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![conj c, (s : 𝕜); (s : 𝕜), -c]

omit α β t in
/-- If $|c|^2 + s^2 = 1$, the reflector $\begin{bmatrix}\bar c & s \\ s & -c\end{bmatrix}$ is
unitary. -/
theorem reflectorBlock_mem_unitaryGroup {c : 𝕜} {s : ℝ} (h : ‖c‖ ^ 2 + s ^ 2 = 1) :
    reflectorBlock c s ∈ Matrix.unitaryGroup (Fin 2) 𝕜 := by
  have h1 : c * conj c + (s : 𝕜) * s = 1 := by
    rw [RCLike.mul_conj]; exact_mod_cast congrArg (fun x : ℝ => (x : 𝕜)) (by rw [← h]; ring)
  have h2 : (s : 𝕜) * s + c * conj c = 1 := by rw [← h1]; ring
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflectorBlock, Matrix.vecMul, dotProduct, h1, h2, mul_comm]

/-- The **product of the MINRES reflectors** $Q_t \in \mathbb{K}^{(t+1) \times (t+1)}$ of (2.5b) of
[liu2022minres] and (A.4b) of [liu2025obtaining]: $Q_0 = (1)$ and
$$Q_t = Q_{t,t+1} \begin{bmatrix} Q_{t-1} & 0 \\ 0 & 1 \end{bmatrix},$$
where $Q_{t,t+1}$ is the identity matrix except for the block $\begin{bmatrix}\bar c_t & s_t \\
s_t & -c_t\end{bmatrix}$ on the last two rows and columns (0-based $t - 1$ and $t$). In the
degenerate case $\gamma^{(2)}_t = 0$ this block is $\begin{bmatrix}0 & 1 \\ 1 & 0\end{bmatrix}$.

The block is `Matrix.planeEmbed` of `MINRES.reflectorBlock`, and
$\operatorname{diag}(Q_{t-1}, 1)$ is `Matrix.padOne`. -/
noncomputable def reflectorQ (α : ℕ → 𝕜) (β : ℕ → ℝ) :
    (t : ℕ) → Matrix (Fin (t + 1)) (Fin (t + 1)) 𝕜
  | 0 => 1
  | t + 1 => Matrix.planeEmbed (Fin.last t).castSucc (Fin.last (t + 1))
      (reflectorBlock (qr α β (t + 1)).c (qr α β (t + 1)).s) *
        Matrix.padOne (reflectorQ α β t) (Nat.le_succ (t + 1))

/-- $Q_0 = (1)$. -/
@[simp] theorem reflectorQ_zero : reflectorQ α β 0 = 1 := rfl

/-- $Q_{t+1} = Q_{t+1,t+2} \operatorname{diag}(Q_t, 1)$. -/
theorem reflectorQ_succ : reflectorQ α β (t + 1) =
    Matrix.planeEmbed (Fin.last t).castSucc (Fin.last (t + 1))
      (reflectorBlock (qr α β (t + 1)).c (qr α β (t + 1)).s) *
        Matrix.padOne (reflectorQ α β t) (Nat.le_succ (t + 1)) := rfl

private theorem castSucc_last_ne_last (t : ℕ) :
    (Fin.last t).castSucc ≠ Fin.last (t + 1) := (Fin.castSucc_lt_last _).ne

/-- The recursion of $Q_{t+1} w$ for $w \in \mathbb{K}^{t+2}$, rows $0, \dots, t$: with $w'$ the
first $t + 1$ entries of $w$, the entry $i < t$ is $(Q_t w')_i$, and the entry $t$ is
$\bar c_{t+1} (Q_t w')_t + s_{t+1} w_{t+1}$. -/
theorem reflectorQ_succ_mulVec_castSucc (w : Fin (t + 2) → 𝕜) (i : Fin (t + 1)) :
    (reflectorQ α β (t + 1) *ᵥ w) i.castSucc =
      if i = Fin.last t then
        conj (qr α β (t + 1)).c * (reflectorQ α β t *ᵥ Fin.init w) i +
          ((qr α β (t + 1)).s : 𝕜) * w (Fin.last (t + 1))
      else (reflectorQ α β t *ᵥ Fin.init w) i := by
  rw [reflectorQ_succ, ← Matrix.mulVec_mulVec,
    Matrix.planeEmbed_mulVec_apply _ (castSucc_last_ne_last t)]
  simp only [Fin.castSucc_inj, (Fin.castSucc_lt_last i).ne, ite_false,
    Matrix.padOne_mulVec_castSucc, Matrix.padOne_mulVec_last]
  split_ifs with h
  · subst h
    simp [reflectorBlock]
  · rfl

/-- The recursion of $Q_{t+1} w$ for $w \in \mathbb{K}^{t+2}$, last row: with $w'$ the first $t + 1$
entries of $w$, the entry $t + 1$ is $s_{t+1} (Q_t w')_t - c_{t+1} w_{t+1}$. -/
theorem reflectorQ_succ_mulVec_last (w : Fin (t + 2) → 𝕜) :
    (reflectorQ α β (t + 1) *ᵥ w) (Fin.last (t + 1)) =
      ((qr α β (t + 1)).s : 𝕜) * (reflectorQ α β t *ᵥ Fin.init w) (Fin.last t) -
        (qr α β (t + 1)).c * w (Fin.last (t + 1)) := by
  rw [reflectorQ_succ, ← Matrix.mulVec_mulVec,
    Matrix.planeEmbed_mulVec_apply _ (castSucc_last_ne_last t),
    ite_eq_right (castSucc_last_ne_last t).symm, ite_eq_left rfl, Matrix.padOne_mulVec_castSucc,
    Matrix.padOne_mulVec_last]
  simp [reflectorBlock, sub_eq_add_neg]


private theorem apply_eq_mulVec_single {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin n) :
    M i j = (M *ᵥ Pi.single j 1) i := by
  simp [Matrix.mulVec_single]

/-- The leading $(t+1) \times (t+1)$ block of $Q_{t+1}$: it is $Q_t$ with the last row multiplied by
$\bar c_{t+1}$. -/
theorem reflectorQ_succ_apply_castSucc_castSucc (i j : Fin (t + 1)) :
    reflectorQ α β (t + 1) i.castSucc j.castSucc =
      if i = Fin.last t then conj (qr α β (t + 1)).c * reflectorQ α β t i j
      else reflectorQ α β t i j := by
  rw [apply_eq_mulVec_single (reflectorQ α β (t + 1)) i.castSucc j.castSucc,
    reflectorQ_succ_mulVec_castSucc]
  have h1 : Fin.init (Pi.single j.castSucc 1 : Fin (t + 2) → 𝕜) = Pi.single j 1 := by
    ext k
    simp [Fin.init, Pi.single_apply, Fin.castSucc_inj]
  have h2 : (Pi.single j.castSucc 1 : Fin (t + 2) → 𝕜) (Fin.last (t + 1)) = 0 :=
    Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne' _
  rw [h1, h2, ← apply_eq_mulVec_single, mul_zero, add_zero]

/-- The last column of $Q_{t+1}$ above the last row: $s_{t+1}$ in row $t$ and $0$ above. -/
theorem reflectorQ_succ_apply_castSucc_last (i : Fin (t + 1)) :
    reflectorQ α β (t + 1) i.castSucc (Fin.last (t + 1)) =
      if i = Fin.last t then ((qr α β (t + 1)).s : 𝕜) else 0 := by
  rw [apply_eq_mulVec_single (reflectorQ α β (t + 1)) i.castSucc (Fin.last (t + 1)),
    reflectorQ_succ_mulVec_castSucc]
  have h1 : Fin.init (Pi.single (Fin.last (t + 1)) 1 : Fin (t + 2) → 𝕜) = 0 := by
    ext k
    simp [Fin.init, (Fin.castSucc_lt_last k).ne]
  simp [h1]

/-- The last row of $Q_{t+1}$ outside the last column: $s_{t+1}$ times the last row of $Q_t$. -/
theorem reflectorQ_succ_apply_last_castSucc (j : Fin (t + 1)) :
    reflectorQ α β (t + 1) (Fin.last (t + 1)) j.castSucc =
      ((qr α β (t + 1)).s : 𝕜) * reflectorQ α β t (Fin.last t) j := by
  rw [apply_eq_mulVec_single (reflectorQ α β (t + 1)) (Fin.last (t + 1)) j.castSucc,
    reflectorQ_succ_mulVec_last]
  have h1 : Fin.init (Pi.single j.castSucc 1 : Fin (t + 2) → 𝕜) = Pi.single j 1 := by
    ext k
    simp [Fin.init, Pi.single_apply, Fin.castSucc_inj]
  have h2 : (Pi.single j.castSucc 1 : Fin (t + 2) → 𝕜) (Fin.last (t + 1)) = 0 :=
    Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne' _
  rw [h1, h2, ← apply_eq_mulVec_single, mul_zero, sub_zero]

/-- The last diagonal entry of $Q_t$ is $-c_t$ (also at $t = 0$, where it is $1 = -c_0$). -/
theorem reflectorQ_apply_last_last :
    reflectorQ α β t (Fin.last t) (Fin.last t) = -(qr α β t).c := by
  cases t with
  | zero => simp
  | succ t =>
    rw [apply_eq_mulVec_single (reflectorQ α β (t + 1)) (Fin.last (t + 1)) (Fin.last (t + 1)),
      reflectorQ_succ_mulVec_last]
    have h1 : Fin.init (Pi.single (Fin.last (t + 1)) 1 : Fin (t + 2) → 𝕜) = 0 := by
      ext k
      simp [Fin.init, (Fin.castSucc_lt_last k).ne]
    simp [h1]

/-- The last column of $Q_t$ is $s_t e_{t-1} - c_t e_t$ (0-based): its entry $i$ is $-c_t$ if
$i = t$, $s_t$ if $i + 1 = t$, and $0$ otherwise. -/
theorem reflectorQ_apply_last_col (i : Fin (t + 1)) :
    reflectorQ α β t i (Fin.last t) =
      if (i : ℕ) = t then -(qr α β t).c
      else if (i : ℕ) + 1 = t then ((qr α β t).s : 𝕜) else 0 := by
  induction i using Fin.lastCases with
  | last => rw [reflectorQ_apply_last_last, ite_eq_left (Fin.val_last t)]
  | cast i =>
    cases t with
    | zero => exact i.elim0
    | succ t =>
      rw [reflectorQ_succ_apply_castSucc_last, Fin.val_castSucc]
      by_cases h : i = Fin.last t
      · subst h
        simp
      · have hi : (i : ℕ) < t := Fin.val_lt_last h
        rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The **last row of $Q_t$**: for $0 \le j \le t$,
$$(Q_t)_{t,j} = -c_j \prod_{k=j+1}^{t} s_k.$$
So $Q_t^* e_{t+1}$, which gives the residual $r_t = \phi_t V_{t+1} Q_t^* e_{t+1}$, has the
entries $-\bar c_j s_{j+1} \cdots s_t$. -/
theorem reflectorQ_apply_last_row (j : Fin (t + 1)) :
    reflectorQ α β t (Fin.last t) j =
      -(qr α β j).c * ((∏ k ∈ Ioc (j : ℕ) t, (qr α β k).s : ℝ) : 𝕜) := by
  induction t with
  | zero =>
    rw [Fin.fin_one_eq_zero j]
    simp
  | succ t ih =>
    induction j using Fin.lastCases with
    | last => simp [reflectorQ_apply_last_last]
    | cast j =>
      rw [reflectorQ_succ_apply_last_castSucc, ih, Fin.val_castSucc,
        prod_Ioc_succ_top (by omega)]
      push_cast
      ring


/-- $Q_t$ is unitary, for all inputs: each reflector is unitary by `MINRES.norm_c_sq_add_s_sq`. -/
theorem reflectorQ_mem_unitaryGroup : reflectorQ α β t ∈ Matrix.unitaryGroup (Fin (t + 1)) 𝕜 := by
  induction t with
  | zero => exact one_mem _
  | succ t ih =>
    rw [reflectorQ_succ]
    refine mul_mem ((Matrix.planeEmbed_mem_unitaryGroup_iff _ (castSucc_last_ne_last t)).2
      (reflectorBlock_mem_unitaryGroup (norm_c_sq_add_s_sq α β (t + 1))))
      (Matrix.padOne_mem_unitaryGroup ih _)

/-- The entries of $Q_t T_{t+1}$, with $T_{t+1}$ the square tridiagonal matrix of order $t + 1$:
those of $R_{t+1}$, except that the last row is $(0, \dots, 0, \gamma^{(1)}_{t+1})$. -/
private noncomputable def preR (α : ℕ → 𝕜) (β : ℕ → ℝ) (t i j : ℕ) : 𝕜 :=
  if i < t then rEntry α β i j else if j = t then (qr α β (t + 1)).gamma1 else 0

omit t in
private theorem rEntry_self (i : ℕ) : rEntry α β i i = (qr α β (i + 1)).gamma2 := by
  simp [rEntry]

omit t in
private theorem rEntry_succ (i : ℕ) : rEntry α β i (i + 1) = (qr α β (i + 2)).delta2 := by
  simp [rEntry]

omit t in
private theorem rEntry_add_two (i : ℕ) : rEntry α β i (i + 2) = (qr α β (i + 3)).epsilon := by
  simp [rEntry]

omit t in
private theorem rEntry_eq_zero {i j : ℕ} (h : j < i ∨ i + 2 < j) : rEntry α β i j = 0 := by
  rw [rEntry, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem preR_of_lt {i : ℕ} (h : i < t) (j : ℕ) : preR α β t i j = rEntry α β i j := by
  rw [preR, ite_eq_left h]

private theorem preR_self_self : preR α β t t t = (qr α β (t + 1)).gamma1 := by
  simp [preR]

private theorem preR_self_of_ne {j : ℕ} (h : j ≠ t) : preR α β t t j = 0 := by
  simp [preR, h]

/-- The new column $t + 1$ of the reflected tridiagonal matrix: $Q_{t+1}$ applied to column
$t + 1$ of $T$ gives column $t + 1$ of the triangular factor. -/
private theorem reflectorQ_succ_mulVec_col_succ (i : Fin (t + 2)) :
    (reflectorQ α β (t + 1) *ᵥ fun k => tridiagCoeff α β k (t + 1)) i =
      preR α β (t + 1) i (t + 1) := by
  have hinit : Fin.init (fun k : Fin (t + 2) => tridiagCoeff α β k (t + 1)) =
      fun k : Fin (t + 1) => tridiagCoeff α β k (t + 1) := rfl
  have hcol : ∀ i, (reflectorQ α β t *ᵥ fun k : Fin (t + 1) => tridiagCoeff α β k (t + 1)) i =
      reflectorQ α β t i (Fin.last t) * (β (t + 2) : 𝕜) := by
    intro i
    rw [Matrix.mulVec, dotProduct, sum_eq_single (Fin.last t)]
    · rw [Fin.val_last, tridiagCoeff_self_succ]
    · intro k _ hk
      rw [tridiagCoeff_eq_zero α β (Or.inl (by have := Fin.val_lt_last hk; omega)), mul_zero]
    · simp
  induction i using Fin.lastCases with
  | last =>
    rw [reflectorQ_succ_mulVec_last, hinit, hcol, reflectorQ_apply_last_last]
    change _ - _ * tridiagCoeff α β (t + 1) (t + 1) = preR α β (t + 1) (t + 1) (t + 1)
    rw [tridiagCoeff_self, preR_self_self, qr.gamma1_succ, qr.delta1_add_two]
  | cast i =>
    rw [reflectorQ_succ_mulVec_castSucc, hinit, hcol, Fin.val_castSucc]
    split_ifs with hi
    · subst hi
      change _ + _ * tridiagCoeff α β (t + 1) (t + 1) = preR α β (t + 1) t (t + 1)
      rw [tridiagCoeff_self, reflectorQ_apply_last_last,
        preR_of_lt α β (t + 1) (Nat.lt_succ_self t), rEntry_succ, qr.delta2_succ,
        qr.delta1_add_two]
    · have hi' : (i : ℕ) < t := Fin.val_lt_last hi
      rw [reflectorQ_apply_last_col, preR_of_lt α β (t + 1) (by omega),
        ite_eq_right (by omega : (i : ℕ) ≠ t)]
      by_cases h : (i : ℕ) + 1 = t
      · obtain ⟨i, hi⟩ := i
        obtain rfl : t = i + 1 := h.symm
        rw [ite_eq_left rfl, rEntry_add_two, qr.epsilon_add_two]
        push_cast
        ring
      · rw [ite_eq_right h, rEntry_eq_zero α β (by omega), zero_mul]

/-- The columns $j \le t$ of the reflected tridiagonal matrix: $Q_t$ applied to column $j$ of $T$
gives column $j$ of the triangular factor. By induction on $t$; the old columns $j \le t$ are
carried by the recursion of $Q_{t+1}$, the new one is `reflectorQ_succ_mulVec_col_succ`. -/
private theorem reflectorQ_mulVec_col :
    ∀ j ≤ t, ∀ i : Fin (t + 1),
      (reflectorQ α β t *ᵥ fun k => tridiagCoeff α β k j) i = preR α β t i j := by
  induction t with
  | zero =>
    intro j hj i
    obtain rfl : j = 0 := by omega
    rw [Fin.fin_one_eq_zero i]
    simp [preR, tridiagCoeff_self, qr.gamma1_one]
  | succ t ih =>
    intro j hj i
    rcases Nat.lt_or_ge j (t + 1) with hjt | hjt
    swap
    · obtain rfl : j = t + 1 := by omega
      exact reflectorQ_succ_mulVec_col_succ α β t i
    have hinit : Fin.init (fun k : Fin (t + 2) => tridiagCoeff α β k j) =
        fun k : Fin (t + 1) => tridiagCoeff α β k j := rfl
    induction i using Fin.lastCases with
    | last =>
      rw [reflectorQ_succ_mulVec_last, hinit, ih j (by omega)]
      change _ * preR α β t t j - _ * tridiagCoeff α β (t + 1) j = preR α β (t + 1) (t + 1) j
      rw [preR_self_of_ne α β (t + 1) (by omega)]
      by_cases h : j = t
      · subst h
        rw [preR_self_self, tridiagCoeff_succ_self, qr.s_mul_gamma1_sub_c_mul]
      · rw [preR_self_of_ne α β t h, tridiagCoeff_eq_zero α β (by omega), mul_zero, mul_zero,
          sub_zero]
    | cast i =>
      rw [reflectorQ_succ_mulVec_castSucc, hinit, ih j (by omega), Fin.val_castSucc]
      split_ifs with hi
      · subst hi
        change _ * preR α β t t j + _ * tridiagCoeff α β (t + 1) j = preR α β (t + 1) t j
        rw [preR_of_lt α β (t + 1) (Nat.lt_succ_self t)]
        by_cases h : j = t
        · subst h
          rw [preR_self_self, tridiagCoeff_succ_self, rEntry_self, gamma2_eq]
        · rw [preR_self_of_ne α β t h, tridiagCoeff_eq_zero α β (by omega),
            rEntry_eq_zero α β (by omega), mul_zero, mul_zero, add_zero]
      · have hi' : (i : ℕ) < t := Fin.val_lt_last hi
        rw [preR_of_lt α β t hi', preR_of_lt α β (t + 1) (by omega)]


/-- The first $t$ rows of $Q_t \hat T_t$ form $R_t$. -/
theorem reflectorQ_mul_hessenbergOf_apply_castSucc (i j : Fin t) :
    (reflectorQ α β t * Krylov.hessenbergOf (tridiagCoeff α β) t) i.castSucc j =
      rMatrix α β t i j := by
  have h := reflectorQ_mulVec_col α β t j j.isLt.le i.castSucc
  rw [Fin.val_castSucc, preR_of_lt α β t i.isLt] at h
  exact h

/-- The last row of $Q_t \hat T_t$ is zero. -/
theorem reflectorQ_mul_hessenbergOf_apply_last (j : Fin t) :
    (reflectorQ α β t * Krylov.hessenbergOf (tridiagCoeff α β) t) (Fin.last t) j = 0 := by
  have h := reflectorQ_mulVec_col α β t j j.isLt.le (Fin.last t)
  rw [Fin.val_last, preR_self_of_ne α β t j.isLt.ne] at h
  exact h

private theorem reflectorQ_mulVec_firstVec_apply (i : Fin (t + 1)) :
    (reflectorQ α β t *ᵥ Krylov.firstVec (β 1 : 𝕜) (t + 1)) i =
      if (i : ℕ) < t then (qr α β (i + 1)).tau else ((qr α β t).phi : 𝕜) := by
  induction t with
  | zero =>
    rw [Fin.fin_one_eq_zero i]
    simp [Krylov.firstVec]
  | succ t ih =>
    have hinit :
        Fin.init (Krylov.firstVec (β 1 : 𝕜) (t + 2)) = Krylov.firstVec (β 1 : 𝕜) (t + 1) := rfl
    have hlast : Krylov.firstVec (β 1 : 𝕜) (t + 2) (Fin.last (t + 1)) = 0 := by
      simp [Krylov.firstVec]
    induction i using Fin.lastCases with
    | last =>
      rw [reflectorQ_succ_mulVec_last, hinit, ih, hlast, Fin.val_last, Fin.val_last,
        ite_eq_right (lt_irrefl t), ite_eq_right (lt_irrefl (t + 1)), qr.phi_succ, mul_zero,
        sub_zero]
      push_cast
      ring
    | cast i =>
      rw [reflectorQ_succ_mulVec_castSucc, hinit, Fin.val_castSucc]
      by_cases hi : i = Fin.last t
      · subst hi
        rw [ite_eq_left rfl, ih, hlast, Fin.val_last, ite_eq_right (lt_irrefl t),
          ite_eq_left (Nat.lt_succ_self t), qr.tau_succ, mul_zero, add_zero]
      · have hi' : (i : ℕ) < t := Fin.val_lt_last hi
        rw [ite_eq_right hi, ih, ite_eq_left hi', ite_eq_left (by omega)]

/-- The first $t$ entries of $Q_t (\beta_1 e_1)$ are $\tau_1, \dots, \tau_t$. -/
theorem reflectorQ_mulVec_firstVec_castSucc (i : Fin t) :
    (reflectorQ α β t *ᵥ Krylov.firstVec (β 1 : 𝕜) (t + 1)) i.castSucc = (qr α β (i + 1)).tau := by
  rw [reflectorQ_mulVec_firstVec_apply, Fin.val_castSucc, ite_eq_left i.isLt]

/-- The last entry of $Q_t (\beta_1 e_1)$ is $\phi_t$. -/
theorem reflectorQ_mulVec_firstVec_last :
    (reflectorQ α β t *ᵥ Krylov.firstVec (β 1 : 𝕜) (t + 1)) (Fin.last t) = (qr α β t).phi := by
  rw [reflectorQ_mulVec_firstVec_apply, Fin.val_last, ite_eq_right (lt_irrefl t)]

/-- **The QR factorization** (2.5) of [liu2022minres] and (A.4) of [liu2025obtaining]. For all
$\alpha$, $\beta$ and every $t \in \mathbb{N}$, the product of reflectors $Q_t$ =
`MINRES.reflectorQ α β t` is unitary, and
$$Q_t\hat T_t = \begin{bmatrix} R_t \\ 0\end{bmatrix},\qquad
Q_t(\beta_1 e_1) = \begin{bmatrix} \tau_1 \\ \vdots \\ \tau_t \\ \phi_t\end{bmatrix},$$
where $\hat T_t$ is `Krylov.hessenbergOf (MINRES.tridiagCoeff α β) t`, $R_t$ is
`MINRES.rMatrix α β t`, and `Krylov.firstVec (β 1 : 𝕜) (t + 1)` is the vector $\beta_1 e_1$. No
hypothesis is needed: the degenerate reflectors are unitary permutations, and they keep the zero
last row.

The statement is entrywise on `Fin (t + 1)`: the rows `Fin.castSucc i` and the row `Fin.last t`.
The five parts are also the separate lemmas `MINRES.reflectorQ_mem_unitaryGroup`,
`MINRES.reflectorQ_mul_hessenbergOf_apply_castSucc`,
`MINRES.reflectorQ_mul_hessenbergOf_apply_last`, `MINRES.reflectorQ_mulVec_firstVec_castSucc`
and `MINRES.reflectorQ_mulVec_firstVec_last`. -/
theorem reflectorQ_mul_hessenbergOf :
    reflectorQ α β t ∈ Matrix.unitaryGroup (Fin (t + 1)) 𝕜 ∧
      (∀ i j : Fin t, (reflectorQ α β t * Krylov.hessenbergOf (tridiagCoeff α β) t) i.castSucc j =
        rMatrix α β t i j) ∧
      (∀ j : Fin t, (reflectorQ α β t * Krylov.hessenbergOf (tridiagCoeff α β) t) (Fin.last t) j =
        0) ∧
      (∀ i : Fin t, (reflectorQ α β t *ᵥ Krylov.firstVec (β 1 : 𝕜) (t + 1)) i.castSucc =
        (qr α β (i + 1)).tau) ∧
      (reflectorQ α β t *ᵥ Krylov.firstVec (β 1 : 𝕜) (t + 1)) (Fin.last t) = (qr α β t).phi :=
  ⟨reflectorQ_mem_unitaryGroup α β t, reflectorQ_mul_hessenbergOf_apply_castSucc α β t,
    reflectorQ_mul_hessenbergOf_apply_last α β t, reflectorQ_mulVec_firstVec_castSucc α β t,
    reflectorQ_mulVec_firstVec_last α β t⟩


/-! ### The vector recurrences -/

section Vectors

variable {M N : Type*} [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N]

/-- The pair $(d_{t-1}, d_t)$ of consecutive directions, with $d_{-1} = d_0 = 0$. -/
private noncomputable def dPair (α : ℕ → 𝕜) (β : ℕ → ℝ) (u : ℕ → M) : ℕ → M × M
  | 0 => (0, 0)
  | t + 1 => ((dPair α β u t).2, ((qr α β (t + 1)).gamma2 : 𝕜)⁻¹ •
      (u (t + 1) - (qr α β (t + 1)).delta2 • (dPair α β u t).2 -
        ((qr α β (t + 1)).epsilon : 𝕜) • (dPair α β u t).1))

/-- The **vector recurrences** of MINRES (§2 and Algorithm 2.1 of [liu2022minres], Algorithm 2.1 and
(3.13)–(3.18) of [liu2025obtaining]). For a sequence $u : \mathbb{N} \to M$ in a
$\mathbb{K}$-module $M$, `MINRES.qrDirection α β u t` is the direction $d_t$, with
$d_{-1} = d_0 = 0$ and
$$d_t = (\gamma^{(2)}_t)^{-1}\left(u_t - \delta^{(2)}_t d_{t-1} - \epsilon_t d_{t-2}\right)$$
for $t \ge 1$, with the scalars of `MINRES.qr α β`; it is $0$ when $\gamma^{(2)}_t = 0$, by the
convention $0^{-1} = 0$. The other recurrences are `MINRES.qrIterate`, `MINRES.qrResidual` and
`MINRES.qrConjResidual`, for $x_t$, $\rho_t$ and $\tilde\rho_t$. -/
noncomputable def qrDirection (α : ℕ → 𝕜) (β : ℕ → ℝ) (u : ℕ → M) (t : ℕ) : M :=
  (dPair α β u t).2

/-- The **MINRES iterates** $x_t$: $x_0 = 0$ and $x_t = x_{t-1} + \tau_t d_t$, with $d_t$ =
`MINRES.qrDirection α β u t`. -/
noncomputable def qrIterate (α : ℕ → 𝕜) (β : ℕ → ℝ) (u : ℕ → M) : ℕ → M
  | 0 => 0
  | t + 1 => qrIterate α β u t + (qr α β (t + 1)).tau • qrDirection α β u (t + 1)

/-- The **MINRES residual recurrence**: for $\rho_0 \in M$ and $u' : \mathbb{N} \to M$,
$$\rho_t = s_t^2\rho_{t-1} - \phi_t\bar c_t u'_{t+1} \qquad (t \ge 1).$$
For $u' = v$ the residual basis and $\rho_0 = b$ it is the residual $r_t$ of Algorithm 2.1 of
[liu2022minres]. -/
noncomputable def qrResidual (α : ℕ → 𝕜) (β : ℕ → ℝ) (ρ₀ : M) (u' : ℕ → M) : ℕ → M
  | 0 => ρ₀
  | t + 1 => ((qr α β (t + 1)).s : 𝕜) ^ 2 • qrResidual α β ρ₀ u' t -
      (((qr α β (t + 1)).phi : 𝕜) * conj (qr α β (t + 1)).c) • u' (t + 2)

/-- The **conjugate residual recurrence**: for $\rho_0 \in M$ and $u' : \mathbb{N} \to M$,
$$\tilde\rho_t = s_t^2\tilde\rho_{t-1} - \phi_t c_t u'_{t+1} \qquad (t \ge 1),$$
the recurrence of $\bar r_t$, and, where $c_t$ is real, of $\check r_t$ in (3.18) of
[liu2025obtaining]. The recurrence (B.9) uses $\bar c_t$ and is `MINRES.qrResidual`. -/
noncomputable def qrConjResidual (α : ℕ → 𝕜) (β : ℕ → ℝ) (ρ₀ : M) (u' : ℕ → M) : ℕ → M
  | 0 => ρ₀
  | t + 1 => ((qr α β (t + 1)).s : 𝕜) ^ 2 • qrConjResidual α β ρ₀ u' t -
      (((qr α β (t + 1)).phi : 𝕜) * (qr α β (t + 1)).c) • u' (t + 2)

variable (u : ℕ → M) (ρ₀ : M) (u' : ℕ → M)

/-- $d_0 = 0$. -/
@[simp] theorem qrDirection_zero : qrDirection α β u 0 = 0 := rfl

private theorem dPair_fst : (dPair α β u t).1 = qrDirection α β u (t - 1) := by
  cases t <;> rfl

/-- $d_{t+1} = (\gamma^{(2)}_{t+1})^{-1}(u_{t+1} - \delta^{(2)}_{t+1} d_t - \epsilon_{t+1}
d_{t-1})$, where $d_{t-1}$ is read with natural subtraction, which is harmless since
$d_{-1} = d_0 = 0$. -/
theorem qrDirection_succ : qrDirection α β u (t + 1) = ((qr α β (t + 1)).gamma2 : 𝕜)⁻¹ •
    (u (t + 1) - (qr α β (t + 1)).delta2 • qrDirection α β u t -
      ((qr α β (t + 1)).epsilon : 𝕜) • qrDirection α β u (t - 1)) := by
  rw [qrDirection, dPair, ← dPair_fst]
  rfl

/-- $x_0 = 0$. -/
@[simp] theorem qrIterate_zero : qrIterate α β u 0 = 0 := rfl

/-- $x_{t+1} = x_t + \tau_{t+1} d_{t+1}$. -/
theorem qrIterate_succ : qrIterate α β u (t + 1) =
    qrIterate α β u t + (qr α β (t + 1)).tau • qrDirection α β u (t + 1) := rfl

/-- The residual recurrence starts at $\rho_0$. -/
@[simp] theorem qrResidual_zero : qrResidual α β ρ₀ u' 0 = ρ₀ := rfl

/-- $\rho_{t+1} = s_{t+1}^2\rho_t - \phi_{t+1}\bar c_{t+1} u'_{t+2}$. -/
theorem qrResidual_succ : qrResidual α β ρ₀ u' (t + 1) =
    ((qr α β (t + 1)).s : 𝕜) ^ 2 • qrResidual α β ρ₀ u' t -
      (((qr α β (t + 1)).phi : 𝕜) * conj (qr α β (t + 1)).c) • u' (t + 2) := rfl

/-- The conjugate residual recurrence starts at $\rho_0$. -/
@[simp] theorem qrConjResidual_zero : qrConjResidual α β ρ₀ u' 0 = ρ₀ := rfl

/-- $\tilde\rho_{t+1} = s_{t+1}^2\tilde\rho_t - \phi_{t+1} c_{t+1} u'_{t+2}$. -/
theorem qrConjResidual_succ : qrConjResidual α β ρ₀ u' (t + 1) =
    ((qr α β (t + 1)).s : 𝕜) ^ 2 • qrConjResidual α β ρ₀ u' t -
      (((qr α β (t + 1)).phi : 𝕜) * (qr α β (t + 1)).c) • u' (t + 2) := rfl

/-- The directions commute with linear maps: for a $\mathbb{K}$-linear map $L : M \to N$ and every
$t$,
$$L(d_t[u]) = d_t[L \circ u],$$
where $d_t[u]$ = `MINRES.qrDirection α β u t`. This is "(3.14) ⟹ (3.13)" and (B.7) of
[liu2025obtaining].

The companion lemmas `MINRES.map_qrIterate`, `MINRES.map_qrResidual` and
`MINRES.map_qrConjResidual` give $L(x_t[u]) = x_t[L \circ u]$ ((3.15) of [liu2025obtaining]),
$L(\rho_t[\rho_0, u']) = \rho_t[L\rho_0, L \circ u']$ ((3.17a), (B.8a)) and the same for
$\tilde\rho_t$. -/
theorem map_qrDirection (L : M →ₗ[𝕜] N) :
    L (qrDirection α β u t) = qrDirection α β (L ∘ u) t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => simp
    | succ t =>
      rw [qrDirection_succ, qrDirection_succ, ← ih t (by omega), ← ih (t - 1) (by omega)]
      simp

/-- The iterates commute with linear maps: $L(x_t[u]) = x_t[L \circ u]$. -/
theorem map_qrIterate (L : M →ₗ[𝕜] N) : L (qrIterate α β u t) = qrIterate α β (L ∘ u) t := by
  induction t with
  | zero => simp
  | succ t ih => rw [qrIterate_succ, qrIterate_succ, map_add, map_smul, ih, map_qrDirection]

/-- The residual recurrence commutes with linear maps: $L(\rho_t[\rho_0, u']) = \rho_t[L\rho_0, L
\circ u']$. -/
theorem map_qrResidual (L : M →ₗ[𝕜] N) :
    L (qrResidual α β ρ₀ u' t) = qrResidual α β (L ρ₀) (L ∘ u') t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [qrResidual_succ, ih]

/-- The conjugate residual recurrence commutes with linear maps: $L(\tilde\rho_t[\rho_0, u']) =
\tilde\rho_t[L\rho_0, L \circ u']$. -/
theorem map_qrConjResidual (L : M →ₗ[𝕜] N) :
    L (qrConjResidual α β ρ₀ u' t) = qrConjResidual α β (L ρ₀) (L ∘ u') t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [qrConjResidual_succ, ih]

/-- The relation $Z_t = D_t R_t$ column by column ($V_k = D_k R_k$ in §2 of [liu2022minres]). For
every $t \in \mathbb{N}$ with $\gamma^{(2)}_{t+1} \ne 0$,
$$u_{t+1} = \epsilon_{t+1} d_{t-1} + \delta^{(2)}_{t+1} d_t + \gamma^{(2)}_{t+1} d_{t+1},$$
with $d$ = `MINRES.qrDirection α β u`; the index $t - 1$ is natural subtraction, and at $t = 0$
both $d_{t-1}$ and $\epsilon_1$ vanish. -/
theorem eq_add_qrDirection (h : (qr α β (t + 1)).gamma2 ≠ 0) :
    u (t + 1) = ((qr α β (t + 1)).epsilon : 𝕜) • qrDirection α β u (t - 1) +
      (qr α β (t + 1)).delta2 • qrDirection α β u t +
        ((qr α β (t + 1)).gamma2 : 𝕜) • qrDirection α β u (t + 1) := by
  rw [qrDirection_succ, smul_inv_smul₀ (RCLike.ofReal_ne_zero.2 h)]
  abel

/-- The iterate is $x_t = D_t t_t$ (§2 of [liu2022minres]): for every $t$,
$$x_t = \sum_{j=1}^{t} \tau_j d_j.$$
The companion lemmas `MINRES.qrDirection_mem_span` and `MINRES.qrIterate_mem_span` give $d_t,
x_t \in \operatorname{span}\{u_1, \dots, u_t\}$. -/
theorem qrIterate_eq_sum :
    qrIterate α β u t = ∑ j ∈ Icc 1 t, (qr α β j).tau • qrDirection α β u j := by
  induction t with
  | zero => simp
  | succ t ih => rw [qrIterate_succ, ih, sum_Icc_succ_top (by omega)]

/-- $d_t \in \operatorname{span}\{u_1, \dots, u_t\}$. -/
theorem qrDirection_mem_span :
    qrDirection α β u t ∈ Submodule.span 𝕜 (u '' Set.Icc 1 t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => exact Submodule.zero_mem _
    | succ t =>
      have hmono : ∀ k ≤ t, Submodule.span 𝕜 (u '' Set.Icc 1 k) ≤
          Submodule.span 𝕜 (u '' Set.Icc 1 (t + 1)) := fun k hk =>
        Submodule.span_mono (Set.image_mono (Set.Icc_subset_Icc_right (by omega)))
      rw [qrDirection_succ]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_)
      · exact Submodule.subset_span ⟨t + 1, ⟨by omega, le_rfl⟩, rfl⟩
      · exact Submodule.smul_mem _ _ (hmono t le_rfl (ih t (by omega)))
      · exact Submodule.smul_mem _ _ (hmono (t - 1) (by omega) (ih (t - 1) (by omega)))

/-- $x_t \in \operatorname{span}\{u_1, \dots, u_t\}$. -/
theorem qrIterate_mem_span : qrIterate α β u t ∈ Submodule.span 𝕜 (u '' Set.Icc 1 t) := by
  rw [qrIterate_eq_sum]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  rw [mem_Icc] at hj
  exact Submodule.span_mono (Set.image_mono (Set.Icc_subset_Icc_right hj.2))
    (qrDirection_mem_span α β j u)

/-- The residual recurrence in matrix form: if $\rho_0 = \beta_1 u'_1$, then for every $t$
$$\rho_t = \phi_t \sum_{j=0}^{t} \overline{(Q_t)_{t,j}}\, u'_{j+1},$$
that is $\rho_t = \phi_t V_{t+1} Q_t^* e_{t+1}$ with $V_{t+1} = (u'_1, \dots, u'_{t+1})$ and
$Q_t$ = `MINRES.reflectorQ α β t`. -/
theorem qrResidual_eq_sum :
    qrResidual α β ((β 1 : 𝕜) • u' 1) u' t = ((qr α β t).phi : 𝕜) •
      ∑ j : Fin (t + 1), conj (reflectorQ α β t (Fin.last t) j) • u' (j + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [qrResidual_succ, ih, Fin.sum_univ_castSucc (n := t + 1), reflectorQ_apply_last_last]
    simp only [reflectorQ_succ_apply_last_castSucc, Fin.val_castSucc, Fin.val_last, map_mul,
      RCLike.conj_ofReal, map_neg, qr.phi_succ, smul_add, smul_sum, smul_smul, neg_smul, smul_neg]
    rw [sub_eq_add_neg]
    congr 1
    exact sum_congr rfl fun j _ => by ring_nf

/-- The conjugate residual recurrence in matrix form: if $\tilde\rho_0 = \beta_1 u'_1$, then for
every $t$
$$\tilde\rho_t = \phi_t \sum_{j=0}^{t} (Q_t)_{t,j}\, u'_{j+1},$$
that is $\tilde\rho_t = \phi_t V_{t+1} Q_t^T e_{t+1}$ with $V_{t+1} = (u'_1, \dots, u'_{t+1})$. -/
theorem qrConjResidual_eq_sum :
    qrConjResidual α β ((β 1 : 𝕜) • u' 1) u' t = ((qr α β t).phi : 𝕜) •
      ∑ j : Fin (t + 1), reflectorQ α β t (Fin.last t) j • u' (j + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [qrConjResidual_succ, ih, Fin.sum_univ_castSucc (n := t + 1), reflectorQ_apply_last_last]
    simp only [reflectorQ_succ_apply_last_castSucc, Fin.val_castSucc, Fin.val_last, qr.phi_succ,
      smul_add, smul_sum, smul_smul, neg_smul, smul_neg]
    push_cast
    rw [sub_eq_add_neg]
    congr 1
    exact sum_congr rfl fun j _ => by ring_nf

end Vectors

/-- For real coefficients the residual recurrence and the conjugate residual recurrence agree, since
$\bar c_t = c_t$. -/
theorem qrResidual_ofReal_eq_qrConjResidual {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    (α β : ℕ → ℝ) (ρ₀ : M) (u' : ℕ → M) (t : ℕ) :
    qrResidual (fun j => (α j : 𝕜)) β ρ₀ u' t = qrConjResidual (fun j => (α j : 𝕜)) β ρ₀ u' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [qrResidual_succ, qrConjResidual_succ, ih, qr_ofReal]
    simp [QRCoeffs.ofReal]

end MINRES
