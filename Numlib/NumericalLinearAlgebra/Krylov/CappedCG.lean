/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Numlib.NumericalLinearAlgebra.Krylov.CG.GeometricDecay
import Numlib.NumericalLinearAlgebra.Krylov.CG.PositivePrefix

/-!
# Capped conjugate gradient

Let $E$ be a real inner product space, $H$ a symmetric continuous linear operator on $E$, $g \in E$,
$\varepsilon > 0$, $\zeta \in (0, 1)$ and $M_0 \ge 0$. The Capped CG procedure (Algorithm 1 of
[royer2020newton]) applies the conjugate gradient method to the damped system
$\bar H y = -g$, $\bar H = H + 2\varepsilon I$, where $H$ may be indefinite. It produces iterates
$y_j$, residuals $r_j = g + \bar H y_j$ and directions $p_j$, with $y_0 = 0$, $r_0 = g$ and
$p_0 = -g$. It stops with either an approximate solution $d = y_j$ (type SOL) or a direction $d$
with $\langle \bar H d, d \rangle < \varepsilon \|d\|^2$ (type NC). Besides the curvature tests on
$y_j$ and $p_j$, it monitors the residual decay
$$\|r_j\| \le \sqrt{T} (\sqrt\tau)^j \|r_0\|$$
that would hold if $\bar H \succeq \varepsilon I$. A violation certifies a direction
$y_{j+1} - y_i$ of curvature less than $\varepsilon$ (Theorem 2 of [royer2020newton]). The
parameters
$$\kappa = \frac{M + 2\varepsilon}{\varepsilon}, \quad \hat\zeta = \frac{\zeta}{3\kappa}, \quad
  \tau = \frac{\sqrt\kappa}{\sqrt\kappa + 1}, \quad T = \frac{4\kappa^4}{(1 - \sqrt\tau)^2}$$
depend on a running upper bound $M$ on the curvature $\|H v\| / \|v\|$ revealed so far.

The module proves that the procedure terminates after at most $\min\{n, J(M, \varepsilon,
\zeta)\}$ iterations, where $n = \dim E$ and $J$ is the least index with
$\sqrt T (\sqrt\tau)^J \le \hat\zeta$ (Lemma 1 and (8) of [royer2020newton]). It also proves that
the SOL output satisfies (13a)–(13c) of [royer2020newton] and that the NC output has curvature
less than $\varepsilon$.

## Main definitions

* `CappedCG.kappa`, `CappedCG.zetaHat`, `CappedCG.tau`, `CappedCG.capT`: the parameters $\kappa$,
  $\hat\zeta$, $\tau$ and $T$ as functions of $(M, \varepsilon, \zeta)$.
* `CappedCG.decayBound`: the expected residual decay $\sqrt T (\sqrt\tau)^j$.
* `CappedCG.capIndex`: the iteration cap $J(M, \varepsilon, \zeta)$.
* `CappedCG.damped`: the damped operator $\bar H = H + 2\varepsilon I$.
* `CappedCG.y`, `CappedCG.r`, `CappedCG.p`: the iterates, residuals and directions.
* `CappedCG.bound`: the running curvature bound $M_j$.
* `CappedCG.Outcome`, `CappedCG.test`: the four termination outcomes and the test at index $j$.
* `CappedCG.termIndex`, `CappedCG.outcome`, `CappedCG.finalBound`: the termination index
  $\hat J$, the outcome there and the returned bound $M_{\hat J}$.
* `CappedCG.slowIndex`, `CappedCG.direction`: the index $i$ of test (6) and the output $d$.
* `CappedCG.matVecCount`, `CappedCG.matVecCountNoStore`: the numbers of Hessian-vector products
  with and without stored iterates.

## Main results

* `CappedCG.capIndex_mono`, `CappedCG.capIndex_le`: $J(M, \varepsilon, \zeta)$ is monotone in $M$
  and satisfies the bound (8).
* `CappedCG.curvature_ge_of_lt_termIndex`: before termination, $p_j$ and $y_j$ have curvature at
  least $\varepsilon$ and the residual lies between $\hat\zeta\|r_0\|$ and
  $\sqrt T (\sqrt\tau)^j \|r_0\|$.
* `CappedCG.exists_test_isSome`: the procedure terminates within $n$ iterations.
* `CappedCG.termIndex_le`, `CappedCG.matVecCount_le`: Lemma 1 and (7) of [royer2020newton].
* `CappedCG.exists_slow_direction`: Theorem 2 of [royer2020newton].
* `CappedCG.direction_sol`, `CappedCG.direction_sol_bounds`: the SOL output satisfies (16) and
  (13a)–(13c) of [royer2020newton].
* `CappedCG.direction_nc`: the NC output satisfies $\langle H d, d \rangle < -\varepsilon\|d\|^2$.

## Implementation notes

* The iterates are the library CG iterates `CG.iterate (damped H ε) (-g) 0 j` in the notation of
  [royer2020newton]: `CappedCG.y` is the library iterate, `CappedCG.r` is the negative of the
  library residual and `CappedCG.p` is the library direction. So all CG facts come from
  `Numlib.NumericalLinearAlgebra.Krylov.CG` and
  `Numlib.NumericalLinearAlgebra.Krylov.CG.PositivePrefix`.
* The algorithm is a test function evaluated on the total CG sequence. The termination index is
  the first index at which the test fires (`Nat.find`), and $0$ if it never fires; the outcome is
  then `sol` by convention. Neither case occurs for $g \ne 0$ on a finite-dimensional space.
* The running bound $M_j$ is the value of $M$ after the updates of iteration $j$, a running maximum
  of $M_0$ and the ratios $\|H v\|/\|v\|$, $v \in \{p_i, y_i, r_i\}$, $i \le j$, with $0/0 = 0$.
  At $j = 0$ the bound includes the ratio of $p_0$ even when the first test fires, which the
  algorithm skips; this changes no returned direction.
* Test (6) is used in the multiplied form $\langle \bar H v, v \rangle < \varepsilon \|v\|^2$, which
  excludes $v = 0$.
* $\tau^{j/2}$ is written $(\sqrt\tau)^j$ throughout.
-/

open Real

namespace CappedCG

/-! ### The parameters $\kappa$, $\hat\zeta$, $\tau$, $T$ and the iteration cap -/

/-- The **condition number estimate** of Algorithm 1 of [royer2020newton]: for a curvature bound
$M$ and $\varepsilon \in \mathbb{R}$,
$$\kappa(M, \varepsilon) = \frac{M + 2\varepsilon}{\varepsilon}.$$
By the Lean convention it is $0$ for $\varepsilon = 0$. -/
noncomputable def kappa (M ε : ℝ) : ℝ := (M + 2 * ε) / ε

/-- The **inner accuracy** of Algorithm 1 of [royer2020newton]:
$\hat\zeta(M, \varepsilon, \zeta) = \zeta / (3\kappa)$ with $\kappa = \kappa(M, \varepsilon)$. -/
noncomputable def zetaHat (M ε ζ : ℝ) : ℝ := ζ / (3 * kappa M ε)

/-- The **decay rate** of Algorithm 1 of [royer2020newton]:
$\tau(M, \varepsilon) = \sqrt\kappa / (\sqrt\kappa + 1)$ with $\kappa = \kappa(M, \varepsilon)$. -/
noncomputable def tau (M ε : ℝ) : ℝ := √(kappa M ε) / (√(kappa M ε) + 1)

/-- The **decay constant** of Algorithm 1 of [royer2020newton]:
$T(M, \varepsilon) = 4\kappa^4 / (1 - \sqrt\tau)^2$ with $\kappa$ and $\tau$ evaluated at
$(M, \varepsilon)$. -/
noncomputable def capT (M ε : ℝ) : ℝ := 4 * kappa M ε ^ 4 / (1 - √(tau M ε)) ^ 2

/-- The expected residual decay $\sqrt{T} (\sqrt\tau)^j$ of Algorithm 1 of [royer2020newton]. -/
noncomputable def decayBound (M ε : ℝ) (j : ℕ) : ℝ := √(capT M ε) * √(tau M ε) ^ j

section Parameters

variable {M M' ε ζ : ℝ}

/-- For $\varepsilon > 0$ and $M \ge 0$, $\kappa \ge 2$. -/
theorem two_le_kappa (hε : 0 < ε) (hM : 0 ≤ M) : 2 ≤ kappa M ε := by
  rw [kappa, le_div_iff₀ hε]; linarith

/-- For $\varepsilon > 0$ and $M \ge 0$, $\kappa > 0$. -/
theorem kappa_pos (hε : 0 < ε) (hM : 0 ≤ M) : 0 < kappa M ε :=
  lt_of_lt_of_le two_pos (two_le_kappa hε hM)

/-- For $\varepsilon > 0$, $\kappa$ is monotone in $M$. -/
theorem kappa_mono (hε : 0 < ε) (h : M ≤ M') : kappa M ε ≤ kappa M' ε :=
  div_le_div_of_nonneg_right (by linarith) hε.le

/-- $\hat\zeta (M + 2\varepsilon) = \zeta\varepsilon/3$. -/
theorem zetaHat_mul (hε : 0 < ε) (hM : 0 ≤ M) :
    zetaHat M ε ζ * (M + 2 * ε) = ζ * ε / 3 := by
  have : M + 2 * ε ≠ 0 := by positivity
  rw [zetaHat, kappa]; field_simp

/-- For $\varepsilon > 0$, $M \ge 0$ and $\zeta \ge 0$, $\hat\zeta \ge 0$. -/
theorem zetaHat_nonneg (hε : 0 < ε) (hM : 0 ≤ M) (hζ : 0 ≤ ζ) : 0 ≤ zetaHat M ε ζ := by
  have := kappa_pos hε hM; unfold zetaHat; positivity

/-- For $\varepsilon > 0$, $M \ge 0$ and $\zeta > 0$, $\hat\zeta > 0$. -/
theorem zetaHat_pos (hε : 0 < ε) (hM : 0 ≤ M) (hζ : 0 < ζ) : 0 < zetaHat M ε ζ := by
  have := kappa_pos hε hM; unfold zetaHat; positivity

/-- For $\varepsilon > 0$, $M \ge 0$ and $\zeta \ge 0$, $\hat\zeta \le \zeta/6$. -/
theorem zetaHat_le (hε : 0 < ε) (hM : 0 ≤ M) (hζ : 0 ≤ ζ) : zetaHat M ε ζ ≤ ζ / 6 := by
  have := two_le_kappa hε hM
  rw [zetaHat]
  exact div_le_div_of_nonneg_left hζ (by norm_num) (by linarith)

/-- For $\varepsilon > 0$, $\zeta \ge 0$ and $0 \le M \le M'$, $\hat\zeta(M') \le \hat\zeta(M)$. -/
theorem zetaHat_anti (hε : 0 < ε) (hζ : 0 ≤ ζ) (hM : 0 ≤ M) (h : M ≤ M') :
    zetaHat M' ε ζ ≤ zetaHat M ε ζ := by
  have := kappa_pos hε hM
  exact div_le_div_of_nonneg_left hζ (by positivity) (by linarith [kappa_mono (ε := ε) hε h])

/-- The definition of $\tau = \sqrt\kappa/(\sqrt\kappa + 1)$. -/
theorem tau_eq (M ε : ℝ) : tau M ε = √(kappa M ε) / (√(kappa M ε) + 1) := rfl

/-- For $\varepsilon > 0$ and $M \ge 0$, $\tau > 0$. -/
theorem tau_pos (hε : 0 < ε) (hM : 0 ≤ M) : 0 < tau M ε := by
  have := Real.sqrt_pos.2 (kappa_pos hε hM); unfold tau; positivity

/-- Always $\tau < 1$. -/
theorem tau_lt_one (M ε : ℝ) : tau M ε < 1 := by
  have := Real.sqrt_nonneg (kappa M ε)
  rw [tau, div_lt_one (by positivity)]; linarith

/-- $1 - \tau = 1/(\sqrt\kappa + 1)$. -/
theorem one_sub_tau (M ε : ℝ) : 1 - tau M ε = 1 / (√(kappa M ε) + 1) := by
  have := Real.sqrt_nonneg (kappa M ε)
  have : √(kappa M ε) + 1 ≠ 0 := by positivity
  rw [tau]; field_simp; ring

/-- For $\varepsilon > 0$ and $0 \le M \le M'$, $\tau(M) \le \tau(M')$. -/
theorem tau_mono (hε : 0 < ε) (hM : 0 ≤ M) (h : M ≤ M') : tau M ε ≤ tau M' ε := by
  have h1 := Real.sqrt_nonneg (kappa M ε)
  have h2 : √(kappa M ε) ≤ √(kappa M' ε) := Real.sqrt_le_sqrt (kappa_mono hε h)
  have := hM
  rw [tau, tau, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Always $\tau \ge 0$. -/
theorem tau_nonneg (M ε : ℝ) : 0 ≤ tau M ε := by
  have := Real.sqrt_nonneg (kappa M ε); unfold tau; positivity

/-- Always $\sqrt\tau < 1$. -/
theorem sqrt_tau_lt_one (M ε : ℝ) : √(tau M ε) < 1 := by
  simpa using Real.sqrt_lt_sqrt (tau_nonneg M ε) (tau_lt_one M ε)

/-- Always $1 - \sqrt\tau > 0$. -/
theorem one_sub_sqrt_tau_pos (M ε : ℝ) : 0 < 1 - √(tau M ε) := by
  linarith [sqrt_tau_lt_one M ε]

/-- Always $T \ge 0$. -/
theorem capT_nonneg (M ε : ℝ) : 0 ≤ capT M ε := by unfold capT; positivity

/-- For $\varepsilon > 0$ and $M \ge 0$, $T \ge 4\kappa^4 \ge 64$. -/
theorem sixtyFour_le_capT (hε : 0 < ε) (hM : 0 ≤ M) : 64 ≤ capT M ε := by
  have hk := two_le_kappa hε hM
  have h1 := one_sub_sqrt_tau_pos M ε
  have h2 : (1 - √(tau M ε)) ^ 2 ≤ 1 := by
    have := Real.sqrt_nonneg (tau M ε)
    nlinarith
  rw [capT, le_div_iff₀ (by positivity)]
  have : (16 : ℝ) ≤ kappa M ε ^ 4 := by
    have : (2 : ℝ) ^ 4 ≤ kappa M ε ^ 4 := pow_le_pow_left₀ (by norm_num) hk 4
    linarith
  nlinarith

/-- For $\varepsilon > 0$ and $M \ge 0$, $\sqrt T \ge 1$. -/
theorem one_le_sqrt_capT (hε : 0 < ε) (hM : 0 ≤ M) : 1 ≤ √(capT M ε) :=
  Real.one_le_sqrt.2 (by linarith [sixtyFour_le_capT hε hM])

/-- For $\varepsilon > 0$ and $0 \le M \le M'$, $T(M) \le T(M')$. -/
theorem capT_mono (hε : 0 < ε) (hM : 0 ≤ M) (h : M ≤ M') : capT M ε ≤ capT M' ε := by
  have hk := kappa_pos hε hM
  have hτ : √(tau M ε) ≤ √(tau M' ε) := Real.sqrt_le_sqrt (tau_mono hε hM h)
  have h1 := one_sub_sqrt_tau_pos M' ε
  unfold capT
  apply div_le_div₀ (by positivity)
  · gcongr; exact kappa_mono hε h
  · positivity
  · gcongr

/-- The decay bound $\sqrt T (\sqrt\tau)^j$ is nonnegative. -/
theorem decayBound_nonneg (M ε : ℝ) (j : ℕ) : 0 ≤ decayBound M ε j := by
  unfold decayBound; positivity

/-- The decay bound at $j = 0$ is $\sqrt T$. -/
@[simp] theorem decayBound_zero (M ε : ℝ) : decayBound M ε 0 = √(capT M ε) := by
  simp [decayBound]

/-- Monotonicity of the residual decay bound of Algorithm 1 of [royer2020newton] in the curvature
bound: for $\varepsilon > 0$, $0 \le M \le M'$ and every $j \in \mathbb{N}$,
$$\sqrt{T(M)} \big(\sqrt{\tau(M)}\big)^j \le \sqrt{T(M')} \big(\sqrt{\tau(M')}\big)^j.$$
The companion facts are that $\hat\zeta$ is antitone in $M$ (`CappedCG.zetaHat_anti`), that
$\sqrt T \ge 1$ (`CappedCG.one_le_sqrt_capT`), and that $\hat\zeta \le \zeta/6$
(`CappedCG.zetaHat_le`). -/
theorem decayBound_mono (hε : 0 < ε) (hM : 0 ≤ M) (h : M ≤ M') (j : ℕ) :
    decayBound M ε j ≤ decayBound M' ε j := by
  unfold decayBound
  have := Real.sqrt_le_sqrt (tau_mono hε hM h)
  gcongr
  exact capT_mono hε hM h

/-- For $\varepsilon > 0$, $M \ge 0$ and $\zeta > 0$, some $J$ has $\sqrt T (\sqrt\tau)^J \le
\hat\zeta$, because $\sqrt\tau < 1$. -/
theorem exists_decayBound_le (hε : 0 < ε) (hM : 0 ≤ M) (hζ : 0 < ζ) :
    ∃ J : ℕ, decayBound M ε J ≤ zetaHat M ε ζ := by
  have hT : 0 < √(capT M ε) := lt_of_lt_of_le one_pos (one_le_sqrt_capT hε hM)
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (div_pos (zetaHat_pos hε hM hζ) hT)
    (sqrt_tau_lt_one M ε)
  refine ⟨J, ?_⟩
  rw [decayBound]
  rw [lt_div_iff₀ hT] at hJ
  linarith

open Classical in
/-- The **iteration cap** $J(M, \varepsilon, \zeta)$ of Lemma 1 of [royer2020newton]: the least
$J \in \mathbb{N}$ with $\sqrt{T} (\sqrt\tau)^J \le \hat\zeta$, where $T$, $\tau$ and
$\hat\zeta$ are evaluated at $(M, \varepsilon, \zeta)$; it is $0$ if there is no such $J$ (which
does not happen for $M \ge 0$, $\varepsilon > 0$ and $\zeta > 0$, by
`CappedCG.exists_decayBound_le`). -/
noncomputable def capIndex (M ε ζ : ℝ) : ℕ :=
  if h : ∃ J : ℕ, decayBound M ε J ≤ zetaHat M ε ζ then Nat.find h else 0

/-- For $\varepsilon > 0$, $M \ge 0$ and $\zeta > 0$, the iteration cap $J$ satisfies $\sqrt T
(\sqrt\tau)^J \le \hat\zeta$. -/
theorem decayBound_capIndex_le (hε : 0 < ε) (hM : 0 ≤ M) (hζ : 0 < ζ) :
    decayBound M ε (capIndex M ε ζ) ≤ zetaHat M ε ζ := by
  have h := exists_decayBound_le hε hM hζ
  unfold capIndex; split_ifs; exact Nat.find_spec h

/-- If $\sqrt T (\sqrt\tau)^J \le \hat\zeta$, then the iteration cap is at most $J$. -/
theorem capIndex_le_of_decayBound_le {J : ℕ} (hJ : decayBound M ε J ≤ zetaHat M ε ζ) :
    capIndex M ε ζ ≤ J := by
  have h : ∃ J : ℕ, decayBound M ε J ≤ zetaHat M ε ζ := ⟨J, hJ⟩
  unfold capIndex; split_ifs; exact Nat.find_min' h hJ

/-- Below the iteration cap, $\hat\zeta < \sqrt T (\sqrt\tau)^J$. -/
theorem zetaHat_lt_decayBound_of_lt_capIndex {J : ℕ} (hJ : J < capIndex M ε ζ) :
    zetaHat M ε ζ < decayBound M ε J :=
  lt_of_not_ge fun h => absurd (capIndex_le_of_decayBound_le h) (not_le.2 hJ)

/-- Monotonicity of the iteration cap (remark after Lemma 1 of [royer2020newton]): for
$\varepsilon > 0$, $\zeta > 0$ and $0 \le M \le M'$,
$$J(M, \varepsilon, \zeta) \le J(M', \varepsilon, \zeta).$$
The reason is that $\hat\zeta$ is antitone in $M$ (`CappedCG.zetaHat_anti`) while $\sqrt T
(\sqrt\tau)^j$ is monotone (`CappedCG.decayBound_mono`). -/
theorem capIndex_mono (hε : 0 < ε) (hζ : 0 < ζ) (hM : 0 ≤ M) (h : M ≤ M') :
    capIndex M ε ζ ≤ capIndex M' ε ζ :=
  capIndex_le_of_decayBound_le <|
    (decayBound_mono hε hM h _).trans <|
      (decayBound_capIndex_le hε (hM.trans h) hζ).trans (zetaHat_anti hε hζ.le hM h)

/-- $\ln(1 + 1/t) \ge 1/(t + 1/2)$ for $t > 0$. -/
theorem inv_add_half_le_log_one_add_inv {t : ℝ} (ht : 0 < t) :
    1 / (t + 1 / 2) ≤ Real.log (1 + t⁻¹) := by
  have h := Real.hasSum_log_one_add_inv ht
  have h0 := le_hasSum h 0 (fun k _ => by positivity)
  have e : (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * (1 / (2 * t + 1)) ^ (2 * 0 + 1) =
      1 / (t + 1 / 2) := by
    have : 2 * t + 1 ≠ 0 := by positivity
    have : t + 1 / 2 ≠ 0 := by positivity
    rw [pow_one, Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, mul_one_div,
      div_eq_div_iff ‹_› ‹_›]
    ring
  rw [e] at h0; exact h0

/-- For $\varepsilon > 0$ and $M \ge 0$, $\tau = (1 + 1/\sqrt\kappa)^{-1}$. -/
theorem tau_eq_inv (hε : 0 < ε) (hM : 0 ≤ M) : tau M ε = (1 + (√(kappa M ε))⁻¹)⁻¹ := by
  have := Real.sqrt_pos.2 (kappa_pos hε hM)
  rw [tau]; field_simp

/-- $1/(1 - \sqrt\tau) \le 2(\sqrt\kappa + 1)$, from $1/(1 - \sqrt\tau) = (1 + \sqrt\tau)/(1 -
\tau)$. -/
theorem one_sub_sqrt_tau_ge (M ε : ℝ) :
    1 / (2 * (√(kappa M ε) + 1)) ≤ 1 - √(tau M ε) := by
  have hs := Real.sqrt_nonneg (kappa M ε)
  have hq := Real.sqrt_nonneg (tau M ε)
  have hq1 := sqrt_tau_lt_one M ε
  have hsq : √(tau M ε) ^ 2 = tau M ε := Real.sq_sqrt (tau_nonneg M ε)
  have h1 := one_sub_tau M ε
  rw [div_le_iff₀ (by positivity)]
  have : (1 - √(tau M ε)) * (1 + √(tau M ε)) = 1 / (√(kappa M ε) + 1) := by
    rw [← h1]; linear_combination (-1 : ℝ) * hsq
  have h2 : (1 - √(tau M ε)) * (1 + √(tau M ε)) * (√(kappa M ε) + 1) = 1 := by
    rw [this]; field_simp
  nlinarith

private theorem sqrt_pow_eq {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : √(a ^ n) = √a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg ha n), ih, pow_succ]

/-- For $M \ge 0$, $\varepsilon > 0$ and $\zeta \in (0, 1)$, with $\kappa = (M +
2\varepsilon)/\varepsilon$, the iteration cap satisfies
$$1 \le J(M, \varepsilon, \zeta) \le \Big\lceil \big(\sqrt\kappa + \tfrac12\big)
  \ln \frac{144 (\sqrt\kappa + 1)^2 \kappa^6}{\zeta^2} \Big\rceil.$$

The ceiling is `Nat.ceil`; its argument is nonnegative. The proof uses
$\ln(1 + 1/t) \ge 1/(t + 1/2)$ (`CappedCG.inv_add_half_le_log_one_add_inv`) and
$1/(1 - \sqrt\tau) \le 2/(1 - \tau)$.

This is (8) of [royer2020newton]. -/
theorem capIndex_le (hε : 0 < ε) (hM : 0 ≤ M) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    1 ≤ capIndex M ε ζ ∧ capIndex M ε ζ ≤
      ⌈(√(kappa M ε) + 1 / 2) *
        Real.log (144 * (√(kappa M ε) + 1) ^ 2 * kappa M ε ^ 6 / ζ ^ 2)⌉₊ := by
  constructor
  · by_contra h0
    have h0 : capIndex M ε ζ = 0 := by omega
    have := decayBound_capIndex_le hε hM hζ
    rw [h0, decayBound_zero] at this
    linarith [one_le_sqrt_capT hε hM, zetaHat_le hε hM hζ.le]
  apply capIndex_le_of_decayBound_le
  set k := kappa M ε with hk_def
  set s := √k with hs_def
  have hk2 : 2 ≤ k := two_le_kappa hε hM
  have hk : 0 < k := by linarith
  have hs : 0 < s := Real.sqrt_pos.2 hk
  set X := 144 * (s + 1) ^ 2 * k ^ 6 / ζ ^ 2 with hX_def
  set N := ⌈(s + 1 / 2) * Real.log X⌉₊ with hN_def
  -- the logarithmic estimate
  have hX1 : 1 ≤ X := by
    rw [hX_def, le_div_iff₀ (by positivity), one_mul]
    have : ζ ^ 2 ≤ 1 := by nlinarith
    have : 1 ≤ k ^ 6 := one_le_pow₀ (by linarith)
    have : 1 ≤ (s + 1) ^ 2 := by nlinarith
    nlinarith
  have hX : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hL := inv_add_half_le_log_one_add_inv hs
  have hNL : Real.log X ≤ N * Real.log (1 + s⁻¹) := by
    have hN : (s + 1 / 2) * Real.log X ≤ N := Nat.le_ceil _
    have : Real.log X = (s + 1 / 2) * Real.log X * (1 / (s + 1 / 2)) := by
      field_simp
    rw [this]
    exact mul_le_mul hN hL (by positivity) (by positivity)
  have hpow : X ≤ (1 + s⁻¹) ^ N := by
    rw [← Real.log_le_log_iff hX (by positivity), Real.log_pow]
    exact hNL
  have hτN : tau M ε ^ N ≤ 1 / X := by
    rw [tau_eq_inv hε hM, inv_pow, ← one_div]
    exact one_div_le_one_div_of_le hX hpow
  -- the bound on `T`
  have hq := one_sub_sqrt_tau_ge M ε
  have hq0 := one_sub_sqrt_tau_pos M ε
  have hT : capT M ε ≤ 16 * k ^ 4 * (s + 1) ^ 2 := by
    rw [capT, div_le_iff₀ (by positivity)]
    have h1 : 1 / (2 * (s + 1)) ^ 2 ≤ (1 - √(tau M ε)) ^ 2 := by
      rw [one_div, ← inv_pow, ← one_div]; gcongr
    have h2 : 16 * k ^ 4 * (s + 1) ^ 2 * (1 / (2 * (s + 1)) ^ 2) = 4 * k ^ 4 := by
      field_simp; ring
    calc 4 * k ^ 4 = 16 * k ^ 4 * (s + 1) ^ 2 * (1 / (2 * (s + 1)) ^ 2) := h2.symm
      _ ≤ _ := by gcongr
  have hζh : zetaHat M ε ζ = ζ / (3 * k) := rfl
  have hprod : capT M ε * tau M ε ^ N ≤ zetaHat M ε ζ ^ 2 := by
    calc capT M ε * tau M ε ^ N ≤ (16 * k ^ 4 * (s + 1) ^ 2) * (1 / X) :=
          mul_le_mul hT hτN (pow_nonneg (tau_nonneg M ε) _) (by positivity)
      _ = zetaHat M ε ζ ^ 2 := by
          rw [hζh, hX_def]; field_simp; ring
  have hz := zetaHat_nonneg hε hM hζ.le
  calc decayBound M ε N = √(capT M ε * tau M ε ^ N) := by
        rw [decayBound, Real.sqrt_mul (capT_nonneg M ε), sqrt_pow_eq (tau_nonneg M ε)]
    _ ≤ √(zetaHat M ε ζ ^ 2) := Real.sqrt_le_sqrt hprod
    _ = zetaHat M ε ζ := Real.sqrt_sq hz

/-- $(1 - \tau)^2 \le \varepsilon/(M + 2\varepsilon) = 1/\kappa$. -/
theorem sq_one_sub_tau_le (hε : 0 < ε) (hM : 0 ≤ M) :
    (1 - tau M ε) ^ 2 ≤ ε / (M + 2 * ε) := by
  have hk := kappa_pos hε hM
  have hs := Real.sqrt_pos.2 hk
  have hsq : √(kappa M ε) ^ 2 = kappa M ε := Real.sq_sqrt hk.le
  have e : ε / (M + 2 * ε) = 1 / kappa M ε := by
    rw [kappa, one_div_div]
  rw [one_sub_tau, e, div_pow, one_pow]
  conv_rhs => rw [← hsq]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- $\sqrt T = 2\kappa^2/(1 - \sqrt\tau) = \frac{2 (M + 2\varepsilon)^2}{\varepsilon^2}
\frac{1}{1 - \sqrt\tau}$, in the form used with `CG.norm_residual_le_of_curvature_ge`. -/
theorem two_mul_sq_div_mul_eq_sqrt_capT (hε : 0 < ε) (hM : 0 ≤ M) (j : ℕ) (x : ℝ) :
    2 * (M + 2 * ε) ^ 2 / ε ^ 2 * (√(tau M ε) ^ j / (1 - √(tau M ε))) * x =
      √(capT M ε) * √(tau M ε) ^ j * x := by
  have h1 := one_sub_sqrt_tau_pos M ε
  have hT : √(capT M ε) = 2 * kappa M ε ^ 2 / (1 - √(tau M ε)) := by
    rw [capT, show 4 * kappa M ε ^ 4 = (2 * kappa M ε ^ 2) ^ 2 by ring, ← div_pow,
      Real.sqrt_sq]
    have := kappa_pos hε hM
    positivity
  rw [hT, kappa, div_pow]
  field_simp

end Parameters

/-! ### The damped operator and the CG sequences -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **damped operator** $\bar H = H + 2\varepsilon I$ of Algorithm 1 of [royer2020newton],
for a continuous linear operator $H$ on $E$ and $\varepsilon \in \mathbb{R}$. -/
noncomputable def damped (H : E →L[ℝ] E) (ε : ℝ) : E →L[ℝ] E :=
  H + (2 * ε) • ContinuousLinearMap.id ℝ E

variable (H : E →L[ℝ] E) (g : E) (ε : ℝ)

/-- $\bar H v = H v + 2\varepsilon v$. -/
@[simp] theorem damped_apply (v : E) : damped H ε v = H v + (2 * ε) • v := rfl

/-- The curvature of $\bar H$ along $v$: $\langle \bar H v, v \rangle = \langle H v, v \rangle +
2\varepsilon\|v\|^2$. -/
theorem inner_damped_self (v : E) :
    inner ℝ (damped H ε v) v = inner ℝ (H v) v + 2 * ε * ‖v‖ ^ 2 := by
  rw [damped_apply, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp

variable {H ε} in
/-- The damped operator of a symmetric operator is symmetric. -/
theorem isSymmetric_damped (hH : (H : E →ₗ[ℝ] E).IsSymmetric) :
    (damped H ε : E →ₗ[ℝ] E).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, damped_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right]
  rw [show inner ℝ (H u) v = inner ℝ u (H v) from hH u v]; simp

variable {H ε} in
/-- If $\|H v\| \le M \|v\|$ and $\varepsilon \ge 0$, then
$\|\bar H v\| \le (M + 2\varepsilon)\|v\|$. -/
theorem norm_damped_apply_le {M : ℝ} (hε : 0 ≤ ε) {v : E} (h : ‖H v‖ ≤ M * ‖v‖) :
    ‖damped H ε v‖ ≤ (M + 2 * ε) * ‖v‖ := by
  rw [damped_apply]
  calc ‖H v + (2 * ε) • v‖ ≤ ‖H v‖ + ‖(2 * ε) • v‖ := norm_add_le _ _
    _ ≤ M * ‖v‖ + 2 * ε * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]; linarith
    _ = (M + 2 * ε) * ‖v‖ := by ring

/-- The state of CG applied to $\bar H y = -g$ from $y_0 = 0$ after $j$ steps, that is
`CG.iterate (damped H ε) (-g) 0 j`. -/
noncomputable def state (j : ℕ) : CG.State E :=
  CG.iterate (damped H ε : E →ₗ[ℝ] E) (-g) 0 j

/-- The **Capped CG iterate** $y_j$ of Algorithm 1 of [royer2020newton]: the CG iterate $x_j$ of
`CG.iterate (damped H ε) (-g) 0 j` for the system $\bar H y = -g$, $\bar H = H + 2\varepsilon I$,
started at $0$. Its companions are the residual `CappedCG.r` $r_j = g + \bar H y_j$ (the negative
of the library residual $-g - \bar H x_j$) and the direction `CappedCG.p` $p_j$ (the library
direction), so that $y_0 = 0$, $r_0 = g$ and $p_0 = -g$. -/
noncomputable def y (j : ℕ) : E := (state H g ε j).x

/-- The **Capped CG residual** $r_j = g + \bar H y_j$, the negative of the library CG residual. -/
noncomputable def r (j : ℕ) : E := -(state H g ε j).r

/-- The **Capped CG direction** $p_j$, the library CG direction. -/
noncomputable def p (j : ℕ) : E := (state H g ε j).p

/-- The Capped CG state is the library CG state for $\bar H y = -g$ from $0$. -/
theorem state_eq (j : ℕ) : state H g ε j = CG.iterate (damped H ε : E →ₗ[ℝ] E) (-g) 0 j := rfl

/-- The iterate $y_j$ is the library CG iterate $x_j$. -/
theorem y_eq (j : ℕ) : y H g ε j = (CG.iterate (damped H ε : E →ₗ[ℝ] E) (-g) 0 j).x := rfl

/-- The residual $r_j$ is the negative of the library CG residual. -/
theorem r_eq_neg (j : ℕ) : r H g ε j = -(CG.iterate (damped H ε : E →ₗ[ℝ] E) (-g) 0 j).r := rfl

/-- The direction $p_j$ is the library CG direction. -/
theorem p_eq (j : ℕ) : p H g ε j = (CG.iterate (damped H ε : E →ₗ[ℝ] E) (-g) 0 j).p := rfl

/-- $y_0 = 0$. -/
@[simp] theorem y_zero : y H g ε 0 = 0 := by simp [y, state]

/-- $r_0 = g$. -/
@[simp] theorem r_zero : r H g ε 0 = g := by simp [r, state]

/-- $p_0 = -g$. -/
@[simp] theorem p_zero : p H g ε 0 = -g := by simp [p, state]

/-- The residual is $r_j = g + \bar H y_j$. -/
theorem r_eq (j : ℕ) : r H g ε j = g + damped H ε (y H g ε j) := by
  rw [r, y, state, CG.residual_eq]; simp [add_comm]

/-- The iterate update $y_{j+1} = y_j + \alpha_j p_j$ with the CG step length $\alpha_j$. -/
theorem y_succ (j : ℕ) : y H g ε (j + 1) =
    y H g ε j + CG.alpha (damped H ε : E →ₗ[ℝ] E) (state H g ε j) • p H g ε j := by
  rw [y, y, p, state, state, CG.iterate_succ_x]

/-! ### The running curvature bound -/

/-- The curvature ratio $\|H v\| / \|v\|$, with the Lean convention $0/0 = 0$. -/
noncomputable def ratio (v : E) : ℝ := ‖H v‖ / ‖v‖

/-- The curvature ratio is nonnegative. -/
theorem ratio_nonneg (v : E) : 0 ≤ ratio H v := by unfold ratio; positivity

/-- $\|H v\| \le (\|H v\|/\|v\|) \|v\|$, also for $v = 0$. -/
theorem norm_apply_le_ratio_mul (v : E) : ‖H v‖ ≤ ratio H v * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [ratio, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]

/-- $\|H v\|/\|v\| \le \|H\|$. -/
theorem ratio_le_opNorm (v : E) : ratio H v ≤ ‖H‖ := H.ratio_le_opNorm v

/-- The largest curvature ratio $\|H v\|/\|v\|$ over $v \in \{p_i, y_i, r_i\}$. -/
noncomputable def stepRatio (i : ℕ) : ℝ :=
  max (ratio H (p H g ε i)) (max (ratio H (y H g ε i)) (ratio H (r H g ε i)))

/-- The **running curvature bound** $M_j$ of Algorithm 1 of [royer2020newton]: the maximum of $M_0$
and of the ratios $\|H v\|/\|v\|$ over $v \in \{p_i, y_i, r_i\}$, $i \le j$ (with
$0/0 = 0$). It is the value of $M$ after the updates of iteration $j$. -/
noncomputable def bound (M₀ : ℝ) : ℕ → ℝ
  | 0 => max M₀ (stepRatio H g ε 0)
  | j + 1 => max (bound M₀ j) (stepRatio H g ε (j + 1))

section Bound

variable (M₀ : ℝ)

/-- The running bound after iteration $0$ is the maximum of $M_0$ and the ratios at $0$. -/
@[simp] theorem bound_zero : bound H g ε M₀ 0 = max M₀ (stepRatio H g ε 0) := rfl

/-- The running bound after iteration $j + 1$ is the maximum of $M_j$ and the ratios at $j + 1$. -/
@[simp] theorem bound_succ (j : ℕ) :
    bound H g ε M₀ (j + 1) = max (bound H g ε M₀ j) (stepRatio H g ε (j + 1)) := rfl

/-- The running bound $M_j$ is monotone in $j$. -/
theorem bound_mono : Monotone (bound H g ε M₀) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

/-- $M_0 \le M_j$ for every $j$. -/
theorem le_bound (j : ℕ) : M₀ ≤ bound H g ε M₀ j := by
  induction j with
  | zero => exact le_max_left _ _
  | succ j ih => exact ih.trans (le_max_left _ _)

/-- For $i \le j$, the ratios at $i$ are at most $M_j$. -/
theorem stepRatio_le_bound {i j : ℕ} (h : i ≤ j) : stepRatio H g ε i ≤ bound H g ε M₀ j := by
  refine le_trans ?_ (bound_mono H g ε M₀ h)
  cases i with
  | zero => exact le_max_right _ _
  | succ i => exact le_max_right _ _

/-- If $M_0 \ge 0$, then $M_j \ge 0$. -/
theorem bound_nonneg {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (j : ℕ) : 0 ≤ bound H g ε M₀ j :=
  hM₀.trans (le_bound H g ε M₀ j)

/-- Every running curvature bound is at most $\max\{M_0, \|H\|\}$:
$$M_j \le \max\{M_0, \|H\|\}.$$
The bounds on $\|H v\|$ that $M_j$ certifies are `CappedCG.norm_apply_le_bound` and
`CappedCG.norm_damped_apply_le_bound`.

This is the bound on $M$ stated in Section 3.1 of [royer2020newton]. -/
theorem bound_le (j : ℕ) : bound H g ε M₀ j ≤ max M₀ ‖H‖ := by
  have hs : ∀ i, stepRatio H g ε i ≤ ‖H‖ := fun i =>
    max_le (ratio_le_opNorm H _) (max_le (ratio_le_opNorm H _) (ratio_le_opNorm H _))
  induction j with
  | zero => exact max_le_max le_rfl (hs 0)
  | succ j ih => exact max_le ih ((hs _).trans (le_max_right _ _))

/-- For $i \le j$ and $v \in \{p_i, y_i, r_i\}$, $\|H v\| \le M_j \|v\|$. -/
theorem norm_apply_le_bound {i j : ℕ} (hij : i ≤ j) {v : E}
    (hv : v ∈ ({p H g ε i, y H g ε i, r H g ε i} : Set E)) :
    ‖H v‖ ≤ bound H g ε M₀ j * ‖v‖ := by
  refine (norm_apply_le_ratio_mul H v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine le_trans ?_ (stepRatio_le_bound H g ε M₀ hij)
  rcases hv with rfl | rfl | rfl
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- For $\varepsilon \ge 0$, $i \le j$ and $v \in \{p_i, y_i, r_i\}$,
$\|\bar H v\| \le (M_j + 2\varepsilon) \|v\|$. -/
theorem norm_damped_apply_le_bound {ε : ℝ} (hε : 0 ≤ ε) {i j : ℕ} (hij : i ≤ j) {v : E}
    (hv : v ∈ ({p H g ε i, y H g ε i, r H g ε i} : Set E)) :
    ‖damped H ε v‖ ≤ (bound H g ε M₀ j + 2 * ε) * ‖v‖ :=
  norm_damped_apply_le hε (norm_apply_le_bound H g ε M₀ hij hv)

/-- For $\varepsilon \ge 0$, $i \le j$ and $v \in \{p_i, y_i, r_i\}$,
$\langle \bar H v, v \rangle \le (M_j + 2\varepsilon) \|v\|^2$. -/
theorem inner_damped_le_bound {ε : ℝ} (hε : 0 ≤ ε) {i j : ℕ} (hij : i ≤ j) {v : E}
    (hv : v ∈ ({p H g ε i, y H g ε i, r H g ε i} : Set E)) :
    inner ℝ (damped H ε v) v ≤ (bound H g ε M₀ j + 2 * ε) * ‖v‖ ^ 2 := by
  calc inner ℝ (damped H ε v) v ≤ ‖damped H ε v‖ * ‖v‖ := real_inner_le_norm _ _
    _ ≤ (bound H g ε M₀ j + 2 * ε) * ‖v‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (norm_damped_apply_le_bound H g M₀ hε hij hv) (norm_nonneg _)
    _ = _ := by ring

end Bound

/-! ### The termination tests -/

/-- The four ways in which Algorithm 1 of [royer2020newton] terminates. The returned d_type is
SOL for `sol` and NC for the other three. -/
inductive Outcome
  /-- The iterate $y_j$ has curvature less than $\varepsilon$. -/
  | ncY
  /-- The residual is small: $\|r_j\| \le \hat\zeta \|r_0\|$. -/
  | sol
  /-- The direction $p_j$ has curvature less than $\varepsilon$. -/
  | ncP
  /-- The residual decays too slowly: $\|r_j\| > \sqrt{T} (\sqrt\tau)^j \|r_0\|$. -/
  | slow
  deriving DecidableEq, Repr

variable (ζ M₀ : ℝ)

/-- The **termination test** of Algorithm 1 of [royer2020newton] at index $j$, with
$\bar H = H + 2\varepsilon I$ and the parameters $\hat\zeta$, $T$, $\tau$ evaluated at the
running bound $M_j$ (`CappedCG.bound`).

* For $j = 0$: if $\langle \bar H p_0, p_0 \rangle < \varepsilon \|p_0\|^2$, the test returns
  `CappedCG.Outcome.ncP`; otherwise it returns `none`.
* For $j \ge 1$ the conditions are checked in this order. If
  $\langle \bar H y_j, y_j \rangle < \varepsilon \|y_j\|^2$, the test returns
  `CappedCG.Outcome.ncY`. Else, if $\|r_j\| \le \hat\zeta \|r_0\|$, it returns
  `CappedCG.Outcome.sol`. Else, if $\langle \bar H p_j, p_j \rangle < \varepsilon \|p_j\|^2$,
  it returns `CappedCG.Outcome.ncP`. Else, if $\|r_j\| > \sqrt{T} (\sqrt\tau)^j \|r_0\|$, it
  returns `CappedCG.Outcome.slow`. Otherwise it returns `none`. -/
noncomputable def test : ℕ → Option Outcome
  | 0 => if inner ℝ (damped H ε (p H g ε 0)) (p H g ε 0) < ε * ‖p H g ε 0‖ ^ 2 then some .ncP
      else none
  | j + 1 =>
    if inner ℝ (damped H ε (y H g ε (j + 1))) (y H g ε (j + 1)) < ε * ‖y H g ε (j + 1)‖ ^ 2 then
      some .ncY
    else if ‖r H g ε (j + 1)‖ ≤ zetaHat (bound H g ε M₀ (j + 1)) ε ζ * ‖r H g ε 0‖ then
      some .sol
    else if inner ℝ (damped H ε (p H g ε (j + 1))) (p H g ε (j + 1)) <
        ε * ‖p H g ε (j + 1)‖ ^ 2 then
      some .ncP
    else if decayBound (bound H g ε M₀ (j + 1)) ε (j + 1) * ‖r H g ε 0‖ < ‖r H g ε (j + 1)‖ then
      some .slow
    else none

/-- The test at $0$ does not fire if and only if $\langle \bar H p_0, p_0 \rangle \ge \varepsilon
\|p_0\|^2$. -/
theorem test_zero_eq_none_iff : test H g ε ζ M₀ 0 = none ↔
    ε * ‖p H g ε 0‖ ^ 2 ≤ inner ℝ (damped H ε (p H g ε 0)) (p H g ε 0) := by
  simp only [test]
  split_ifs with h1 <;> simp only [false_iff, true_iff, not_le] <;>
    first | exact h1 | exact not_lt.1 h1

/-- The test at $j \ge 1$ does not fire if and only if $y_j$ and $p_j$ have curvature at least
$\varepsilon$ and $\hat\zeta \|r_0\| < \|r_j\| \le \sqrt{T}(\sqrt\tau)^j \|r_0\|$, with the
parameters at $M_j$. -/
theorem test_eq_none_iff {j : ℕ} (hj : j ≠ 0) : test H g ε ζ M₀ j = none ↔
    ε * ‖y H g ε j‖ ^ 2 ≤ inner ℝ (damped H ε (y H g ε j)) (y H g ε j) ∧
    zetaHat (bound H g ε M₀ j) ε ζ * ‖r H g ε 0‖ < ‖r H g ε j‖ ∧
    ε * ‖p H g ε j‖ ^ 2 ≤ inner ℝ (damped H ε (p H g ε j)) (p H g ε j) ∧
    ‖r H g ε j‖ ≤ decayBound (bound H g ε M₀ j) ε j * ‖r H g ε 0‖ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj
  simp only [test]
  split_ifs with h1 h2 h3 h4 <;>
    simp only [false_iff, true_iff, not_and, not_le, not_lt] at * <;>
    first | tauto | (intros; linarith)

/-- If the test at $j$ returns `ncY`, then $j \ge 1$ and $\langle \bar H y_j, y_j \rangle <
\varepsilon \|y_j\|^2$. -/
theorem test_eq_some_ncY {j : ℕ} (h : test H g ε ζ M₀ j = some .ncY) :
    j ≠ 0 ∧ inner ℝ (damped H ε (y H g ε j)) (y H g ε j) < ε * ‖y H g ε j‖ ^ 2 := by
  cases j with
  | zero =>
    simp only [test] at h; split_ifs at h; simp only [Option.some.injEq, reduceCtorEq] at h
  | succ j =>
    simp only [test] at h
    split_ifs at h with h1 <;> simp only [Option.some.injEq, reduceCtorEq] at h
    exact ⟨Nat.succ_ne_zero j, h1⟩

/-- If the test at $j$ returns `sol`, then $j \ge 1$, $\langle \bar H y_j, y_j \rangle \ge
\varepsilon \|y_j\|^2$ and $\|r_j\| \le \hat\zeta \|r_0\|$ with $\hat\zeta$ at $M_j$. -/
theorem test_eq_some_sol {j : ℕ} (h : test H g ε ζ M₀ j = some .sol) :
    j ≠ 0 ∧ ε * ‖y H g ε j‖ ^ 2 ≤ inner ℝ (damped H ε (y H g ε j)) (y H g ε j) ∧
    ‖r H g ε j‖ ≤ zetaHat (bound H g ε M₀ j) ε ζ * ‖r H g ε 0‖ := by
  cases j with
  | zero =>
    simp only [test] at h; split_ifs at h; simp only [Option.some.injEq, reduceCtorEq] at h
  | succ j =>
    simp only [test] at h
    split_ifs at h with h1 h2 <;> simp only [Option.some.injEq, reduceCtorEq] at h
    exact ⟨Nat.succ_ne_zero j, not_lt.1 h1, h2⟩

/-- If the test at $j$ returns `ncP`, then $\langle \bar H p_j, p_j \rangle < \varepsilon
\|p_j\|^2$. -/
theorem test_eq_some_ncP {j : ℕ} (h : test H g ε ζ M₀ j = some .ncP) :
    inner ℝ (damped H ε (p H g ε j)) (p H g ε j) < ε * ‖p H g ε j‖ ^ 2 := by
  cases j with
  | zero => simp only [test] at h; split_ifs at h with h1; exact h1
  | succ j =>
    simp only [test] at h
    split_ifs at h with h1 h2 h3 <;> simp only [Option.some.injEq, reduceCtorEq] at h
    exact h3

/-- If the test at $j$ returns `slow`, then $j \ge 1$, $y_j$ and $p_j$ have curvature at least
$\varepsilon$, and $\|r_j\| > \max\{\hat\zeta, \sqrt T (\sqrt\tau)^j\} \|r_0\|$ with the parameters
at $M_j$. -/
theorem test_eq_some_slow {j : ℕ} (h : test H g ε ζ M₀ j = some .slow) :
    j ≠ 0 ∧ ε * ‖y H g ε j‖ ^ 2 ≤ inner ℝ (damped H ε (y H g ε j)) (y H g ε j) ∧
    zetaHat (bound H g ε M₀ j) ε ζ * ‖r H g ε 0‖ < ‖r H g ε j‖ ∧
    ε * ‖p H g ε j‖ ^ 2 ≤ inner ℝ (damped H ε (p H g ε j)) (p H g ε j) ∧
    decayBound (bound H g ε M₀ j) ε j * ‖r H g ε 0‖ < ‖r H g ε j‖ := by
  cases j with
  | zero =>
    simp only [test] at h; split_ifs at h; simp only [Option.some.injEq, reduceCtorEq] at h
  | succ j =>
    simp only [test] at h
    split_ifs at h with h1 h2 h3 h4 <;> simp only [Option.some.injEq, reduceCtorEq] at h
    exact ⟨Nat.succ_ne_zero j, not_lt.1 h1, not_le.1 h2, not_lt.1 h3, h4⟩

/-! ### Termination and the output -/

open Classical in
/-- The **termination index** $\hat J$ of Algorithm 1 of [royer2020newton]: the least $j$ at which
`CappedCG.test` fires, and $0$ if it never fires (which does not happen for $g \ne 0$ on a
finite-dimensional space, by `CappedCG.exists_test_isSome`). -/
noncomputable def termIndex : ℕ :=
  if h : ∃ j, (test H g ε ζ M₀ j).isSome then Nat.find h else 0

/-- The **outcome** of Algorithm 1 of [royer2020newton]: the value of the test at the termination
index $\hat J$, and `sol` if no test fires. -/
noncomputable def outcome : Outcome := (test H g ε ζ M₀ (termIndex H g ε ζ M₀)).getD .sol

/-- The **final curvature bound** $M_{\hat J}$ returned by Algorithm 1 of [royer2020newton]. -/
noncomputable def finalBound : ℝ := bound H g ε M₀ (termIndex H g ε ζ M₀)

/-- The final bound is $M_{\hat J}$. -/
theorem finalBound_eq : finalBound H g ε ζ M₀ = bound H g ε M₀ (termIndex H g ε ζ M₀) := rfl

/-- No test fires before the termination index. -/
theorem test_eq_none_of_lt_termIndex {j : ℕ} (hj : j < termIndex H g ε ζ M₀) :
    test H g ε ζ M₀ j = none := by
  unfold termIndex at hj
  split_ifs at hj with h
  · exact Option.not_isSome_iff_eq_none.1 (Nat.find_min h hj)
  · exact absurd hj (Nat.not_lt_zero _)

/-- The termination index is at most every index at which a test fires. -/
theorem termIndex_le_of_isSome {j : ℕ} (hj : (test H g ε ζ M₀ j).isSome) :
    termIndex H g ε ζ M₀ ≤ j := by
  have h : ∃ j, (test H g ε ζ M₀ j).isSome := ⟨j, hj⟩
  unfold termIndex; split_ifs; exact Nat.find_min' h hj

/-- If some test fires, the test at the termination index returns the outcome. -/
theorem test_termIndex (h : ∃ j, (test H g ε ζ M₀ j).isSome) :
    test H g ε ζ M₀ (termIndex H g ε ζ M₀) = some (outcome H g ε ζ M₀) := by
  have hs : (test H g ε ζ M₀ (termIndex H g ε ζ M₀)).isSome := by
    unfold termIndex; split_ifs; exact Nat.find_spec h
  rw [outcome]
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hs
  rw [ho]; rfl

open Classical in
/-- The **slow-decay index** of Algorithm 1 of [royer2020newton]: for the termination index
$\hat J$, the least $i < \hat J$ with
$$\langle \bar H (y_{\hat J + 1} - y_i), y_{\hat J + 1} - y_i \rangle <
  \varepsilon \|y_{\hat J + 1} - y_i\|^2$$
(test (6) of [royer2020newton], multiplied by $\|y_{\hat J + 1} - y_i\|^2$), and $0$ if there is
none. -/
noncomputable def slowIndex : ℕ :=
  if h : ∃ i, i < termIndex H g ε ζ M₀ ∧
      inner ℝ (damped H ε (y H g ε (termIndex H g ε ζ M₀ + 1) - y H g ε i))
          (y H g ε (termIndex H g ε ζ M₀ + 1) - y H g ε i) <
        ε * ‖y H g ε (termIndex H g ε ζ M₀ + 1) - y H g ε i‖ ^ 2
  then Nat.find h else 0

/-- If some $i < \hat J$ satisfies test (6), then so does the slow-decay index. -/
theorem slowIndex_spec (h : ∃ i, i < termIndex H g ε ζ M₀ ∧
      inner ℝ (damped H ε (y H g ε (termIndex H g ε ζ M₀ + 1) - y H g ε i))
          (y H g ε (termIndex H g ε ζ M₀ + 1) - y H g ε i) <
        ε * ‖y H g ε (termIndex H g ε ζ M₀ + 1) - y H g ε i‖ ^ 2) :
    slowIndex H g ε ζ M₀ < termIndex H g ε ζ M₀ ∧
      inner ℝ (damped H ε (y H g ε (termIndex H g ε ζ M₀ + 1) - y H g ε (slowIndex H g ε ζ M₀)))
          (y H g ε (termIndex H g ε ζ M₀ + 1) - y H g ε (slowIndex H g ε ζ M₀)) <
        ε * ‖y H g ε (termIndex H g ε ζ M₀ + 1) - y H g ε (slowIndex H g ε ζ M₀)‖ ^ 2 := by
  unfold slowIndex; split_ifs; exact Nat.find_spec h

/-- The **output direction** $d$ of Algorithm 1 of [royer2020newton]. With $\hat J$ the
termination index and $i$ the slow-decay index (`CappedCG.slowIndex`), the direction is
$y_{\hat J}$ for the outcomes ncY and sol,
$p_{\hat J}$ for the outcome ncP, and
$y_{\hat J + 1} - y_i$ for the outcome slow. -/
noncomputable def direction : E :=
  match outcome H g ε ζ M₀ with
  | .ncY => y H g ε (termIndex H g ε ζ M₀)
  | .sol => y H g ε (termIndex H g ε ζ M₀)
  | .ncP => p H g ε (termIndex H g ε ζ M₀)
  | .slow => y H g ε (termIndex H g ε ζ M₀ + 1) - y H g ε (slowIndex H g ε ζ M₀)

/-- For the outcome `ncY`, the direction is $y_{\hat J}$. -/
theorem direction_of_ncY (h : outcome H g ε ζ M₀ = .ncY) :
    direction H g ε ζ M₀ = y H g ε (termIndex H g ε ζ M₀) := by rw [direction, h]

/-- For the outcome `sol`, the direction is $y_{\hat J}$. -/
theorem direction_of_sol (h : outcome H g ε ζ M₀ = .sol) :
    direction H g ε ζ M₀ = y H g ε (termIndex H g ε ζ M₀) := by rw [direction, h]

/-- For the outcome `ncP`, the direction is $p_{\hat J}$. -/
theorem direction_of_ncP (h : outcome H g ε ζ M₀ = .ncP) :
    direction H g ε ζ M₀ = p H g ε (termIndex H g ε ζ M₀) := by rw [direction, h]

/-- For the outcome `slow`, the direction is $y_{\hat J + 1} - y_i$ with $i$ the slow-decay index.
-/
theorem direction_of_slow (h : outcome H g ε ζ M₀ = .slow) :
    direction H g ε ζ M₀ =
      y H g ε (termIndex H g ε ζ M₀ + 1) - y H g ε (slowIndex H g ε ζ M₀) := by
  rw [direction, h]

/-- The **number of Hessian-vector products** of Algorithm 1 of [royer2020newton] when the
iterates are stored: $\hat J + 1$, one product $H p_j$ per iteration plus $H p_0$ (cost model of
Lemma 1 of [royer2020newton]). -/
noncomputable def matVecCount : ℕ := termIndex H g ε ζ M₀ + 1

/-- The number of Hessian-vector products of Algorithm 1 of [royer2020newton] when the iterates
are regenerated: $2\hat J + 1$ for the outcome `slow`, which reruns CG to recover
$y_0, \dots, y_{\hat J - 1}$, and $\hat J + 1$ otherwise. -/
noncomputable def matVecCountNoStore : ℕ :=
  if outcome H g ε ζ M₀ = .slow then 2 * termIndex H g ε ζ M₀ + 1 else termIndex H g ε ζ M₀ + 1

/-- Without storage, Algorithm 1 uses at most $2\hat J + 1$ Hessian-vector products. -/
theorem matVecCountNoStore_le :
    matVecCountNoStore H g ε ζ M₀ ≤ 2 * termIndex H g ε ζ M₀ + 1 := by
  unfold matVecCountNoStore; split_ifs <;> omega

/-! ### Before termination -/

/-- If the test at $j$ does not fire, then $\varepsilon\|p_j\|^2 \le \langle \bar H p_j, p_j
\rangle$, and if $j \ge 1$, then also $\varepsilon\|y_j\|^2 \le \langle \bar H y_j, y_j \rangle$ and
$\hat\zeta \|r_0\| < \|r_j\| \le \sqrt{T} (\sqrt\tau)^j \|r_0\|$, with $\hat\zeta$, $T$ and
$\tau$ evaluated at $(M_j, \varepsilon, \zeta)$. -/
theorem curvature_ge_of_test_eq_none {j : ℕ} (h : test H g ε ζ M₀ j = none) :
    ε * ‖p H g ε j‖ ^ 2 ≤ inner ℝ (damped H ε (p H g ε j)) (p H g ε j) ∧
    (j ≠ 0 → ε * ‖y H g ε j‖ ^ 2 ≤ inner ℝ (damped H ε (y H g ε j)) (y H g ε j) ∧
      zetaHat (bound H g ε M₀ j) ε ζ * ‖r H g ε 0‖ < ‖r H g ε j‖ ∧
      ‖r H g ε j‖ ≤ decayBound (bound H g ε M₀ j) ε j * ‖r H g ε 0‖) := by
  rcases eq_or_ne j 0 with rfl | hj0
  · exact ⟨(test_zero_eq_none_iff H g ε ζ M₀).1 h, fun h0 => absurd rfl h0⟩
  · obtain ⟨h1, h2, h3, h4⟩ := (test_eq_none_iff H g ε ζ M₀ hj0).1 h
    exact ⟨h3, fun _ => ⟨h1, h2, h4⟩⟩

/-- Before termination the explored curvature is at least $\varepsilon$. Let $\hat J$ be the
termination index and $j < \hat J$. Then $\varepsilon\|p_j\|^2 \le \langle \bar H p_j, p_j
\rangle$, and if $j \ge 1$, then also $\varepsilon\|y_j\|^2 \le \langle \bar H y_j, y_j \rangle$
and
$$\hat\zeta \|r_0\| < \|r_j\| \le \sqrt{T} (\sqrt\tau)^j \|r_0\|,$$
with $\hat\zeta$, $T$ and $\tau$ evaluated at $(M_j, \varepsilon, \zeta)$.

The positive-curvature prefix that this gives for CG is
`CappedCG.inner_damped_p_pos_of_lt_termIndex`. -/
theorem curvature_ge_of_lt_termIndex {j : ℕ} (hj : j < termIndex H g ε ζ M₀) :
    ε * ‖p H g ε j‖ ^ 2 ≤ inner ℝ (damped H ε (p H g ε j)) (p H g ε j) ∧
    (j ≠ 0 → ε * ‖y H g ε j‖ ^ 2 ≤ inner ℝ (damped H ε (y H g ε j)) (y H g ε j) ∧
      zetaHat (bound H g ε M₀ j) ε ζ * ‖r H g ε 0‖ < ‖r H g ε j‖ ∧
      ‖r H g ε j‖ ≤ decayBound (bound H g ε M₀ j) ε j * ‖r H g ε 0‖) :=
  curvature_ge_of_test_eq_none H g ε ζ M₀ (test_eq_none_of_lt_termIndex H g ε ζ M₀ hj)

variable {H g ε ζ M₀}

/-- If $g \ne 0$, $\varepsilon > 0$, $\zeta \ge 0$, $M_0 \ge 0$ and the test at $j$ does not fire,
then $r_j \ne 0$. -/
theorem r_ne_zero_of_test_eq_none (hg : g ≠ 0) (hε : 0 < ε) (hζ : 0 ≤ ζ) (hM₀ : 0 ≤ M₀)
    {j : ℕ} (h : test H g ε ζ M₀ j = none) : r H g ε j ≠ 0 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simpa using hg
  · have h := ((curvature_ge_of_test_eq_none H g ε ζ M₀ h).2 hj0).2.1
    have := zetaHat_nonneg hε (bound_nonneg H g ε hM₀ j) hζ
    intro h0
    rw [h0, norm_zero] at h
    linarith [mul_nonneg this (norm_nonneg (r H g ε 0))]

/-- Let $H$ be symmetric, $g \ne 0$, $\varepsilon > 0$, $\zeta \ge 0$ and $M_0 \ge 0$, and suppose
that no test fires at the indices $j < k$. Then $p_l \ne 0$ and $\langle \bar H p_l, p_l \rangle >
0$ for every $l < k$. -/
theorem inner_damped_p_pos_of_test_eq_none (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0)
    (hε : 0 < ε) (hζ : 0 ≤ ζ) (hM₀ : 0 ≤ M₀) {k : ℕ}
    (hk : ∀ j < k, test H g ε ζ M₀ j = none) :
    ∀ l < k, p H g ε l ≠ 0 ∧ 0 < inner ℝ (damped H ε (p H g ε l)) (p H g ε l) := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl
    have hp : p H g ε l ≠ 0 := by
      rcases eq_or_ne l 0 with rfl | hl0
      · simpa using hg
      · intro hp0
        have hr := r_ne_zero_of_test_eq_none hg hε hζ hM₀ (hk l hl)
        have hdiag := CG.inner_residual_direction_self_of_pos_prefix (-g) 0
          (isSymmetric_damped (ε := ε) hH) (k := l) (fun j hj => by
            simpa [RCLike.re_to_real, ← p_eq] using (ih j hj (hj.trans hl)).2)
        rw [← p_eq, hp0, inner_zero_right, eq_comm, inner_self_eq_zero] at hdiag
        exact hr (by rw [r_eq_neg, hdiag, neg_zero])
    refine ⟨hp, lt_of_lt_of_le ?_ (curvature_ge_of_test_eq_none H g ε ζ M₀ (hk l hl)).1⟩
    have := norm_pos_iff.2 hp
    positivity

/-- The positive-prefix hypothesis of the CG lemmas of `Numlib.NumericalLinearAlgebra.Krylov.CG`,
for the CG run on $\bar H y = -g$, as long as no test fires before $k$. -/
theorem pos_prefix_of_test_eq_none (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0)
    (hε : 0 < ε) (hζ : 0 ≤ ζ) (hM₀ : 0 ≤ M₀) {k : ℕ}
    (hk : ∀ j < k, test H g ε ζ M₀ j = none) : ∀ l < k,
      0 < RCLike.re (inner ℝ ((damped H ε : E →ₗ[ℝ] E)
        (CG.iterate (damped H ε : E →ₗ[ℝ] E) (-g) 0 l).p)
        (CG.iterate (damped H ε : E →ₗ[ℝ] E) (-g) 0 l).p) := fun l hl => by
  simpa [RCLike.re_to_real, ← p_eq] using
    (inner_damped_p_pos_of_test_eq_none hH hg hε hζ hM₀ hk l hl).2

/-- The **positive-curvature prefix** of Capped CG. Let $H$ be symmetric, $g \ne 0$,
$\varepsilon > 0$, $\zeta \ge 0$ and $M_0 \ge 0$. Then $p_l \ne 0$ and
$\langle \bar H p_l, p_l \rangle > 0$ for every $l < \hat J$. -/
theorem inner_damped_p_pos_of_lt_termIndex (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0)
    (hε : 0 < ε) (hζ : 0 ≤ ζ) (hM₀ : 0 ≤ M₀) :
    ∀ l < termIndex H g ε ζ M₀, p H g ε l ≠ 0 ∧
      0 < inner ℝ (damped H ε (p H g ε l)) (p H g ε l) :=
  inner_damped_p_pos_of_test_eq_none hH hg hε hζ hM₀ fun _ hj =>
    test_eq_none_of_lt_termIndex H g ε ζ M₀ hj

/-- The positive-prefix hypothesis of the CG lemmas, for the Capped CG run up to $\hat J$. -/
theorem pos_prefix (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0) (hε : 0 < ε) (hζ : 0 ≤ ζ)
    (hM₀ : 0 ≤ M₀) : ∀ l < termIndex H g ε ζ M₀,
      0 < RCLike.re (inner ℝ ((damped H ε : E →ₗ[ℝ] E)
        (CG.iterate (damped H ε : E →ₗ[ℝ] E) (-g) 0 l).p)
        (CG.iterate (damped H ε : E →ₗ[ℝ] E) (-g) 0 l).p) :=
  pos_prefix_of_test_eq_none hH hg hε hζ hM₀ fun _ hj =>
    test_eq_none_of_lt_termIndex H g ε ζ M₀ hj

/-! ### Termination -/

/-- **Termination of Algorithm 1.** Let $E$ be finite-dimensional with $n = \dim E$, $H$ symmetric,
$g \ne 0$, $\varepsilon > 0$, $\zeta \ge 0$ and $M_0 \ge 0$. Then some $j \le n$ has
`(CappedCG.test H g ε ζ M₀ j).isSome`.

If no test fires before $n$, the residuals $r_0, \dots, r_{n-1}$ are nonzero and mutually
orthogonal, so $r_n = 0$ and the test at $n$ fires.

This is a step of the proof of Lemma 1 of [royer2020newton]. -/
theorem exists_test_isSome [FiniteDimensional ℝ E] (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hg : g ≠ 0) (hε : 0 < ε) (hζ : 0 ≤ ζ) (hM₀ : 0 ≤ M₀) :
    ∃ j ≤ Module.finrank ℝ E, (test H g ε ζ M₀ j).isSome := by
  by_contra hne
  push Not at hne
  have hnone : ∀ j ≤ Module.finrank ℝ E, test H g ε ζ M₀ j = none := fun j hj =>
    Option.not_isSome_iff_eq_none.1 (by simpa using hne j hj)
  have hr0 := CG.residual_eq_zero_of_finrank_le_of_pos_prefix (-g) 0
    (isSymmetric_damped (ε := ε) hH)
    (pos_prefix_of_test_eq_none hH hg hε hζ hM₀ fun j hj => hnone j hj.le) le_rfl
  exact r_ne_zero_of_test_eq_none hg hε hζ hM₀ (hnone _ le_rfl)
    (by rw [r_eq_neg, hr0, neg_zero])

/-- Under the hypotheses of `CappedCG.exists_test_isSome`, the test at the termination index
returns the outcome. -/
theorem test_termIndex_eq [FiniteDimensional ℝ E] (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hg : g ≠ 0) (hε : 0 < ε) (hζ : 0 ≤ ζ) (hM₀ : 0 ≤ M₀) :
    test H g ε ζ M₀ (termIndex H g ε ζ M₀) = some (outcome H g ε ζ M₀) :=
  test_termIndex H g ε ζ M₀ <| by
    obtain ⟨j, -, hj⟩ := exists_test_isSome hH hg hε hζ hM₀; exact ⟨j, hj⟩

/-- The termination index is bounded by the iteration cap at the final bound: for
$\varepsilon > 0$, $\zeta \in (0, 1)$ and $M_0 \ge 0$, $\hat J \le J(M_{\hat J}, \varepsilon,
\zeta)$. This needs no assumption on $H$ or $g$. -/
theorem termIndex_le_capIndex (hε : 0 < ε) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hM₀ : 0 ≤ M₀) :
    termIndex H g ε ζ M₀ ≤ capIndex (finalBound H g ε ζ M₀) ε ζ := by
  by_contra hlt
  push Not at hlt
  set J := capIndex (finalBound H g ε ζ M₀) ε ζ
  have hM := bound_nonneg H g ε hM₀ (termIndex H g ε ζ M₀)
  have hJ1 : J ≠ 0 := Nat.one_le_iff_ne_zero.1 (capIndex_le hε hM hζ hζ1).1
  obtain ⟨-, h2, h3⟩ := (curvature_ge_of_lt_termIndex H g ε ζ M₀ hlt).2 hJ1
  have hMJ := bound_nonneg H g ε hM₀ J
  have hle : bound H g ε M₀ J ≤ finalBound H g ε ζ M₀ := bound_mono H g ε M₀ hlt.le
  have h4 : decayBound (bound H g ε M₀ J) ε J ≤ zetaHat (bound H g ε M₀ J) ε ζ :=
    (decayBound_mono hε hMJ hle J).trans <|
      (decayBound_capIndex_le hε hM hζ).trans (zetaHat_anti hε hζ.le hMJ hle)
  have := mul_le_mul_of_nonneg_right h4 (norm_nonneg (r H g ε 0))
  linarith

/-- Let $E$ be finite-dimensional with $n = \dim E$, $H$ symmetric, $g \ne 0$, $\varepsilon > 0$,
$\zeta \in (0, 1)$ and $M_0 \ge 0$. Then the termination index satisfies
$$\hat J \le \min\{n, J(M, \varepsilon, \zeta)\},$$
where $M = M_{\hat J}$ is the returned bound (`CappedCG.finalBound`) and $J$ is
`CappedCG.capIndex`.

This is the iteration count of Lemma 1 of [royer2020newton]. -/
theorem termIndex_le [FiniteDimensional ℝ E] (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0)
    (hε : 0 < ε) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hM₀ : 0 ≤ M₀) :
    termIndex H g ε ζ M₀ ≤ min (Module.finrank ℝ E) (capIndex (finalBound H g ε ζ M₀) ε ζ) := by
  obtain ⟨j, hjn, hj⟩ := exists_test_isSome hH hg hε hζ.le hM₀
  exact le_min ((termIndex_le_of_isSome H g ε ζ M₀ hj).trans hjn)
    (termIndex_le_capIndex hε hζ hζ1 hM₀)

/-- The final bound is at most $\max\{M_0, \|H\|\}$. -/
theorem finalBound_le : finalBound H g ε ζ M₀ ≤ max M₀ ‖H‖ := bound_le H g ε M₀ _

/-- Under the hypotheses of `CappedCG.termIndex_le`, with $M = M_{\hat J}$ the returned bound and $n
= \dim E$, Algorithm 1 uses at most $\min\{n, J(M, \varepsilon, \zeta)\} + 1$ Hessian-vector
products when the iterates are stored (`CappedCG.matVecCount`), and at most $2\min\{n, J(M,
\varepsilon, \zeta)\} + 1$ when they are regenerated (`CappedCG.matVecCountNoStore`).

The same bounds with $J(U, \varepsilon, \zeta)$ for any $U \ge \max\{M_0, \|H\|\}$ are
`CappedCG.matVecCount_le_of_le`.

This is (7) of Lemma 1 of [royer2020newton]. -/
theorem matVecCount_le [FiniteDimensional ℝ E] (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0)
    (hε : 0 < ε) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hM₀ : 0 ≤ M₀) :
    matVecCount H g ε ζ M₀ ≤
        min (Module.finrank ℝ E) (capIndex (finalBound H g ε ζ M₀) ε ζ) + 1 ∧
      matVecCountNoStore H g ε ζ M₀ ≤
        2 * min (Module.finrank ℝ E) (capIndex (finalBound H g ε ζ M₀) ε ζ) + 1 := by
  have h := termIndex_le hH hg hε hζ hζ1 hM₀
  have h2 := matVecCountNoStore_le H g ε ζ M₀
  exact ⟨by unfold matVecCount; omega, by omega⟩

/-- The bounds of `CappedCG.matVecCount_le` with the iteration cap at a known bound: if moreover
$M_0 \le U$ and $\|H\| \le U$, then the counts are at most $\min\{n, J(U, \varepsilon, \zeta)\} + 1$
and $2\min\{n, J(U, \varepsilon, \zeta)\} + 1$ (remark after Lemma 1 of [royer2020newton]). -/
theorem matVecCount_le_of_le [FiniteDimensional ℝ E] (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hg : g ≠ 0) (hε : 0 < ε) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hM₀ : 0 ≤ M₀) {U : ℝ} (hM₀U : M₀ ≤ U)
    (hHU : ‖H‖ ≤ U) :
    matVecCount H g ε ζ M₀ ≤ min (Module.finrank ℝ E) (capIndex U ε ζ) + 1 ∧
      matVecCountNoStore H g ε ζ M₀ ≤ 2 * min (Module.finrank ℝ E) (capIndex U ε ζ) + 1 := by
  have hJ : capIndex (finalBound H g ε ζ M₀) ε ζ ≤ capIndex U ε ζ :=
    capIndex_mono hε hζ (bound_nonneg H g ε hM₀ _) (finalBound_le.trans (max_le hM₀U hHU))
  have hmin : min (Module.finrank ℝ E) (capIndex (finalBound H g ε ζ M₀) ε ζ) ≤
      min (Module.finrank ℝ E) (capIndex U ε ζ) := min_le_min le_rfl hJ
  obtain ⟨h1, h2⟩ := matVecCount_le hH hg hε hζ hζ1 hM₀
  exact ⟨by omega, by omega⟩

/-! ### The output direction -/

/-- If the outcome is not `sol`, the test at the termination index returns it. -/
theorem test_termIndex_of_ne_sol (h : outcome H g ε ζ M₀ ≠ .sol) :
    test H g ε ζ M₀ (termIndex H g ε ζ M₀) = some (outcome H g ε ζ M₀) := by
  cases ht : test H g ε ζ M₀ (termIndex H g ε ζ M₀) with
  | none => exact absurd (by rw [outcome, ht]; rfl) h
  | some o => rw [outcome, ht]; rfl

/-- The SOL output of Algorithm 1 of [royer2020newton] (proof of Lemma 3, (16)). Let $E$ be
finite-dimensional, $H$ symmetric, $g \ne 0$, $\varepsilon > 0$, $\zeta \ge 0$ and $M_0 \ge 0$, and
suppose the outcome is `sol`. Then $\hat J \ge 1$, the direction is $d = y_{\hat J}$, and with
$\hat r = \bar H d + g$ and $M = M_{\hat J}$ the returned bound,
$$\langle \bar H d, d \rangle \ge \varepsilon\|d\|^2, \quad \|\hat r\| \le \hat\zeta \|g\|, \quad
  \langle \hat r, g \rangle = 0, \quad \|\bar H d\| \le (M + 2\varepsilon)\|d\|,$$
where $\hat\zeta$ is evaluated at $(M, \varepsilon, \zeta)$. -/
theorem direction_sol [FiniteDimensional ℝ E] (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0)
    (hε : 0 < ε) (hζ : 0 ≤ ζ) (hM₀ : 0 ≤ M₀) (h : outcome H g ε ζ M₀ = .sol) :
    1 ≤ termIndex H g ε ζ M₀ ∧
    direction H g ε ζ M₀ = y H g ε (termIndex H g ε ζ M₀) ∧
    ε * ‖direction H g ε ζ M₀‖ ^ 2 ≤
      inner ℝ (damped H ε (direction H g ε ζ M₀)) (direction H g ε ζ M₀) ∧
    ‖damped H ε (direction H g ε ζ M₀) + g‖ ≤ zetaHat (finalBound H g ε ζ M₀) ε ζ * ‖g‖ ∧
    inner ℝ (damped H ε (direction H g ε ζ M₀) + g) g = 0 ∧
    ‖damped H ε (direction H g ε ζ M₀)‖ ≤
      (finalBound H g ε ζ M₀ + 2 * ε) * ‖direction H g ε ζ M₀‖ := by
  have ht := test_termIndex_eq hH hg hε hζ hM₀
  rw [h] at ht
  obtain ⟨hJ0, h1, h2⟩ := test_eq_some_sol H g ε ζ M₀ ht
  have hd := direction_of_sol H g ε ζ M₀ h
  set J := termIndex H g ε ζ M₀
  have hr : damped H ε (direction H g ε ζ M₀) + g = r H g ε J := by
    rw [hd, r_eq, add_comm]
  refine ⟨Nat.one_le_iff_ne_zero.2 hJ0, hd, hd ▸ h1, ?_, ?_, ?_⟩
  · rw [hr]; simpa [finalBound] using h2
  · have key := CG.inner_residual_eq_zero_of_pos_prefix (-g) 0 (isSymmetric_damped hH)
      (pos_prefix hH hg hε hζ hM₀) le_rfl (Nat.zero_le _) hJ0
    have e0 : (CG.iterate (damped H ε : E →ₗ[ℝ] E) (-g) 0 0).r = -g := by simp
    rw [e0, inner_neg_right] at key
    rw [hr, r_eq_neg, inner_neg_left]
    linarith
  · rw [hd]
    exact norm_damped_apply_le_bound H g M₀ hε.le le_rfl (Or.inr (Or.inl rfl))

/-- Let $E$ be finite-dimensional, $H$ symmetric, $g \ne 0$, $\varepsilon > 0$, $\zeta \in [0, 1]$
and $M_0 \ge 0$, and suppose the outcome of Algorithm 1 is `sol`. Then the direction $d$ and $\hat r
= \bar H d + g$ satisfy
$$\langle \bar H d, d \rangle \ge \varepsilon \|d\|^2, \qquad
  \|d\| \le 1.1\, \varepsilon^{-1} \|g\|, \qquad
  \|\hat r\| \le \tfrac12 \varepsilon \zeta \|d\|.$$

The proof uses $\hat\zeta \le \zeta/6 \le 1/6$ and $\hat\zeta(M + 2\varepsilon) =
\zeta\varepsilon/3$.

This is the SOL case (13a)–(13c) of Lemma 3 of [royer2020newton]. -/
theorem direction_sol_bounds [FiniteDimensional ℝ E] (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hg : g ≠ 0) (hε : 0 < ε) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hM₀ : 0 ≤ M₀)
    (h : outcome H g ε ζ M₀ = .sol) :
    ε * ‖direction H g ε ζ M₀‖ ^ 2 ≤
      inner ℝ (damped H ε (direction H g ε ζ M₀)) (direction H g ε ζ M₀) ∧
    ‖direction H g ε ζ M₀‖ ≤ 11 / 10 * ε⁻¹ * ‖g‖ ∧
    ‖damped H ε (direction H g ε ζ M₀) + g‖ ≤ 1 / 2 * ε * ζ * ‖direction H g ε ζ M₀‖ := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := direction_sol hH hg hε hζ hM₀ h
  set d := direction H g ε ζ M₀
  set M := finalBound H g ε ζ M₀
  have hM : 0 ≤ M := bound_nonneg H g ε hM₀ _
  have hz0 := zetaHat_nonneg hε hM hζ
  have hz6 : zetaHat M ε ζ ≤ 1 / 6 := (zetaHat_le hε hM hζ).trans (by linarith)
  have hzM := zetaHat_mul (ζ := ζ) hε hM
  set z := zetaHat M ε ζ
  set rh := damped H ε d + g
  refine ⟨h1, ?_, ?_⟩
  · -- (13b)
    have hεd : ε * ‖d‖ ≤ ‖damped H ε d‖ := by
      rcases eq_or_ne d 0 with hd | hd
      · rw [hd, norm_zero, mul_zero]; exact norm_nonneg _
      · have hpos := norm_pos_iff.2 hd
        have : ε * ‖d‖ * ‖d‖ ≤ ‖damped H ε d‖ * ‖d‖ := by
          calc ε * ‖d‖ * ‖d‖ = ε * ‖d‖ ^ 2 := by ring
            _ ≤ _ := h1
            _ ≤ _ := real_inner_le_norm _ _
        exact le_of_mul_le_mul_right this hpos
    have hHd : damped H ε d = rh - g := by simp [rh]
    have hsq : ‖damped H ε d‖ ^ 2 = ‖rh‖ ^ 2 + ‖g‖ ^ 2 := by
      rw [hHd, @norm_sub_sq_real, h3]; ring
    have hrh : ‖rh‖ ^ 2 ≤ (1 / 6) ^ 2 * ‖g‖ ^ 2 := by
      have : ‖rh‖ ≤ 1 / 6 * ‖g‖ := h2.trans (mul_le_mul_of_nonneg_right hz6 (norm_nonneg _))
      nlinarith [norm_nonneg rh]
    have hfin : (ε * ‖d‖) ^ 2 ≤ (11 / 10 * ‖g‖) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hεd 2
      nlinarith [norm_nonneg g]
    have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hfin
    rw [mul_assoc, mul_comm ε⁻¹, ← mul_assoc, le_mul_inv_iff₀ hε]
    linarith
  · -- (13c)
    have hg' : ‖g‖ ≤ ‖rh‖ + (M + 2 * ε) * ‖d‖ := by
      have : g = rh - damped H ε d := by simp [rh]
      calc ‖g‖ = ‖rh - damped H ε d‖ := by rw [← this]
        _ ≤ ‖rh‖ + ‖damped H ε d‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have e1 : z * ‖g‖ ≤ z * ‖rh‖ + ζ * ε / 3 * ‖d‖ := by
      calc z * ‖g‖ ≤ z * (‖rh‖ + (M + 2 * ε) * ‖d‖) := mul_le_mul_of_nonneg_left hg' hz0
        _ = z * ‖rh‖ + z * (M + 2 * ε) * ‖d‖ := by ring
        _ = _ := by rw [hzM]
    have e2 : z * ‖rh‖ ≤ 1 / 6 * ‖rh‖ := mul_le_mul_of_nonneg_right hz6 (norm_nonneg _)
    have e3 : 0 ≤ ζ * ε * ‖d‖ := by positivity
    nlinarith

/-- Let $H$ be symmetric, $\varepsilon > 0$ and $M_0 \ge 0$, and suppose Algorithm 1 terminates with
outcome `slow` at $\hat J$. Then some $i < \hat J$ satisfies
$$\langle \bar H (y_{\hat J + 1} - y_i), y_{\hat J + 1} - y_i \rangle <
  \varepsilon \|y_{\hat J + 1} - y_i\|^2.$$

The proof applies `CG.norm_residual_le_of_curvature_ge` with $L = M + 2\varepsilon$,
$M = M_{\hat J}$ and $c = \sqrt T$: if every $y_{\hat J + 1} - y_i$ had curvature at least
$\varepsilon$, the residual
would satisfy $\|r_{\hat J}\| \le \sqrt T (\sqrt\tau)^{\hat J} \|r_0\|$, so the slow-decay test
would not fire.

This is Theorem 2 of [royer2020newton]. -/
theorem exists_slow_direction (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hε : 0 < ε) (hM₀ : 0 ≤ M₀)
    (h : outcome H g ε ζ M₀ = .slow) :
    ∃ i < termIndex H g ε ζ M₀,
      inner ℝ (damped H ε (y H g ε (termIndex H g ε ζ M₀ + 1) - y H g ε i))
          (y H g ε (termIndex H g ε ζ M₀ + 1) - y H g ε i) <
        ε * ‖y H g ε (termIndex H g ε ζ M₀ + 1) - y H g ε i‖ ^ 2 := by
  by_contra hne
  push Not at hne
  have ht := test_termIndex_of_ne_sol (H := H) (g := g) (ε := ε) (ζ := ζ) (M₀ := M₀)
    (by rw [h]; exact nofun)
  rw [h] at ht
  obtain ⟨hJ0, -, -, hpJ, hslow⟩ := test_eq_some_slow H g ε ζ M₀ ht
  set J := termIndex H g ε ζ M₀ with hJdef
  set M := bound H g ε M₀ J with hMdef
  have hM : 0 ≤ M := bound_nonneg H g ε hM₀ J
  have hL : 0 < M + 2 * ε := by linarith
  set A : E →ₗ[ℝ] E := (damped H ε : E →ₗ[ℝ] E) with hA
  have hAv : ∀ v, A v = damped H ε v := fun _ => rfl
  have hit : ∀ i, CG.iterate A (-g) 0 i = state H g ε i := fun _ => rfl
  have hx : ∀ i, (CG.iterate A (-g) 0 i).x = y H g ε i := fun _ => rfl
  have hp : ∀ i, (CG.iterate A (-g) 0 i).p = p H g ε i := fun _ => rfl
  have hr : ∀ i, (CG.iterate A (-g) 0 i).r = -r H g ε i := fun i => by
    rw [r, neg_neg]; rfl
  have key := CG.norm_residual_le_of_curvature_ge (A := A) (-g) (isSymmetric_damped hH) hε
    (L := M + 2 * ε) hL (tau_nonneg M ε) (tau_lt_one M ε) (sq_one_sub_tau_le hε hM)
    (J := J)
    (fun i hi => by
      rw [hp, hAv]
      rcases lt_or_eq_of_le hi with hi | rfl
      · exact (curvature_ge_of_lt_termIndex H g ε ζ M₀ hi).1
      · exact hpJ)
    (fun i hi => by
      rw [hr, map_neg, inner_neg_left, inner_neg_right, neg_neg, norm_neg, hAv]
      exact inner_damped_le_bound H g M₀ hε.le hi.le (Or.inr (Or.inr rfl)))
    (by rw [hp, hAv]; exact norm_damped_apply_le_bound H g M₀ hε.le le_rfl (Or.inl rfl))
    (fun i hi => by rw [hx, hx, hAv]; exact hne i hi)
    (c := √(capT M ε)) (fun i hi => by
      rw [hr, hr, norm_neg, norm_neg]
      rcases eq_or_ne i 0 with rfl | hi0
      · have := one_le_sqrt_capT hε hM
        simp only [pow_zero, mul_one]
        nlinarith [norm_nonneg (r H g ε 0)]
      · have h3 := ((curvature_ge_of_lt_termIndex H g ε ζ M₀ hi).2 hi0).2.2
        have hle : bound H g ε M₀ i ≤ M := bound_mono H g ε M₀ hi.le
        have h4 := decayBound_mono hε (bound_nonneg H g ε hM₀ i) hle i
        have := mul_le_mul_of_nonneg_right h4 (norm_nonneg (r H g ε 0))
        change _ ≤ decayBound M ε i * _
        linarith)
    (by rw [hr, hr, norm_neg, norm_neg]; rw [decayBound] at hslow; exact hslow.le)
  rw [hr, hr, norm_neg, norm_neg, two_mul_sq_div_mul_eq_sqrt_capT hε hM] at key
  rw [decayBound] at hslow
  linarith

/-- A vector $d$ with $\langle \bar H d, d \rangle < \varepsilon \|d\|^2$ is nonzero and satisfies
$\langle H d, d \rangle < -\varepsilon \|d\|^2$. -/
theorem inner_apply_lt_of_inner_damped_lt {d : E}
    (h : inner ℝ (damped H ε d) d < ε * ‖d‖ ^ 2) :
    inner ℝ (H d) d < -(ε * ‖d‖ ^ 2) ∧ d ≠ 0 := by
  rw [inner_damped_self] at h
  refine ⟨by linarith, ?_⟩
  rintro rfl
  simp at h

/-- The NC output of Algorithm 1 of [royer2020newton] (Section 3.1 and proof of Lemma 3). Let $H$
be symmetric, $\varepsilon > 0$ and $M_0 \ge 0$, and suppose the outcome is not `sol`. Then the
direction $d$ satisfies
$$\langle \bar H d, d \rangle < \varepsilon \|d\|^2, \qquad \text{equivalently} \qquad
  \langle H d, d \rangle < -\varepsilon \|d\|^2,$$
and $d \ne 0$. -/
theorem direction_nc (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hε : 0 < ε) (hM₀ : 0 ≤ M₀)
    (h : outcome H g ε ζ M₀ ≠ .sol) :
    inner ℝ (damped H ε (direction H g ε ζ M₀)) (direction H g ε ζ M₀) <
        ε * ‖direction H g ε ζ M₀‖ ^ 2 ∧
      inner ℝ (H (direction H g ε ζ M₀)) (direction H g ε ζ M₀) <
        -(ε * ‖direction H g ε ζ M₀‖ ^ 2) ∧
      direction H g ε ζ M₀ ≠ 0 := by
  suffices hd : inner ℝ (damped H ε (direction H g ε ζ M₀)) (direction H g ε ζ M₀) <
      ε * ‖direction H g ε ζ M₀‖ ^ 2 from ⟨hd, inner_apply_lt_of_inner_damped_lt hd⟩
  have ht := test_termIndex_of_ne_sol h
  cases ho : outcome H g ε ζ M₀ with
  | sol => exact absurd ho h
  | ncY =>
    rw [ho] at ht
    rw [direction_of_ncY H g ε ζ M₀ ho]
    exact (test_eq_some_ncY H g ε ζ M₀ ht).2
  | ncP =>
    rw [ho] at ht
    rw [direction_of_ncP H g ε ζ M₀ ho]
    exact test_eq_some_ncP H g ε ζ M₀ ht
  | slow =>
    rw [direction_of_slow H g ε ζ M₀ ho]
    exact (slowIndex_spec H g ε ζ M₀ (by
      obtain ⟨i, hi, hc⟩ := exists_slow_direction hH hε hM₀ ho
      exact ⟨i, hi, hc⟩)).2

end CappedCG
