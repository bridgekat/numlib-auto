/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Eigen.RandomizedLanczos
import Numlib.Optimization.Subproblem.MinCurvature

/-!
# Minimum eigenvalue oracles

Procedure 2 of [royer2020newton], the minimum eigenvalue oracle: given a symmetric operator $H$
on a finite-dimensional real inner product space $E$ of dimension $n$ and $\varepsilon > 0$,
return either a unit vector $v$ with $\langle H v, v\rangle \le -\varepsilon/2$ or a certificate
that $\lambda_{\min}(H) \ge -\varepsilon$, where the certificate may be false with probability at
most $\delta$. `NewtonCG.IsMinEigOracle` states this together with the cost bound of Assumption 3.
The module proves that three randomized procedures with seeds uniform on the unit sphere
(`MeasureTheory.Measure.uniformSphere`) are such oracles: the Lanczos method with a known bound
$M \ge \|H\|$ (Lemma 2), CG applied to $(H + \frac{\varepsilon}{2} I) d = b$ (Theorem 1), and the
Lanczos method that first estimates $\|H\|$ (Algorithm 5, Lemma 10). The probabilistic bounds come
from `Numlib.NumericalLinearAlgebra.Eigen.RandomizedLanczos`.

## Main definitions

* `NewtonCG.IsMinEigOracle`: Procedure 2 with the cost bound of Assumption 3.
* `NewtonCG.lanczosOracle`: the Lanczos method with $k$ steps.
* `NewtonCG.cgOracle`, `NewtonCG.cgCost`: CG on $(H + \frac{\varepsilon}{2} I) d = b$, stopped at
  the first direction of nonpositive curvature or after $k$ steps.
* `NewtonCG.adaptiveLanczosOracle`, `NewtonCG.adaptiveLanczosCost`: Algorithm 5.

## Main results

* `NewtonCG.isMinEigOracle_lanczosOracle`: Lemma 2 and §3.2, the Lanczos method with
  $\min\{n, 1 + \lceil\frac12\ln(2.75n/\delta^2)\sqrt{M/\varepsilon}\rceil\}$ steps is an oracle.
* `NewtonCG.isMinEigOracle_cgOracle`: Theorem 1, the same for CG.
* `NewtonCG.isMinEigOracle_adaptiveLanczosOracle`: Lemma 10, Algorithm 5 is an oracle.
* `Lanczos.minRitz_eq_leftmostOn`: $\xi_{\min}(A, b, k)$ is `Subproblem.leftmostOn` on the Krylov
  subspace.
* `NewtonCG.isMinEigOracle_adaptiveLanczosOracle_of_le`: the remark after Lemma 10, the count (27)
  with $\mathcal{C}_{meo} = \ln(25n/\delta^2)\sqrt{U}/\sqrt2$, for $2U \ge \varepsilon$.

## Implementation notes

* $\lambda_{\min}(H)$ is `⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y`; for the Hessian it equals
  `minCurvature (iteratedFDeriv ℝ 2 f x)` by
  `Optimization.minCurvature_iteratedFDeriv_two_eq_iInf_rayleigh`.
* The cost of an oracle call counts Hessian-vector products: $k$ Lanczos or CG steps cost $k$
  products.
* Seeds are points of the subtype `Metric.sphere (0 : E) 1`.
* Assumption 3 attaches the probability $1 - \delta$ to both the correctness and the cost, so the
  failure event of `NewtonCG.IsMinEigOracle` is "false certificate, or more than $N$ products".
  For the Lanczos method with a known bound and for CG the cost is at most $N$ for every seed
  (`NewtonCG.isMinEigOracle_of_cost_le`); for Algorithm 5 the cost bound (55) holds on the same
  high-probability event as the correctness.
* No measurability of the oracles is assumed: the bound in `NewtonCG.IsMinEigOracle` is on the
  outer measure.
* The returned eigen-directions are chosen noncomputably (`NewtonCG.minRitzVector`).
* For the Lanczos method and for CG, any number of steps at least the count printed in Lemma 2
  and Theorem 1 of [royer2020newton] works.
* The remark after Lemma 10 of [royer2020newton] claims the count (27) with
  $\mathcal{C}_{meo} = \ln(25n/\delta^2)\sqrt{U_H}/\sqrt2$ for Algorithm 5. It holds when
  $2U_H \ge \varepsilon$ (`NewtonCG.isMinEigOracle_adaptiveLanczosOracle_of_le`) and can fail when
  $2U_H < \varepsilon$ (`NewtonCG.not_isMinEigOracle_adaptiveLanczosOracle_zero`).
-/

open MeasureTheory MeasureTheory.Measure Metric Module Real Set Lanczos
open scoped ENNReal RealInnerProductSpace

namespace NewtonCG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The oracle property -/

section Oracle

variable {S : Type*} [MeasurableSpace S]

/-- Let $S$ be a measurable space of seeds with a measure $\nu$, and let `meo` map an operator $H$
on $E$ and a seed $s$ to an answer `meo H s : Option E`, with cost `cost H s` $\in \mathbb{N}$. Let
$\varepsilon, \delta, U \in \mathbb{R}$ and $N \in \mathbb{N}$. Then `meo` is a **minimum eigenvalue
oracle** with cost bound $N$ if
1. every returned direction `meo H s = some v` satisfies $\|v\| = 1$ and
   $\langle H v, v\rangle \le -\varepsilon/2$, for every operator $H$ and seed $s$;
2. for every symmetric $H$ with $\|H\| \le U$, the outer measure of failure is at most $\delta$:
   the set of seeds $s$ for which either the answer is the certificate `none` although
   $\lambda_{\min}(H) < -\varepsilon$, or the cost exceeds $N$, has $\nu$-measure at most
   $\delta$, where $\lambda_{\min}(H) = \inf_{y \ne 0}\langle H y, y\rangle/\|y\|^2$.

The answer `none` is the certificate $\lambda_{\min}(H) \ge -\varepsilon$. Assumption
3 asks for both outcomes "in at most $N_{meo}$ Hessian-vector products, with probability
$1 - \delta$"; the failure event here is the union of a false certificate and a cost above $N$.
Procedure 2 alone is the case `cost = 0`. The source uses $\varepsilon = \varepsilon_H$ and
$U = U_H$, with $\varepsilon > 0$ and $0 \le \delta < 1$, and a probability measure $\nu$; these
are not part of the definition.

The probability is the value of `ν` on a set that need not be measurable, that is, an outer
measure, and $\delta$ enters as `ENNReal.ofReal δ`. The infimum $\lambda_{\min}(H)$ is
`⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y`, which is $0$ when $E = 0$.

This is Procedure 2 and Assumption 3 of [royer2020newton]. -/
structure IsMinEigOracle (ν : Measure S) (meo : (E →L[ℝ] E) → S → Option E)
    (cost : (E →L[ℝ] E) → S → ℕ) (ε δ : ℝ) (N : ℕ) (U : ℝ) : Prop where
  /-- A returned direction is a unit vector. -/
  norm_eq_one : ∀ {H : E →L[ℝ] E} {s : S} {v : E}, meo H s = some v → ‖v‖ = 1
  /-- A returned direction has curvature at most $-\varepsilon/2$. -/
  inner_le : ∀ {H : E →L[ℝ] E} {s : S} {v : E}, meo H s = some v → ⟪H v, v⟫ ≤ -(ε / 2)
  /-- For a symmetric $H$ with $\|H\| \le U$, the oracle fails (false certificate, or more than
  $N$ products) with outer probability at most $\delta$. -/
  measure_fail_le : ∀ {H : E →L[ℝ] E}, (H : E →ₗ[ℝ] E).IsSymmetric → ‖H‖ ≤ U →
    ν {s | (meo H s = none ∧ (⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) < -ε) ∨
      N < cost H s} ≤ ENNReal.ofReal δ

variable {ν : Measure S} {meo : (E →L[ℝ] E) → S → Option E} {cost : (E →L[ℝ] E) → S → ℕ}
  {ε δ : ℝ} {N : ℕ} {U : ℝ}

/-- If the cost is at most $N$ for every operator and every seed, then `meo` is a minimum
eigenvalue oracle (`NewtonCG.IsMinEigOracle ν meo cost ε δ N U`) if and only if its directions
are unit vectors of curvature at most $-\varepsilon/2$ and, for every symmetric $H$ with
$\|H\| \le U$, the set of seeds $s$ whose answer is the certificate `none` although
$\lambda_{\min}(H) < -\varepsilon$ has outer measure at most $\delta$. -/
theorem isMinEigOracle_iff_of_cost_le (hcost : ∀ H s, cost H s ≤ N) :
    IsMinEigOracle ν meo cost ε δ N U ↔
      (∀ {H : E →L[ℝ] E} {s : S} {v : E}, meo H s = some v → ‖v‖ = 1 ∧ ⟪H v, v⟫ ≤ -(ε / 2)) ∧
      ∀ {H : E →L[ℝ] E}, (H : E →ₗ[ℝ] E).IsSymmetric → ‖H‖ ≤ U →
        ν {s | meo H s = none ∧ (⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) < -ε} ≤
          ENNReal.ofReal δ := by
  have hset : ∀ H : E →L[ℝ] E,
      {s | (meo H s = none ∧ (⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) < -ε) ∨
        N < cost H s} =
      {s | meo H s = none ∧ (⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) < -ε} := by
    intro H
    ext s
    simp only [mem_ofPred_eq, or_iff_left_iff_imp]
    intro h
    exact absurd (hcost H s) (not_le.2 h)
  constructor
  · intro h
    exact ⟨fun hs => ⟨h.norm_eq_one hs, h.inner_le hs⟩,
      fun hH hU => (hset _).symm ▸ h.measure_fail_le hH hU⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun hs => (h1 hs).1, fun hs => (h1 hs).2, fun hH hU => (hset _).symm ▸ h2 hH hU⟩

/-- A procedure with cost at most $N$ for every operator and every seed, whose directions are unit
vectors of curvature at most $-\varepsilon/2$ and whose false certificates for every symmetric
$H$ with $\|H\| \le U$ have outer measure at most $\delta$, is a minimum eigenvalue oracle
`NewtonCG.IsMinEigOracle ν meo cost ε δ N U`. -/
theorem isMinEigOracle_of_cost_le (hcost : ∀ H s, cost H s ≤ N)
    (h1 : ∀ {H : E →L[ℝ] E} {s : S} {v : E}, meo H s = some v → ‖v‖ = 1 ∧ ⟪H v, v⟫ ≤ -(ε / 2))
    (h2 : ∀ {H : E →L[ℝ] E}, (H : E →ₗ[ℝ] E).IsSymmetric → ‖H‖ ≤ U →
      ν {s | meo H s = none ∧ (⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) < -ε} ≤
        ENNReal.ofReal δ) :
    IsMinEigOracle ν meo cost ε δ N U :=
  (isMinEigOracle_iff_of_cost_le hcost).2 ⟨h1, h2⟩

end Oracle

/-! ### The Lanczos method with a known norm bound -/

section Lanczos

variable {H : E →L[ℝ] E} {b : E} {k : ℕ} {ε : ℝ}

/-- The smallest Ritz value is the least eigenvalue of the restriction to the Krylov subspace:
$\xi_{\min}(A, b, k) = \lambda_{\min}(A|_{\mathcal{K}_k(A, b)})$, where the right side is
`Subproblem.leftmostOn A (Krylov.subspace A b k)`. -/
theorem _root_.Lanczos.minRitz_eq_leftmostOn (A : E →L[ℝ] E) (b : E) (k : ℕ) :
    minRitz A b k = Subproblem.leftmostOn A (Krylov.subspace (A : E →ₗ[ℝ] E) b k) := rfl

open Classical in
/-- A unit vector $v \in \mathcal{K}_k(H, b)$ with $\langle H v, v\rangle = \xi_{\min}(H, b, k)$,
chosen when it exists (in finite dimension, when $b \ne 0$ and $k \ge 1$), and $0$ otherwise. -/
noncomputable def minRitzVector (H : E →L[ℝ] E) (b : E) (k : ℕ) : E :=
  if h : ∃ v ∈ Krylov.subspace (H : E →ₗ[ℝ] E) b k, ‖v‖ = 1 ∧ ⟪H v, v⟫ = minRitz H b k then
    h.choose
  else 0

/-- On a finite-dimensional space, for $b \ne 0$ and $k \ge 1$, `NewtonCG.minRitzVector H b k`
is a unit vector of $\mathcal{K}_k(H, b)$ whose Rayleigh quotient is $\xi_{\min}(H, b, k)$. -/
theorem minRitzVector_spec [FiniteDimensional ℝ E] (hb : b ≠ 0) (hk : 0 < k) :
    minRitzVector H b k ∈ Krylov.subspace (H : E →ₗ[ℝ] E) b k ∧ ‖minRitzVector H b k‖ = 1 ∧
      ⟪H (minRitzVector H b k), minRitzVector H b k⟫ = minRitz H b k := by
  have h := exists_minRitz_eq (A := H) hb hk
  rw [minRitzVector, dite_eq_left h]
  exact h.choose_spec

open Classical in
/-- Procedure 2 of [royer2020newton] by the **Lanczos method** with $k$ steps (§3.2). For an
operator $H$ and a seed $b$ on the unit sphere, the answer is `some v`, with $v$ =
`NewtonCG.minRitzVector H b k` a unit minimizer of the Rayleigh quotient on the Krylov subspace
$\mathcal{K}_k(H, b)$, if $k \ge 1$ and $\xi_{\min}(H, b, k) \le -\varepsilon/2$; otherwise it is
`none`. Its cost is $k$ Hessian-vector products.

The guard $k \ge 1$ only excludes the zero Krylov subspace. The smallest Ritz value
$\xi_{\min}(H, b, k)$ is `Lanczos.minRitz H b k`. -/
noncomputable def lanczosOracle (ε : ℝ) (k : ℕ) (H : E →L[ℝ] E) (b : sphere (0 : E) 1) :
    Option E :=
  if 0 < k ∧ minRitz H b k ≤ -(ε / 2) then some (minRitzVector H b k) else none

/-- `NewtonCG.lanczosOracle ε k H b` is `some (NewtonCG.minRitzVector H b k)` if $k \ge 1$ and
$\xi_{\min}(H, b, k) \le -\varepsilon/2$, and `none` otherwise. -/
theorem lanczosOracle_def (ε : ℝ) (k : ℕ) (H : E →L[ℝ] E) (b : sphere (0 : E) 1) :
    lanczosOracle ε k H b =
      if 0 < k ∧ minRitz H b k ≤ -(ε / 2) then some (minRitzVector H b k) else none := by
  rw [lanczosOracle]

/-- `NewtonCG.lanczosOracle ε k H b` is `none` if and only if $k = 0$ or
$\xi_{\min}(H, b, k) > -\varepsilon/2$. -/
theorem lanczosOracle_eq_none_iff {b : sphere (0 : E) 1} :
    lanczosOracle ε k H b = none ↔ k = 0 ∨ -(ε / 2) < minRitz H b k := by
  rw [lanczosOracle_def]
  split_ifs with h
  · simp only [false_iff, not_or, not_lt]
    exact ⟨h.1.ne', h.2⟩
  · simp only [true_iff]
    by_contra h'
    push Not at h'
    exact h ⟨Nat.pos_of_ne_zero h'.1, h'.2⟩

/-- On a finite-dimensional space, a direction $v$ returned by `NewtonCG.lanczosOracle ε k H b`
is a unit vector with $\langle H v, v\rangle \le -\varepsilon/2$. -/
theorem lanczosOracle_spec [FiniteDimensional ℝ E] {b : sphere (0 : E) 1} {v : E}
    (h : lanczosOracle ε k H b = some v) : ‖v‖ = 1 ∧ ⟪H v, v⟫ ≤ -(ε / 2) := by
  rw [lanczosOracle_def] at h
  split_ifs at h with hk
  cases h
  have hb : (b : E) ≠ 0 := ne_zero_of_mem_unit_sphere b
  obtain ⟨-, h1, h2⟩ := minRitzVector_spec (H := H) hb hk.1
  exact ⟨h1, h2 ▸ hk.2⟩

/-- If $k \ge 1$, a false certificate of `NewtonCG.lanczosOracle ε k H b`
(the answer `none` while $\lambda_{\min}(H) < -\varepsilon$) has
$\xi_{\min}(H, b, k) > \lambda_{\min}(H) + \varepsilon/2$. -/
theorem lanczosOracle_fail_subset (hk : 0 < k) :
    {b : sphere (0 : E) 1 | lanczosOracle ε k H b = none ∧
        (⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) < -ε} ⊆
      {b | (⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) + ε / 2 < minRitz H b k} := by
  rintro b ⟨h1, h2⟩
  rcases lanczosOracle_eq_none_iff.1 h1 with h | h
  · omega
  · simp only [mem_ofPred_eq]
    linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Let $E$ have dimension $n$, let $M, \varepsilon, \delta \in \mathbb{R}$ with $\varepsilon > 0$
and $\delta \in (0, 1)$, and let
$$k \ge \min\Big\{n, 1 + \Big\lceil \frac12 \ln\frac{2.75\, n}{\delta^2}\sqrt{\frac{M}
{\varepsilon}}\Big\rceil\Big\}.$$
Then the Lanczos method with $k$ steps, `NewtonCG.lanczosOracle ε k`, with seeds uniform on the
unit sphere and cost $k$, is a minimum eigenvalue oracle
`NewtonCG.IsMinEigOracle (uniformSphere E) (lanczosOracle ε k) (fun _ _ => k) ε δ k M`: for
symmetric $H$ with $\|H\| \le M$, the certificate is false with probability at most $\delta$.

The source takes $k$ equal to the displayed count, which is (27) with
$\mathcal{C}_{meo} = \ln(2.75n/\delta^2)\sqrt{M}/2$; every larger $k$ works too. The source
allows $\delta = 0$; here $\delta \in (0, 1)$.

The proof applies `Lanczos.measure_minRitz_gt_le`: a false certificate has
$\xi_{\min}(H, b, k) > -\varepsilon/2 > \lambda_{\min}(H) + \varepsilon/2$.

This is Lemma 2 of [royer2020newton] (§3.2 and §4.3). -/
theorem isMinEigOracle_lanczosOracle {M δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hk : min (finrank ℝ E) (1 + ⌈1 / 2 * log (2.75 * finrank ℝ E / δ ^ 2) * √(M / ε)⌉₊) ≤ k) :
    IsMinEigOracle (uniformSphere E) (lanczosOracle ε k) (fun _ _ => k) ε δ k M := by
  refine isMinEigOracle_of_cost_le (fun _ _ => le_rfl) lanczosOracle_spec fun {H} hH hHM => ?_
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) := inferInstance
    exact le_trans (le_of_eq (by convert measure_empty (μ := uniformSphere E))) zero_le
  have hk1 : 0 < k := by
    have : 0 < finrank ℝ E := Module.finrank_pos
    omega
  exact (measure_mono (lanczosOracle_fail_subset hk1)).trans
    (measure_minRitz_gt_le hH hHM hε hδ0 hδ1 hk)

end Lanczos

/-! ### CG with a random right-hand side -/

section CG

variable {H : E →L[ℝ] E} {k : ℕ} {ε : ℝ}

/-- $\langle (H + \frac{\varepsilon}{2} I) z, z\rangle = \langle H z, z\rangle +
\frac{\varepsilon}{2}\|z\|^2$. -/
theorem inner_add_smul_one_apply (H : E →L[ℝ] E) (ε : ℝ) (z : E) :
    ⟪(H + (ε / 2) • 1 : E →L[ℝ] E) z, z⟫ = ⟪H z, z⟫ + ε / 2 * ‖z‖ ^ 2 := by
  simp [inner_add_left, inner_smul_left]

open Classical in
/-- Procedure 2 of [royer2020newton] by **CG** (Algorithm 4, Theorem 1). For an operator
$H$ and a seed $b$ on the unit sphere, let $p_0, p_1, \dots$ be the search directions
`CG.shiftedDirection H ε b j` of CG applied to $(H + \frac{\varepsilon}{2} I) d = b$ from
$d_0 = 0$. If no $j < k$ has $\langle (H + \frac{\varepsilon}{2} I) p_j, p_j\rangle \le 0$, the
answer is `none`. Otherwise let $j$ be the first such index: the answer is `none` if $p_j = 0$
(the residual vanished), and otherwise it is `some v` for the unit vector
$v = p_j/\|p_j\|$. The cost is
`NewtonCG.cgCost ε k H b`, that is, $\min\{j + 1, k\}$ in the second case and $k$ in the first.

At the first index $j$ all earlier directions have positive curvature
$\langle (H + \frac{\varepsilon}{2} I) p_i, p_i\rangle > 0$, as in Algorithm 4. -/
noncomputable def cgOracle (ε : ℝ) (k : ℕ) (H : E →L[ℝ] E) (b : sphere (0 : E) 1) : Option E :=
  if h : ∃ j < k, ⟪(H + (ε / 2) • 1 : E →L[ℝ] E) (CG.shiftedDirection H ε b j),
      CG.shiftedDirection H ε b j⟫ ≤ 0
  then
    if CG.shiftedDirection H ε b (Nat.find h) = 0 then none
    else some (‖CG.shiftedDirection H ε b (Nat.find h)‖⁻¹ • CG.shiftedDirection H ε b (Nat.find h))
  else none

open Classical in
/-- An upper bound on the number of CG steps (Hessian-vector products) performed by
`NewtonCG.cgOracle ε k H b`:
$\min\{j + 1, k\}$ for the first $j < k$ with $\langle (H + \frac{\varepsilon}{2} I)p_j,
p_j\rangle \le 0$, and $k$ if there is none. When the stop is caused by $p_j = 0$, the product
$H p_j$ is not formed, so the count is one more than needed. -/
noncomputable def cgCost (ε : ℝ) (k : ℕ) (H : E →L[ℝ] E) (b : sphere (0 : E) 1) : ℕ :=
  if h : ∃ j < k, ⟪(H + (ε / 2) • 1 : E →L[ℝ] E) (CG.shiftedDirection H ε b j),
      CG.shiftedDirection H ε b j⟫ ≤ 0
  then Nat.find h + 1
  else k

/-- `NewtonCG.cgOracle` performs at most $k$ CG steps. -/
theorem cgCost_le (ε : ℝ) (k : ℕ) (H : E →L[ℝ] E) (b : sphere (0 : E) 1) : cgCost ε k H b ≤ k := by
  classical
  rw [cgCost]
  split_ifs with h
  · have := (Nat.find_spec h).1
    omega
  · exact le_rfl

/-- A direction $v$ returned by `NewtonCG.cgOracle ε k H b` is a unit vector with
$\langle H v, v\rangle \le -\varepsilon/2$. -/
theorem cgOracle_spec {b : sphere (0 : E) 1} {v : E} (h : cgOracle ε k H b = some v) :
    ‖v‖ = 1 ∧ ⟪H v, v⟫ ≤ -(ε / 2) := by
  classical
  rw [cgOracle] at h
  split_ifs at h with h1 h2
  cases h
  set p := CG.shiftedDirection H ε b (Nat.find h1)
  have hp : 0 < ‖p‖ := norm_pos_iff.2 h2
  have hB := (Nat.find_spec h1).2
  rw [inner_add_smul_one_apply] at hB
  refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne'], ?_⟩
  rw [map_smul, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have : ⟪H p, p⟫ ≤ -(ε / 2) * ‖p‖ ^ 2 := by linarith
  calc ‖p‖⁻¹ * (‖p‖⁻¹ * ⟪H p, p⟫) = ⟪H p, p⟫ / ‖p‖ ^ 2 := by field_simp
    _ ≤ -(ε / 2) * ‖p‖ ^ 2 / ‖p‖ ^ 2 := by gcongr
    _ = -(ε / 2) := by field_simp

/-- If some $j < k$ has $p_j \ne 0$, $\langle (H + \frac{\varepsilon}{2} I)p_j, p_j\rangle \le 0$
and $\langle (H + \frac{\varepsilon}{2} I)p_i, p_i\rangle > 0$ for all $i < j$, then
`NewtonCG.cgOracle ε k H b` returns a direction. -/
theorem cgOracle_ne_none {b : sphere (0 : E) 1} {j : ℕ} (hjk : j < k)
    (hp : CG.shiftedDirection H ε b j ≠ 0)
    (hneg : ⟪(H + (ε / 2) • 1 : E →L[ℝ] E) (CG.shiftedDirection H ε b j),
        CG.shiftedDirection H ε b j⟫ ≤ 0)
    (hpos : ∀ i < j,
      0 < ⟪(H + (ε / 2) • 1 : E →L[ℝ] E) (CG.shiftedDirection H ε b i),
          CG.shiftedDirection H ε b i⟫) :
    cgOracle ε k H b ≠ none := by
  classical
  have h : ∃ j < k,
      ⟪(H + (ε / 2) • 1 : E →L[ℝ] E) (CG.shiftedDirection H ε b j),
        CG.shiftedDirection H ε b j⟫ ≤ 0 :=
    ⟨j, hjk, hneg⟩
  have hfind : Nat.find h = j := by
    refine le_antisymm (Nat.find_min' h ⟨hjk, hneg⟩) ?_
    by_contra hlt
    push Not at hlt
    exact absurd (Nat.find_spec h).2 (not_le.2 (hpos _ hlt))
  rw [cgOracle, dite_eq_left h, hfind, ite_eq_right hp]
  exact Option.some_ne_none _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Let $E$ have dimension $n$, let $M, \varepsilon, \delta \in \mathbb{R}$ with $\varepsilon > 0$
and $\delta \in (0, 1)$, and let
$$k \ge \min\Big\{n, 1 + \Big\lceil \frac12 \ln\frac{2.75\, n}{\delta^2}\sqrt{\frac{M}
{\varepsilon}}\Big\rceil\Big\}.$$
Then CG with at most $k$ steps, `NewtonCG.cgOracle ε k` with cost `NewtonCG.cgCost ε k` and seeds
uniform on the unit sphere, is a minimum eigenvalue oracle with cost bound $k$ for operators with
$\|H\| \le M$: `NewtonCG.IsMinEigOracle (uniformSphere E) (cgOracle ε k) (cgCost ε k) ε δ k M`.

The source states that CG applied to $(H + \frac{\varepsilon}{2} I) d = b$ detects
the negative curvature in at most the displayed number of iterations with probability at least
$1 - \delta$, when $\lambda_{\min}(H) < -\varepsilon$; here the detection is the answer of
`NewtonCG.cgOracle`, and the cost is at most $k$ for every seed. The source allows $\delta = 0$;
here $\delta \in (0, 1)$.

The source takes $k$ equal to the displayed count; every larger $k$ works too.

The proof applies Corollary 3, `CG.measure_not_detect_le`.

This is Theorem 1 of [royer2020newton]. -/
theorem isMinEigOracle_cgOracle {M δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hk : min (finrank ℝ E) (1 + ⌈1 / 2 * log (2.75 * finrank ℝ E / δ ^ 2) * √(M / ε)⌉₊) ≤ k) :
    IsMinEigOracle (uniformSphere E) (cgOracle ε k) (cgCost ε k) ε δ k M := by
  refine isMinEigOracle_of_cost_le (cgCost_le _ _) cgOracle_spec fun {H} hH hHM => ?_
  by_cases hneg : (⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) < -ε
  · refine (measure_mono ?_).trans (CG.measure_not_detect_le hH hHM hε hδ0 hδ1 hneg hk)
    rintro b ⟨hb, -⟩
    simp only [mem_ofPred_eq]
    rintro ⟨j, hj, hp, hB, hpos, -⟩
    exact cgOracle_ne_none hj hp hB hpos hb
  · refine (measure_mono (t := ∅) ?_).trans ?_
    · intro b hb
      exact hneg hb.2
    · rw [measure_empty]
      exact zero_le

end CG

/-! ### The Lanczos method with an estimated norm bound (Algorithm 5) -/

section Adaptive

variable {H : E →L[ℝ] E} {ε δ : ℝ}

/-- The Lanczos method with an estimated norm bound, as Procedure 2. For an operator $H$ and a seed
$b$ on the unit sphere, with $j_{total}(b)$ = `Lanczos.adaptiveIterations H ε δ b`, the answer is
`some v`, with $v$ a unit minimizer of the Rayleigh quotient on $\mathcal{K}_{j_{total}(b)}(H, b)$,
if $j_{total}(b) \ge 1$ and $\xi_{\min}(H, b, j_{total}(b)) \le -\varepsilon/2$; otherwise it is
`none`. Its cost is `NewtonCG.adaptiveLanczosCost ε δ H b` $= \max\{j_M, j_{total}(b)\} \le n$.

The count $j_{total}$ is corrected as in `Lanczos.adaptiveIterations` ($\min\{n,
\dots\}$ instead of the printed $\min\{j_M, \dots\}$).

This is Algorithm 5 of [royer2020newton]. -/
noncomputable def adaptiveLanczosOracle (ε δ : ℝ) (H : E →L[ℝ] E) (b : sphere (0 : E) 1) :
    Option E :=
  lanczosOracle ε (adaptiveIterations H ε δ b) H b

/-- `NewtonCG.adaptiveLanczosOracle ε δ H b` is `NewtonCG.lanczosOracle` with
$j_{total}(b)$ = `Lanczos.adaptiveIterations H ε δ b` steps. -/
theorem adaptiveLanczosOracle_def (ε δ : ℝ) (H : E →L[ℝ] E) (b : sphere (0 : E) 1) :
    adaptiveLanczosOracle ε δ H b = lanczosOracle ε (adaptiveIterations H ε δ b) H b := rfl

/-- The number of Lanczos steps (Hessian-vector products) of Algorithm 5 of [royer2020newton]:
$\max\{j_M, j_{total}(b)\}$, with $j_M$ = `Lanczos.normIterations n δ` and $j_{total}(b)$ =
`Lanczos.adaptiveIterations H ε δ b`. -/
noncomputable def adaptiveLanczosCost (ε δ : ℝ) (H : E →L[ℝ] E) (b : sphere (0 : E) 1) : ℕ :=
  max (normIterations (finrank ℝ E) δ) (adaptiveIterations H ε δ b)

/-- The defining formula of `NewtonCG.adaptiveLanczosCost`. -/
theorem adaptiveLanczosCost_def (ε δ : ℝ) (H : E →L[ℝ] E) (b : sphere (0 : E) 1) :
    adaptiveLanczosCost ε δ H b =
      max (normIterations (finrank ℝ E) δ) (adaptiveIterations H ε δ b) := rfl

/-- Algorithm 5 performs at most $n = \dim E$ Lanczos steps. -/
theorem adaptiveLanczosCost_le (ε δ : ℝ) (H : E →L[ℝ] E) (b : sphere (0 : E) 1) :
    adaptiveLanczosCost ε δ H b ≤ finrank ℝ E := by
  rw [adaptiveLanczosCost_def, normIterations_def, adaptiveIterations_def]
  omega

/-- For $\delta \in (0, 1)$, $\log(25 n/\delta^2) \ge 0$. -/
theorem log_twentyFive_nonneg (n : ℕ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ log (25 * n / δ ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Let $E$ have dimension $n$, let $U, \varepsilon, \delta \in \mathbb{R}$ with $\varepsilon > 0$
and $\delta \in (0, 1)$, and
$$N = \min\Big\{n, 1 + \max\Big\{\Big\lceil\tfrac12\ln\tfrac{25n}{\delta^2}\Big\rceil,
\Big\lceil\tfrac12\ln\tfrac{25n}{\delta^2}\sqrt{\tfrac{2U}{\varepsilon}}\Big\rceil\Big\}\Big\}.$$
Then Algorithm 5, `NewtonCG.adaptiveLanczosOracle ε δ` with cost
`NewtonCG.adaptiveLanczosCost ε δ` and seeds uniform on the unit sphere, is a minimum eigenvalue
oracle with cost bound $N$ for operators with $\|H\| \le U$:
`NewtonCG.IsMinEigOracle (uniformSphere E) (adaptiveLanczosOracle ε δ) (adaptiveLanczosCost ε δ)
ε δ N U`.

Lemma 10 bounds the probability of a wrong answer or a step count above (55) with
$\|H\|$; here $\|H\|$ is replaced by its bound $U$, as in the remark after the lemma. The source
allows $\delta = 0$; here $\delta \in (0, 1)$.

The failure event lies in the set of `Lanczos.measure_adaptive_fail_le`.

This is Lemma 10 of [royer2020newton]. -/
theorem isMinEigOracle_adaptiveLanczosOracle {U : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsMinEigOracle (uniformSphere E) (adaptiveLanczosOracle ε δ) (adaptiveLanczosCost ε δ) ε δ
      (min (finrank ℝ E) (1 + max ⌈1 / 2 * log (25 * finrank ℝ E / δ ^ 2)⌉₊
        ⌈1 / 2 * log (25 * finrank ℝ E / δ ^ 2) * √(2 * U / ε)⌉₊)) U := by
  refine ⟨fun h => (lanczosOracle_spec h).1, fun h => (lanczosOracle_spec h).2,
    fun {H} hH hHU => ?_⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) := inferInstance
    exact le_trans (le_of_eq (by convert measure_empty (μ := uniformSphere E))) zero_le
  have hn : 0 < finrank ℝ E := Module.finrank_pos
  refine (measure_mono ?_).trans (measure_adaptive_fail_le hH hε hδ0 hδ1)
  intro b hb
  simp only [mem_ofPred_eq] at hb ⊢
  rcases hb with ⟨h1, h2⟩ | h
  · left
    have hj : 0 < adaptiveIterations H ε δ b := by rw [adaptiveIterations_def]; omega
    exact lanczosOracle_fail_subset (H := H) hj ⟨h1, h2⟩
  · right
    have hL := log_twentyFive_nonneg (finrank ℝ E) hδ0 hδ1
    have : 1 / 2 * log (25 * finrank ℝ E / δ ^ 2) * √(2 * ‖H‖ / ε) ≤
        1 / 2 * log (25 * finrank ℝ E / δ ^ 2) * √(2 * U / ε) := by
      gcongr
    have := Nat.ceil_mono this
    rw [adaptiveLanczosCost_def] at h
    refine lt_of_le_of_lt ?_ h
    gcongr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The count of the remark after Lemma 10 of [royer2020newton]. Let $n \in \mathbb{N}$,
$\varepsilon > 0$, $\delta \in (0, 1)$ and $2U \ge \varepsilon$. Then
$$\min\Big\{n, 1 + \max\Big\{\Big\lceil\tfrac12\ln\tfrac{25n}{\delta^2}\Big\rceil,
\Big\lceil\tfrac12\ln\tfrac{25n}{\delta^2}\sqrt{\tfrac{2U}{\varepsilon}}\Big\rceil\Big\}\Big\} =
\min\Big\{n, 1 + \Big\lceil\frac{\ln(25n/\delta^2)}{\sqrt2}\sqrt{U}\,\varepsilon^{-1/2}
\Big\rceil\Big\},$$
the count (27) with $\mathcal{C}_{meo} = \ln(25n/\delta^2)\sqrt{U}/\sqrt2$. The factor
$\varepsilon^{-1/2}$ is written `1 / √ε` (as a division by `√ε`). -/
theorem adaptiveLanczosCount_eq_of_le {U : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hU : ε ≤ 2 * U) (n : ℕ) :
    min n (1 + max ⌈1 / 2 * log (25 * n / δ ^ 2)⌉₊ ⌈1 / 2 * log (25 * n / δ ^ 2) * √(2 * U / ε)⌉₊) =
      min n (1 + ⌈log (25 * n / δ ^ 2) / √2 * √U / √ε⌉₊) := by
  have hL := log_twentyFive_nonneg n hδ0 hδ1
  have hU0 : 0 ≤ U := by linarith
  have h1 : 1 ≤ √(2 * U / ε) := by
    rw [Real.one_le_sqrt, le_div_iff₀ hε]
    linarith
  have heq : 1 / 2 * log (25 * n / δ ^ 2) * √(2 * U / ε) =
      log (25 * n / δ ^ 2) / √2 * √U / √ε := by
    have h2 : (0 : ℝ) < √2 := by positivity
    have hε' : 0 < √ε := Real.sqrt_pos.2 hε
    rw [Real.sqrt_div' _ hε.le, Real.sqrt_mul (by norm_num)]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hle : ⌈1 / 2 * log (25 * n / δ ^ 2)⌉₊ ≤
      ⌈1 / 2 * log (25 * n / δ ^ 2) * √(2 * U / ε)⌉₊ :=
    Nat.ceil_mono (le_mul_of_one_le_right (by positivity) h1)
  rw [max_eq_right hle, heq]

/-- Let $E$ have dimension $n$, let $\varepsilon > 0$, $\delta \in (0, 1)$ and $U \in \mathbb{R}$
with $2U \ge \varepsilon$. Then Algorithm 5 (`NewtonCG.adaptiveLanczosOracle ε δ`, cost
`NewtonCG.adaptiveLanczosCost ε δ`) is a minimum eigenvalue oracle for operators with $\|H\| \le U$
with the cost bound (27),
$$N_{meo} = \min\Big\{n, 1 + \Big\lceil\mathcal{C}_{meo}\,\varepsilon^{-1/2}\Big\rceil\Big\},
\qquad \mathcal{C}_{meo} = \frac{\ln(25n/\delta^2)}{\sqrt2}\sqrt{U}.$$

The source states this for every bound $U_H \ge \|H\|$. When $2U < \varepsilon$
the first phase of $j_M$ steps can exceed (27), and the statement fails; see
`NewtonCG.not_isMinEigOracle_adaptiveLanczosOracle_zero`. For $2U \ge \varepsilon$ the cost bound of
`NewtonCG.isMinEigOracle_adaptiveLanczosOracle` equals (27)
(`NewtonCG.adaptiveLanczosCount_eq_of_le`).

This is the remark after Lemma 10 of [royer2020newton]. -/
theorem isMinEigOracle_adaptiveLanczosOracle_of_le {U : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hU : ε ≤ 2 * U) :
    IsMinEigOracle (uniformSphere E) (adaptiveLanczosOracle ε δ) (adaptiveLanczosCost ε δ) ε δ
      (min (finrank ℝ E) (1 + ⌈log (25 * finrank ℝ E / δ ^ 2) / √2 * √U / √ε⌉₊)) U := by
  rw [← adaptiveLanczosCount_eq_of_le hε hδ0 hδ1 hU]
  exact isMinEigOracle_adaptiveLanczosOracle hε hδ0 hδ1

/-- The remark after Lemma 10 of [royer2020newton] fails for small $U_H$. Let $E$ have
dimension $n \ge 2$ and $\delta \in (0, 1)$. Then for every $\varepsilon$, Algorithm 5 is not a
minimum eigenvalue oracle for operators with $\|H\| \le 0$ with the cost bound (27) for
$U_H = 0$, which is $\min\{n, 1 + \lceil 0 \rceil\} = 1$: for $H = 0$ the first phase alone costs
$j_M = \min\{n, 1 + \lceil\frac12\ln(25n/\delta^2)\rceil\} \ge 2$ products for every seed. -/
theorem not_isMinEigOracle_adaptiveLanczosOracle_zero (hn : 2 ≤ finrank ℝ E)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ¬IsMinEigOracle (uniformSphere E) (adaptiveLanczosOracle ε δ) (adaptiveLanczosCost ε δ) ε δ
      (min (finrank ℝ E) (1 + ⌈log (25 * finrank ℝ E / δ ^ 2) / √2 * √0 / √ε⌉₊)) 0 := by
  intro h
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hfail := h.measure_fail_le (H := 0) (fun _ _ => by simp) (by simp)
  have hL : 0 < log (25 * finrank ℝ E / δ ^ 2) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
    nlinarith
  have huniv : {s : sphere (0 : E) 1 | (adaptiveLanczosOracle ε δ 0 s = none ∧
      (⨅ y : {y : E // y ≠ 0}, (0 : E →L[ℝ] E).rayleighQuotient y) < -ε) ∨
      min (finrank ℝ E) (1 + ⌈log (25 * finrank ℝ E / δ ^ 2) / √2 * √0 / √ε⌉₊) <
        adaptiveLanczosCost ε δ 0 s} = univ := by
    refine eq_univ_of_forall fun s => Or.inr ?_
    simp only [Real.sqrt_zero, mul_zero, zero_div, Nat.ceil_zero, add_zero]
    have hc : 0 < ⌈1 / 2 * log (25 * finrank ℝ E / δ ^ 2)⌉₊ := Nat.ceil_pos.2 (by positivity)
    rw [adaptiveLanczosCost_def, normIterations_def]
    omega
  rw [huniv, measure_univ] at hfail
  exact absurd (ENNReal.ofReal_le_ofReal_iff'.1 (ENNReal.ofReal_one ▸ hfail)) (by
    simp only [not_or, not_le]; exact ⟨hδ1, one_pos⟩)

end Adaptive

end NewtonCG
