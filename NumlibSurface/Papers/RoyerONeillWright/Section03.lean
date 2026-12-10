/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Eigen.RandomizedLanczos
import Numlib.NumericalLinearAlgebra.Krylov.CappedCG
import Numlib.Optimization.NewtonCG
import Numlib.Optimization.NewtonCG.MinEigOracle
import NumlibSurface.Papers.RoyerONeillWright.Section02

/-!
# Royer, O'Neill and Wright, Section 3: Damped-Newton/Capped-CG method with negative curvature steps

This module formalizes Section 3 of [royer2020newton]. Capped CG (Algorithm 1) applies CG to the
damped system $\bar H y = -g$, $\bar H = H + 2\varepsilon I$, for a possibly indefinite $H$; it
returns an approximate solution (d_type = SOL) or a direction of curvature less than
$\varepsilon$ (d_type = NC), and it stops after at most $\min\{n, J(M, \varepsilon, \zeta)\}$
iterations (Lemma 1, (8)). The minimum eigenvalue oracle (Procedure 2) can be implemented by the
randomized Lanczos method (Lemma 2) or by CG on $H + \frac{\varepsilon}{2} I$ with a random
right-hand side (Theorem 1). The damped Newton-CG method (Algorithm 3) calls Capped CG while
$\|\nabla f(x_k)\| > \varepsilon_g$ and the oracle otherwise, and steps by a backtracking line
search with the cubic decrease condition (10).

Algorithm 1 specializes `Numlib.NumericalLinearAlgebra.Krylov.CappedCG`; Procedure 2, Lemma 2 and
Theorem 1 specialize `Numlib.NumericalLinearAlgebra.Eigen.RandomizedLanczos` and
`Numlib.Optimization.NewtonCG.MinEigOracle`; Algorithm 3 specializes
`Numlib.Optimization.NewtonCG`.

## Main definitions

* Algorithm 1, `RoyerONeillWright.algorithm_1`: the output (d_type, $d$) of Capped CG, with the
  type `RoyerONeillWright.DType` of d_type.
* Procedure 2, `RoyerONeillWright.Procedure2`: the specification of a minimum eigenvalue oracle.
* Algorithm 3, `RoyerONeillWright.algorithm_3`: the iterates of damped Newton-CG for a sequence
  of oracle seeds.

## Main results

* Lemma 1, `RoyerONeillWright.lemma_1`: Capped CG stops within $\min\{n, J(M, \varepsilon,
  \zeta)\}$ iterations and uses at most $\min\{n, J\} + 1$ Hessian-vector products (7).
* Display (8), `RoyerONeillWright.equation_8`: the bound on $J(M, \varepsilon, \zeta)$.
* Lemma 2, `RoyerONeillWright.lemma_2`: randomized Lanczos estimates $\lambda_{\min}(H)$ to
  precision $\varepsilon/2$ within the iteration count (9) with probability at least
  $1 - \delta$; `RoyerONeillWright.lemma_2_procedure2` states that it implements Procedure 2.
* Theorem 1, `RoyerONeillWright.theorem_1`: CG with a random right-hand side detects
  $\lambda_{\min}(H) < -\varepsilon$ within (9) iterations with probability at least
  $1 - \delta$, and implements Procedure 2.

## Conventions

* The iterates $y_j$, residuals $r_j = g + \bar H y_j$ and directions $p_j$ of Algorithm 1 are
  `CappedCG.y`, `CappedCG.r` and `CappedCG.p`; they are the sequences of Algorithm 4
  (`RoyerONeillWright.algorithm_4`) for the damped operator $\bar H$, which is
  `CappedCG.damped H ε`.
* The running bound $M$ is `CappedCG.bound`. The termination index $\hat J$ is
  `CappedCG.termIndex`. The returned bound is `CappedCG.finalBound`.
* The iteration cap $J(M, \varepsilon, \zeta)$ is `CappedCG.capIndex M ε ζ`.
* "Iterations of the Lanczos method" in Lemma 2 is the dimension of the Krylov subspace: the
  smallest Ritz value after $k$ iterations is `Lanczos.minRitz H b k`, taken over
  `Krylov.subspace H b k`, spanned by $b, H b, \dots, H^{k-1} b$. In the indexing of (42) of
  Appendix B this is $\xi_{\min}(H, b, k - 1)$ (`RoyerONeillWright.equation_42a H b (k - 1)`).

## Deviations from the source

* **Lemma 1** (generalization). The source takes $\varepsilon \in (0, 1)$; $\varepsilon > 0$
  suffices. See `RoyerONeillWright.lemma_1`.
* **Display (8)** (typo). The source prints $J(M, \varepsilon, \zeta) \le \min\{n, \lceil
  \dots \rceil\}$, but $J$ is defined without the cap $n$. The intended statements are
  $J \le \lceil \dots \rceil$ and $\min\{n, J\} \le \min\{n, \lceil \dots \rceil\}$. See
  `RoyerONeillWright.equation_8`.
* **Theorem 1** (reading). "$\lambda_{\min}(H) \ge -\varepsilon$ with probability at least
  $1 - \delta$" is read as a bound $\delta$ on the probability that CG runs (9) iterations
  without meeting nonpositive curvature although $\lambda_{\min}(H) < -\varepsilon$. See
  `RoyerONeillWright.theorem_1`.
* **Lemma 2** (reading). "$k$ iterations" is the $k$-dimensional Krylov subspace, $\delta \in
  (0, 1)$, and "with probability at least $1 - \delta$" bounds the outer measure of the failure
  set under the uniform distribution on the sphere by $\delta$. See `RoyerONeillWright.lemma_2`.
* **Algorithm 3** (reading). In the rescaling of negative curvature directions,
  $\operatorname{sgn}(0) = 1$, and the method is driven by a sequence of oracle seeds. See
  `RoyerONeillWright.algorithm_3`.
-/

open MeasureTheory Module Real
open scoped RealInnerProductSpace

namespace RoyerONeillWright

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Capped CG -/

/-- The type of the output d_type of Algorithm 1 of [royer2020newton]: an approximate solution
of the damped Newton system (`SOL`) or a direction of negative curvature (`NC`). -/
inductive DType
  /-- The output is an approximate solution of $\bar H d = -g$. -/
  | SOL
  /-- The output is a direction of negative curvature. -/
  | NC
  deriving DecidableEq, Repr

/-- **Algorithm 1** of [royer2020newton] (Capped Conjugate Gradient). Let $H$ be a symmetric
operator on $E$, $g \ne 0$, $\varepsilon > 0$, $\zeta \in (0, 1)$ and $M \ge 0$. Capped CG runs
Algorithm 4 on $\bar H y = -g$, $\bar H = H + 2\varepsilon I$, starting from $y_0 = 0$, while
updating the bound $M$ on the curvature $\|H v\|/\|v\|$ observed along $p_j$, $y_j$, $r_j$ and the
parameters
$$\kappa = \frac{M + 2\varepsilon}{\varepsilon}, \quad \hat\zeta = \frac{\zeta}{3\kappa}, \quad
  \tau = \frac{\sqrt\kappa}{\sqrt\kappa + 1}, \quad T = \frac{4\kappa^4}{(1 - \sqrt\tau)^2}.$$
At iteration $j$ it stops, in this order of the tests,

* with d_type = NC and $d = y_j$ if $y_j^\top \bar H y_j < \varepsilon \|y_j\|^2$;
* with d_type = SOL and $d = y_j$ if $\|r_j\| \le \hat\zeta \|r_0\|$;
* with d_type = NC and $d = p_j$ if $p_j^\top \bar H p_j < \varepsilon \|p_j\|^2$;
* with d_type = NC and $d = y_{j+1} - y_i$ if $\|r_j\| > \sqrt T \tau^{j/2} \|r_0\|$, where $i < j$
  is an index with $(y_{j+1} - y_i)^\top \bar H (y_{j+1} - y_i) < \varepsilon \|y_{j+1} -
  y_i\|^2$ (it exists by Theorem 2).

The value is the pair (d_type, $d$). The other outputs are the returned bound
`CappedCG.finalBound H g ε ζ M` and the parameters `CappedCG.kappa`, `CappedCG.zetaHat`,
`CappedCG.tau` and `CappedCG.capT` at that bound.

The test at index $j$ is `CappedCG.test`, the termination index is `CappedCG.termIndex` and the
direction is `CappedCG.direction`. At $j = 0$ only the curvature test on $p_0 = -g$ is applied,
since $y_0 = 0$ and $r_0 = g$. -/
noncomputable def algorithm_1 (H : E →L[ℝ] E) (g : E) (ε ζ M : ℝ) : DType × E :=
  (match CappedCG.outcome H g ε ζ M with
    | .sol => .SOL
    | _ => .NC,
   CappedCG.direction H g ε ζ M)

/-- The output direction of Algorithm 1 is `CappedCG.direction`. -/
@[simp] theorem algorithm_1_snd (H : E →L[ℝ] E) (g : E) (ε ζ M : ℝ) :
    (algorithm_1 H g ε ζ M).2 = CappedCG.direction H g ε ζ M := rfl

/-- Algorithm 1 returns d_type = SOL exactly when it stops with the outcome `sol`. -/
theorem algorithm_1_fst_eq_SOL_iff (H : E →L[ℝ] E) (g : E) (ε ζ M : ℝ) :
    (algorithm_1 H g ε ζ M).1 = .SOL ↔ CappedCG.outcome H g ε ζ M = .sol := by
  unfold algorithm_1
  cases CappedCG.outcome H g ε ζ M <;> simp

/-- **Lemma 1** of [royer2020newton] and display (7). Let $E$ be finite-dimensional with
$n = \dim E$, $H$ a symmetric operator on $E$, $g \ne 0$, $\varepsilon > 0$, $\zeta \in (0, 1)$
and $M_0 \ge 0$, and let $M$ be the bound returned by Algorithm 1. Then the main loop stops at
an index
$$\hat J \le \min\{n, J(M, \varepsilon, \zeta)\},$$
and the number of Hessian-vector products is at most $\min\{n, J(M, \varepsilon, \zeta)\} + 1$
when the iterates $y_j$ are stored (7), and at most $2\min\{n, J(M, \varepsilon, \zeta)\} + 1$
when they are regenerated.

**Generalization.** The source takes $\varepsilon \in (0, 1)$; $\varepsilon > 0$ suffices.

$J(M, \varepsilon, \zeta)$ is the least $J$ with $\sqrt T \tau^{J/2} \le \hat\zeta$
(`CappedCG.capIndex`). The counts are `CappedCG.matVecCount` and `CappedCG.matVecCountNoStore`.
The proof specializes `CappedCG.termIndex_le` and `CappedCG.matVecCount_le`. -/
theorem lemma_1 [FiniteDimensional ℝ E] {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {g : E} (hg : g ≠ 0) {ε ζ M₀ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hM₀ : 0 ≤ M₀) :
    CappedCG.termIndex H g ε ζ M₀ ≤
        min (finrank ℝ E) (CappedCG.capIndex (CappedCG.finalBound H g ε ζ M₀) ε ζ) ∧
      CappedCG.matVecCount H g ε ζ M₀ ≤
        min (finrank ℝ E) (CappedCG.capIndex (CappedCG.finalBound H g ε ζ M₀) ε ζ) + 1 ∧
      CappedCG.matVecCountNoStore H g ε ζ M₀ ≤
        2 * min (finrank ℝ E) (CappedCG.capIndex (CappedCG.finalBound H g ε ζ M₀) ε ζ) + 1 :=
  ⟨CappedCG.termIndex_le hH hg hε hζ hζ1 hM₀, CappedCG.matVecCount_le hH hg hε hζ hζ1 hM₀⟩

/-- **Display (8)** of [royer2020newton], corrected. Let $M \ge 0$, $\varepsilon > 0$,
$\zeta \in (0, 1)$, $\kappa = (M + 2\varepsilon)/\varepsilon$ and $n \in \mathbb{N}$. Then
$$J(M, \varepsilon, \zeta) \le \Big\lceil \big(\sqrt\kappa + \tfrac12\big)
  \ln\Big(\frac{144 (\sqrt\kappa + 1)^2 \kappa^6}{\zeta^2}\Big) \Big\rceil,$$
hence $\min\{n, J(M, \varepsilon, \zeta)\} \le \min\{n, \lceil \dots \rceil\}$. Moreover
$J(M, \varepsilon, \zeta)$ is nondecreasing in $M$, as remarked after Lemma 1.

**Typo.** The source prints $J(M, \varepsilon, \zeta) \le \min\{n, \lceil \dots \rceil\}$, but
$J$ is defined without the cap $n$; the two intended inequalities are stated.

The ceiling is `Nat.ceil`. The proof specializes `CappedCG.capIndex_le` and
`CappedCG.capIndex_mono`. -/
theorem equation_8 {M ε ζ : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (hζ : 0 < ζ) (hζ1 : ζ < 1) (n : ℕ) :
    CappedCG.capIndex M ε ζ ≤
        ⌈(√(CappedCG.kappa M ε) + 1 / 2) *
          log (144 * (√(CappedCG.kappa M ε) + 1) ^ 2 * CappedCG.kappa M ε ^ 6 / ζ ^ 2)⌉₊ ∧
      min n (CappedCG.capIndex M ε ζ) ≤
        min n ⌈(√(CappedCG.kappa M ε) + 1 / 2) *
          log (144 * (√(CappedCG.kappa M ε) + 1) ^ 2 * CappedCG.kappa M ε ^ 6 / ζ ^ 2)⌉₊ ∧
      ∀ ⦃M'⦄, M ≤ M' → CappedCG.capIndex M ε ζ ≤ CappedCG.capIndex M' ε ζ := by
  have h := (CappedCG.capIndex_le hε hM hζ hζ1).2
  exact ⟨h, min_le_min_left n h, fun M' hMM' => CappedCG.capIndex_mono hε hζ hM hMM'⟩


/-! ### The minimum eigenvalue oracle -/

section Oracle

variable {S : Type*} [MeasurableSpace S]

/-- **Procedure 2** of [royer2020newton] (minimum eigenvalue oracle), as a specification. Let
$S$ be a measurable space of seeds with law $\nu$, $\varepsilon, \delta, M \in \mathbb{R}$, and let
`meo H s` be the output of a randomized procedure on the operator $H$ with seed $s$. The
procedure is a minimum eigenvalue oracle if

* whenever it returns a vector $v$, then $\|v\| = 1$ and $v^\top H v \le -\varepsilon/2$;
* for every symmetric $H$ with $\|H\| \le M$, it returns the certificate (`none`) although
  $\lambda_{\min}(H) < -\varepsilon$ with probability at most $\delta$.

The certificate "$\lambda_{\min}(H) \ge -\varepsilon$" is `none`. "With probability at most
$\delta$" bounds the outer measure under $\nu$. This is `NewtonCG.IsMinEigOracle` with the zero
cost function; `RoyerONeillWright.procedure2_iff` unfolds it. -/
def Procedure2 (ν : MeasureTheory.Measure S) (meo : (E →L[ℝ] E) → S → Option E) (ε δ M : ℝ) :
    Prop :=
  NewtonCG.IsMinEigOracle ν meo (fun _ _ => 0) ε δ 0 M

/-- Procedure 2 of [royer2020newton], unfolded: returned vectors are unit vectors of curvature
at most $-\varepsilon/2$, and false certificates have outer probability at most $\delta$ for
every symmetric $H$ with $\|H\| \le M$. -/
theorem procedure2_iff {ν : MeasureTheory.Measure S} {meo : (E →L[ℝ] E) → S → Option E}
    {ε δ M : ℝ} :
    Procedure2 ν meo ε δ M ↔
      (∀ {H : E →L[ℝ] E} {s : S} {v : E}, meo H s = some v → ‖v‖ = 1 ∧ ⟪H v, v⟫ ≤ -(ε / 2)) ∧
      ∀ {H : E →L[ℝ] E}, (H : E →ₗ[ℝ] E).IsSymmetric → ‖H‖ ≤ M →
        ν {s | meo H s = none ∧ (⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) < -ε} ≤
          ENNReal.ofReal δ :=
  NewtonCG.isMinEigOracle_iff_of_cost_le fun _ _ => le_rfl

/-- An oracle with a cost bound is in particular an oracle in the sense of Procedure 2. -/
private theorem procedure2_of_isMinEigOracle {ν : MeasureTheory.Measure S}
    {meo : (E →L[ℝ] E) → S → Option E} {cost : (E →L[ℝ] E) → S → ℕ} {ε δ M : ℝ} {N : ℕ}
    (hcost : ∀ H s, cost H s ≤ N) (h : NewtonCG.IsMinEigOracle ν meo cost ε δ N M) :
    Procedure2 ν meo ε δ M :=
  procedure2_iff.2 ((NewtonCG.isMinEigOracle_iff_of_cost_le hcost).1 h)

end Oracle

/-! ### The minimum eigenvalue oracle via randomized Lanczos -/

section Lanczos

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open MeasureTheory.Measure

/-- **Lemma 2** of [royer2020newton]. Let $H$ be a symmetric operator on $E$ of dimension
$n \ge 1$ with $\|H\| \le M$, $\varepsilon > 0$, $\delta \in (0, 1)$, and let $b$ be uniformly
distributed on the unit sphere. Run the Lanczos method from $b$ for $k$ iterations, where
$$k \ge \min\Big\{n, 1 + \Big\lceil \frac12 \ln(2.75 n/\delta^2) \sqrt{\frac{M}{\varepsilon}}
  \Big\rceil\Big\}. \tag{9}$$
Let $\xi$ be the smallest Ritz value after $k$ iterations, the minimum of $z^\top H z$ over the
unit vectors $z$ of the $k$-dimensional Krylov subspace. Then $\xi$ is attained at a unit vector
$v$ of that subspace, $v^\top H v = \xi$, and with probability at least $1 - \delta$,
$$v^\top H v \le \lambda_{\min}(H) + \frac{\varepsilon}{2}.$$

**Reading.** "$k$ iterations" is the $k$-dimensional Krylov subspace `Krylov.subspace H b k`,
so $\xi$ = `Lanczos.minRitz H b k` is $\xi_{\min}(H, b, k - 1)$ in the indexing of (42);
$\delta \in (0, 1)$, and "with probability at least $1 - \delta$" means that the outer measure
of the set of $b$ with $\xi > \lambda_{\min}(H) + \varepsilon/2$ under
`MeasureTheory.Measure.uniformSphere E` is at most $\delta$.

The proof specializes `Lanczos.measure_minRitz_gt_le` and `Lanczos.exists_minRitz_eq`. -/
theorem lemma_2 {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {M ε δ : ℝ} (hHM : ‖H‖ ≤ M)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hn : 0 < finrank ℝ E) {k : ℕ}
    (hk : min (finrank ℝ E) (1 + ⌈1 / 2 * log (2.75 * finrank ℝ E / δ ^ 2) * √(M / ε)⌉₊) ≤ k) :
    (∀ b : Metric.sphere (0 : E) 1, ∃ v ∈ Krylov.subspace (H : E →ₗ[ℝ] E) b k,
        ‖v‖ = 1 ∧ ⟪H v, v⟫ = Lanczos.minRitz H b k) ∧
      uniformSphere E {b | (⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) + ε / 2 <
        Lanczos.minRitz H b k} ≤ ENNReal.ofReal δ := by
  refine ⟨fun b => ?_, Lanczos.measure_minRitz_gt_le hH hHM hε hδ0 hδ1 hk⟩
  have hb : (b : E) ≠ 0 := by
    intro h
    have := b.2
    rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at this
    exact zero_ne_one this
  have hk0 : 0 < k := lt_of_lt_of_le (lt_min hn (by omega)) hk
  exact Lanczos.exists_minRitz_eq hb hk0

/-- **Section 3.2** of [royer2020newton]: by Lemma 2, the Lanczos method implements Procedure 2.
Let $E$ have dimension $n$, $\varepsilon > 0$, $\delta \in (0, 1)$ and $M \in \mathbb{R}$, and let
$k$ satisfy (9). Run the Lanczos method for $k$ iterations from $b$ uniformly distributed on the
unit sphere, and return a unit vector $v$ with $v^\top H v$ equal to the smallest Ritz value if
that value is at most $-\varepsilon/2$, and the certificate otherwise. This is a minimum
eigenvalue oracle (Procedure 2) for operators with $\|H\| \le M$; counting its $k$
matrix-vector products, the certificate is false or more than $k$ products are used with
probability at most $\delta$ (`NewtonCG.IsMinEigOracle` with cost $k$).

The procedure is `NewtonCG.lanczosOracle ε k`. The proof specializes
`NewtonCG.isMinEigOracle_lanczosOracle`. -/
theorem lemma_2_procedure2 {M ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) {k : ℕ}
    (hk : min (finrank ℝ E) (1 + ⌈1 / 2 * log (2.75 * finrank ℝ E / δ ^ 2) * √(M / ε)⌉₊) ≤ k) :
    Procedure2 (uniformSphere E) (NewtonCG.lanczosOracle ε k) ε δ M ∧
      NewtonCG.IsMinEigOracle (uniformSphere E) (NewtonCG.lanczosOracle ε k) (fun _ _ => k) ε δ k
        M :=
  ⟨procedure2_of_isMinEigOracle (fun _ _ => le_rfl)
    (NewtonCG.isMinEigOracle_lanczosOracle (M := M) hε hδ0 hδ1 hk),
    NewtonCG.isMinEigOracle_lanczosOracle (M := M) hε hδ0 hδ1 hk⟩

/-- **Theorem 1** of [royer2020newton]. Let $H$ be a symmetric operator on $E$ of dimension $n$
with $\|H\| \le M$, $\varepsilon > 0$ and $\delta \in (0, 1)$, and apply CG to
$$\Big(H + \frac{\varepsilon}{2} I\Big) d = b,$$
with $b$ uniformly distributed on the unit sphere, for $k$ iterations with $k$ as in (9).

* If $\lambda_{\min}(H) < -\varepsilon$, then with probability at least $1 - \delta$ CG meets,
  within the $k$ iterations, a direction $p_j \ne 0$ with
  $p_j^\top (H + \frac{\varepsilon}{2} I) p_j \le 0$ (while the earlier directions have positive
  curvature), and $p_j^\top H p_j \le -\frac{\varepsilon}{2}\|p_j\|^2$.
* Returning $v = p_j/\|p_j\|$ in that case and the certificate otherwise is a minimum
  eigenvalue oracle (Procedure 2) for operators with $\|H\| \le M$, using at most $k$
  matrix-vector products.

**Reading.** The second sentence of the source, "$\lambda_{\min}(H) \ge -\varepsilon$ with
probability at least $1 - \delta$", is about a deterministic $H$; it is read as the first item: if
$\lambda_{\min}(H) < -\varepsilon$, CG runs the $k$ iterations without meeting nonpositive
curvature with probability at most $\delta$. "With probability" bounds outer measures under
`MeasureTheory.Measure.uniformSphere E`.

The detection event is `CG.DetectsNegCurvature`, the oracle `NewtonCG.cgOracle ε k` and its
cost `NewtonCG.cgCost ε k`. The proof specializes `CG.measure_not_detect_le` and
`NewtonCG.isMinEigOracle_cgOracle`; Corollary 3 (`RoyerONeillWright.corollary_3_a`) states the
first item for Algorithm 4. -/
theorem theorem_1 {M ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) {k : ℕ}
    (hk : min (finrank ℝ E) (1 + ⌈1 / 2 * log (2.75 * finrank ℝ E / δ ^ 2) * √(M / ε)⌉₊) ≤ k) :
    (∀ {H : E →L[ℝ] E}, (H : E →ₗ[ℝ] E).IsSymmetric → ‖H‖ ≤ M →
      (⨅ y : {y : E // y ≠ 0}, H.rayleighQuotient y) < -ε →
      uniformSphere E {b | ¬CG.DetectsNegCurvature H ε (b : E) k} ≤ ENNReal.ofReal δ) ∧
    Procedure2 (uniformSphere E) (NewtonCG.cgOracle ε k) ε δ M ∧
    ∀ (H : E →L[ℝ] E) b, NewtonCG.cgCost ε k H b ≤ k :=
  ⟨fun hH hHM hneg => CG.measure_not_detect_le hH hHM hε hδ0 hδ1 hneg hk,
    procedure2_of_isMinEigOracle (NewtonCG.cgCost_le ε k)
      (NewtonCG.isMinEigOracle_cgOracle (M := M) hε hδ0 hδ1 hk),
    NewtonCG.cgCost_le ε k⟩

end Lanczos

/-! ### The damped Newton-CG method -/

section Algorithm3

variable [CompleteSpace E] {S : Type*}

/-- **Algorithm 3** of [royer2020newton] (damped Newton-CG). Let $f : E \to \mathbb{R}$, let $P$
collect the parameters $\varepsilon_g, \varepsilon_H > 0$, $\theta, \zeta \in (0, 1)$, $\eta > 0$
and the bound $M \ge 0$ passed to Algorithm 1, let `meo` be a minimum eigenvalue oracle with
seeds in $S$, $x_0 \in E$ and $\omega = (\omega_k)$ a sequence of seeds. At iteration $k$:

* if $\|\nabla f(x_k)\| > \varepsilon_g$, call Algorithm 1 with $H = \nabla^2 f(x_k)$,
  $g = \nabla f(x_k)$, $\varepsilon = \varepsilon_H$, $\zeta$ and $M$; for d_type = SOL take
  $d_k = d$, and for d_type = NC take
  $$d_k = -\operatorname{sgn}(d^\top g)\,\frac{|d^\top H d|}{\|d\|^2}\,\frac{d}{\|d\|};$$
* otherwise call the oracle with seed $\omega_k$; if it returns $v$, take $d_k$ as above with $v$
  in place of $d$, and if it returns the certificate, terminate with $x_k$;
* set $x_{k+1} = x_k + \theta^{j_k} d_k$, where $j_k$ is the least $j \ge 0$ with
  $$f(x_k + \theta^j d_k) < f(x_k) - \frac{\eta}{6}\theta^{3j}\|d_k\|^3. \tag{10}$$

The value at $k$ is `some x_k` while the method runs and `none` after it has terminated; the
termination at iteration $k$ is `NewtonCG.TerminatesAt`. The direction is `NewtonCG.direction`,
the rescaling `NewtonCG.ncScale`, the step `NewtonCG.step` and $j_k$
`LineSearch.cubicBacktrackingIndex`; it is `NewtonCG.run f P meo x₀ ω`.

**Reading.** In the rescaling, $\operatorname{sgn}(0) = 1$: with $\operatorname{sgn}(0) = 0$ the
step would vanish when $d \perp g$, and the line search could not terminate. The method is
driven by the sequence of oracle seeds. -/
noncomputable def algorithm_3 (f : E → ℝ) (P : NewtonCG.Params)
    (meo : (E →L[ℝ] E) → S → Option E) (x₀ : E) (ω : ℕ → S) : ℕ → Option E :=
  NewtonCG.run f P meo x₀ ω

/-- One iteration of Algorithm 3 of [royer2020newton]: $x_{k+1} = y$ if and only if $x_k = x$,
the direction $d_k$ at $x$ with seed $\omega_k$ is defined and $y = x + \theta^{j_k} d_k$, with
$j_k$ the backtracking index of (10). -/
theorem algorithm_3_succ_eq_some_iff {f : E → ℝ} {P : NewtonCG.Params}
    {meo : (E →L[ℝ] E) → S → Option E} {x₀ : E} {ω : ℕ → S} {k : ℕ} {y : E} :
    algorithm_3 f P meo x₀ ω (k + 1) = some y ↔
      ∃ x d, algorithm_3 f P meo x₀ ω k = some x ∧ NewtonCG.direction f P meo x (ω k) = some d ∧
        y = x + P.θ ^ LineSearch.cubicBacktrackingIndex f P.η P.θ x d • d := by
  simp only [algorithm_3, NewtonCG.run_succ_eq_some_iff, NewtonCG.step_def, eq_comm (a := y)]

/-- The direction of Algorithm 3 of [royer2020newton]: for $\|\nabla f(x)\| > \varepsilon_g$ it
is the output of Algorithm 1, rescaled for d_type = NC (`NewtonCG.cappedDirection`); otherwise it
is the rescaled output of the oracle, or the certificate (`none`). -/
theorem algorithm_3_direction {f : E → ℝ} {P : NewtonCG.Params}
    {meo : (E →L[ℝ] E) → S → Option E} {x : E} {s : S} :
    NewtonCG.direction f P meo x s =
      if P.εg < ‖gradient f x‖ then
        some (if (algorithm_1 (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ
            P.M₀).1 = .SOL then
          (algorithm_1 (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀).2
        else NewtonCG.ncScale (Optimization.hessianOperator f x) (gradient f x)
          (algorithm_1 (Optimization.hessianOperator f x) (gradient f x) P.εH P.ζ P.M₀).2)
      else (meo (Optimization.hessianOperator f x) s).map
        (NewtonCG.ncScale (Optimization.hessianOperator f x) (gradient f x)) := by
  simp only [NewtonCG.direction, NewtonCG.cappedDirection, algorithm_1_fst_eq_SOL_iff,
    algorithm_1_snd]

end Algorithm3

end RoyerONeillWright
