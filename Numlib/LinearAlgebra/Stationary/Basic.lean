/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Numlib.Analysis.Normed.Algebra.SpectralRadius
import Numlib.Analysis.Normed.Module.NormEquivalence
import Numlib.Analysis.Normed.Ring.Inverse

/-!
# Stationary iterations

Let $E$ be a normed space over a nontrivially normed field, let $G \colon E \to E$ be a continuous
linear map and let $f \in E$. The **stationary iteration** with iteration operator $G$ and constant
term $f$ is $x_{k+1} = G x_k + f$. If $x^*$ is a fixed point, $G x^* + f = x^*$, then the errors
satisfy $x_k - x^* = G^k (x_0 - x^*)$, and every convergence statement of this module follows from
this identity. The iteration converges for all data if and only if the spectral radius satisfies
$\rho(G) < 1$ ([saad2003iterative], Theorem 4.1; [kress1998numerical], Theorem 4.1). The direction
from $\rho(G) < 1$ to convergence holds in every complex Banach space, and the converse is proved in
finite dimension. In the contraction case $\|G\| < 1$ there are a priori and a posteriori error
bounds ([kress1998numerical], Theorem 3.48; [han2009theoretical], §5.2.2).

The spectral radius is also the sharp asymptotic convergence factor. For every starting error $d_0$,
the limit superior of $(\|G^k d_0\| / \|d_0\|)^{1/k}$ is at most $\rho(G)$, and in finite dimension
an eigenvector for an eigenvalue of maximal modulus attains this bound. The module also gives the
increments $x_{k+1} - x_k = G^k (x_1 - x_0)$ and the closed form $x_k = G^k x_0 + \sum_{j<k} G^j f$;
the convergence factor $\|G^m\|$, the average convergence factor $\|G^m\|^{1/m}$ and the average
convergence rate $R_m(G) = -\frac{1}{m} \log \|G^m\|$ of [quarteroni2000numerical], Definition 4.2,
with Gelfand's formula read as $\|G^m\|^{1/m} \to \rho(G)$ and $R_m(G) \to R(G) = -\log \rho(G)$
([quarteroni2000numerical], (4.5)); and the iteration $x_{k+1} = G x_k + f_k$ with a step-dependent
forcing term, which is the form of a stationary iteration run in finite precision, with its error
decomposition ([quarteroni2000numerical], §4.2.4).

## Main definitions

* `Stationary.step`: the affine step $x \mapsto G x + f$.
* `Stationary.forcedIterate`: the sequence $x_{k+1} = G x_k + f_k$ with a step-dependent forcing
  term.
* `Stationary.convergenceFactor`: the convergence factor $\|G^m\|$ after $m$ steps.
* `Stationary.averageConvergenceFactor`: the average convergence factor $\|G^m\|^{1/m}$.
* `Stationary.averageConvergenceRate`: the average convergence rate
  $R_m(G) = -\frac{1}{m} \log \|G^m\|$.
* `Stationary.asymptoticConvergenceRate`: the asymptotic convergence rate $R(G) = -\log \rho(G)$.

## Main results

* `Stationary.step_iterate_sub`: the error propagation identity $x_k - x^* = G^k (x_0 - x^*)$.
* `Stationary.norm_iterate_sub_le` and `Stationary.norm_iterate_sub_le'`: the a priori and the a
  posteriori error bounds for $\|G\| < 1$.
* `Stationary.step_iterate_succ_sub`: the increments satisfy $x_{k+1} - x_k = G^k (x_1 - x_0)$.
* `Stationary.step_iterate_eq_pow_add_sum`: the closed form $x_k = G^k x_0 + \sum_{j<k} G^j f$.
* `Stationary.sub_forcedIterate_eq`: the error decomposition of a perturbed stationary iteration.
* `Stationary.tendsto_of_spectralRadius_lt_one`: in a complex Banach space, $\rho(G) < 1$ implies
  convergence to $(1 - G)^{-1} f$ from every $x_0$.
* `Stationary.forall_tendsto_iff_spectralRadius_lt_one`: in finite dimension, the iteration
  converges for all $f$ and $x_0$ if and only if $\rho(G) < 1$.
* `Stationary.limsup_norm_pow_apply_rpow_le_spectralRadius` and
  `Stationary.exists_limsup_norm_pow_apply_rpow_eq_spectralRadius`: $\rho(G)$ is the sharp
  asymptotic convergence factor.
* `Stationary.tendsto_averageConvergenceFactor`: Gelfand's formula $\|G^m\|^{1/m} \to \rho(G)$.
* `Stationary.tendsto_averageConvergenceRate`: $R_m(G) \to R(G)$ when $\rho(G) \neq 0$.

## Implementation notes

* The spectral results are stated for operators on a complex normed space, because the spectral
  radius must be the complex one. A real matrix reaches them through `Matrix.complexify` and
  `Matrix.toEuclideanCLM`.
* The spectral radius `spectralRadius ℂ G` is an extended nonnegative real. Statements that compare
  it with real numbers use its real value.
* At $m = 0$ the average convergence factor is $1$ and the average convergence rate is $0$. Because
  `Real.log 0 = 0`, the average convergence rate is $0$ when $G^m = 0$, and the asymptotic
  convergence rate is $0$ when $\rho(G) = 0$, for example for a nilpotent $G$. The source has
  $+\infty$ in both cases.
-/

open Filter Topology

namespace Stationary

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The **affine step** with iteration operator $G$ and constant term $f$ is the map
$x \mapsto G x + f$. Its iterates from $x_0$, $x_{k+1} = G x_k + f$, form the stationary
iteration.

The $k$-th iterate is `(Stationary.step G f)^[k] x₀`. -/
def step (G : E →L[𝕜] E) (f : E) (x : E) : E := G x + f

/-- For a continuous linear map $G$ on a normed space and every $k \in \mathbb{N}$,
$\|G^k\| \le \|G\|^k$.

The case $k = 0$ is included. There `NormOneClass` is not available, because the space may be
the zero space. -/
theorem _root_.ContinuousLinearMap.norm_pow_le_pow_norm (G : E →L[𝕜] E) (k : ℕ) :
    ‖G ^ k‖ ≤ ‖G‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

variable (G : E →L[𝕜] E) (f : E)

/-- The **error propagation identity**. Let $x^* \in E$ satisfy $G x^* + f = x^*$. Then for every
$x_0 \in E$ and every $k \in \mathbb{N}$, the iterates of the stationary iteration satisfy
$$x_k - x^* = G^k (x_0 - x^*).$$

Every convergence statement of this module follows from this identity. -/
theorem step_iterate_sub {x' : E} (hfix : G x' + f = x') (x₀ : E) (k : ℕ) :
    (step G f)^[k] x₀ - x' = (G ^ k) (x₀ - x') := by
  have hf : f - x' = -G x' := by rw [eq_sub_of_add_eq' hfix]; abel
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp, ← ih, step, map_sub,
      add_sub_assoc, hf, ← sub_eq_add_neg]

/-- A vector $x$ is a fixed point of the affine step, $G x + f = x$, if and only if $(1 - G) x = f$.
-/
theorem step_fixed_iff (x : E) : step G f x = x ↔ (1 - G) x = f := by
  rw [step, sub_apply, one_apply_eq_self, sub_eq_iff_eq_add, eq_comm, add_comm f]

/-- The contraction case. If $\|G\| < 1$, then the affine step $x \mapsto G x + f$ is a contraction
with Lipschitz constant $\|G\|$. This is the setting of [kress1998numerical], Theorem 3.48, and
of [han2009theoretical], §5.2.2.

The conclusion is Mathlib's `ContractingWith`, with the constant $\|G\|$ as a nonnegative real
number. -/
theorem contractingWith (hG : ‖G‖ < 1) :
    ContractingWith ⟨‖G‖, norm_nonneg _⟩ (step G f) := by
  refine ⟨by exact_mod_cast hG, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  simp only [step, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
  exact G.le_opNorm _

/-- If $\|G\| < 1$ and $G x^* + f = x^*$, then $\|x_0 - x^*\| \le \|x_1 - x_0\| / (1 - \|G\|)$ with
$x_1 = G x_0 + f$; this one-step estimate gives both the a priori and the a posteriori bound. -/
private theorem norm_sub_fixed_le (hG : ‖G‖ < 1) {x' : E} (hfix : G x' + f = x') (x₀ : E) :
    ‖x₀ - x'‖ ≤ ‖step G f x₀ - x₀‖ / (1 - ‖G‖) := by
  have h1 : step G f x₀ - x' = G (x₀ - x') := by
    simpa using step_iterate_sub G f hfix x₀ 1
  have h2 : ‖x₀ - x'‖ ≤ ‖step G f x₀ - x₀‖ + ‖G‖ * ‖x₀ - x'‖ :=
    calc ‖x₀ - x'‖ = ‖x₀ - step G f x₀ + (step G f x₀ - x')‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x₀ - step G f x₀‖ + ‖step G f x₀ - x'‖ := norm_add_le _ _
      _ ≤ ‖step G f x₀ - x₀‖ + ‖G‖ * ‖x₀ - x'‖ := by
          rw [norm_sub_rev, h1]; gcongr; exact G.le_opNorm _
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- The **a priori bound**. Let $\|G\| < 1$ and let $x^* \in E$ satisfy $G x^* + f = x^*$. Then for
every $x_0 \in E$ and every $k \in \mathbb{N}$,
$$\|x_k - x^*\| \le \frac{\|G\|^k}{1 - \|G\|} \, \|x_1 - x_0\|.$$
-/
theorem norm_iterate_sub_le (hG : ‖G‖ < 1) {x' : E} (hfix : G x' + f = x')
    (x₀ : E) (k : ℕ) :
    ‖(step G f)^[k] x₀ - x'‖ ≤ ‖G‖ ^ k / (1 - ‖G‖) * ‖step G f x₀ - x₀‖ := by
  rw [step_iterate_sub G f hfix]
  calc ‖(G ^ k) (x₀ - x')‖ ≤ ‖G ^ k‖ * ‖x₀ - x'‖ := (G ^ k).le_opNorm _
    _ ≤ ‖G‖ ^ k * (‖step G f x₀ - x₀‖ / (1 - ‖G‖)) := by
        gcongr
        · exact G.norm_pow_le_pow_norm k
        · exact norm_sub_fixed_le G f hG hfix x₀
    _ = ‖G‖ ^ k / (1 - ‖G‖) * ‖step G f x₀ - x₀‖ := by ring

/-- The **a posteriori bound**. Let $\|G\| < 1$ and let $x^* \in E$ satisfy $G x^* + f = x^*$. Then
for every $x_0 \in E$ and every $k \in \mathbb{N}$,
$$\|x_{k+1} - x^*\| \le \frac{\|G\|}{1 - \|G\|} \, \|x_{k+1} - x_k\|.$$
-/
theorem norm_iterate_sub_le' (hG : ‖G‖ < 1) {x' : E} (hfix : G x' + f = x')
    (x₀ : E) (k : ℕ) :
    ‖(step G f)^[k + 1] x₀ - x'‖ ≤
      ‖G‖ / (1 - ‖G‖) * ‖(step G f)^[k + 1] x₀ - (step G f)^[k] x₀‖ := by
  set y := (step G f)^[k] x₀ with hy
  rw [Function.iterate_succ_apply']
  have h1 : step G f y - x' = G (y - x') := by simpa using step_iterate_sub G f hfix y 1
  calc ‖step G f y - x'‖ = ‖G (y - x')‖ := by rw [h1]
    _ ≤ ‖G‖ * ‖y - x'‖ := G.le_opNorm _
    _ ≤ ‖G‖ * (‖step G f y - y‖ / (1 - ‖G‖)) := by
        gcongr
        exact norm_sub_fixed_le G f hG hfix y
    _ = ‖G‖ / (1 - ‖G‖) * ‖step G f y - y‖ := by ring

/-- Let $x^* \in E$ satisfy $G x^* + f = x^*$. Then for every $x_0 \in E$ and every
$k \in \mathbb{N}$,
$$\|x_k - x^*\| \le \|G^k\| \, \|x_0 - x^*\|.$$

So $\|G^k\|$ bounds the error reduction $\|e_k\| / \|e_0\|$ after $k$ steps. For this reason
[quarteroni2000numerical], Definition 4.2 and §4.6, calls $\|G^k\|$ the convergence factor after
$k$ steps. -/
theorem norm_step_iterate_sub_le {x' : E} (hfix : G x' + f = x') (x₀ : E) (k : ℕ) :
    ‖(step G f)^[k] x₀ - x'‖ ≤ ‖G ^ k‖ * ‖x₀ - x'‖ := by
  rw [step_iterate_sub G f hfix]
  exact (G ^ k).le_opNorm _

/-- The **increment recursion**. For every $x_0 \in E$ and every $k \in \mathbb{N}$, the iterates of
the stationary iteration satisfy
$$x_{k+1} - x_k = G^k (x_1 - x_0).$$
So consecutive increments satisfy $x_{k+1} - x_k = G (x_k - x_{k-1})$. No fixed point is needed.

This makes the increments a computable substitute for the error. For their norms $\delta_k$ it
gives $\delta_{k+1} \le \|G\| \delta_k$, as in [quarteroni2000numerical], §4.6.1. -/
theorem step_iterate_succ_sub (x₀ : E) (k : ℕ) :
    (step G f)^[k + 1] x₀ - (step G f)^[k] x₀ = (G ^ k) (step G f x₀ - x₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (step G f)^[k + 1 + 1] x₀ = step G f ((step G f)^[k + 1] x₀) :=
      Function.iterate_succ_apply' _ _ _
    have h2 : (step G f)^[k + 1] x₀ = step G f ((step G f)^[k] x₀) :=
      Function.iterate_succ_apply' _ _ _
    rw [h1, pow_succ', mul_apply_eq_comp, ← ih, h2]
    simp only [step]
    rw [add_sub_add_right_eq_sub, map_sub]

/-- The **closed form of the stationary iteration**. For every $x_0 \in E$ and every
$k \in \mathbb{N}$,
$$x_k = G^k x_0 + \sum_{j=0}^{k-1} G^j f.$$
In particular, $k$ steps from $x_0 = 0$ give the truncated Neumann series $\sum_{j<k} G^j f$.

This turns $m$ inner sweeps of a stationary method started from $0$ into one composite step, as
in [quarteroni2000numerical], Exercise 7.1 and the Newton–SOR step (7.8). -/
theorem step_iterate_eq_pow_add_sum (x₀ : E) (k : ℕ) :
    (step G f)^[k] x₀ = (G ^ k) x₀ + ∑ j ∈ Finset.range k, (G ^ j) f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, step, map_add, map_sum, Finset.sum_range_succ', pow_zero,
      one_apply_eq_self, ← mul_apply_eq_comp, ← pow_succ']
    simp only [← mul_apply_eq_comp, ← pow_succ']
    abel

/-! ### The iteration with a step-dependent forcing term -/

/-- Let $(f_k)_{k \in \mathbb{N}}$ be a sequence in $E$ and let $x_0 \in E$. The **forced
iteration** is the sequence that starts at $x_0$ and satisfies $x_{k+1} = G x_k + f_k$.

This is the form of a stationary iteration run in finite precision: the perturbed iteration
$P \hat x_{k+1} = N \hat x_k + b - \zeta_k$ of [quarteroni2000numerical], (4.20), is the case
$f_k = P^{-1} b - P^{-1} \zeta_k$. It is also the form of a stationary iteration with a variable
right-hand side. The case of a constant forcing term is `Stationary.step`
(`Stationary.forcedIterate_const`). -/
noncomputable def forcedIterate (f : ℕ → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => G (forcedIterate f x₀ k) + f k

/-- The forced iteration starts at $x_0$. -/
@[simp]
theorem forcedIterate_zero (f : ℕ → E) (x₀ : E) : forcedIterate G f x₀ 0 = x₀ := rfl

/-- One step of the forced iteration: $x_{k+1} = G x_k + f_k$. -/
theorem forcedIterate_succ (f : ℕ → E) (x₀ : E) (k : ℕ) :
    forcedIterate G f x₀ (k + 1) = G (forcedIterate G f x₀ k) + f k := rfl

/-- If $f_k = f$ for every $k$, then for every $k \in \mathbb{N}$ the $k$-th term of the forced
iteration from $x_0$ is the $k$-th iterate of the affine step $x \mapsto G x + f$ from $x_0$. -/
theorem forcedIterate_const (x₀ : E) (k : ℕ) :
    forcedIterate G (fun _ => f) x₀ k = (step G f)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [forcedIterate_succ, ih, Function.iterate_succ_apply', step]

/-- The **discrete variation-of-constants formula**. For every sequence $(f_k)$ in $E$, every
$x_0 \in E$ and every $k \in \mathbb{N}$, the forced iteration satisfies
$$x_k = G^k x_0 + \sum_{j=0}^{k-1} G^j f_{k-1-j}.$$
This is the display for $\hat x^{(k+1)}$ in [quarteroni2000numerical], §4.2.4. -/
theorem forcedIterate_eq (f : ℕ → E) (x₀ : E) (k : ℕ) :
    forcedIterate G f x₀ k = (G ^ k) x₀ + ∑ j ∈ Finset.range k, (G ^ j) (f (k - 1 - j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : ∑ j ∈ Finset.range k, (G ^ (j + 1)) (f (k + 1 - 1 - (j + 1)))
        = ∑ j ∈ Finset.range k, G ((G ^ j) (f (k - 1 - j))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', mul_apply_eq_comp, show k + 1 - 1 - (j + 1) = k - 1 - j by omega]
    rw [forcedIterate_succ, ih, map_add, map_sum, Finset.sum_range_succ', hs, pow_zero,
      one_apply_eq_self, Nat.add_sub_cancel, Nat.sub_zero, pow_succ', mul_apply_eq_comp, add_assoc]

/-- The **error of a perturbed stationary iteration**. Let $x^* \in E$ satisfy $G x^* + f = x^*$,
let $(\zeta_k)$ be a sequence in $E$, and let $\hat x_k$ be the forced iteration from $x_0$ with
the forcing terms $f - \zeta_k$, so that $\hat x_{k+1} = G \hat x_k + f - \zeta_k$. Then for
every $k \in \mathbb{N}$,
$$x^* - \hat x_{k+1} = G^{k+1} (x^* - x_0) + \sum_{j=0}^{k} G^j \zeta_{k-j}.$$
This is the error decomposition of [quarteroni2000numerical], §4.2.4.

The first term is the error in exact arithmetic (`Stationary.step_iterate_sub`), and the second
term is the propagated perturbation. If $\|G\| < 1$ and $\|\zeta_j\| \le \varepsilon$ for every
$j$, the second term has norm at most $\varepsilon / (1 - \|G\|)$. -/
theorem sub_forcedIterate_eq {x' : E} (hfix : G x' + f = x') (ζ : ℕ → E) (x₀ : E) (k : ℕ) :
    x' - forcedIterate G (fun j => f - ζ j) x₀ (k + 1) =
      (G ^ (k + 1)) (x' - x₀) + ∑ j ∈ Finset.range (k + 1), (G ^ j) (ζ (k - j)) := by
  induction k with
  | zero =>
    simp only [forcedIterate_succ, forcedIterate_zero, zero_add, pow_one, Finset.sum_range_one,
      pow_zero, one_apply_eq_self, Nat.sub_self]
    rw [map_sub]
    have : x' = G x' + f := hfix.symm
    conv_lhs => rw [this]
    abel
  | succ k ih =>
    have hsub : ∀ j ∈ Finset.range (k + 1),
        (G ^ (j + 1)) (ζ (k + 1 - (j + 1))) = G ((G ^ j) (ζ (k - j))) := by
      intro j _
      rw [pow_succ', mul_apply_eq_comp, Nat.add_sub_add_right]
    rw [forcedIterate_succ, Finset.sum_range_succ', pow_zero, one_apply_eq_self, Nat.sub_zero,
      Finset.sum_congr rfl hsub, ← map_sum, pow_succ' G (k + 1), mul_apply_eq_comp, ← add_assoc,
      ← map_add, ← ih, map_sub]
    have : x' = G x' + f := hfix.symm
    conv_lhs => rw [this]
    abel

/-! ### Convergence factors and rates -/

/-- The **convergence factor** after $m$ steps is $\|G^m\|$ ([quarteroni2000numerical], Definition
4.2 (1)). It is the worst-case reduction of the error over $m$ steps:
$\|x_m - x^*\| \le \|G^m\| \, \|x_0 - x^*\|$ (`Stationary.norm_step_iterate_sub_le`).

For a matrix $G$ that acts on `EuclideanSpace` through `Matrix.toEuclideanCLM`, it is the
$\ell^2$ operator norm of $G^m$ (`Matrix.l2_opNorm_eq_norm_toEuclideanLin`). -/
noncomputable def convergenceFactor (m : ℕ) : ℝ := ‖G ^ m‖

/-- The **average convergence factor** after $m$ steps is $\|G^m\|^{1/m}$
([quarteroni2000numerical], Definition 4.2 (2)).

At $m = 0$ the exponent $1/m$ is $0$ in Lean, so the value is $\|1\|^0 = 1$. -/
noncomputable def averageConvergenceFactor (m : ℕ) : ℝ := ‖G ^ m‖ ^ (1 / m : ℝ)

/-- The **average convergence rate** after $m$ steps is
$$R_m(G) = -\frac{1}{m} \log \|G^m\|$$
([quarteroni2000numerical], Definition 4.2 (3)).

Because `Real.log 0 = 0`, the value is $0$ when $G^m = 0$, where the source has $+\infty$.
Statements about the rate therefore assume $\rho(G) \neq 0$. At $m = 0$ the value is $0$. -/
noncomputable def averageConvergenceRate (m : ℕ) : ℝ := -(1 / m : ℝ) * Real.log ‖G ^ m‖

/-- The average convergence factor after $m$ steps is the convergence factor after $m$ steps raised
to the power $1/m$. -/
theorem averageConvergenceFactor_eq (m : ℕ) :
    averageConvergenceFactor G m = convergenceFactor G m ^ (1 / m : ℝ) := rfl

/-- The average convergence rate after $m$ steps is $-\frac{1}{m}$ times the logarithm of the
convergence factor after $m$ steps. -/
theorem averageConvergenceRate_eq (m : ℕ) :
    averageConvergenceRate G m = -(1 / m : ℝ) * Real.log (convergenceFactor G m) := rfl

/-- For $m \neq 0$, the average convergence rate is minus the logarithm of the average convergence
factor:
$$R_m(G) = -\log \bigl(\|G^m\|^{1/m}\bigr).$$
This holds also when $\|G^m\| = 0$, where both sides are $0$. -/
theorem averageConvergenceRate_eq_neg_log {m : ℕ} (hm : m ≠ 0) :
    averageConvergenceRate G m = -Real.log (averageConvergenceFactor G m) := by
  rw [averageConvergenceRate, averageConvergenceFactor]
  rcases (norm_nonneg (G ^ m)).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero, mul_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 hm)),
      Real.log_zero, neg_zero]
  · rw [Real.log_rpow h0, neg_mul]

section Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Let $F$ be a complex Banach space and let $G$ be a continuous linear operator on $F$ with
spectral radius $\rho(G) < 1$. Then $1 - G$ is invertible. By `Stationary.step_fixed_iff`, the
stationary iteration $x \mapsto G x + f$ therefore has the unique fixed point $(1 - G)^{-1} f$.

The Banach-algebra form `isUnit_one_sub_of_spectralRadius_lt_one` assumes `NormOneClass`. The
algebra `F →L[ℂ] F` satisfies it only for a nonzero space $F$; on the zero space every operator
is invertible. -/
theorem isUnit_one_sub_of_spectralRadius_lt_one [CompleteSpace F] (G : F →L[ℂ] F)
    (hG : spectralRadius ℂ G < 1) : IsUnit (1 - G) := by
  rcases subsingleton_or_nontrivial F with _ | _
  · exact isUnit_of_subsingleton _
  · exact _root_.isUnit_one_sub_of_spectralRadius_lt_one hG

/-- Let $F$ be a complex Banach space, let $G$ be a continuous linear operator on $F$ with spectral
radius $\rho(G) < 1$, and let $f, x_0 \in F$. Then the iterates $x_{k+1} = G x_k + f$ converge
to $(1 - G)^{-1} f$. This is the direction from $\rho(G) < 1$ to convergence of
[saad2003iterative], Theorem 4.1, in an arbitrary complex Banach space.

The limit is `Ring.inverse (1 - G) f`. -/
theorem tendsto_of_spectralRadius_lt_one [CompleteSpace F] (G : F →L[ℂ] F)
    (hG : spectralRadius ℂ G < 1) (f x₀ : F) :
    Tendsto (fun k => (step G f)^[k] x₀) atTop (𝓝 (Ring.inverse (1 - G) f)) := by
  rcases subsingleton_or_nontrivial F with _ | _
  · simp only [fun k => Subsingleton.elim ((step G f)^[k] x₀) (Ring.inverse (1 - G) f)]
    exact tendsto_const_nhds
  · have hu : IsUnit ((1 : F →L[ℂ] F) - G) := isUnit_one_sub_of_spectralRadius_lt_one G hG
    have hfix : G (Ring.inverse (1 - G) f) + f = Ring.inverse (1 - G) f := by
      refine (step_fixed_iff G f _).mpr ?_
      rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
    have hpow : Tendsto (fun k => (G : F →L[ℂ] F) ^ k) atTop (𝓝 0) :=
      (spectralRadius_lt_one_iff_tendsto_pow G).mp hG
    rw [← tendsto_sub_nhds_zero_iff]
    simp only [step_iterate_sub G f hfix]
    refine squeeze_zero_norm (fun k => (G ^ k).le_opNorm _) ?_
    simpa using hpow.norm.mul_const ‖x₀ - Ring.inverse (1 - G) f‖

/-- Let $F$ be a finite-dimensional complex normed space and let $G$ be a linear operator on $F$. If
$G^k x_0 \to 0$ for every $x_0 \in F$, then the spectral radius satisfies $\rho(G) < 1$. This is
the direction from convergence to $\rho(G) < 1$ of [saad2003iterative], Theorem 4.1, in finite
dimension. -/
theorem spectralRadius_lt_one_of_forall_tendsto [FiniteDimensional ℂ F] (G : F →L[ℂ] F)
    (h : ∀ x₀, Tendsto (fun k => (G ^ k) x₀) atTop (𝓝 0)) : spectralRadius ℂ G < 1 := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  rcases subsingleton_or_nontrivial F with _ | _
  · simp
  · refine (spectralRadius_lt_one_iff_tendsto_pow G).mpr ?_
    -- In finite dimension, evaluation at a basis is a closed embedding, so pointwise
    -- convergence of `G ^ k` upgrades to convergence in the operator norm.
    set b := Module.finBasis ℂ F with hb
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : (F →L[ℂ] F) →ₗ[ℂ] (Fin (Module.finrank ℂ F) → F),
        ∀ T i, Φ T i = T (b i) :=
      ⟨{ toFun := fun T i => T (b i)
         map_add' := fun T S => by funext i; simp
         map_smul' := fun c T => by funext i; simp }, fun _ _ => rfl⟩
    have hinj : Function.Injective Φ := by
      intro T S hTS
      refine ContinuousLinearMap.coe_injective (b.ext fun i => ?_)
      have hi := congrFun hTS i
      rwa [hΦ, hΦ] at hi
    have hemb : Topology.IsEmbedding Φ :=
      (LinearMap.isClosedEmbedding_of_injective (f := Φ)
        (LinearMap.ker_eq_bot.mpr hinj)).isEmbedding
    rw [hemb.tendsto_nhds_iff, map_zero, tendsto_pi_nhds]
    intro i
    simpa [Function.comp_def, hΦ] using h (b i)

/-- Let $F$ be a finite-dimensional complex normed space and let $G$ be a linear operator on $F$.
The stationary iteration $x_{k+1} = G x_k + f$ converges for every $f \in F$ and every
$x_0 \in F$ if and only if the spectral radius satisfies $\rho(G) < 1$. This is
[saad2003iterative], Theorem 4.1, as an equivalence.

Convergence means that the sequence of iterates has a limit in $F$; the limit is not specified. -/
theorem forall_tendsto_iff_spectralRadius_lt_one [FiniteDimensional ℂ F] (G : F →L[ℂ] F) :
    (∀ f x₀, ∃ x, Tendsto (fun k => (step G f)^[k] x₀) atTop (𝓝 x)) ↔
      spectralRadius ℂ G < 1 := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  constructor
  · intro hconv
    -- the limit of the iteration is a fixed point, so `1 - G` is onto, hence injective
    have hfixed : ∀ f : F, ∃ x, step G f x = x := by
      intro f
      obtain ⟨x, hx⟩ := hconv f 0
      have hcont : Continuous (step G f) := G.continuous.add continuous_const
      refine ⟨x, tendsto_nhds_unique ?_ (hx.comp (Filter.tendsto_add_atTop_nat 1))⟩
      simpa only [Function.iterate_succ_apply', Function.comp_def] using (hcont.tendsto x).comp hx
    have hsurj : Function.Surjective (((1 : F →L[ℂ] F) - G : F →L[ℂ] F) : F →ₗ[ℂ] F) := fun f =>
      (hfixed f).imp fun x hx => (step_fixed_iff G f x).mp hx
    have hinj : Function.Injective (((1 : F →L[ℂ] F) - G : F →L[ℂ] F) : F →ₗ[ℂ] F) :=
      LinearMap.injective_iff_surjective.mpr hsurj
    refine spectralRadius_lt_one_of_forall_tendsto G fun x₀ => ?_
    obtain ⟨x, hx⟩ := hconv 0 x₀
    have hfix0 : G (0 : F) + (0 : F) = 0 := by simp
    have hiter : ∀ k, (step G (0 : F))^[k] x₀ = (G ^ k) x₀ := fun k => by
      simpa using step_iterate_sub G (0 : F) hfix0 x₀ k
    have hcont : Continuous (step G (0 : F)) := G.continuous.add continuous_const
    have hxfix : step G (0 : F) x = x := by
      refine tendsto_nhds_unique ?_ (hx.comp (Filter.tendsto_add_atTop_nat 1))
      simpa only [Function.iterate_succ_apply', Function.comp_def] using (hcont.tendsto x).comp hx
    have hx0 : x = 0 := hinj (by simpa using (step_fixed_iff G (0 : F) x).mp hxfix)
    simpa only [hiter, hx0] using hx
  · exact fun hG f x₀ => ⟨_, tendsto_of_spectralRadius_lt_one G hG f x₀⟩

/-- **Geometric convergence.** Let $F$ be a complex Banach space, let $G$ be a continuous linear
operator on $F$, let $r \ge 0$ be a real number with $\rho(G) < r$, let $f \in F$, and let
$x^* \in F$ satisfy $G x^* + f = x^*$. Then there is a constant $C$ such that for every
$x_0 \in F$ and every $k \in \mathbb{N}$,
$$\|x_k - x^*\| \le C r^k \|x_0 - x^*\|.$$
-/
theorem exists_norm_iterate_sub_le [CompleteSpace F] (G : F →L[ℂ] F) {r : NNReal}
    (hr : spectralRadius ℂ G < r) (f : F) {x' : F} (hfix : G x' + f = x') :
    ∃ C : ℝ, ∀ x₀ k, ‖(step G f)^[k] x₀ - x'‖ ≤ C * (r : ℝ) ^ k * ‖x₀ - x'‖ := by
  rcases subsingleton_or_nontrivial F with _ | _
  · exact ⟨0, fun x₀ k => by simp [Subsingleton.elim ((step G f)^[k] x₀) x']⟩
  · obtain ⟨C, hC0, hC⟩ := exists_norm_pow_le_of_spectralRadius_lt G hr
    refine ⟨C, fun x₀ k => ?_⟩
    rw [step_iterate_sub G f hfix]
    calc ‖(G ^ k) (x₀ - x')‖ ≤ ‖G ^ k‖ * ‖x₀ - x'‖ := (G ^ k).le_opNorm _
      _ ≤ C * (r : ℝ) ^ k * ‖x₀ - x'‖ := by gcongr; exact hC k

/-- Let $F$ be a complex Banach space, let $G$ be a continuous linear operator on $F$, and let
$d_0 \in F$. Then
$$\limsup_{k \to \infty} \left( \frac{\|G^k d_0\|}{\|d_0\|} \right)^{1/k} \le \rho(G).$$
So every starting error decays asymptotically at least as fast as $\rho(G)^k$.

The proof uses the geometric bound $\|G^k\| \le C r^k$ for each $r > \rho(G)$, which gives
$(\|G^k d_0\| / \|d_0\|)^{1/k} \le C^{1/k} r \to r$. The bound is attained
(`Stationary.exists_limsup_norm_pow_apply_rpow_eq_spectralRadius`), so $\rho(G)$ is the sharp
asymptotic convergence factor of the stationary iteration. For $d_0 = 0$ the quotient is $0$ in
Lean, and the right-hand side is the real value of the spectral radius. -/
theorem limsup_norm_pow_apply_rpow_le_spectralRadius [CompleteSpace F] (G : F →L[ℂ] F) (d₀ : F) :
    limsup (fun k : ℕ => (‖(G ^ k) d₀‖ / ‖d₀‖) ^ (1 / k : ℝ)) atTop
      ≤ (spectralRadius ℂ G).toReal := by
  have hnn : ∀ k : ℕ, 0 ≤ (‖(G ^ k) d₀‖ / ‖d₀‖) ^ (1 / k : ℝ) :=
    fun k => Real.rpow_nonneg (by positivity) _
  have hcob : IsCoboundedUnder (· ≤ ·) atTop
      fun k : ℕ => (‖(G ^ k) d₀‖ / ‖d₀‖) ^ (1 / k : ℝ) :=
    ⟨0, fun a ha => by
      obtain ⟨k, hk⟩ := (Filter.eventually_map.mp ha).exists
      exact (hnn k).trans hk⟩
  have hρtop : spectralRadius ℂ G ≠ ⊤ := by
    rcases subsingleton_or_nontrivial F with hF | hF
    · simp
    · exact ((spectralRadius_le_eNorm ℂ G).trans_lt eNorm_lt_top).ne
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  have hc0 : (0 : ℝ) < c := lt_of_le_of_lt ENNReal.toReal_nonneg hc
  obtain ⟨r, hρr, hrc⟩ : ∃ r : NNReal, spectralRadius ℂ G < r ∧ (r : ENNReal) < ENNReal.ofReal c :=
    ENNReal.lt_iff_exists_nnreal_btwn.mp (by
      rw [← ENNReal.ofReal_toReal hρtop]
      exact (ENNReal.ofReal_lt_ofReal_iff hc0).mpr hc)
  have hrc' : (r : ℝ) < c := by
    simpa using (ENNReal.lt_ofReal_iff_toReal_lt (a := (r : ENNReal)) (by simp)).mp hrc
  obtain ⟨C, hC0, hC⟩ := exists_norm_pow_le_of_spectralRadius_lt G hρr
  have hC1 : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbound : ∀ k : ℕ, 1 ≤ k →
      (‖(G ^ k) d₀‖ / ‖d₀‖) ^ (1 / k : ℝ) ≤ max C 1 ^ (1 / k : ℝ) * r := by
    intro k hk
    have h1 : ‖(G ^ k) d₀‖ / ‖d₀‖ ≤ max C 1 * (r : ℝ) ^ k := by
      rcases eq_or_ne d₀ 0 with rfl | hd
      · simp only [map_zero, norm_zero, zero_div]
        positivity
      · rw [div_le_iff₀ (norm_pos_iff.mpr hd)]
        calc ‖(G ^ k) d₀‖ ≤ ‖G ^ k‖ * ‖d₀‖ := (G ^ k).le_opNorm _
          _ ≤ max C 1 * (r : ℝ) ^ k * ‖d₀‖ := by
              gcongr
              exact (hC k).trans (by gcongr; exact le_max_left _ _)
    calc (‖(G ^ k) d₀‖ / ‖d₀‖) ^ (1 / k : ℝ)
        ≤ (max C 1 * (r : ℝ) ^ k) ^ (1 / k : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = max C 1 ^ (1 / k : ℝ) * ((r : ℝ) ^ k) ^ (1 / k : ℝ) :=
          Real.mul_rpow hC1.le (by positivity)
      _ = max C 1 ^ (1 / k : ℝ) * r := by
          rw [one_div, Real.pow_rpow_inv_natCast r.coe_nonneg (by omega)]
  have hlim : Tendsto (fun k : ℕ => max C 1 ^ (1 / k : ℝ) * (r : ℝ)) atTop (𝓝 ((1 : ℝ) * r)) :=
    (tendsto_const_rpow_one_div_natCast hC1).mul_const _
  refine Filter.limsup_le_of_le hcob ?_
  filter_upwards [eventually_ge_atTop 1,
    hlim.eventually_lt_const (by rw [one_mul]; exact hrc')] with k hk1 hk2
  exact (hbound k hk1).trans hk2.le

/-- The **sharp convergence factor of a stationary iteration**. Let $F$ be a nonzero
finite-dimensional complex normed space and let $G$ be a linear operator on $F$. Then there is
$d_0 \neq 0$ in $F$ with
$$\limsup_{k \to \infty} \left( \frac{\|G^k d_0\|}{\|d_0\|} \right)^{1/k} = \rho(G).$$

An eigenvector for an eigenvalue of maximal modulus is such a $d_0$. Together with
`Stationary.limsup_norm_pow_apply_rpow_le_spectralRadius`, this says that the spectral radius is
the worst-case asymptotic convergence factor of the iteration. -/
theorem exists_limsup_norm_pow_apply_rpow_eq_spectralRadius [FiniteDimensional ℂ F] [Nontrivial F]
    (G : F →L[ℂ] F) :
    ∃ d₀ : F, d₀ ≠ 0 ∧
      limsup (fun k : ℕ => (‖(G ^ k) d₀‖ / ‖d₀‖) ^ (1 / k : ℝ)) atTop
        = (spectralRadius ℂ G).toReal := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨μ, hμ, hμρ⟩ := spectrum.exists_eNorm_eq_spectralRadius G
  rw [ContinuousLinearMap.spectrum_eq] at hμ
  obtain ⟨d₀, hd, hd0⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ).exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hd
  have hd' : G d₀ = μ • d₀ := hd
  refine ⟨d₀, hd0, ?_⟩
  have hpow : ∀ k : ℕ, (G ^ k) d₀ = μ ^ k • d₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' G, mul_apply_eq_comp, ih, map_smul, hd', smul_smul, ← pow_succ]
  have hconst : ∀ᶠ k : ℕ in atTop, (‖(G ^ k) d₀‖ / ‖d₀‖) ^ (1 / k : ℝ) = ‖μ‖ := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [hpow, norm_smul, norm_pow, mul_div_assoc, div_self (norm_ne_zero_iff.mpr hd0), mul_one,
      one_div, Real.pow_rpow_inv_natCast (norm_nonneg μ) (by omega)]
  rw [Filter.limsup_congr (v := fun _ : ℕ => ‖μ‖) hconst, limsup_const, ← hμρ]
  simp

/-- The **asymptotic convergence rate** of a continuous linear operator $G$ on a complex normed
space is
$$R(G) = -\log \rho(G)$$
([quarteroni2000numerical], (4.5)).

It is defined over $\mathbb{C}$ because the spectral radius must be the complex one. A real
matrix reaches it through `Matrix.complexify` and `Matrix.toEuclideanCLM`. Because
`Real.log 0 = 0`, the value is $0$ when $\rho(G) = 0$, for example for a nilpotent $G$, where
the source has $+\infty$. -/
noncomputable def asymptoticConvergenceRate (G : F →L[ℂ] F) : ℝ :=
  -Real.log (spectralRadius ℂ G).toReal

/-- **Gelfand's formula** for the average convergence factor. Let $G$ be a continuous linear
operator on a complex Banach space. Then
$$\|G^m\|^{1/m} \to \rho(G) \quad (m \to \infty)$$
([quarteroni2000numerical], Property 1.13 and the sentence after Definition 4.2). So the
spectral radius is the asymptotic convergence factor.

On the zero space both sides are $0$. -/
theorem tendsto_averageConvergenceFactor [CompleteSpace F] (G : F →L[ℂ] F) :
    Tendsto (averageConvergenceFactor G) atTop (𝓝 (spectralRadius ℂ G).toReal) :=
  spectrum.pow_norm_pow_one_div_tendsto_nhds_toReal_spectralRadius G

/-- Let $G$ be a continuous linear operator on a complex Banach space with $\rho(G) \neq 0$. Then
the average convergence rate tends to the asymptotic one:
$$R_m(G) \to R(G) = -\log \rho(G) \quad (m \to \infty)$$
([quarteroni2000numerical], (4.5)).

The proof composes Gelfand's formula with the continuity of $\log$ at the positive limit. -/
theorem tendsto_averageConvergenceRate [CompleteSpace F] (G : F →L[ℂ] F)
    (hρ : spectralRadius ℂ G ≠ 0) :
    Tendsto (averageConvergenceRate G) atTop (𝓝 (asymptoticConvergenceRate G)) := by
  have hρ' : 0 < (spectralRadius ℂ G).toReal :=
    ENNReal.toReal_pos hρ (spectrum.spectralRadius_ne_top G)
  refine (((Real.continuousAt_log hρ'.ne').tendsto.comp
    (tendsto_averageConvergenceFactor G)).neg).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  exact (averageConvergenceRate_eq_neg_log G hm).symm

end Complex

end Stationary
