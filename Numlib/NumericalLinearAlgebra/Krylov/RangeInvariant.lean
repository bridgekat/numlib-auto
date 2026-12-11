/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Numlib.NumericalLinearAlgebra.Krylov.Subspace
import Numlib.NumericalLinearAlgebra.Projection.Basic

/-!
# Range-invariant Krylov subspaces and the norm of minimal-residual iterates

Let $A$ be a symmetric operator on a finite-dimensional inner product space $E$ and $b \in E$. For
a least-squares problem $\min \|Ax - b\|$ that may be inconsistent, MINRES-QLP and MR-II search in
a Krylov subspace contained in $\operatorname{range} A$: $\mathcal{K}_t(A, b)$ when
$b \in \operatorname{range} A$ and $\mathcal{K}_t(A, Ab)$ otherwise. This is the
**range-invariant Krylov subspace** of Definition 3.15 of [liu2021convergence]. On such a subspace
$K$ the operator $A$ is injective, because $\operatorname{range} A = (\ker A)^\perp$, so the
minimal-residual iterate over $K$ is unique and is the least-norm one, as in (3.7) of
[liu2021convergence].

This file defines that subspace and bounds the norms of the minimal-residual iterates from
$x_0 = 0$ over it. If $a \|v\| \le \|Av\|$ for $v \in \operatorname{range} A$, then every iterate
satisfies $\|x_t\| \le \|P_{\operatorname{range} A}\, b\| / a \le \|b\| / a$; with
$a = 1 / \|A^\dagger\|$ this is $\|x_t\| \le \|A^\dagger\| \|b\|$.

## Main definitions

* `Krylov.rangeInvariantSubspace A b t`: $\mathcal{K}_t(A, b)$ if $b \in \operatorname{range} A$,
  and $\mathcal{K}_t(A, Ab)$ otherwise.

## Main results

* `Krylov.rangeInvariantSubspace_le_range`: the range-invariant Krylov subspace lies in
  $\operatorname{range} A$.
* `Krylov.IsMinResidual.norm_le_of_rangeInvariant` and
  `Krylov.IsMinResidual.norm_le_starProjection_of_rangeInvariant`: if $A$ is symmetric and
  $a \|v\| \le \|Av\|$ on $\operatorname{range} A$ with $a > 0$, then every minimal-residual
  iterate from $0$ over the range-invariant subspace has
  $\|x\| \le \|P_{\operatorname{range} A}\, b\| / a \le \|b\| / a$.

## Implementation notes

* Lemma 3.14 of [liu2021convergence] claims the finer bound
  $\|x_t\| \le \|b\| / a + \|P_{R_2} b\| / \mu$ when $\operatorname{range} A = R_1 \oplus R_2$
  orthogonally with $A$-invariant $R_i$, $\|Av\| \ge a \|v\|$ on $R_1$ and
  $\|Av\| \ge \mu \|v\|$ on $R_2$. It is not formalized. Its printed proof decouples the problem
  along $R_1$ and $R_2$ (Lemma 3.12), which fails for Krylov subspaces: for
  $A = \operatorname{diag}(1, 2)$, $b = (1, 1)$, $t = 1$ and the coordinate projections, the
  minimizer over $\operatorname{span}\{b\}$ is $(3/5, 3/5)$, while the decoupled problems give
  $(1, 1/2)$. The decoupling holds when the projections map the trial space into itself
  (`IsMinResidual.iff_of_orthogonal_split`). When $\mu \ge a$, in particular when $R_2 = 0$, the
  bound follows from `Krylov.IsMinResidual.norm_le_of_rangeInvariant`.
* `Krylov.rangeInvariantSubspace` is defined for any endomorphism of a module over a commutative
  ring; the case split on $b \in \operatorname{range} A$ is classical.
* A minimal-residual iterate from $0$ over $K$ is `IsMinResidual A b 0 K x`.
-/

namespace Krylov

section Ring

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

open Classical in
/-- The **range-invariant Krylov subspace** of Definition 3.15 of [liu2021convergence]. Let $A$ be
an endomorphism of $M$, $b \in M$ and $t \in \mathbb{N}$. It is
$$\begin{cases} \mathcal{K}_t(A, b) & \text{if } b \in \operatorname{range} A, \\
  \mathcal{K}_t(A, Ab) & \text{otherwise,} \end{cases}$$
where $\mathcal{K}_t$ is `Krylov.subspace`, the span of the first $t$ Krylov vectors. -/
noncomputable def rangeInvariantSubspace (A : Module.End R M) (b : M) (t : ℕ) : Submodule R M :=
  if b ∈ LinearMap.range A then subspace A b t else subspace A (A b) t

variable {A : Module.End R M} {b : M}

/-- If $b \in \operatorname{range} A$, the range-invariant Krylov subspace is
$\mathcal{K}_t(A, b)$. -/
theorem rangeInvariantSubspace_of_mem (hb : b ∈ LinearMap.range A) (t : ℕ) :
    rangeInvariantSubspace A b t = subspace A b t := by
  classical
  simp [rangeInvariantSubspace, hb]

/-- If $b \notin \operatorname{range} A$, the range-invariant Krylov subspace is
$\mathcal{K}_t(A, Ab)$. -/
theorem rangeInvariantSubspace_of_notMem (hb : b ∉ LinearMap.range A) (t : ℕ) :
    rangeInvariantSubspace A b t = subspace A (A b) t := by
  classical
  simp [rangeInvariantSubspace, hb]

/-- If $v \in \operatorname{range} A$, then $\mathcal{K}_t(A, v) \le \operatorname{range} A$
for every $t$. -/
theorem subspace_le_range {v : M} (hv : v ∈ LinearMap.range A) (t : ℕ) :
    subspace A v t ≤ LinearMap.range A := by
  refine (subspace_le_fullSubspace A v t).trans (fullSubspace_le_of_mem_invtSubmodule A v ?_ hv)
  exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem A).2
    fun x _ => LinearMap.mem_range_self A x

/-- The range-invariant Krylov subspace lies in the range:
`Krylov.rangeInvariantSubspace A b t ≤ LinearMap.range A` for every $t$.

For a symmetric operator on a finite-dimensional inner product space,
$\operatorname{range} A = (\ker A)^\perp$, so $A$ is injective on the subspace, and a
minimal-residual iterate from $0$ over it is unique and has the least norm among the minimizers. -/
theorem rangeInvariantSubspace_le_range (A : Module.End R M) (b : M) (t : ℕ) :
    rangeInvariantSubspace A b t ≤ LinearMap.range A := by
  by_cases hb : b ∈ LinearMap.range A
  · rw [rangeInvariantSubspace_of_mem hb]
    exact subspace_le_range hb t
  · rw [rangeInvariantSubspace_of_notMem hb]
    exact subspace_le_range (LinearMap.mem_range_self A b) t

end Ring

section InnerProduct

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {A : E →ₗ[𝕜] E} {b x : E}

/-- Let $A$ be a symmetric operator on a finite-dimensional inner product space $E$, let $a > 0$
with $a \|v\| \le \|Av\|$ for all $v \in \operatorname{range} A$, and let $x$ satisfy the
minimal-residual condition for $(A, b, 0, K)$ with $K$ = `Krylov.rangeInvariantSubspace A b t`.
Then
$$\|x\| \le \frac{\|P_{\operatorname{range} A}\, b\|}{a} .$$

The iterate $x$ lies in $\operatorname{range} A = (\ker A)^\perp$, and it is also a
minimal-residual iterate for the right-hand side $P_{\operatorname{range} A}\, b$, so
`IsMinResidual.norm_le_of_le_orthogonal_ker` applies with $c = 1/a$. -/
theorem IsMinResidual.norm_le_starProjection_of_rangeInvariant (hA : A.IsSymmetric) {a : ℝ}
    (ha : 0 < a) (hAa : ∀ v ∈ LinearMap.range A, a * ‖v‖ ≤ ‖A v‖) {t : ℕ}
    (hx : IsMinResidual A b 0 (rangeInvariantSubspace A b t) x) :
    ‖x‖ ≤ ‖(LinearMap.range A).starProjection b‖ / a := by
  have hrange : LinearMap.range A = (LinearMap.ker A)ᗮ := by
    rw [← hA.orthogonal_range, Submodule.orthogonal_orthogonal]
  have hK := rangeInvariantSubspace_le_range A b t
  have hP : IsMinResidual A ((LinearMap.range A).starProjection b) 0
      (rangeInvariantSubspace A b t) x := by
    refine (IsMinResidual.iff_of_sub_mem_orthogonal ?_).1 hx
    refine Submodule.orthogonal_le (Submodule.map_le_iff_le_comap.2 fun v _ => ?_)
      ((LinearMap.range A).sub_starProjection_mem_orthogonal b)
    exact LinearMap.mem_range_self A v
  have hc : ∀ v ∈ (LinearMap.ker A)ᗮ, ‖v‖ ≤ a⁻¹ * ‖A v‖ := by
    intro v hv
    rw [← hrange] at hv
    rw [inv_mul_eq_div, le_div_iff₀ ha, mul_comm]
    exact hAa v hv
  have h1 := hP.norm_le_of_le_orthogonal_ker (hrange ▸ hK) (inv_nonneg.2 ha.le) hc
  rwa [← div_eq_inv_mul] at h1

/-- **Norm of minimal-residual iterates over the range-invariant subspace.** Let $A$ be a
symmetric operator on a finite-dimensional inner product space $E$, let $a > 0$ with
$$a \|v\| \le \|Av\| \quad \text{for all } v \in \operatorname{range} A ,$$
let $b \in E$, $t \in \mathbb{N}$, and let $x$ satisfy the minimal-residual condition for
$(A, b, 0, K)$ with $K$ = `Krylov.rangeInvariantSubspace A b t`. Then
$$\|x\| \le \frac{\|b\|}{a} .$$
This gives Lemma 3.14 of [liu2021convergence] in the acute case, where $R_2 = 0$.

The finer bound $\|x\| \le \|P_{\operatorname{range} A}\, b\| / a$ is
`Krylov.IsMinResidual.norm_le_starProjection_of_rangeInvariant`. -/
theorem IsMinResidual.norm_le_of_rangeInvariant (hA : A.IsSymmetric) {a : ℝ} (ha : 0 < a)
    (hAa : ∀ v ∈ LinearMap.range A, a * ‖v‖ ≤ ‖A v‖) {t : ℕ}
    (hx : IsMinResidual A b 0 (rangeInvariantSubspace A b t) x) :
    ‖x‖ ≤ ‖b‖ / a :=
  (norm_le_starProjection_of_rangeInvariant hA ha hAa hx).trans
    (div_le_div_of_nonneg_right ((LinearMap.range A).norm_starProjection_apply_le b) ha.le)

end InnerProduct

end Krylov
