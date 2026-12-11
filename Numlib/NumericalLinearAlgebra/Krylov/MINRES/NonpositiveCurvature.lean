/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Spectrum
import Numlib.NumericalLinearAlgebra.Krylov.IterateSpec
import Numlib.NumericalLinearAlgebra.Krylov.LanczosTridiag
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Hermitian

/-!
# Nonpositive curvature detection in MINRES

Let $A$ be a symmetric operator on an inner product space $E$ over $\mathbb{K} = \mathbb{R}$ or
$\mathbb{C}$, let $b \in E$, and let $x_k$ be the minimal-residual iterates for $Ax = b$ from
$x_0 = 0$, with residuals $r_k = b - A x_k$. A *nonpositive curvature (NPC) direction* is a vector
$z \neq 0$ with $\operatorname{Re} \langle z, A z \rangle \le 0$. This file proves that MINRES
detects such directions as soon as the Krylov space contains one ([liu2022minres], §3.1 and
Lemma A.1):

* the residual is $A$-orthogonal to the Krylov space, $\langle z, A r_k \rangle = 0$ for
  $z \in \mathcal{K}_k$, and the residuals are mutually $A$-orthogonal,
  $\langle r_i, A r_j \rangle = 0$ for $i \neq j$ ((3.1a)–(3.1b) of [liu2022minres]);
* if $\operatorname{Re} \langle r_i, A r_i \rangle > 0$ for all $i < \ell$, then the residuals
  $r_0, \dots, r_{\ell-1}$ span $\mathcal{K}_\ell(A, b)$, and $A$ is positive definite on
  $\mathcal{K}_\ell(A, b)$ (the core of Theorem 3.3 of [liu2022minres]);
* in the algorithm, $\langle r_{k-1}, A r_{k-1}\rangle = -\phi_{k-1}^2 c_{k-1}\gamma^{(1)}_k$ for
  $1 \le k \le g$, where $g$ is the grade of $b$ ((3.1c)). So the *NPC condition*
  $0 \le c_{k-1}\gamma^{(1)}_k$ ((3.3)) holds exactly when $r_{k-1}$ is an NPC direction, and the
  NPC condition fails at the steps $1, \dots, k$ exactly when the Lanczos matrix $T_k$ is positive
  definite, for $k \le g$ (Theorem 3.3);
* if $A$ is positive semidefinite, the NPC condition can only hold at $k = g$, and it holds there
  if and only if $b \notin \operatorname{range} A$, in which case $r_{g-1}$ has zero curvature
  and $T_g$ is singular (Lemma 3.4); if the grade equals the number of
  distinct eigenvalues of $A$ and $A$ is not positive semidefinite, the NPC condition holds at some
  $k \le g$ (Theorem 3.5);
* before the NPC condition is detected, the scalars of the recurrence have a fixed sign pattern:
  $c_i$, $\gamma^{(1)}_i$ and $\tau_i$ have the sign $(-1)^{i+1}$, and $\alpha_i$, $\beta_i$,
  $\gamma^{(2)}_i$, $\delta^{(2)}_i$, $\epsilon_i$ are positive where defined (Lemma A.1).

## Main definitions

* `MINRES.NonposCurvatureCondition`: the NPC condition (3.3), $0 \le c_{k-1}\gamma^{(1)}_k$.
* `MINRES.PosCurvaturePrefix`: the NPC condition has not been detected in the first $k$
  iterations, $c_{i-1}\gamma^{(1)}_i < 0$ for $1 \le i \le k$.

## Main results

* `Krylov.IsMinResidualIterate.inner_apply_residual_eq_zero`: $\langle z, A r_m \rangle = 0$ for
  every $z \in \mathcal{K}_m(A, r_0)$.
* `Krylov.IsMinResidualIterate.inner_residual_apply_residual_eq_zero`: $\langle r_i, A r_j \rangle
  = 0$ for $i \neq j$.
* `Krylov.IsMinResidualIterate.linearIndependent_residual`: positive curvature of
  $r_0, \dots, r_{\ell-1}$ makes them linearly independent.
* `Krylov.IsMinResidualIterate.span_residual_eq`: positive curvature of $r_0, \dots, r_{\ell-1}$
  makes them a spanning family of $\mathcal{K}_\ell(A, b)$.
* `Krylov.IsMinResidualIterate.re_inner_apply_pos_of_mem_subspace`: positive curvature of
  $r_0, \dots, r_{\ell-1}$ gives $\operatorname{Re} \langle z, A z \rangle > 0$ for every nonzero
  $z \in \mathcal{K}_\ell(A, b)$.
* `Krylov.IsMinResidualIterate.re_inner_residual_apply_residual_nonpos_of_isLeast`: the residual
  $r_{\ell-1}$ is a nonpositive curvature direction at the first $\ell$ for which
  $\mathcal{K}_\ell(A, b)$ contains one.
* `MINRES.inner_residual_apply_residual_eq`: (3.1c),
  $\langle r_{k-1}, A r_{k-1}\rangle = -\phi_{k-1}^2 c_{k-1}\gamma^{(1)}_k$ for $1 \le k \le g$.
* `MINRES.nonposCurvatureCondition_iff`: for $1 \le k \le g$, the NPC condition holds at $k$ if
  and only if $r_{k-1}$ has nonpositive curvature (Remark 3.2).
* `MINRES.posCurvaturePrefix_iff_inner_apply_pos`, `MINRES.posCurvaturePrefix_iff_posDef`: for
  $k \le g$, no detection in the first $k$ iterations is equivalent to positive definiteness of
  $A$ on $\mathcal{K}_k(A, b)$ and to $T_k \succ 0$.
* `MINRES.exists_nonposCurvatureCondition_of_not_posDef`,
  `MINRES.nonposCurvatureCondition_of_isLeast`: if $T_\ell \not\succ 0$, the NPC condition holds at
  some $k \le \ell$, and at the first $k$ with $T_k \not\succ 0$ (Theorem 3.3).
* `MINRES.posCurvaturePrefix_of_isPositive`, `MINRES.posCurvaturePrefix_grade_iff_mem_range`,
  `MINRES.nonposCurvatureCondition_grade_of_not_mem_range`,
  `Lanczos.det_tridiag_grade_eq_zero_of_not_mem_range`: Lemma 3.4.
* `MINRES.exists_nonposCurvatureCondition_of_grade_eq_card`: Theorem 3.5.
* `MINRES.PosCurvaturePrefix.alpha_pos`, `MINRES.PosCurvaturePrefix.sign_pattern`,
  `MINRES.PosCurvaturePrefix.sign_pattern_mul`, `MINRES.PosCurvaturePrefix.delta2_pos`,
  `MINRES.PosCurvaturePrefix.span_residual_eq`: Lemma A.1.

## Implementation notes

* The results come in two layers. The spec-level results, in the namespace
  `Krylov.IsMinResidualIterate`, are about any family of iterates satisfying
  `Krylov.IsMinResidualIterate`; they need neither the MINRES recurrences nor finite dimension,
  except the last one, which uses that $r_i \neq 0$ below the grade of $b$. Except for the
  $A$-orthogonality, the iterates start at $x_0 = 0$, so that the Krylov spaces are
  $\mathcal{K}_k(A, b)$.
* The algorithm-level results, in the namespace `MINRES`, are about the Lanczos instance of
  `Numlib.NumericalLinearAlgebra.Krylov.MINRES.Hermitian`: `MINRES.iterate`, `MINRES.residual` and
  the real scalars `MINRES.c`, `MINRES.gamma1`, …, with the 1-based indexing of [liu2022minres].
  They assume that `Krylov.fullSubspace A b` is finite-dimensional, and transfer the spec-level
  results through `MINRES.isMinResidualIterate`.
* Over $\mathbb{C}$ the curvature is the real part $\operatorname{Re} \langle z, A z \rangle$,
  which is the whole of $\langle z, A z \rangle$ for symmetric $A$; (3.1c) holds in $\mathbb{K}$
  with the real right side coerced.
* If the NPC condition has not been detected in the first $k$ iterations, then $k \le g$, since
  $\gamma^{(1)}_{g+1} = 0$ (`MINRES.PosCurvaturePrefix.le_grade`). So the lemmas with this
  hypothesis need neither $b \ne 0$ nor $k \le g$. The two forms of Theorem 3.3 are stated
  without the bound $\ell \le g$ of the source; they have content only for $\ell \le g$, since
  beyond the grade both $T_\ell \not\succ 0$ and the NPC condition at $g + 1$ are conventions of
  the recurrence continued past the last iteration.
* (A.1d) is stated with the index ranges of its proof: $\delta^{(2)}_i > 0$ for $i \ge 2$ and
  $\epsilon_i > 0$ for $i \ge 3$, since $\delta^{(2)}_1 = \epsilon_1 = \epsilon_2 = 0$.
-/

open Krylov

namespace Krylov

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : E →ₗ[𝕜] E} {b : E}

/-! ### Spec-level results -/

namespace IsMinResidualIterate

/-- **(3.1a)** of [liu2022minres]. Let $A$ be symmetric, and let $x$ be a minimal-residual iterate
at step $m$ from $x_0$, with residual $r = b - Ax$ and $r_0 = b - A x_0$. Then
$$\langle z, A r \rangle = 0 \quad \text{for every } z \in \mathcal{K}_m(A, r_0).$$
In particular $\langle x_i, A r_k \rangle = 0$ for $i \le k$ when $x_0 = 0$.

The residual is orthogonal to $A \mathcal{K}_m(A, r_0)$
(`Krylov.IsMinResidualIterate.residual_mem_orthogonal`), and
$\langle z, A r \rangle = \langle A z, r \rangle$ by symmetry. -/
theorem inner_apply_residual_eq_zero (hA : A.IsSymmetric) {x₀ x : E} {m : ℕ}
    (hx : IsMinResidualIterate A b x₀ m x) {z : E} (hz : z ∈ subspace A (b - A x₀) m) :
    inner 𝕜 z (A (b - A x)) = 0 := by
  rw [← hA z]
  exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hz)
    hx.residual_mem_orthogonal

/-- **(3.1b)** of [liu2022minres]: the residuals of minimal-residual iterates are $A$-orthogonal.
Let $A$ be symmetric, and let $x_i$ and $x_j$ be minimal-residual iterates at steps $i \neq j$ from
the same $x_0$, with residuals $r_i = b - A x_i$ and $r_j = b - A x_j$. Then
$$\langle r_i, A r_j \rangle = 0.$$

For $i < j$ the residual $r_i$ lies in $\mathcal{K}_{i+1} \subseteq \mathcal{K}_j$, and
`Krylov.IsMinResidualIterate.inner_apply_residual_eq_zero` applies; the case $i > j$ follows by
symmetry. -/
theorem inner_residual_apply_residual_eq_zero (hA : A.IsSymmetric) {x₀ xi xj : E} {i j : ℕ}
    (hij : i ≠ j) (hxi : IsMinResidualIterate A b x₀ i xi)
    (hxj : IsMinResidualIterate A b x₀ j xj) :
    inner 𝕜 (b - A xi) (A (b - A xj)) = 0 := by
  have key : ∀ {i j : ℕ} {xi xj : E}, i < j → IsMinResidualIterate A b x₀ i xi →
      IsMinResidualIterate A b x₀ j xj → inner 𝕜 (b - A xi) (A (b - A xj)) = 0 :=
    fun hlt hxi hxj => hxj.inner_apply_residual_eq_zero hA
      (subspace_mono A (b - A x₀) hlt (residual_mem_subspace_succ hxi.mem))
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key h hxi hxj
  · rw [← hA, ← inner_conj_symm, key h hxj hxi, map_zero]

variable {x : ℕ → E} {ℓ : ℕ}

/-- If the residuals $r_i = b - A x_i$, $i < \ell$, of minimal-residual iterates from $0$ have
positive curvature $\operatorname{Re} \langle r_i, A r_i \rangle > 0$, then they are linearly
independent. -/
theorem linearIndependent_residual (hA : A.IsSymmetric)
    (hx : ∀ i < ℓ, IsMinResidualIterate A b 0 i (x i))
    (hpos : ∀ i < ℓ, 0 < RCLike.re (inner 𝕜 (b - A (x i)) (A (b - A (x i))))) :
    LinearIndependent 𝕜 fun i : Fin ℓ => b - A (x i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun w => inner 𝕜 w (A (b - A (x j)))) hc
  simp only [sum_inner, inner_smul_left, inner_zero_left] at h
  rw [Finset.sum_eq_single j (fun i _ hij => by
      rw [inner_residual_apply_residual_eq_zero hA (fun h => hij (Fin.ext h)) (hx i i.2)
        (hx j j.2), mul_zero])
    (fun h => absurd (Finset.mem_univ j) h)] at h
  have hne : inner 𝕜 (b - A (x j)) (A (b - A (x j))) ≠ 0 := fun h0 => by
    have := hpos j j.2
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  simpa using (mul_eq_zero.1 h).resolve_right hne

/-- Let $A$ be symmetric, and let $x_i$, $i < \ell$, be minimal-residual iterates at step $i$
from $x_0 = 0$, with residuals $r_i = b - A x_i$. If $\operatorname{Re} \langle r_i, A r_i \rangle
> 0$ for every $i < \ell$, then
$$\operatorname{span}\{r_0, \dots, r_{\ell-1}\} = \mathcal{K}_\ell(A, b).$$
This is (A.1e) of [liu2022minres] in a form that needs no recurrence.

The residuals lie in $\mathcal{K}_\ell(A, b)$, they are linearly independent
(`Krylov.IsMinResidualIterate.linearIndependent_residual`), and
$\dim \mathcal{K}_\ell(A, b) \le \ell$. -/
theorem span_residual_eq (hA : A.IsSymmetric)
    (hx : ∀ i < ℓ, IsMinResidualIterate A b 0 i (x i))
    (hpos : ∀ i < ℓ, 0 < RCLike.re (inner 𝕜 (b - A (x i)) (A (b - A (x i))))) :
    Submodule.span 𝕜 (Set.range fun i : Fin ℓ => b - A (x i)) = subspace A b ℓ := by
  have hmem : ∀ i < ℓ, b - A (x i) ∈ subspace A b ℓ := fun i hi => by
    have h := residual_mem_subspace_succ (hx i hi).mem
    rw [map_zero, sub_zero] at h
    exact subspace_mono A b (Nat.succ_le_of_lt hi) h
  refine Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => hmem i i.2)) ?_
  rw [finrank_span_eq_card (linearIndependent_residual hA hx hpos), Fintype.card_fin]
  exact (finrank_range_le_card _).trans (Fintype.card_fin ℓ).le

/-- **Core of Theorem 3.3** of [liu2022minres]. Let $A$ be symmetric, and let $x_i$, $i < \ell$, be
minimal-residual iterates at step $i$ from $x_0 = 0$, with residuals $r_i = b - A x_i$. If
$\operatorname{Re} \langle r_i, A r_i \rangle > 0$ for every $i < \ell$, then
$$\operatorname{Re} \langle z, A z \rangle > 0 \quad \text{for every nonzero }
  z \in \mathcal{K}_\ell(A, b).$$

No bound $\ell \le \operatorname{grade}(A, b)$ and no finite dimension are needed. The residuals
span $\mathcal{K}_\ell(A, b)$ (`Krylov.IsMinResidualIterate.span_residual_eq`) and are
$A$-orthogonal, so $\operatorname{Re} \langle z, A z \rangle = \sum_i |\xi_i|^2
\operatorname{Re} \langle r_i, A r_i \rangle$ for $z = \sum_i \xi_i r_i$. This replaces the case
analysis of the source. -/
theorem re_inner_apply_pos_of_mem_subspace (hA : A.IsSymmetric)
    (hx : ∀ i < ℓ, IsMinResidualIterate A b 0 i (x i))
    (hpos : ∀ i < ℓ, 0 < RCLike.re (inner 𝕜 (b - A (x i)) (A (b - A (x i)))))
    {z : E} (hz : z ∈ subspace A b ℓ) (hz0 : z ≠ 0) :
    0 < RCLike.re (inner 𝕜 z (A z)) := by
  rw [← span_residual_eq hA hx hpos] at hz
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 hz
  have hq : inner 𝕜 (∑ i, c i • (b - A (x i))) (A (∑ i, c i • (b - A (x i)))) =
      ∑ i, ((‖c i‖ ^ 2 : ℝ) : 𝕜) * inner 𝕜 (b - A (x i)) (A (b - A (x i))) := by
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by
        rw [inner_residual_apply_residual_eq_zero hA (fun h => hji (Fin.ext h)) (hx j j.2)
          (hx i i.2), mul_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
    rw [← mul_assoc, RCLike.mul_conj]
    push_cast
    rfl
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hz0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
  rw [hq, map_sum]
  simp only [RCLike.re_ofReal_mul]
  refine Finset.sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (hpos i i.2).le)
    ⟨j, Finset.mem_univ j, mul_pos (pow_pos (norm_pos_iff.2 hj) 2) (hpos j j.2)⟩

/-- **Theorem 3.3** of [liu2022minres], "in particular" part, at the level of the iterates. Let $A$
be symmetric, let $b$ have a finite-dimensional Krylov space, and let $x_i$, $i < \ell$, be
minimal-residual iterates at step $i$ from $x_0 = 0$, with residuals $r_i = b - A x_i$. Suppose
that $\ell$ is the least $k$ such that $\mathcal{K}_k(A, b)$ contains a nonzero $z$ with
$\operatorname{Re} \langle z, A z \rangle \le 0$. Then $r_{\ell-1} \neq 0$ and
$$\operatorname{Re} \langle r_{\ell-1}, A r_{\ell-1} \rangle \le 0,$$
so $r_{\ell-1}$ is a nonpositive curvature direction.

Necessarily $1 \le \ell \le \operatorname{grade}(A, b)$, since $\mathcal{K}_0 = 0$ and the Krylov
spaces stop growing at the grade. For $i < \ell - 1$ the residual $r_i \in \mathcal{K}_{\ell-1}$
is nonzero below the grade, so it has positive curvature, and
`Krylov.IsMinResidualIterate.re_inner_apply_pos_of_mem_subspace` excludes positive curvature of
$r_{\ell-1}$. -/
theorem re_inner_residual_apply_residual_nonpos_of_isLeast (hA : A.IsSymmetric)
    [FiniteDimensional 𝕜 (fullSubspace A b)]
    (hx : ∀ i < ℓ, IsMinResidualIterate A b 0 i (x i))
    (hℓ : IsLeast {k | ∃ z ∈ subspace A b k, z ≠ 0 ∧ RCLike.re (inner 𝕜 z (A z)) ≤ 0} ℓ) :
    b - A (x (ℓ - 1)) ≠ 0 ∧
      RCLike.re (inner 𝕜 (b - A (x (ℓ - 1))) (A (b - A (x (ℓ - 1))))) ≤ 0 := by
  obtain ⟨⟨z, hz, hz0, hzA⟩, hmin⟩ := hℓ
  have hℓ0 : 0 < ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with rfl | h
    · rw [subspace_zero, Submodule.mem_bot] at hz
      exact absurd hz hz0
    · exact h
  have hℓg : ℓ ≤ grade A b := by
    by_contra hlt
    have hle : grade A b ≤ ℓ - 1 := by omega
    have heq : subspace A b (ℓ - 1) = subspace A b ℓ := by
      rw [subspace_eq_of_grade_le A b hle, subspace_eq_of_grade_le A b (m := ℓ) (by omega)]
    have := hmin ⟨z, heq ▸ hz, hz0, hzA⟩
    omega
  have : FiniteDimensional 𝕜 (fullSubspace A (b - A 0)) := by
    rw [map_zero, sub_zero]
    infer_instance
  have hne : ∀ i < ℓ, b - A (x i) ≠ 0 := fun i hi h0 => by
    have hle := grade_le_of_apply_eq (A := A) (b := b) (x₀ := 0) (x := x i) (m := i)
      (hx i hi).mem (sub_eq_zero.1 h0).symm
    rw [map_zero, sub_zero] at hle
    omega
  refine ⟨hne _ (by omega), not_lt.1 fun hpos => ?_⟩
  have hall : ∀ i < ℓ, 0 < RCLike.re (inner 𝕜 (b - A (x i)) (A (b - A (x i)))) := by
    intro i hi
    rcases Nat.lt_or_ge i (ℓ - 1) with h | h
    · have hmem : b - A (x i) ∈ subspace A b (ℓ - 1) := by
        have h' := residual_mem_subspace_succ (hx i hi).mem
        rw [map_zero, sub_zero] at h'
        exact subspace_mono A b (Nat.succ_le_of_lt h) h'
      by_contra hnp
      have := hmin ⟨_, hmem, hne i hi, not_lt.1 hnp⟩
      omega
    · rwa [show i = ℓ - 1 by omega]
  exact absurd hzA (not_le.2 (re_inner_apply_pos_of_mem_subspace hA hx hall hz hz0))

end IsMinResidualIterate

end Krylov

/-! ### The NPC condition -/

namespace MINRES

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : E →ₗ[𝕜] E} {b : E}

variable (A b) in
/-- The **NPC condition** (3.3) of [liu2022minres] at iteration $k$ of MINRES: for a linear operator
$A$ on $E$ and $b \in E$,
$$0 \le c_{k-1}\gamma^{(1)}_k,$$
with the scalars `MINRES.c` and `MINRES.gamma1` of Algorithm 2.1. For $A$ symmetric and
$1 \le k \le g$ it holds exactly when the residual $r_{k-1}$ is a nonpositive curvature direction
(`MINRES.nonposCurvatureCondition_iff`).

The condition is meant for $k \ge 1$. At $k = 0$ the natural-number subtraction gives
$c_0\gamma^{(1)}_0 = 0$, so it holds. -/
def NonposCurvatureCondition (k : ℕ) : Prop :=
  0 ≤ c A b (k - 1) * gamma1 A b k

variable (A b) in
/-- The NPC condition (3.3) of [liu2022minres] **has not been detected in the first $k$ iterations**
of MINRES: for a linear operator $A$ on $E$, $b \in E$ and $k \in \mathbb{N}$,
$$c_{i-1}\gamma^{(1)}_i < 0 \quad \text{for } 1 \le i \le k.$$
This is the standing hypothesis of §3.2 and Appendix A of [liu2022minres] ("as long as the NPC
condition has not been detected"), read up to iteration $k$.

It holds for $k = 0$ (`MINRES.posCurvaturePrefix_zero`), and if it holds at $l$, it holds at
every $k \le l$ (`MINRES.PosCurvaturePrefix.mono`). It implies $k \le g$
(`MINRES.PosCurvaturePrefix.le_grade`). For $A$ symmetric and $k \le g$ it is equivalent to
$T_k \succ 0$ (`MINRES.posCurvaturePrefix_iff_posDef`). -/
def PosCurvaturePrefix (k : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ k → c A b (i - 1) * gamma1 A b i < 0

/-- The NPC condition at $k$ is $0 \le c_{k-1}\gamma^{(1)}_k$. -/
theorem nonposCurvatureCondition_def {k : ℕ} :
    NonposCurvatureCondition A b k ↔ 0 ≤ c A b (k - 1) * gamma1 A b k := Iff.rfl

/-- The NPC condition fails at $k$ if and only if $c_{k-1}\gamma^{(1)}_k < 0$. -/
theorem not_nonposCurvatureCondition_iff {k : ℕ} :
    ¬ NonposCurvatureCondition A b k ↔ c A b (k - 1) * gamma1 A b k < 0 := not_le

/-- `MINRES.PosCurvaturePrefix A b k` says $c_{i-1}\gamma^{(1)}_i < 0$ for $1 \le i \le k$. -/
theorem posCurvaturePrefix_def {k : ℕ} :
    PosCurvaturePrefix A b k ↔ ∀ i, 1 ≤ i → i ≤ k → c A b (i - 1) * gamma1 A b i < 0 := Iff.rfl

/-- The NPC condition has not been detected in the first $k$ iterations if and only if it fails at
every $1 \le i \le k$. -/
theorem posCurvaturePrefix_iff_forall_not {k : ℕ} :
    PosCurvaturePrefix A b k ↔ ∀ i, 1 ≤ i → i ≤ k → ¬ NonposCurvatureCondition A b i := by
  simp only [posCurvaturePrefix_def, not_nonposCurvatureCondition_iff]

/-- The NPC condition has been detected in the first $k$ iterations if and only if it holds at some
$1 \le i \le k$. -/
theorem not_posCurvaturePrefix_iff {k : ℕ} :
    ¬ PosCurvaturePrefix A b k ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ NonposCurvatureCondition A b i := by
  simp only [posCurvaturePrefix_iff_forall_not, not_forall, not_not, exists_prop]

variable (A b) in
/-- Nothing has been detected in the first $0$ iterations. -/
theorem posCurvaturePrefix_zero : PosCurvaturePrefix A b 0 := fun _ _ _ => by omega

/-- If the NPC condition has not been detected in the first $l$ iterations, then neither in the
first $k \le l$. -/
theorem PosCurvaturePrefix.mono {k l : ℕ} (h : PosCurvaturePrefix A b l) (hkl : k ≤ l) :
    PosCurvaturePrefix A b k := fun i h1 hi => h i h1 (hi.trans hkl)

/-- The NPC condition has not been detected in the first $k + 1$ iterations if and only if it has
not been detected in the first $k$ and $c_k\gamma^{(1)}_{k+1} < 0$. -/
theorem posCurvaturePrefix_succ_iff {k : ℕ} :
    PosCurvaturePrefix A b (k + 1) ↔
      PosCurvaturePrefix A b k ∧ c A b k * gamma1 A b (k + 1) < 0 := by
  refine ⟨fun h => ⟨h.mono (Nat.le_succ k), h (k + 1) (by omega) le_rfl⟩,
    fun ⟨h, hk⟩ i h1 hi => ?_⟩
  rcases Nat.lt_or_ge i (k + 1) with hlt | hge
  · exact h i h1 (by omega)
  · obtain rfl : i = k + 1 := by omega
    exact hk

/-- If the NPC condition has not been detected in the first $k$ iterations, it fails at every
$1 \le i \le k$. -/
theorem PosCurvaturePrefix.not_nonposCurvatureCondition {k i : ℕ} (h : PosCurvaturePrefix A b k)
    (hi1 : 1 ≤ i) (hik : i ≤ k) : ¬ NonposCurvatureCondition A b i :=
  not_nonposCurvatureCondition_iff.2 (h i hi1 hik)

/-! ### Beyond the grade -/

variable [FiniteDimensional 𝕜 (fullSubspace A b)]

variable (A b) in
/-- $\alpha_{g+1} = 0$, since $v_{g+1} = 0$. -/
theorem alpha_grade_add_one : alpha A b (grade A b + 1) = 0 := by
  rw [alpha_succ, Lanczos.alpha, Arnoldi.coeff, (Arnoldi.vec_eq_zero_iff A b _).2 le_rfl,
    inner_zero_left, map_zero]

variable (A b) in
/-- $\gamma^{(1)}_{g+1} = 0$, since $\alpha_{g+1} = 0$ and $\delta^{(1)}_{g+1} = 0$. -/
theorem gamma1_grade_add_one : gamma1 A b (grade A b + 1) = 0 := by
  have hδ : delta1 A b (grade A b + 1) = 0 := by
    rcases h : grade A b with _ | n
    · exact qr.delta1_one _ _
    · have := beta_grade_add_one A b
      rw [h] at this
      rw [delta1, qr.delta1_add_two, this, RCLike.ofReal_zero, mul_zero]
  rw [gamma1, qr.gamma1_succ]
  change _ * delta1 A b (grade A b + 1) - _ * alpha A b (grade A b + 1) = 0
  rw [hδ, alpha_grade_add_one]
  simp

variable (A b) in
/-- The NPC condition holds at $g + 1$, where $\gamma^{(1)}_{g+1} = 0$. -/
theorem nonposCurvatureCondition_grade_add_one :
    NonposCurvatureCondition A b (grade A b + 1) := by
  rw [nonposCurvatureCondition_def, gamma1_grade_add_one, mul_zero]

/-- If the NPC condition has not been detected in the first $k$ iterations, then $k \le g$. -/
theorem PosCurvaturePrefix.le_grade {k : ℕ} (h : PosCurvaturePrefix A b k) : k ≤ grade A b := by
  by_contra hk
  exact h.not_nonposCurvatureCondition (by omega) (by omega)
    (nonposCurvatureCondition_grade_add_one A b)

variable (A b) in
/-- The Lanczos matrix $T_{g+1}$ is not positive definite: its last diagonal entry is
$\alpha_{g+1} = 0$. -/
theorem not_posDef_tridiag_grade_add_one :
    ¬ (Lanczos.tridiag A b (grade A b + 1)).PosDef := fun h => by
  have := h.diag_pos (i := Fin.last _)
  simp only [Lanczos.tridiag_apply, ↓reduceIte, Fin.val_last] at this
  rw [← alpha_succ, alpha_grade_add_one] at this
  exact lt_irrefl _ this

/-! ### The curvature of the residuals -/

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
variable (A b) in
/-- $\langle r_k, v_{k+2}\rangle = 0$: the residual $r_k \in \mathcal{K}_{k+1}(A, b)$ is orthogonal
to $v_{k+2}$. -/
theorem inner_residual_v_add_two (k : ℕ) : inner 𝕜 (residual A b k) (v A b (k + 2)) = 0 :=
  Submodule.inner_right_of_mem_orthogonal (residual_mem_subspace A b k)
    (Arnoldi.vec_mem_orthogonal A b (k + 1))

/-- Let $A$ be symmetric and let $b$ have a finite-dimensional full Krylov space with grade $g$.
For $k < g$, $\langle r_k, v_{k+1}\rangle = -\phi_k c_k$. -/
theorem inner_residual_v_succ (hA : A.IsSymmetric) {k : ℕ} (hk : k < grade A b) :
    inner 𝕜 (residual A b k) (v A b (k + 1)) = ((-(phi A b k * c A b k) : ℝ) : 𝕜) := by
  rcases k with _ | j
  · have h0 : residual A b 0 = b := by simp [residual, iterate]
    have key : inner 𝕜 ((beta A b 1 : 𝕜) • v A b 1) (v A b 1) = (beta A b 1 : 𝕜) := by
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K, v_succ,
        Arnoldi.norm_vec_eq_one_of_lt_grade A b hk]
      simp
    rw [← eq_beta_one_smul_v_one A b] at key
    rw [h0, key]
    simp [phi, c]
  · rw [residual_recurrence hA hk.le, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_residual_v_add_two, inner_self_eq_norm_sq_to_K, v_succ,
      Arnoldi.norm_vec_eq_one_of_lt_grade A b hk]
    simp

/-- (3.1c) of [liu2022minres] with the index shifted by one: for $A$ symmetric and $k < g$,
$\langle r_k, A r_k\rangle = -\phi_k^2 c_k\gamma^{(1)}_{k+1}$. -/
theorem inner_residual_apply_residual_eq_of_lt (hA : A.IsSymmetric) {k : ℕ}
    (hk : k < grade A b) :
    inner 𝕜 (residual A b k) (A (residual A b k)) =
      ((-(phi A b k ^ 2 * c A b k * gamma1 A b (k + 1)) : ℝ) : 𝕜) := by
  rw [apply_residual hA hk.le, inner_smul_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_residual_v_succ hA hk, inner_residual_v_add_two]
  push_cast
  ring

/-- **(3.1c)** of [liu2022minres]. Let $A$ be a symmetric operator on $E$ and let $b \in E$ have a
finite-dimensional full Krylov space with grade $g$. For $1 \le k \le g$, the curvature of the
residual $r_{k-1}$ of MINRES is
$$\langle r_{k-1}, A r_{k-1}\rangle = -\phi_{k-1}^2\, c_{k-1}\gamma^{(1)}_k.$$

The identity holds in $\mathbb{K}$, with the real right side coerced; in particular
$\langle r_{k-1}, A r_{k-1}\rangle$ is real. The companion lemmas are
`MINRES.inner_residual_apply_residual_eq_of_lt` (the same identity for $r_k$, $k < g$),
`MINRES.inner_residual_v_succ` ($\langle r_k, v_{k+1}\rangle = -\phi_k c_k$ for $k < g$) and
`MINRES.inner_residual_v_add_two` ($\langle r_k, v_{k+2}\rangle = 0$). The proof combines them with
$A r_{k-1} = \phi_{k-1}(\gamma^{(1)}_k v_k + \delta^{(1)}_{k+1} v_{k+1})$
(`MINRES.apply_residual`). -/
theorem inner_residual_apply_residual_eq (hA : A.IsSymmetric) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ grade A b) :
    inner 𝕜 (residual A b (k - 1)) (A (residual A b (k - 1))) =
      ((-(phi A b (k - 1) ^ 2 * c A b (k - 1) * gamma1 A b k) : ℝ) : 𝕜) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [Nat.add_sub_cancel]
  exact inner_residual_apply_residual_eq_of_lt hA (by omega)

/-- For $A$ symmetric and $k < g$,
$\operatorname{Re}\langle r_k, A r_k\rangle = -\phi_k^2 c_k\gamma^{(1)}_{k+1}$. -/
theorem re_inner_residual_apply_residual_eq_of_lt (hA : A.IsSymmetric) {k : ℕ}
    (hk : k < grade A b) :
    RCLike.re (inner 𝕜 (residual A b k) (A (residual A b k))) =
      -(phi A b k ^ 2 * c A b k * gamma1 A b (k + 1)) := by
  rw [inner_residual_apply_residual_eq_of_lt hA hk, RCLike.ofReal_re]

/-- For $A$ symmetric and $k < g$, the NPC condition holds at $k + 1$ if and only if
$\operatorname{Re}\langle r_k, A r_k\rangle \le 0$. -/
theorem nonposCurvatureCondition_succ_iff (hA : A.IsSymmetric) {k : ℕ} (hk : k < grade A b) :
    NonposCurvatureCondition A b (k + 1) ↔
      RCLike.re (inner 𝕜 (residual A b k) (A (residual A b k))) ≤ 0 := by
  have hφ := pow_pos (phi_pos_of_lt_grade hk) 2
  rw [re_inner_residual_apply_residual_eq_of_lt hA hk, nonposCurvatureCondition_def,
    Nat.add_sub_cancel, neg_nonpos, mul_assoc]
  exact (mul_nonneg_iff_of_pos_left hφ).symm

/-- **Remark 3.2** of [liu2022minres]. Let $A$ be a symmetric operator on $E$ and let $b \in E$
have a finite-dimensional full Krylov space with grade $g$. For $1 \le k \le g$, the NPC condition
(3.3) holds at $k$ if and only if
$$\operatorname{Re}\langle r_{k-1}, A r_{k-1}\rangle \le 0,$$
that is, if and only if the residual $r_{k-1}$ is a nonpositive curvature direction.

The residual is nonzero, $r_{k-1} \ne 0$ (`MINRES.residual_ne_zero_of_lt_grade`), and
$\operatorname{Re}\langle r_{k-1}, A r_{k-1}\rangle / \|r_{k-1}\|^2 = -c_{k-1}\gamma^{(1)}_k$
(`MINRES.re_inner_residual_apply_residual_div_norm_sq`). The source assumes $b \ne 0$, which
follows from $1 \le k \le g$. -/
theorem nonposCurvatureCondition_iff (hA : A.IsSymmetric) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ grade A b) :
    NonposCurvatureCondition A b k ↔
      RCLike.re (inner 𝕜 (residual A b (k - 1)) (A (residual A b (k - 1)))) ≤ 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [Nat.add_sub_cancel]
  exact nonposCurvatureCondition_succ_iff hA (by omega)

/-- For $A$ symmetric and $1 \le k \le g$,
$\operatorname{Re}\langle r_{k-1}, A r_{k-1}\rangle / \|r_{k-1}\|^2 = -c_{k-1}\gamma^{(1)}_k$. -/
theorem re_inner_residual_apply_residual_div_norm_sq (hA : A.IsSymmetric) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ grade A b) :
    RCLike.re (inner 𝕜 (residual A b (k - 1)) (A (residual A b (k - 1)))) /
        ‖residual A b (k - 1)‖ ^ 2 = -(c A b (k - 1) * gamma1 A b k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [Nat.add_sub_cancel, re_inner_residual_apply_residual_eq_of_lt hA (by omega),
    norm_residual hA (by omega)]
  have hφ := (phi_pos_of_lt_grade (A := A) (b := b) (k := j) (by omega)).ne'
  field_simp

/-- For $A$ symmetric, if the NPC condition has not been detected in the first $k$ iterations,
then $\operatorname{Re}\langle r_i, A r_i\rangle > 0$ for $i < k$. -/
theorem PosCurvaturePrefix.re_inner_residual_apply_residual_pos (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) {i : ℕ} (hi : i < k) :
    0 < RCLike.re (inner 𝕜 (residual A b i) (A (residual A b i))) := by
  have := h.le_grade
  exact not_le.1 fun hle => h.not_nonposCurvatureCondition (i := i + 1) (by omega) (by omega)
    ((nonposCurvatureCondition_succ_iff hA (by omega)).2 hle)

/-! ### Certificates for positive definiteness -/

/-- **Theorem 3.3** of [liu2022minres] and the discussion after Remark 3.2, as an equivalence. Let
$A$ be a symmetric operator on $E$, let $b \in E$ have a finite-dimensional full Krylov space with
grade $g$, and let $k \le g$. The NPC condition (3.3) has not been detected in the first $k$
iterations of MINRES if and only if
$$\operatorname{Re}\langle z, A z\rangle > 0 \quad \text{for every nonzero }
  z \in \mathcal{K}_k(A, b).$$

The companion `MINRES.posCurvaturePrefix_iff_posDef` states the equivalence with $T_k \succ 0$.
The bound $k \le g$ is needed for the converse direction only: the forward direction holds for
every $k$, since `MINRES.PosCurvaturePrefix A b k` forces $k \le g$. The forward direction is
`Krylov.IsMinResidualIterate.re_inner_apply_pos_of_mem_subspace`, since the residuals
$r_0, \dots, r_{k-1}$ have positive curvature (`MINRES.nonposCurvatureCondition_iff`); the
converse holds because $r_{i-1} \in \mathcal{K}_k(A, b)$ is nonzero for $i \le k$. -/
theorem posCurvaturePrefix_iff_inner_apply_pos (hA : A.IsSymmetric) {k : ℕ}
    (hk : k ≤ grade A b) :
    PosCurvaturePrefix A b k ↔
      ∀ z ∈ subspace A b k, z ≠ 0 → 0 < RCLike.re (inner 𝕜 z (A z)) := by
  constructor
  · intro h z hz hz0
    exact Krylov.IsMinResidualIterate.re_inner_apply_pos_of_mem_subspace hA
      (x := iterate A b) (fun i hi => isMinResidualIterate hA (by omega))
      (fun i hi => h.re_inner_residual_apply_residual_pos hA hi) hz hz0
  · intro h i hi1 hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    rw [Nat.add_sub_cancel]
    refine not_le.1 fun hle => ?_
    have hpos := h (residual A b j) (subspace_mono A b (by omega) (residual_mem_subspace A b j))
      (residual_ne_zero_of_lt_grade hA (by omega))
    exact not_le.2 hpos ((nonposCurvatureCondition_succ_iff hA (by omega)).1
      (by rw [nonposCurvatureCondition_def, Nat.add_sub_cancel]; exact hle))

/-- For $A$ symmetric and $k \le g$, the NPC condition has not been detected in the first $k$
iterations if and only if the Lanczos matrix $T_k$ = `Lanczos.tridiag A b k` is positive
definite. -/
theorem posCurvaturePrefix_iff_posDef (hA : A.IsSymmetric) {k : ℕ} (hk : k ≤ grade A b) :
    PosCurvaturePrefix A b k ↔ (Lanczos.tridiag A b k).PosDef :=
  (posCurvaturePrefix_iff_inner_apply_pos hA hk).trans (Lanczos.posDef_tridiag_iff hA hk).symm

/-- **Theorem 3.3** of [liu2022minres] (certificate for $T_k \succ 0$). Let $A$ be a symmetric
operator on $E$, let $b \in E$ have a finite-dimensional full Krylov space, and let
$\ell \in \mathbb{N}$. If the Lanczos matrix $T_\ell$ is not positive definite, then the NPC
condition (3.3) holds at some $k$ with $1 \le k \le \ell$.

The source assumes $\ell \le g$, and the statement has content only then. The bound is dropped
because for $\ell > g$ both sides are conventions of the recurrence continued beyond the grade:
$T_\ell$ is never positive definite (`MINRES.not_posDef_tridiag_grade_add_one`), and the NPC
condition holds at $g + 1$ (`MINRES.nonposCurvatureCondition_grade_add_one`), which is not an
iteration of the algorithm.

The Lanczos matrix is `Lanczos.tridiag A b ℓ`. The proof is the contrapositive of
`MINRES.posCurvaturePrefix_iff_posDef`. -/
theorem exists_nonposCurvatureCondition_of_not_posDef (hA : A.IsSymmetric) {ℓ : ℕ}
    (h : ¬ (Lanczos.tridiag A b ℓ).PosDef) :
    ∃ k, 1 ≤ k ∧ k ≤ ℓ ∧ NonposCurvatureCondition A b k :=
  not_posCurvaturePrefix_iff.1 fun hp => h ((posCurvaturePrefix_iff_posDef hA hp.le_grade).1 hp)

/-- **Theorem 3.3** of [liu2022minres], "in particular" part. Let $A$ be a symmetric operator on
$E$ and let $b \in E$ have a finite-dimensional full Krylov space. If $k$ is the least index such
that the Lanczos matrix $T_k$ is not positive definite, then the NPC condition (3.3) holds at $k$.
So MINRES detects nonpositive curvature as soon as $T_k \not\succ 0$, and $r_{k-1}$ is a
nonpositive curvature direction (`MINRES.nonposCurvatureCondition_iff`).

The source assumes $k \le g$, and the statement has content only then. The bound is dropped
because the least such $k$ is at most $g + 1$ (`MINRES.not_posDef_tridiag_grade_add_one`), and at
$k = g + 1$, which is not an iteration of the algorithm, the NPC condition holds by the
convention of the recurrence continued beyond the grade.

The hypothesis is `IsLeast {j | ¬ (Lanczos.tridiag A b j).PosDef} k`. Since the empty matrix $T_0$
is positive definite, $k \ge 1$. -/
theorem nonposCurvatureCondition_of_isLeast (hA : A.IsSymmetric) {k : ℕ}
    (hk : IsLeast {j | ¬ (Lanczos.tridiag A b j).PosDef} k) :
    NonposCurvatureCondition A b k := by
  have hk1 : k ≤ grade A b + 1 := hk.2 (not_posDef_tridiag_grade_add_one A b)
  rcases k with _ | j
  · rw [nonposCurvatureCondition_def, gamma1, qr_zero, mul_zero]
  · by_contra hn
    have hTj : (Lanczos.tridiag A b j).PosDef := by
      by_contra hj
      have := hk.2 hj
      omega
    have hp : PosCurvaturePrefix A b (j + 1) := posCurvaturePrefix_succ_iff.2
      ⟨(posCurvaturePrefix_iff_posDef hA (by omega)).2 hTj,
        by simpa using not_nonposCurvatureCondition_iff.1 hn⟩
    exact hk.1 ((posCurvaturePrefix_iff_posDef hA hp.le_grade).1 hp)

end MINRES

namespace Lanczos

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : E →ₗ[𝕜] E} {b : E} [FiniteDimensional 𝕜 (fullSubspace A b)]

open Matrix in
/-- **Lemma 3.4(iii)** of [liu2022minres], singularity of $T_g$. Let $A$ be a symmetric operator on
$E$ and let $b \in E$ have a finite-dimensional full Krylov space with grade $g$. If
$b \notin \operatorname{range} A$, then the Lanczos matrix $T_g$ is singular:
$$\det T_g = 0.$$

The Krylov space $\mathcal{K}_g(A, b)$ is invariant under $A$, and $T_g$ represents $A$ on it
(`Lanczos.apply_sum_grade`). If $T_g$ were invertible, $b \in \mathcal{K}_g(A, b)$ would lie in
$A\,\mathcal{K}_g(A, b) \subseteq \operatorname{range} A$. The source assumes $A \succeq 0$,
which is not needed. -/
theorem det_tridiag_grade_eq_zero_of_not_mem_range (hA : A.IsSymmetric)
    (hb : b ∉ LinearMap.range A) : (tridiag A b (grade A b)).det = 0 := by
  by_contra hdet
  have hM : IsUnit ((tridiag A b (grade A b)).map (algebraMap ℝ 𝕜)).det := by
    have h := RingHom.map_det (algebraMap ℝ 𝕜) (tridiag A b (grade A b))
    rw [RingHom.mapMatrix_apply] at h
    rw [← h]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero _).2 hdet)
  have hbK : b ∈ subspace A b (grade A b) := by
    rw [subspace_grade_eq_fullSubspace]
    exact subspace_le_fullSubspace A b 1 (self_mem_subspace A b one_pos)
  obtain ⟨c, hc⟩ := (mem_subspace_iff_exists_coeffs A b _ b).1 hbK
  refine hb ⟨∑ j, (((tridiag A b (grade A b)).map (algebraMap ℝ 𝕜))⁻¹ *ᵥ c) j •
    Arnoldi.vec A b j, ?_⟩
  rw [apply_sum_grade b hA, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  exact hc.symm

end Lanczos

namespace MINRES

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : E →ₗ[𝕜] E} {b : E} [FiniteDimensional 𝕜 (fullSubspace A b)]

/-! ### Positive semidefinite operators -/

/-- **Lemma 3.4(i)** of [liu2022minres] for the NPC condition. Let $A$ be a positive semidefinite
operator on $E$ (`LinearMap.IsPositive`) and let $b \in E$ have a finite-dimensional full Krylov
space with grade $g$. Then the NPC condition (3.3) is not detected in the first $g - 1$
iterations of MINRES.

The companion `MINRES.posCurvaturePrefix_grade_iff_mem_range` adds that it is not detected in the
first $g$ iterations if and only if $b \in \operatorname{range} A$ (Lemma 3.4(ii)–(iii)). The
standing assumption $b \ne 0$ of the source is not needed: for $b = 0$ the statement is about
$0$ iterations.
The proof is `Lanczos.posDef_tridiag_of_isPositive_of_lt_grade` and
`MINRES.posCurvaturePrefix_iff_posDef`. -/
theorem posCurvaturePrefix_of_isPositive (hA : A.IsPositive) :
    PosCurvaturePrefix A b (grade A b - 1) := by
  rcases Nat.eq_zero_or_pos (grade A b) with h0 | hpos
  · rw [h0]
    exact posCurvaturePrefix_zero A b
  · exact (posCurvaturePrefix_iff_posDef hA.isSymmetric (by omega)).2
      (Lanczos.posDef_tridiag_of_isPositive_of_lt_grade hA (by omega))

/-- For $A$ positive semidefinite, the NPC condition is not detected in the first $g$ iterations
if and only if $b \in \operatorname{range} A$. -/
theorem posCurvaturePrefix_grade_iff_mem_range (hA : A.IsPositive) :
    PosCurvaturePrefix A b (grade A b) ↔ b ∈ LinearMap.range A :=
  (posCurvaturePrefix_iff_posDef hA.isSymmetric le_rfl).trans
    (Lanczos.posDef_tridiag_grade_iff_mem_range hA)

/-- For $A$ symmetric and $b \notin \operatorname{range} A$, $\gamma^{(1)}_g = 0$. -/
theorem gamma1_grade_eq_zero_of_not_mem_range (hA : A.IsSymmetric)
    (hb : b ∉ LinearMap.range A) : gamma1 A b (grade A b) = 0 := by
  have hb0 : b ≠ 0 := fun h => hb (h ▸ Submodule.zero_mem _)
  have h := mt (residual_grade_eq hA hb0).1 hb
  rw [not_not, gamma2_grade_eq_abs, abs_eq_zero] at h
  exact h

/-- For $A$ symmetric and $b \notin \operatorname{range} A$, the residual $r_{g-1}$ is a zero
curvature direction: $\langle r_{g-1}, A r_{g-1}\rangle = 0$. -/
theorem inner_residual_apply_residual_grade_eq_zero (hA : A.IsSymmetric)
    (hb : b ∉ LinearMap.range A) :
    inner 𝕜 (residual A b (grade A b - 1)) (A (residual A b (grade A b - 1))) = 0 := by
  have hb0 : b ≠ 0 := fun h => hb (h ▸ Submodule.zero_mem _)
  rw [inner_residual_apply_residual_eq hA (grade_pos_of_ne_zero A b hb0) le_rfl,
    gamma1_grade_eq_zero_of_not_mem_range hA hb]
  simp

/-- **Lemma 3.4(iii)** of [liu2022minres] (and Remark 3.10(ii)). Let $A$ be a symmetric operator on
$E$ and let $b \in E$ have a finite-dimensional full Krylov space with grade $g$. If
$b \notin \operatorname{range} A$, then the NPC condition (3.3) holds at $g$.

The companion lemmas give $\gamma^{(1)}_g = 0$ (`MINRES.gamma1_grade_eq_zero_of_not_mem_range`),
$\gamma^{(2)}_g = 0$ (`MINRES.gamma2_grade_eq_zero_of_not_mem_range`) and
$\langle r_{g-1}, A r_{g-1}\rangle = 0$
(`MINRES.inner_residual_apply_residual_grade_eq_zero`), so $r_{g-1}$ is a zero curvature direction;
$T_g$ is singular (`Lanczos.det_tridiag_grade_eq_zero_of_not_mem_range`). The source assumes
$A \succeq 0$, which is not needed here. -/
theorem nonposCurvatureCondition_grade_of_not_mem_range (hA : A.IsSymmetric)
    (hb : b ∉ LinearMap.range A) : NonposCurvatureCondition A b (grade A b) := by
  rw [nonposCurvatureCondition_def, gamma1_grade_eq_zero_of_not_mem_range hA hb, mul_zero]

/-! ### The sign pattern before detection -/

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
variable (A b) in
/-- For every $x \in \mathbb{R}$ and $t \in \mathbb{N}$, if $x\gamma^{(1)}_{t+1} > 0$ then
$x c_{t+1} > 0$: $c_{t+1} = \gamma^{(1)}_{t+1} / \gamma^{(2)}_{t+1}$ has the sign of
$\gamma^{(1)}_{t+1}$. -/
theorem pos_mul_c_of_pos_mul_gamma1 {x : ℝ} (t : ℕ) (h : 0 < x * gamma1 A b (t + 1)) :
    0 < x * c A b (t + 1) := by
  have hγ1 : gamma1 A b (t + 1) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h
    exact lt_irrefl _ h
  have hγ2 : 0 < gamma2 A b (t + 1) := (qr.gamma2_nonneg _ _ _).lt_of_ne' fun h0 =>
    hγ1 ((qr.gamma2_eq_zero_iff _ _ _).1 h0).1
  rw [c, qr.c_succ, RCLike.ofReal_real_eq_id, id, ← mul_div_assoc]
  exact div_pos h hγ2

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
/-- If $(-1)^{i+1}c_i > 0$ and $c_i\gamma^{(1)}_{i+1} < 0$, then
$(-1)^{i+2}\gamma^{(1)}_{i+1} > 0$. -/
private theorem neg_one_pow_mul_gamma1_succ_pos {i : ℕ} (hc : 0 < (-1) ^ (i + 1) * c A b i)
    (hn : c A b i * gamma1 A b (i + 1) < 0) : 0 < (-1) ^ (i + 1 + 1) * gamma1 A b (i + 1) := by
  have hσ : ((-1 : ℝ) ^ (i + 1)) * (-1) ^ (i + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have : 0 < ((-1) ^ (i + 1) * c A b i) * ((-1) ^ (i + 1 + 1) * gamma1 A b (i + 1)) := by
    have e : ((-1 : ℝ) ^ (i + 1) * c A b i) * ((-1) ^ (i + 1 + 1) * gamma1 A b (i + 1)) =
        -(((-1) ^ (i + 1)) * (-1) ^ (i + 1)) * (c A b i * gamma1 A b (i + 1)) := by ring
    rw [e, hσ]
    linarith
  exact pos_of_mul_pos_right this hc.le

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
/-- If the NPC condition has not been detected in the first $k$ iterations, then
$(-1)^{i+1}c_i > 0$ for $0 \le i \le k$: $c_i$ is positive for odd $i$ and negative for even $i$
(with $c_0 = -1$). -/
theorem PosCurvaturePrefix.neg_one_pow_mul_c_pos {k : ℕ} (h : PosCurvaturePrefix A b k) {i : ℕ}
    (hi : i ≤ k) : 0 < (-1) ^ (i + 1) * c A b i := by
  induction i with
  | zero => simp [c]
  | succ i ih =>
    have hn := h (i + 1) (by omega) hi
    rw [Nat.add_sub_cancel] at hn
    exact pos_mul_c_of_pos_mul_gamma1 A b i (neg_one_pow_mul_gamma1_succ_pos (ih (by omega)) hn)

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
/-- If the NPC condition has not been detected in the first $k$ iterations, then
$(-1)^{i+1}\gamma^{(1)}_i > 0$ for $1 \le i \le k$. -/
theorem PosCurvaturePrefix.neg_one_pow_mul_gamma1_pos {k : ℕ} (h : PosCurvaturePrefix A b k)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ k) : 0 < (-1) ^ (i + 1) * gamma1 A b i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  have hn := h (j + 1) hi1 hi
  rw [Nat.add_sub_cancel] at hn
  exact neg_one_pow_mul_gamma1_succ_pos (h.neg_one_pow_mul_c_pos (by omega)) hn

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
/-- If the NPC condition has not been detected in the first $k$ iterations, then $c_i \ne 0$ for
$0 \le i \le k$. -/
theorem PosCurvaturePrefix.c_ne_zero {k : ℕ} (h : PosCurvaturePrefix A b k) {i : ℕ}
    (hi : i ≤ k) : c A b i ≠ 0 := fun h0 => by
  have := h.neg_one_pow_mul_c_pos hi
  rw [h0, mul_zero] at this
  exact lt_irrefl _ this

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
/-- If the NPC condition has not been detected in the first $k$ iterations, then $s_i < 1$ for
$0 \le i \le k$. Together with $s_i \ge 0$ (`MINRES.qr.s_nonneg`), $|c_i| \le 1$
(`MINRES.qr.norm_c_le_one`) and `MINRES.PosCurvaturePrefix.c_ne_zero` this is (A.1b) of
[liu2022minres]. -/
theorem PosCurvaturePrefix.s_lt_one {k : ℕ} (h : PosCurvaturePrefix A b k) {i : ℕ}
    (hi : i ≤ k) : s A b i < 1 := by
  have hsq := (qr.s_sq_lt_one_iff _ _ i).2 (h.c_ne_zero hi)
  have h0 : 0 ≤ s A b i := qr.s_nonneg _ _ _ (beta_nonneg A b _)
  nlinarith

omit [FiniteDimensional 𝕜 (fullSubspace A b)] in
/-- If the NPC condition has not been detected in the first $k$ iterations, then
$\gamma^{(2)}_i > 0$ for $1 \le i \le k$. -/
theorem PosCurvaturePrefix.gamma2_pos {k : ℕ} (h : PosCurvaturePrefix A b k) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ k) : 0 < gamma2 A b i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  have hγ1 : gamma1 A b (j + 1) ≠ 0 := fun h0 => by
    have := h.neg_one_pow_mul_gamma1_pos hi1 hi
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  exact (qr.gamma2_nonneg _ _ _).lt_of_ne' fun h0 => hγ1 ((qr.gamma2_eq_zero_iff _ _ _).1 h0).1

/-- If the NPC condition has not been detected in the first $k$ iterations, then
$(-1)^{i+1}\tau_i > 0$ for $1 \le i \le k$, since $\tau_i = c_i\phi_{i-1}$ with $\phi_{i-1} > 0$. -/
theorem PosCurvaturePrefix.neg_one_pow_mul_tau_pos {k : ℕ} (h : PosCurvaturePrefix A b k)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ k) : 0 < (-1) ^ (i + 1) * tau A b i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  have hφ := phi_pos_of_lt_grade (A := A) (b := b) (k := j) (by have := h.le_grade; omega)
  rw [tau, qr.tau_succ, conj_trivial, RCLike.ofReal_real_eq_id, id, ← mul_assoc]
  exact mul_pos (h.neg_one_pow_mul_c_pos hi) hφ

/-- **Lemma A.1**, sign pattern of (A.1c), of [liu2022minres]. Let $b \in E$ have a
finite-dimensional full Krylov space. If the NPC condition (3.3) has not been detected in the
first $k$ iterations of MINRES, then for $1 \le i \le k$,
$$(-1)^{i+1}c_i > 0, \qquad (-1)^{i+1}\gamma^{(1)}_i > 0, \qquad (-1)^{i+1}\tau_i > 0,$$
that is, $c_i$, $\gamma^{(1)}_i$ and $\tau_i$ are positive for odd $i$ and negative for even $i$.

No symmetry of $A$ is needed, and no hypotheses $b \ne 0$ or $k \le g$: the prefix forces
$k \le g$ (`MINRES.PosCurvaturePrefix.le_grade`). The companion lemmas are
`MINRES.PosCurvaturePrefix.neg_one_pow_mul_c_pos` (which includes $i = 0$, where $c_0 = -1$),
`MINRES.PosCurvaturePrefix.sign_pattern_mul` (the products of (A.1c)),
`MINRES.PosCurvaturePrefix.c_ne_zero`, `MINRES.PosCurvaturePrefix.s_lt_one` (A.1b) and
`MINRES.PosCurvaturePrefix.gamma2_pos`. The proof is an induction on $i$: the NPC condition fails
at $i$, so $\gamma^{(1)}_i$ has the sign opposite to $c_{i-1}$, and $c_i$ and $\tau_i$ have the sign
of $\gamma^{(1)}_i$. -/
theorem PosCurvaturePrefix.sign_pattern {k : ℕ} (h : PosCurvaturePrefix A b k) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ k) :
    0 < (-1) ^ (i + 1) * c A b i ∧ 0 < (-1) ^ (i + 1) * gamma1 A b i ∧
      0 < (-1) ^ (i + 1) * tau A b i :=
  ⟨h.neg_one_pow_mul_c_pos hi, h.neg_one_pow_mul_gamma1_pos hi1 hi,
    h.neg_one_pow_mul_tau_pos hi1 hi⟩

/-- For $i \le j$, $(-1)^{j-i} = (-1)^{i+1}(-1)^{j+1}$ in $\mathbb{R}$. -/
private theorem neg_one_pow_sub_eq {i j : ℕ} (hij : i ≤ j) :
    (-1 : ℝ) ^ (j - i) = (-1) ^ (i + 1) * (-1) ^ (j + 1) := by
  rw [← pow_add, show i + 1 + (j + 1) = j - i + 2 * (i + 1) by omega, pow_add, pow_mul]
  norm_num

/-- **(A.1c)** of [liu2022minres]. Let $b \in E$ have a finite-dimensional full Krylov space. If the
NPC condition (3.3) has not been detected in the first $k$ iterations of MINRES, then for
$0 \le i \le j \le k$ with $j \ge 1$,
$$(-1)^{j-i}c_i\gamma^{(1)}_j > 0, \qquad (-1)^{j-i}c_i\tau_j > 0, \qquad (-1)^{j-i}c_ic_j > 0.$$
The source states this for $j = k$. -/
theorem PosCurvaturePrefix.sign_pattern_mul {k : ℕ} (h : PosCurvaturePrefix A b k) {i j : ℕ}
    (hij : i ≤ j) (hj1 : 1 ≤ j) (hj : j ≤ k) :
    0 < (-1) ^ (j - i) * c A b i * gamma1 A b j ∧ 0 < (-1) ^ (j - i) * c A b i * tau A b j ∧
      0 < (-1) ^ (j - i) * c A b i * c A b j := by
  have hc := h.neg_one_pow_mul_c_pos (hij.trans hj)
  obtain ⟨h1, h2, h3⟩ := h.sign_pattern hj1 hj
  have e : ∀ y : ℝ, (-1) ^ (j - i) * c A b i * y =
      ((-1) ^ (i + 1) * c A b i) * ((-1) ^ (j + 1) * y) := fun y => by
    rw [neg_one_pow_sub_eq hij]
    ring
  rw [e, e, e]
  exact ⟨mul_pos hc h2, mul_pos hc h3, mul_pos hc h1⟩

/-- **(A.1a)** of [liu2022minres]. Let $A$ be a symmetric operator on $E$ and let $b \in E$ have a
finite-dimensional full Krylov space. If the NPC condition (3.3) has not been detected in the first
$k$ iterations of MINRES, then for $1 \le i \le k$,
$$\alpha_i > 0 \quad \text{and} \quad \beta_i > 0.$$

The source assumes $k \le g$, which follows from the hypothesis
(`MINRES.PosCurvaturePrefix.le_grade`). The coefficient $\alpha_i = \langle v_i, A v_i\rangle$ is
positive since $A$ is positive definite on $\mathcal{K}_k(A, b) \ni v_i$
(`MINRES.posCurvaturePrefix_iff_inner_apply_pos`); $\beta_i > 0$ is
`MINRES.beta_pos_of_le_grade`. -/
theorem PosCurvaturePrefix.alpha_pos (hA : A.IsSymmetric) {k : ℕ} (h : PosCurvaturePrefix A b k)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ k) : 0 < alpha A b i ∧ 0 < beta A b i := by
  have hk := h.le_grade
  refine ⟨?_, beta_pos_of_le_grade hi1 (hi.trans hk)⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  have hv : v A b (j + 1) ≠ 0 := by
    rw [← norm_ne_zero_iff, v_succ, Arnoldi.norm_vec_eq_one_of_lt_grade A b (by omega)]
    exact one_ne_zero
  exact (posCurvaturePrefix_iff_inner_apply_pos hA hk).1 h _
    (subspace_mono A b hi (v_mem_subspace A b _)) hv

/-- If the NPC condition has not been detected in the first $k$ iterations, then $\epsilon_i > 0$
for $3 \le i \le k$, since $\epsilon_i = s_{i-2}\beta_i$. -/
theorem PosCurvaturePrefix.epsilon_pos {k : ℕ} (h : PosCurvaturePrefix A b k) {i : ℕ}
    (hi3 : 3 ≤ i) (hi : i ≤ k) : 0 < epsilon A b i := by
  have hk := h.le_grade
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
  rw [epsilon, qr.epsilon_add_two]
  exact mul_pos (s_pos_of_lt_grade (by omega) (by omega))
    (beta_pos_of_le_grade (by omega) (by omega))

/-- **(A.1d)** of [liu2022minres], with the index ranges of its proof. Let $A$ be a symmetric
operator on $E$ and let $b \in E$ have a finite-dimensional full Krylov space. If the NPC condition
(3.3) has not been detected in the first $k$ iterations of MINRES, then for $2 \le i \le k$,
$$\delta^{(2)}_i > 0.$$

The source prints $\gamma^{(2)}_i > 0$, $\delta^{(2)}_i > 0$ and $\epsilon_i > 0$ for every
$1 \le i \le k$, but $\delta^{(2)}_1 = 0$ and $\epsilon_1 = \epsilon_2 = 0$ always. The companion
lemmas are `MINRES.PosCurvaturePrefix.gamma2_pos` ($\gamma^{(2)}_i > 0$ for $1 \le i \le k$) and
`MINRES.PosCurvaturePrefix.epsilon_pos` ($\epsilon_i > 0$ for $3 \le i \le k$). The proof uses
$\delta^{(2)}_i = -c_{i-1}c_{i-2}\beta_i + s_{i-1}\alpha_i$ (`MINRES.delta2_eq_of_two_le`),
$c_{i-1}c_{i-2} < 0$ and (A.1a). -/
theorem PosCurvaturePrefix.delta2_pos (hA : A.IsSymmetric) {k : ℕ} (h : PosCurvaturePrefix A b k)
    {i : ℕ} (hi2 : 2 ≤ i) (hi : i ≤ k) : 0 < delta2 A b i := by
  have hk := h.le_grade
  have hcc := (h.sign_pattern_mul (i := i - 2) (j := i - 1) (by omega) (by omega)
    (by omega)).2.2
  rw [show i - 1 - (i - 2) = 1 by omega, pow_one] at hcc
  have hβ := beta_pos_of_le_grade (A := A) (b := b) (by omega) (hi.trans hk)
  have hα := (h.alpha_pos hA (by omega) hi).1
  have hs : 0 ≤ s A b (i - 1) := qr.s_nonneg _ _ _ (beta_nonneg A b _)
  rw [delta2, delta2_eq_of_two_le _ _ _ hi2, conj_trivial]
  simp only [RCLike.ofReal_real_eq_id, id]
  nlinarith [mul_nonneg hs hα.le]

/-- **(A.1e)** of [liu2022minres]. Let $A$ be a symmetric operator on $E$ and let $b \in E$ have a
finite-dimensional full Krylov space. If the NPC condition (3.3) has not been detected in the first
$k$ iterations of MINRES, then
$$\operatorname{span}\{r_0, \dots, r_{k-1}\} = \mathcal{K}_k(A, b).$$

The residuals have positive curvature (`MINRES.nonposCurvatureCondition_iff`), so this is
`Krylov.IsMinResidualIterate.span_residual_eq`; the source assumes $k \le g$, which follows from
the hypothesis. -/
theorem PosCurvaturePrefix.span_residual_eq (hA : A.IsSymmetric) {k : ℕ}
    (h : PosCurvaturePrefix A b k) :
    Submodule.span 𝕜 (Set.range fun i : Fin k => residual A b i) = subspace A b k := by
  have hk := h.le_grade
  exact Krylov.IsMinResidualIterate.span_residual_eq hA (x := iterate A b)
    (fun i hi => isMinResidualIterate hA (by omega))
    (fun i hi => h.re_inner_residual_apply_residual_pos hA hi)

end MINRES

/-! ### Operators with as many distinct eigenvalues as the grade -/

namespace Lanczos

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {A : E →ₗ[𝕜] E} {b : E}

/-- **Theorem 3.5** of [liu2022minres], first part. Let $E$ be finite-dimensional, let $A$ be a
symmetric operator on $E$ that is not positive semidefinite, let $b \in E$, and let $S$ be the set
of distinct eigenvalues of $A$. If the grade of $b$ equals $|S|$, then the Lanczos matrix $T_g$ is
not positive definite.

By `Lanczos.grade_eq_card_eigenvalues_iff`, the projection $P_\mu b$ of $b$ onto every eigenspace
is nonzero, and it lies in $\mathcal{K}_g(A, b)$
(`Lanczos.orthogonalProjection_eigenspace_mem_fullSubspace`). If $T_g$ were positive definite, then
$\operatorname{Re}\mu\,\|P_\mu b\|^2 = \operatorname{Re}\langle P_\mu b, A P_\mu b\rangle > 0$ for
every eigenvalue $\mu$, and $A$ would be positive semidefinite. -/
theorem not_posDef_tridiag_grade_of_grade_eq_card (hA : A.IsSymmetric) {S : Finset 𝕜}
    (hS : ∀ μ : 𝕜, μ ∈ S ↔ Module.End.HasEigenvalue A μ) (hg : grade A b = S.card)
    (hpos : ¬ A.IsPositive) : ¬ (tridiag A b (grade A b)).PosDef := by
  intro hT
  have hT' := (posDef_tridiag_iff hA le_rfl).1 hT
  rw [subspace_grade_eq_fullSubspace] at hT'
  refine hpos (hA.isPositive_of_forall_hasEigenvalue fun μ hμ => ?_)
  have hP := (grade_eq_card_eigenvalues_iff hA hS b).1 hg μ ((hS μ).2 hμ)
  have hw : A ((Module.End.eigenspace A μ).starProjection b) =
      μ • (Module.End.eigenspace A μ).starProjection b :=
    Module.End.mem_eigenspace_iff.1 ((Module.End.eigenspace A μ).starProjection_apply_mem b)
  have := hT' _ (orthogonalProjection_eigenspace_mem_fullSubspace hA b μ) hP
  rw [hw, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    RCLike.re_mul_ofReal] at this
  exact (pos_of_mul_pos_left this (by positivity)).le

end Lanczos

namespace MINRES

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {A : E →ₗ[𝕜] E} {b : E}

/-- **Theorem 3.5** of [liu2022minres] (certificate for $A \succeq 0$). Let $E$ be
finite-dimensional, let $A$ be a symmetric operator on $E$, let $b \in E$ have grade $g$, and let
$S$ be the set of distinct eigenvalues of $A$: $\mu \in S$ if and only if $\mu$ is an eigenvalue of
$A$. If $g = |S|$ and $A$ is not positive semidefinite, then the NPC condition (3.3) holds at some
$k$ with $1 \le k \le g$.

Positive semidefiniteness is `LinearMap.IsPositive`. The companion
`Lanczos.not_posDef_tridiag_grade_of_grade_eq_card` states that $T_g$ is not positive definite;
the NPC condition then follows from `MINRES.exists_nonposCurvatureCondition_of_not_posDef`. -/
theorem exists_nonposCurvatureCondition_of_grade_eq_card (hA : A.IsSymmetric) {S : Finset 𝕜}
    (hS : ∀ μ : 𝕜, μ ∈ S ↔ Module.End.HasEigenvalue A μ) (hg : grade A b = S.card)
    (hpos : ¬ A.IsPositive) :
    ∃ k, 1 ≤ k ∧ k ≤ grade A b ∧ NonposCurvatureCondition A b k :=
  exists_nonposCurvatureCondition_of_not_posDef hA
    (Lanczos.not_posDef_tridiag_grade_of_grade_eq_card hA hS hg hpos)

end MINRES
