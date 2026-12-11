/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Copositive
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Monotonicity
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.NonpositiveCurvature

/-!
# Curvature of the minimal residuals, stated for the iterate specification

Let $A$ be symmetric on a real inner product space $E$, $b \in E$, and for each $m$ let $x_m$ be
a minimal-residual iterate of $A x = b$ from $x_0 = 0$ on the Krylov space
$\mathcal{K}_m = \mathcal{K}_m(A, b)$ (`Krylov.IsMinResidualIterate A b 0 m x`), with residual
$r_m = b - A x_m$. The Newton-MR method of [liu2023newton] uses MINRES only through such
iterates, and phrases "no nonpositive curvature detected" as positive definiteness of $A$ on a
Krylov space (`LinearMap.IsStrictlyCopositiveOn`). This module restates Theorems 3.3 and 3.8 of
[liu2022minres] in that form, as corollaries of their versions in
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.NonpositiveCurvature` and
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Monotonicity`.

## Main results

* `Krylov.IsMinResidualIterate.residual_ne_zero_of_lt_grade`: $r_m \ne 0$ for $m$ below the grade.
* `Krylov.IsMinResidualIterate.isStrictlyCopositiveOn_succ_iff`: Theorem 3.3 of [liu2022minres]
  in the form of Lemma 12 of [liu2023newton]: if $A$ is positive definite on $\mathcal{K}_m$ and
  $m + 1 \le$ grade, then $A$ is positive definite on $\mathcal{K}_{m+1}$ if and only if
  $\langle A r_m, r_m\rangle > 0$.
* `Krylov.IsMinResidualIterate.inner_sub_inner_apply_nonneg`: Theorem 3.8 of [liu2022minres]
  (Lemma 13 of [liu2023newton]): if $A$ is positive definite on $\mathcal{K}_m$, then
  $\langle x_m, b\rangle - \langle x_m, A x_m\rangle \ge 0$.

## Implementation notes

* "$T_k \succ 0$" of [liu2023newton] is `LinearMap.IsStrictlyCopositiveOn A (Krylov.subspace A b k)`
  (`Numlib.Analysis.InnerProductSpace.Copositive`). It agrees with `MINRES.PosCurvaturePrefix`
  for $k \le$ grade (`MINRES.posCurvaturePrefix_iff_inner_apply_pos`) and with positive
  definiteness of `Lanczos.tridiag` (`Lanczos.posDef_tridiag_iff`).
* The identities (29a), (29b), (29d) of [liu2023newton] are
  `Krylov.IsMinResidualIterate.inner_residual_apply_residual_eq_zero`,
  `Krylov.IsMinResidualIterate.inner_residual_eq_norm_sq` and
  `Krylov.IsMinResidualIterate.norm_apply_sq_add_norm_residual_sq`.
-/

open scoped RealInnerProductSpace

namespace Krylov

namespace IsMinResidualIterate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : E →ₗ[ℝ] E} {b : E}
  [FiniteDimensional ℝ (fullSubspace A b)]

/-- Let $b$ have a finite-dimensional Krylov space, and let $x$ be a minimal-residual iterate at
step $m$ from $0$. If $m$ is less than the grade of $b$, then $b - A x \ne 0$: an exact solution
in $\mathcal{K}_m(A, b)$ forces the grade down to $m$ (`Krylov.grade_le_of_apply_eq`). -/
theorem residual_ne_zero_of_lt_grade {m : ℕ} {x : E} (hx : IsMinResidualIterate A b 0 m x)
    (hm : m < grade A b) : b - A x ≠ 0 := by
  intro h0
  have : FiniteDimensional ℝ (fullSubspace A (b - A 0)) := by
    rw [map_zero, sub_zero]
    infer_instance
  have hle := grade_le_of_apply_eq (A := A) (b := b) (x₀ := 0) hx.mem (sub_eq_zero.1 h0).symm
  rw [map_zero, sub_zero] at hle
  omega

/-- **Theorem 3.3 of [liu2022minres]** (Lemma 12 of [liu2023newton]), specification form. Let $A$
be symmetric on a real inner product space, let $b$ have a finite-dimensional Krylov space with
grade at least $m + 1$, and let $x$ be a minimal-residual iterate at step $m$ from $0$, with
residual $r = b - A x$. If $A$ is positive definite on $\mathcal{K}_m(A, b)$, then
$$A \text{ is positive definite on } \mathcal{K}_{m+1}(A, b) \iff \langle A r, r\rangle > 0.$$

Positive definiteness on a subspace is `LinearMap.IsStrictlyCopositiveOn`. The residual
$r \in \mathcal{K}_{m+1}$ is nonzero below the grade, which gives one direction. Conversely, the
residuals $r_i$, $i < m$, of any minimal-residual iterates are nonzero vectors of
$\mathcal{K}_m$, so they have positive curvature, and
`Krylov.IsMinResidualIterate.re_inner_apply_pos_of_mem_subspace` applies to
$r_0, \dots, r_{m-1}, r$. -/
theorem isStrictlyCopositiveOn_succ_iff (hA : A.IsSymmetric) {m : ℕ} {x : E}
    (hx : IsMinResidualIterate A b 0 m x) (hm : m + 1 ≤ grade A b)
    (hpd : A.IsStrictlyCopositiveOn (subspace A b m)) :
    A.IsStrictlyCopositiveOn (subspace A b (m + 1)) ↔ 0 < ⟪A (b - A x), b - A x⟫ := by
  have hres : ∀ {i : ℕ} {y : E}, IsMinResidualIterate A b 0 i y → b - A y ∈ subspace A b (i + 1) :=
    fun hy => by simpa using residual_mem_subspace_succ hy.mem
  constructor
  · exact fun h => h _ (hres hx) (hx.residual_ne_zero_of_lt_grade (by omega))
  · intro hpos z hz hz0
    classical
    let y : ℕ → E := fun i =>
      if i = m then x else (exists_isMinResidualIterate A b 0 i).choose
    have hy : ∀ i, IsMinResidualIterate A b 0 i (y i) := fun i => by
      by_cases hi : i = m
      · subst hi; simp [y, hx]
      · simpa [y, hi] using (exists_isMinResidualIterate A b 0 i).choose_spec
    have hall : ∀ i < m + 1, 0 < RCLike.re (inner ℝ (b - A (y i)) (A (b - A (y i)))) := by
      intro i hi
      rw [RCLike.re_to_real, real_inner_comm]
      rcases Nat.lt_or_ge i m with h | h
      · exact hpd _ (subspace_mono A b (Nat.succ_le_of_lt h) (hres (hy i)))
          ((hy i).residual_ne_zero_of_lt_grade (by omega))
      · obtain rfl : i = m := by omega
        simpa [y] using hpos
    have := re_inner_apply_pos_of_mem_subspace hA (fun i _ => hy i) hall hz hz0
    rwa [RCLike.re_to_real, real_inner_comm] at this

/-- **Theorem 3.8 of [liu2022minres]** (Lemma 13 of [liu2023newton]), specification form. Let $A$
be symmetric on a real inner product space, let $b$ have a finite-dimensional Krylov space, and
let $x$ be a minimal-residual iterate at step $m$ from $0$. If $A$ is positive definite on
$\mathcal{K}_m(A, b)$, then
$$\langle x, b\rangle - \langle x, A x\rangle \ge 0,$$
and $\langle x, b\rangle > 0$ if $x \ne 0$. With $b = -g$ this reads
$\langle x, g\rangle + \langle x, A x\rangle \le 0$ and $\langle x, g\rangle < 0$.

The left side is $\langle x, r\rangle$, $r = b - A x$. Beyond the grade $n$ the iterate is also a
minimal-residual iterate at step $n$. Below the grade it is the MINRES iterate
(`MINRES.eq_iterate_of_isMinResidualIterate`), positive definiteness is
`MINRES.PosCurvaturePrefix` (`MINRES.posCurvaturePrefix_iff_inner_apply_pos`), and
`MINRES.PosCurvaturePrefix.inner_iterate_residual_nonneg` applies. At the grade the residual of
the MINRES iterate vanishes, and all minimal-residual iterates have the same residual. -/
theorem inner_sub_inner_apply_nonneg (hA : A.IsSymmetric) {m : ℕ} {x : E}
    (hx : IsMinResidualIterate A b 0 m x) (hpd : A.IsStrictlyCopositiveOn (subspace A b m)) :
    0 ≤ ⟪x, b⟫ - ⟪x, A x⟫ ∧ (x ≠ 0 → 0 < ⟪x, b⟫) := by
  have hmain : 0 ≤ ⟪x, b⟫ - ⟪x, A x⟫ := by
    rw [← inner_sub_right]
    set n := min m (grade A b) with hn
    have hKn : subspace A b n = subspace A b m := by
      rcases le_total m (grade A b) with h | h
      · rw [hn, min_eq_left h]
      · rw [hn, min_eq_right h, subspace_eq_of_grade_le A b h]
    have hxn : IsMinResidualIterate A b 0 n x := by
      simpa only [IsMinResidualIterate, map_zero, sub_zero, hKn] using hx
    have hpdn : A.IsStrictlyCopositiveOn (subspace A b n) := hKn ▸ hpd
    have hng : n ≤ grade A b := min_le_right _ _
    have hpre : MINRES.PosCurvaturePrefix A b n := by
      refine (MINRES.posCurvaturePrefix_iff_inner_apply_pos hA hng).2 fun z hz hz0 => ?_
      rw [RCLike.re_to_real, real_inner_comm]
      exact hpdn z hz hz0
    rcases hng.lt_or_eq with hlt | heq
    · rw [MINRES.eq_iterate_of_isMinResidualIterate hA hlt hxn]
      simpa using hpre.inner_iterate_residual_nonneg hA
    · have hres := hxn.residual_unique (MINRES.isMinResidualIterate hA hng)
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · have hx0 : x = 0 := by
          simpa [h0, subspace_zero] using hxn.mem
        simp [hx0]
      · have hb : b ≠ 0 := fun hb => by
          rw [hb, grade_zero] at heq
          omega
        have hg2 : 0 < MINRES.gamma2 A b (grade A b) := heq ▸ hpre.gamma2_pos h0 le_rfl
        have hr : MINRES.residual A b (grade A b) = 0 :=
          (MINRES.residual_grade_eq_zero_iff_mem_range hA).2
            ((MINRES.residual_grade_eq hA hb).1 hg2.ne')
        have hr' : b - A (MINRES.iterate A b n) = 0 := by rw [heq]; exact hr
        rw [hres, hr', inner_zero_right]
  refine ⟨hmain, fun hx0 => ?_⟩
  have := hpd x (by simpa using hx.mem) hx0
  rw [real_inner_comm] at this
  linarith

end IsMinResidualIterate

end Krylov
