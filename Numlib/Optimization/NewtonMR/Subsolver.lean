/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.CurvatureSpec
import Numlib.NumericalLinearAlgebra.Krylov.RelevantSpectrum

/-!
# The MINRES subproblem solver of Newton-MR

The subproblem of the Newton-MR method of [liu2023newton] at a point with gradient $g$ and Hessian
$H$: run MINRES on $\min_s \|H s + g\|$ over the Krylov spaces $\mathcal{K}_t(H, g)$, and stop at
the first iteration $t$ at which either the residual $r_{t-1} = -g - H s_{t-1}$ of the previous
iterate has nonpositive curvature (the NPC condition (7)), returning $(\mathrm{NPC}, r_{t-1})$, or
the inexactness condition (6) $\|H r_{t-1}\| \le \eta\|H s_{t-1}\|$ holds, returning
$(\mathrm{SOL}, s_{t-1})$ (Algorithm 1 of [liu2023newton]). This module defines the solver from
the minimal-residual specification and proves the properties of its output used by Newton-MR: the
descent conditions (8), the curvature facts of Lemmas 12–13, termination by the grade, NPC
detection through the $g$-relevant spectrum (Theorem 1) and the iteration bounds (19)–(20).

## Main definitions

* `NewtonMR.DType`: the two outcomes `sol` and `npc`.
* `NewtonMR.iterate H g m`, `NewtonMR.residual H g m`: $s_m$ and $r_m = -g - H s_m$.
* `NewtonMR.IsNPCAt H g m`, `NewtonMR.IsSOLAt H g η m`: the two tests applied to $r_m$, $s_m$
  (at iteration $t = m + 1$ of Algorithm 1).
* `NewtonMR.stopIndex H g η`: the first $m$ at which a test succeeds.
* `NewtonMR.subsolve H g η : DType × E`: the output of Algorithm 1 (NPC tested first).

## Main results

* `NewtonMR.exists_isNPCAt_or_isSOLAt`, `NewtonMR.stopIndex_le_grade`: the solver stops by
  $m \le$ grade (Algorithm 1 is well defined).
* `NewtonMR.isStrictlyCopositiveOn_of_le_stopIndex`: $H$ is positive definite on
  $\mathcal{K}_m(H, g)$ for $m \le$ `stopIndex` (Lemma 12 of [liu2023newton]).
* `NewtonMR.subsolve_sol_spec`, `NewtonMR.subsolve_npc_spec`: the properties of the two outputs.
* `NewtonMR.exists_isNPCAt_iff`, `NewtonMR.not_isNPCAt_of_forall_pos`: Theorem 1 of
  [liu2023newton].
* `NewtonMR.stopIndex_le_of_abs_le`, `NewtonMR.stopIndex_le_of_nonneg`: iteration bounds of the
  inexactness test, from the corrected Lemma 4 and Corollary 1 with Lemma 5.
* `NewtonMR.stopIndex_le_of_neg`, `NewtonMR.stopIndex_eq_zero_of_forall_nonpos`: iteration
  bounds of NPC detection (Corollary 2, corrected (19)).
* `NewtonMR.exists_subsolve_npc_inner_apply_pos`: the inequality $\langle d, H g\rangle \le 0$ of
  (8) fails for an NPC direction found at the first iteration.

## Implementation notes

* The iterate is the minimum-norm minimal-residual iterate (`Krylov.IsMinNormMinResidualIterate`
  for $H s = -g$ from $0$, unique by `Krylov.existsUnique_isMinNormMinResidualIterate`). For
  $m$ below the grade the minimal-residual iterate is unique and is the MINRES iterate
  (`NewtonMR.eq_iterate_of_lt_grade`); the solver returns an iterate at the grade only when the
  residual there vanishes.
* The NPC test at index $m$ is $r_m \ne 0 \wedge \langle H r_m, r_m\rangle \le 0$. The paper tests
  $c_{t-1}\gamma_t \ge 0$, equivalent for $r_{t-1} \ne 0$ by (29c); the guard $r_m \ne 0$ makes
  the specification total. At the grade $g$ the residual $r_g$ is either $0$, and then the
  inexactness test succeeds, or a direction of zero curvature, so a test always succeeds by the
  grade (`NewtonMR.exists_isNPCAt_or_isSOLAt`).
* The iteration count of Algorithm 1 (one Hessian-vector product per iteration) is
  `stopIndex + 1`.
* `H : E →L[ℝ] E` with `(H : E →ₗ[ℝ] E).IsSymmetric`; $E$ is a finite-dimensional real inner
  product space. Positive definiteness of $H$ on a subspace is `LinearMap.IsStrictlyCopositiveOn`.
-/

open Krylov
open scoped RealInnerProductSpace

namespace NewtonMR

/-- The output type of Algorithm 1 of [liu2023newton]: `sol`, an inexact solution of the
subproblem, or `npc`, a direction of nonpositive curvature. -/
inductive DType
  /-- An inexact solution satisfying the inexactness condition (6). -/
  | sol
  /-- A direction of nonpositive curvature satisfying (7). -/
  | npc
  deriving DecidableEq, Repr

section Iterate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The $m$-th MINRES iterate $s_m$ of [liu2023newton], (5), for $H s = -g$: the minimum-norm
minimizer of $\|H s + g\|$ over $s \in \mathcal{K}_m(H, g)$, that is, the unique $s$ with
`Krylov.IsMinNormMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 m s`. -/
noncomputable def iterate (H : E →L[ℝ] E) (g : E) (m : ℕ) : E :=
  (existsUnique_isMinNormMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 m).exists.choose

/-- The residual $r_m = -g - H s_m$ of the MINRES iterate $s_m$ = `NewtonMR.iterate H g m`. -/
noncomputable def residual (H : E →L[ℝ] E) (g : E) (m : ℕ) : E :=
  -g - H (iterate H g m)

variable {H : E →L[ℝ] E} {g : E} {m : ℕ}

/-- The residual is $r_m = -g - H s_m$, by definition. -/
theorem residual_def : residual H g m = -g - H (iterate H g m) := rfl

/-- The iterate is the minimum-norm minimal-residual iterate. -/
theorem isMinNormMinResidualIterate_iterate :
    IsMinNormMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 m (iterate H g m) :=
  (existsUnique_isMinNormMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 m).exists.choose_spec

/-- The iterate is a minimal-residual iterate for $H s = -g$ from $0$. -/
theorem isMinResidualIterate_iterate :
    IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 m (iterate H g m) :=
  isMinNormMinResidualIterate_iterate.isMinResidualIterate

/-- The minimum-norm minimal-residual iterate is `NewtonMR.iterate`. -/
theorem eq_iterate_of_isMinNormMinResidualIterate {x : E}
    (hx : IsMinNormMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 m x) : x = iterate H g m :=
  (existsUnique_isMinNormMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 m).unique hx
    isMinNormMinResidualIterate_iterate

/-- $\mathcal{K}_m(H, -g) = \mathcal{K}_m(H, g)$. -/
theorem subspace_neg_eq (A : E →ₗ[ℝ] E) (v : E) (m : ℕ) : subspace A (-v) m = subspace A v m := by
  simpa using subspace_smul_of_ne_zero A v (c := (-1 : ℝ)) (by norm_num) m

/-- $-g$ has the same grade as $g$. -/
theorem grade_neg_eq (A : E →ₗ[ℝ] E) (v : E) : grade A (-v) = grade A v := by
  simpa using grade_smul A v (c := (-1 : ℝ)) (by norm_num)

/-- $s_m \in \mathcal{K}_m(H, g)$. -/
theorem iterate_mem_subspace : iterate H g m ∈ subspace (H : E →ₗ[ℝ] E) g m := by
  have h := isMinResidualIterate_iterate (H := H) (g := g) (m := m).mem
  simpa [subspace_neg_eq] using h

/-- $r_m \in \mathcal{K}_{m+1}(H, g)$. -/
theorem residual_mem_subspace_succ : residual H g m ∈ subspace (H : E →ₗ[ℝ] E) g (m + 1) := by
  have h := Krylov.residual_mem_subspace_succ
    (isMinResidualIterate_iterate (H := H) (g := g) (m := m)).mem
  simpa [subspace_neg_eq, residual_def] using h

/-- $s_0 = 0$. -/
@[simp] theorem iterate_zero : iterate H g 0 = 0 := by
  simpa [subspace_zero] using iterate_mem_subspace (H := H) (g := g) (m := 0)

/-- $r_0 = -g$. -/
@[simp] theorem residual_zero : residual H g 0 = -g := by
  simp [residual_def]

/-- If $H$ is injective on $\mathcal{K}_m(H, g)$, then every minimal-residual iterate for
$H s = -g$ at step $m$ is `NewtonMR.iterate H g m`. -/
theorem eq_iterate_of_injOn (hinj : Set.InjOn H (subspace (H : E →ₗ[ℝ] E) g m)) {x : E}
    (hx : IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 m x) : x = iterate H g m := by
  have hinj' : Set.InjOn (H : E →ₗ[ℝ] E) (subspace (H : E →ₗ[ℝ] E) (-g - (H : E →ₗ[ℝ] E) 0) m) := by
    simpa [subspace_neg_eq] using hinj
  exact (existsUnique_isMinResidual_of_injOn (-g) 0 _ hinj').unique hx isMinResidualIterate_iterate

/-- For $m$ less than the grade of $g$, every minimal-residual iterate for $H s = -g$ at step $m$
is `NewtonMR.iterate H g m`: $H$ is injective on $\mathcal{K}_m(H, g)$. -/
theorem eq_iterate_of_lt_grade [FiniteDimensional ℝ E] (hm : m < grade (H : E →ₗ[ℝ] E) g)
    {x : E} (hx : IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 m x) : x = iterate H g m :=
  eq_iterate_of_injOn (injOn_subspace_of_lt_grade hm) hx

/-- For $m$ less than the grade of $g$, the residual $r_m$ is nonzero. -/
theorem residual_ne_zero_of_lt_grade [FiniteDimensional ℝ E]
    (hm : m < grade (H : E →ₗ[ℝ] E) g) : residual H g m ≠ 0 :=
  isMinResidualIterate_iterate.residual_ne_zero_of_lt_grade (by rwa [grade_neg_eq])

/-- (29d) of [liu2023newton]: $\|H s_m\|^2 + \|r_m\|^2 = \|g\|^2$. -/
theorem norm_apply_iterate_sq_add_norm_residual_sq :
    ‖H (iterate H g m)‖ ^ 2 + ‖residual H g m‖ ^ 2 = ‖g‖ ^ 2 := by
  simpa [residual_def] using
    (isMinResidualIterate_iterate (H := H) (g := g) (m := m)).norm_apply_sq_add_norm_residual_sq

/-- $\|H s_m\| \le \|g\|$ ([liu2022minres], Lemma 3.11). -/
theorem norm_apply_iterate_le : ‖H (iterate H g m)‖ ≤ ‖g‖ := by
  have h := norm_apply_iterate_sq_add_norm_residual_sq (H := H) (g := g) (m := m)
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by nlinarith [sq_nonneg ‖residual H g m‖])

/-- (29b) of [liu2023newton]: $\langle r_m, g\rangle = -\|r_m\|^2$. -/
theorem inner_residual_eq_neg_norm_sq : ⟪residual H g m, g⟫ = -‖residual H g m‖ ^ 2 := by
  have h := (isMinResidualIterate_iterate (H := H) (g := g) (m := m)).inner_residual_eq_norm_sq
  simp only [inner_neg_right] at h
  change -⟪residual H g m, g⟫ = ‖residual H g m‖ ^ 2 at h
  linarith

/-- $\langle H s_m, r_m\rangle = 0$: the residual is orthogonal to $H\mathcal{K}_m(H, g)$. -/
theorem inner_apply_iterate_residual : ⟪H (iterate H g m), residual H g m⟫ = 0 :=
  (isMinResidualIterate_iterate (H := H) (g := g) (m := m)).inner_apply_self_residual_eq_zero

/-- (8) for the iterates: $\langle H s_m, g\rangle = -\|H s_m\|^2$. -/
theorem inner_apply_iterate_eq_neg_norm_sq : ⟪H (iterate H g m), g⟫ = -‖H (iterate H g m)‖ ^ 2 := by
  have h := inner_apply_iterate_residual (H := H) (g := g) (m := m)
  rw [residual_def, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq] at h
  linarith

/-- (29a) of [liu2023newton]: for symmetric $H$ and $i \ne j$, $\langle H r_i, r_j\rangle = 0$. -/
theorem inner_apply_residual_residual_eq_zero (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {i j : ℕ}
    (hij : i ≠ j) : ⟪H (residual H g i), residual H g j⟫ = 0 := by
  have h := IsMinResidualIterate.inner_residual_apply_residual_eq_zero hH hij.symm
    (isMinResidualIterate_iterate (H := H) (g := g) (m := j))
    (isMinResidualIterate_iterate (H := H) (g := g) (m := i))
  rw [real_inner_comm]
  exact h

end Iterate

section Tests

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **NPC test** of Algorithm 1 of [liu2023newton] at index $m$ (iteration $t = m + 1$): the
residual $r_m$ is a direction of nonpositive curvature, $r_m \ne 0$ and
$\langle H r_m, r_m\rangle \le 0$ (the NPC condition (7)). -/
def IsNPCAt (H : E →L[ℝ] E) (g : E) (m : ℕ) : Prop :=
  residual H g m ≠ 0 ∧ ⟪H (residual H g m), residual H g m⟫ ≤ 0

/-- The **inexactness test** of Algorithm 1 of [liu2023newton] at index $m$ (iteration
$t = m + 1$): the inexactness condition (6), $\|H r_m\| \le \eta\|H s_m\|$. -/
def IsSOLAt (H : E →L[ℝ] E) (g : E) (η : ℝ) (m : ℕ) : Prop :=
  ‖H (residual H g m)‖ ≤ η * ‖H (iterate H g m)‖

variable {H : E →L[ℝ] E} {g : E} {η : ℝ} {m : ℕ}

/-- The NPC test, unfolded. -/
theorem isNPCAt_iff :
    IsNPCAt H g m ↔ residual H g m ≠ 0 ∧ ⟪H (residual H g m), residual H g m⟫ ≤ 0 := Iff.rfl

/-- The inexactness test, unfolded. -/
theorem isSOLAt_iff : IsSOLAt H g η m ↔ ‖H (residual H g m)‖ ≤ η * ‖H (iterate H g m)‖ :=
  Iff.rfl

/-- If the NPC test fails at $m$ and $r_m \ne 0$, then $\langle H r_m, r_m\rangle > 0$. -/
theorem inner_apply_residual_pos_of_not_isNPCAt (h : ¬ IsNPCAt H g m) (h0 : residual H g m ≠ 0) :
    0 < ⟪H (residual H g m), residual H g m⟫ :=
  not_le.1 fun hle => h ⟨h0, hle⟩

/-- For symmetric $H$, $g \in E$ and $\eta \ge 0$, a test of Algorithm 1 of [liu2023newton]
succeeds at some $m \le$ `Krylov.grade H g`.

At the grade $n$, the residual $r_n$ lies in the $H$-invariant space $\mathcal{K}_n(H, g)$ and is
orthogonal to $H\mathcal{K}_n(H, g)$, so $\langle H r_n, r_n\rangle = 0$: either $r_n = 0$ and the
inexactness test holds, or $r_n$ is a direction of zero curvature. -/
theorem exists_isNPCAt_or_isSOLAt [FiniteDimensional ℝ E] (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (g : E) (hη : 0 ≤ η) :
    ∃ m ≤ grade (H : E →ₗ[ℝ] E) g, IsNPCAt H g m ∨ IsSOLAt H g η m := by
  set n := grade (H : E →ₗ[ℝ] E) g
  refine ⟨n, le_rfl, ?_⟩
  by_cases h0 : residual H g n = 0
  · refine Or.inr ?_
    rw [isSOLAt_iff, h0, map_zero, norm_zero]
    positivity
  · refine Or.inl ⟨h0, le_of_eq ?_⟩
    have hmem : residual H g n ∈ subspace (H : E →ₗ[ℝ] E) (-g - (H : E →ₗ[ℝ] E) 0) n := by
      rw [map_zero, sub_zero, subspace_neg_eq,
        ← subspace_eq_of_grade_le (H : E →ₗ[ℝ] E) g (Nat.le_succ n)]
      exact residual_mem_subspace_succ
    have h := IsMinResidualIterate.inner_apply_residual_eq_zero hH isMinResidualIterate_iterate hmem
    rw [real_inner_comm]
    exact h

open Classical in
/-- The **stopping index** of Algorithm 1 of [liu2023newton]: the least $m$ at which the NPC test
`NewtonMR.IsNPCAt H g m` or the inexactness test `NewtonMR.IsSOLAt H g η m` succeeds, and $0$ if
there is none. For symmetric $H$ and $\eta \ge 0$ it exists and is at most the grade
(`NewtonMR.stopIndex_le_grade`). Algorithm 1 stops at iteration $t$ = `stopIndex H g η + 1`, after
`stopIndex H g η + 1` Hessian-vector products. -/
noncomputable def stopIndex (H : E →L[ℝ] E) (g : E) (η : ℝ) : ℕ :=
  if h : ∃ m, IsNPCAt H g m ∨ IsSOLAt H g η m then Nat.find h else 0

open Classical in
/-- The **output of Algorithm 1** of [liu2023newton], MINRES with the NPC test of Step 4 before the
inexactness test of Step 7: with $m$ = `NewtonMR.stopIndex H g η`, it is $(\mathtt{npc}, r_m)$ if
the NPC test holds at $m$ and $(\mathtt{sol}, s_m)$ otherwise. -/
noncomputable def subsolve (H : E →L[ℝ] E) (g : E) (η : ℝ) : DType × E :=
  if IsNPCAt H g (stopIndex H g η) then (.npc, residual H g (stopIndex H g η))
  else (.sol, iterate H g (stopIndex H g η))

/-- No test succeeds before the stopping index. -/
theorem not_isNPCAt_or_isSOLAt_of_lt_stopIndex (hm : m < stopIndex H g η) :
    ¬ (IsNPCAt H g m ∨ IsSOLAt H g η m) := by
  classical
  unfold stopIndex at hm
  split_ifs at hm with h
  · exact Nat.find_min h hm
  · omega

/-- The stopping index is at most every index at which a test succeeds. -/
theorem stopIndex_le_of_isNPCAt_or_isSOLAt (h : IsNPCAt H g m ∨ IsSOLAt H g η m) :
    stopIndex H g η ≤ m :=
  not_lt.1 fun hlt => not_isNPCAt_or_isSOLAt_of_lt_stopIndex hlt h

/-- For symmetric $H$ and $\eta \ge 0$, a test succeeds at the stopping index. -/
theorem isNPCAt_or_isSOLAt_stopIndex [FiniteDimensional ℝ E]
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hη : 0 ≤ η) :
    IsNPCAt H g (stopIndex H g η) ∨ IsSOLAt H g η (stopIndex H g η) := by
  classical
  obtain ⟨m, -, hm⟩ := exists_isNPCAt_or_isSOLAt hH g hη
  have h : ∃ m, IsNPCAt H g m ∨ IsSOLAt H g η m := ⟨m, hm⟩
  unfold stopIndex
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_spec h

/-- **Algorithm 1 is well defined.** For symmetric $H$ and $\eta \ge 0$, the stopping index is at
most the grade of $g$ (in particular at most $\dim E$), and for $m <$ `stopIndex H g η` neither
test holds at $m$. -/
theorem stopIndex_le_grade [FiniteDimensional ℝ E] (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hη : 0 ≤ η) :
    stopIndex H g η ≤ grade (H : E →ₗ[ℝ] E) g ∧
      ∀ m < stopIndex H g η, ¬ IsNPCAt H g m ∧ ¬ IsSOLAt H g η m := by
  obtain ⟨m, hm, h⟩ := exists_isNPCAt_or_isSOLAt hH g hη
  exact ⟨(stopIndex_le_of_isNPCAt_or_isSOLAt h).trans hm,
    fun i hi => not_or.1 (not_isNPCAt_or_isSOLAt_of_lt_stopIndex hi)⟩

/-- The solver returns $(\mathtt{npc}, r_m)$ when the NPC test holds at the stopping index $m$. -/
theorem subsolve_of_isNPCAt (h : IsNPCAt H g (stopIndex H g η)) :
    subsolve H g η = (.npc, residual H g (stopIndex H g η)) := by
  simp [subsolve, h]

/-- The solver returns $(\mathtt{sol}, s_m)$ when the NPC test fails at the stopping index $m$. -/
theorem subsolve_of_not_isNPCAt (h : ¬ IsNPCAt H g (stopIndex H g η)) :
    subsolve H g η = (.sol, iterate H g (stopIndex H g η)) := by
  simp [subsolve, h]

/-- The solver returns an NPC direction $d$ iff the NPC test holds at the stopping index $m$ and
$d = r_m$. -/
theorem subsolve_eq_npc_iff {d : E} :
    subsolve H g η = (.npc, d) ↔
      IsNPCAt H g (stopIndex H g η) ∧ d = residual H g (stopIndex H g η) := by
  by_cases h : IsNPCAt H g (stopIndex H g η)
  · rw [subsolve_of_isNPCAt h]; simp [h, eq_comm]
  · rw [subsolve_of_not_isNPCAt h]; simp [h]

/-- The solver returns an inexact solution $d$ iff the NPC test fails at the stopping index $m$ and
$d = s_m$. -/
theorem subsolve_eq_sol_iff {d : E} :
    subsolve H g η = (.sol, d) ↔
      ¬ IsNPCAt H g (stopIndex H g η) ∧ d = iterate H g (stopIndex H g η) := by
  by_cases h : IsNPCAt H g (stopIndex H g η)
  · rw [subsolve_of_isNPCAt h]; simp [h]
  · rw [subsolve_of_not_isNPCAt h]; simp [h, eq_comm]

/-- The solver returns either an inexact solution or an NPC direction. -/
theorem subsolve_eq_sol_or_npc : subsolve H g η = (.sol, iterate H g (stopIndex H g η)) ∨
    subsolve H g η = (.npc, residual H g (stopIndex H g η)) := by
  by_cases h : IsNPCAt H g (stopIndex H g η)
  · exact Or.inr (subsolve_of_isNPCAt h)
  · exact Or.inl (subsolve_of_not_isNPCAt h)

end Tests

section Spec

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : E →L[ℝ] E} {g : E} {η : ℝ} {m : ℕ}

/-- **Lemma 12 of [liu2023newton]**, solver form. For symmetric $H$, if the NPC test fails at every
$i < m$, then $H$ is positive definite on $\mathcal{K}_m(H, g)$.

By induction on $m$ with `Krylov.IsMinResidualIterate.isStrictlyCopositiveOn_succ_iff`; beyond the
grade the Krylov spaces stop growing. -/
theorem isStrictlyCopositiveOn_of_forall_not_isNPCAt (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (h : ∀ i < m, ¬ IsNPCAt H g i) :
    (H : E →ₗ[ℝ] E).IsStrictlyCopositiveOn (subspace (H : E →ₗ[ℝ] E) g m) := by
  induction m with
  | zero =>
    intro z hz hz0
    rw [SetLike.mem_coe, subspace_zero, Submodule.mem_bot] at hz
    exact absurd hz hz0
  | succ m ih =>
    have ihm := ih fun i hi => h i (by omega)
    by_cases hm : m + 1 ≤ grade (H : E →ₗ[ℝ] E) g
    · rw [← subspace_neg_eq] at ihm ⊢
      refine (IsMinResidualIterate.isStrictlyCopositiveOn_succ_iff hH isMinResidualIterate_iterate
        (by rwa [grade_neg_eq]) ihm).2 ?_
      exact inner_apply_residual_pos_of_not_isNPCAt (h m (by omega))
        (residual_ne_zero_of_lt_grade (by omega))
    · rw [subspace_eq_of_grade_le _ _ (show grade (H : E →ₗ[ℝ] E) g ≤ m + 1 by omega),
        ← subspace_eq_of_grade_le _ _ (show grade (H : E →ₗ[ℝ] E) g ≤ m by omega)]
      exact ihm

/-- **Lemma 12 of [liu2023newton]** before the solver stops. For symmetric $H$ and
$m \le$ `NewtonMR.stopIndex H g η`, $H$ is positive definite on $\mathcal{K}_m(H, g)$. When the
solver returns an inexact solution, this extends to $m$ = `stopIndex H g η + 1`
(`NewtonMR.isStrictlyCopositiveOn_succ_stopIndex`). -/
theorem isStrictlyCopositiveOn_of_le_stopIndex (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hm : m ≤ stopIndex H g η) :
    (H : E →ₗ[ℝ] E).IsStrictlyCopositiveOn (subspace (H : E →ₗ[ℝ] E) g m) :=
  isStrictlyCopositiveOn_of_forall_not_isNPCAt hH fun i hi hi' =>
    not_isNPCAt_or_isSOLAt_of_lt_stopIndex (η := η) (by omega) (Or.inl hi')

/-- If the NPC test fails at the stopping index $m$ (the solver returns an inexact solution), then
$H$ is positive definite on $\mathcal{K}_{m+1}(H, g)$, which contains $r_m$. -/
theorem isStrictlyCopositiveOn_succ_stopIndex (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (h : ¬ IsNPCAt H g (stopIndex H g η)) :
    (H : E →ₗ[ℝ] E).IsStrictlyCopositiveOn
      (subspace (H : E →ₗ[ℝ] E) g (stopIndex H g η + 1)) :=
  isStrictlyCopositiveOn_of_forall_not_isNPCAt hH fun i hi => by
    rcases Nat.lt_or_ge i (stopIndex H g η) with hlt | hge
    · exact fun hi' => not_isNPCAt_or_isSOLAt_of_lt_stopIndex hlt (Or.inl hi')
    · rwa [show i = stopIndex H g η by omega]

/-- **Lemma 13 of [liu2023newton]**, solver form: if $H$ is symmetric and positive definite on
$\mathcal{K}_m(H, g)$, then $\langle s_m, g\rangle + \langle H s_m, s_m\rangle \le 0$. -/
theorem inner_iterate_add_inner_apply_iterate_nonpos (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hpd : (H : E →ₗ[ℝ] E).IsStrictlyCopositiveOn (subspace (H : E →ₗ[ℝ] E) g m)) :
    ⟪iterate H g m, g⟫ + ⟪H (iterate H g m), iterate H g m⟫ ≤ 0 := by
  have h := (IsMinResidualIterate.inner_sub_inner_apply_nonneg hH isMinResidualIterate_iterate
    (by rwa [subspace_neg_eq])).1
  rw [inner_neg_right] at h
  change 0 ≤ -⟪iterate H g m, g⟫ - ⟪iterate H g m, H (iterate H g m)⟫ at h
  rw [real_inner_comm (iterate H g m) (H (iterate H g m))]
  linarith

omit [FiniteDimensional ℝ E] in
/-- If the NPC test fails at $0$ and $g \ne 0$, then $\langle H g, g\rangle > 0$. -/
theorem inner_apply_pos_of_not_isNPCAt_zero (hg : g ≠ 0) (h : ¬ IsNPCAt H g 0) :
    0 < ⟪H g, g⟫ := by
  have := inner_apply_residual_pos_of_not_isNPCAt h (by simpa using hg)
  simpa using this

/-- **The NPC output.** Let $H$ be symmetric. If `subsolve H g η = (npc, d)` then, with
$m$ = `NewtonMR.stopIndex H g η`: $d = r_m \ne 0$, $\langle H d, d\rangle \le 0$,
$\langle d, g\rangle = -\|d\|^2 < 0$ ((29b) of [liu2023newton]), $\langle d, H g\rangle = 0$ if
$m \ge 1$ ((29a)), $d = -g$ if $m = 0$, and $H$ is positive definite on $\mathcal{K}_m(H, g)$.

For $m = 0$ the inequality $\langle d, H g\rangle \le 0$ of (8) need not hold: then
$\langle d, H g\rangle = -\langle H g, g\rangle \ge 0$
(`NewtonMR.exists_subsolve_npc_inner_apply_pos`). -/
theorem subsolve_npc_spec (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {d : E}
    (h : subsolve H g η = (.npc, d)) :
    d = residual H g (stopIndex H g η) ∧ d ≠ 0 ∧ ⟪H d, d⟫ ≤ 0 ∧ ⟪d, g⟫ = -‖d‖ ^ 2 ∧
      ⟪d, g⟫ < 0 ∧ (1 ≤ stopIndex H g η → ⟪d, H g⟫ = 0) ∧ (stopIndex H g η = 0 → d = -g) ∧
      (H : E →ₗ[ℝ] E).IsStrictlyCopositiveOn (subspace (H : E →ₗ[ℝ] E) g (stopIndex H g η)) := by
  obtain ⟨⟨hne, hcurv⟩, rfl⟩ := subsolve_eq_npc_iff.1 h
  have hdg := inner_residual_eq_neg_norm_sq (H := H) (g := g) (m := stopIndex H g η)
  refine ⟨rfl, hne, hcurv, hdg, ?_, fun hm => ?_, fun hm => by rw [hm, residual_zero],
    isStrictlyCopositiveOn_of_le_stopIndex hH le_rfl⟩
  · rw [hdg]
    exact neg_neg_of_pos (pow_pos (norm_pos_iff.2 hne) 2)
  · have h0 := inner_apply_residual_residual_eq_zero (H := H) (g := g) hH
      (i := 0) (j := stopIndex H g η) (by omega)
    rw [residual_zero, map_neg, inner_neg_left, neg_eq_zero, real_inner_comm] at h0
    exact h0

/-- **The SOL output.** Let $H$ be symmetric, $g \ne 0$ and $\eta \ge 0$. If
`subsolve H g η = (sol, d)` then, with $m$ = `NewtonMR.stopIndex H g η`: $m \ge 1$,
$d = s_m \in \mathcal{K}_m(H, g)$, $d \ne 0$, $\|H r_m\| \le \eta\|H d\|$ ((6) of
[liu2023newton]), $H$ is positive definite on $\mathcal{K}_{m+1}(H, g)$,
$\langle d, g\rangle + \langle H d, d\rangle \le 0$ (Lemma 13), $\langle d, g\rangle < 0$,
$\langle d, H g\rangle = -\|H d\|^2$ ((8)), and $\|H d\| \le \|g\|$. -/
theorem subsolve_sol_spec (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0) (hη : 0 ≤ η) {d : E}
    (h : subsolve H g η = (.sol, d)) :
    1 ≤ stopIndex H g η ∧ d = iterate H g (stopIndex H g η) ∧
      d ∈ subspace (H : E →ₗ[ℝ] E) g (stopIndex H g η) ∧ d ≠ 0 ∧
      ‖H (residual H g (stopIndex H g η))‖ ≤ η * ‖H d‖ ∧
      (H : E →ₗ[ℝ] E).IsStrictlyCopositiveOn
        (subspace (H : E →ₗ[ℝ] E) g (stopIndex H g η + 1)) ∧
      ⟪d, g⟫ + ⟪H d, d⟫ ≤ 0 ∧ ⟪d, g⟫ < 0 ∧ ⟪d, H g⟫ = -‖H d‖ ^ 2 ∧ ‖H d‖ ≤ ‖g‖ := by
  obtain ⟨hnpc, rfl⟩ := subsolve_eq_sol_iff.1 h
  set m := stopIndex H g η with hm
  have hsol : IsSOLAt H g η m := (isNPCAt_or_isSOLAt_stopIndex hH hη).resolve_left hnpc
  have hnpc0 : ¬ IsNPCAt H g 0 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rwa [← h0]
    · exact fun h' => not_isNPCAt_or_isSOLAt_of_lt_stopIndex h0 (Or.inl h')
  have hHg := inner_apply_pos_of_not_isNPCAt_zero hg hnpc0
  have hHg0 : H g ≠ 0 := fun h0 => by rw [h0, inner_zero_left] at hHg; exact lt_irrefl _ hHg
  have hd0 : iterate H g m ≠ 0 := by
    intro h0
    have := hsol
    rw [isSOLAt_iff, residual_def, h0, map_zero, norm_zero, mul_zero, sub_zero, map_neg,
      norm_neg, norm_le_zero_iff] at this
    exact hHg0 this
  have hm1 : 1 ≤ m := by
    by_contra hlt
    exact hd0 (by rw [show m = 0 by omega, iterate_zero])
  have hpd := isStrictlyCopositiveOn_of_le_stopIndex (η := η) (g := g) hH le_rfl
  have hmem : iterate H g m ∈ subspace (H : E →ₗ[ℝ] E) g m := iterate_mem_subspace
  have hl13 := inner_iterate_add_inner_apply_iterate_nonpos hH hpd
  have hcurv : 0 < ⟪H (iterate H g m), iterate H g m⟫ := hpd _ hmem hd0
  refine ⟨hm1, rfl, hmem, hd0, hsol, isStrictlyCopositiveOn_succ_stopIndex hH hnpc, hl13,
    by linarith, ?_, norm_apply_iterate_le⟩
  rw [← inner_apply_iterate_eq_neg_norm_sq]
  exact (hH _ _).symm

/-- **The SOL output with $\eta = 0$.** For symmetric $H$, if `subsolve H g 0` returns an inexact
solution, then the residual at the stopping index vanishes, the stopping index is the grade of $g$,
and $H$ is positive definite on the full Krylov space $\mathcal{K}_n(H, g)$, $n$ the grade.

With $\eta = 0$ the inexactness test says $H r_m = 0$, and then $r_m \ne 0$ would be a direction of
zero curvature, detected first. -/
theorem subsolve_sol_zero_spec (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (h : (subsolve H g 0).1 = .sol) :
    residual H g (stopIndex H g 0) = 0 ∧ stopIndex H g 0 = grade (H : E →ₗ[ℝ] E) g ∧
      (H : E →ₗ[ℝ] E).IsStrictlyCopositiveOn
        (subspace (H : E →ₗ[ℝ] E) g (grade (H : E →ₗ[ℝ] E) g)) := by
  have hnpc : ¬ IsNPCAt H g (stopIndex H g 0) := fun hn => by
    rw [subsolve_of_isNPCAt hn] at h
    exact DType.noConfusion h
  have hsol : IsSOLAt H g 0 (stopIndex H g 0) :=
    (isNPCAt_or_isSOLAt_stopIndex hH le_rfl).resolve_left hnpc
  rw [isSOLAt_iff, zero_mul, norm_le_zero_iff] at hsol
  have hr : residual H g (stopIndex H g 0) = 0 := by
    by_contra hr
    exact hnpc ⟨hr, by rw [hsol, inner_zero_left]⟩
  have hgr : grade (H : E →ₗ[ℝ] E) g ≤ stopIndex H g 0 := by
    have hx := (isMinResidualIterate_iterate (H := H) (g := g) (m := stopIndex H g 0)).mem
    have hle := grade_le_of_apply_eq hx (by
      rw [residual_def, sub_eq_zero] at hr
      exact hr.symm)
    simpa [grade_neg_eq] using hle
  have heq := le_antisymm (stopIndex_le_grade hH le_rfl).1 hgr
  refine ⟨hr, heq, ?_⟩
  have := isStrictlyCopositiveOn_succ_stopIndex hH hnpc
  rw [subspace_eq_of_grade_le _ _ (heq ▸ Nat.le_succ _)] at this
  exact this

omit [FiniteDimensional ℝ E] in
/-- The solver applied to $H = -I$ and $g \ne 0$ returns the NPC direction $-g$ at the first
iteration. -/
theorem subsolve_neg_id (hg : g ≠ 0) :
    subsolve (-ContinuousLinearMap.id ℝ E) g η = (.npc, -g) := by
  have hnpc : IsNPCAt (-ContinuousLinearMap.id ℝ E) g 0 := by
    refine ⟨by simpa using hg, ?_⟩
    simp only [residual_zero]
    simp
  have h0 : stopIndex (-ContinuousLinearMap.id ℝ E) g η = 0 :=
    Nat.le_zero.1 (stopIndex_le_of_isNPCAt_or_isSOLAt (Or.inl hnpc))
  rw [subsolve_of_isNPCAt (h0 ▸ hnpc), h0, residual_zero]

omit [FiniteDimensional ℝ E] in
/-- **The inequality $\langle d, H g\rangle \le 0$ of (8) of [liu2023newton] fails for NPC
directions detected at the first iteration.** On a nontrivial space there are a symmetric $H$ and
$g \ne 0$ such that the solver returns an NPC direction $d$ with
$\langle d, H g\rangle > 0$: $H = -I$, for which $d = r_0 = -g$ and
$\langle d, H g\rangle = \|g\|^2$. In general an NPC direction found at the first iteration is
$d = -g$, with $\langle d, H g\rangle = -\langle H g, g\rangle \ge 0$
(`NewtonMR.subsolve_npc_spec`); the descent property $\langle d, g\rangle < 0$ holds. -/
theorem exists_subsolve_npc_inner_apply_pos [Nontrivial E] (η : ℝ) :
    ∃ (H : E →L[ℝ] E) (g d : E), (H : E →ₗ[ℝ] E).IsSymmetric ∧ g ≠ 0 ∧
      subsolve H g η = (.npc, d) ∧ 0 < ⟪d, H g⟫ := by
  obtain ⟨g, hg⟩ := exists_ne (0 : E)
  refine ⟨-ContinuousLinearMap.id ℝ E, g, -g, fun x y => ?_, hg, subsolve_neg_id hg, ?_⟩
  · simp [inner_neg_left, inner_neg_right]
  · simpa [real_inner_self_eq_norm_sq] using pow_pos (norm_pos_iff.2 hg) 2

end Spec

section Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : E →L[ℝ] E} {g : E} {η : ℝ} {m : ℕ}

/-- The residual $r_m$ lies in the Krylov space at the grade, for every $m$. -/
theorem residual_mem_subspace_grade :
    residual H g m ∈ subspace (H : E →ₗ[ℝ] E) g (grade (H : E →ₗ[ℝ] E) g) := by
  rcases le_total (m + 1) (grade (H : E →ₗ[ℝ] E) g) with h | h
  · exact subspace_mono (A := (H : E →ₗ[ℝ] E)) (v := g) h residual_mem_subspace_succ
  · rw [← subspace_eq_of_grade_le (A := (H : E →ₗ[ℝ] E)) (v := g) h]
    exact residual_mem_subspace_succ

/-- **Theorem 1 of [liu2023newton] (first part).** For symmetric $H$, the NPC test holds at some
$m$ below the grade of $g$ if and only if some $g$-relevant eigenvalue $\mu \in \Psi(H, g)$ is
nonpositive. -/
theorem exists_isNPCAt_iff (hH : (H : E →ₗ[ℝ] E).IsSymmetric) :
    (∃ m < grade (H : E →ₗ[ℝ] E) g, IsNPCAt H g m) ↔
      ∃ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g, μ ≤ 0 := by
  have key := isStrictlyCopositiveOn_fullSubspace_iff hH g
  constructor
  · rintro ⟨m, -, hr0, hcurv⟩
    by_contra hne
    push Not at hne
    have := key.2 hne _ residual_mem_subspace_grade hr0
    exact absurd hcurv (not_le.2 this)
  · rintro ⟨μ, hμ, hμ0⟩
    by_contra hne
    push Not at hne
    have hpd := isStrictlyCopositiveOn_of_forall_not_isNPCAt hH hne
    exact absurd (key.1 hpd μ hμ) (not_lt.2 hμ0)

/-- **Theorem 1 of [liu2023newton] (no NPC).** For symmetric $H$ with every $g$-relevant
eigenvalue positive, the NPC test fails at every step $m$. -/
theorem not_isNPCAt_of_forall_pos (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hpos : ∀ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g, 0 < μ) (m : ℕ) : ¬ IsNPCAt H g m :=
  fun ⟨hr0, hcurv⟩ => absurd hcurv (not_le.2
    ((isStrictlyCopositiveOn_fullSubspace_iff hH g).2 hpos _ residual_mem_subspace_grade hr0))

/-- If every $g$-relevant eigenvalue of the symmetric $H$ is nonpositive and $g \ne 0$, the NPC
test holds at $m = 0$: `stopIndex H g η = 0` and the solver returns $(\mathtt{npc}, -g)$. -/
theorem stopIndex_eq_zero_of_forall_nonpos (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0)
    (hnp : ∀ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g, μ ≤ 0) :
    IsNPCAt H g 0 ∧ stopIndex H g η = 0 := by
  have h0 : IsNPCAt H g 0 := by
    refine ⟨by simpa using hg, ?_⟩
    have h := inner_apply_aeval_apply hH 1 g
    simp only [map_one, Module.End.one_apply, Polynomial.eval_one, one_pow, mul_one] at h
    simp only [residual_zero, map_neg, inner_neg_neg]
    rw [ContinuousLinearMap.coe_coe] at h
    rw [h]
    exact Finset.sum_nonpos fun μ hμ => mul_nonpos_of_nonpos_of_nonneg (hnp μ hμ) (by positivity)
  exact ⟨h0, Nat.le_zero.1 (stopIndex_le_of_isNPCAt_or_isSOLAt (Or.inl h0))⟩

/-- **Iteration bound for NPC detection** (Corollary 2 and the corrected (19) of
[liu2023newton]). Let $H$ be symmetric, $g \ne 0$, $\lambda_1 > 0$ an upper bound of
$\Psi(H, g)$ and $\lambda \in \Psi(H, g)$ negative, with $\kappa = \lambda_1/(-\lambda)$ and
$\nu = \sum_{\mu \in \Psi, \mu \le \lambda}\|P_\mu g\|^2/\sum_{\mu \in \Psi, \mu \ne 0}\|P_\mu
g\|^2$. Then Algorithm 1 stops after at most
$T = \max\{1, \lceil\frac{\sqrt{\kappa + 1}}{4}\log(4\kappa\frac{1 - \nu}{\nu}) + 1\rceil\}$
iterations: `stopIndex H g η + 1 ≤ T`. The form $\langle H z, z\rangle$ is not positive definite
on $\mathcal{K}_T(H, g)$ (`Lanczos.minRitz_nonpos_of_le`), while it is on
$\mathcal{K}_{m}$ for $m \le$ `stopIndex`. Corollary 2 of the source has $4(\kappa + 1)$ in place
of $4\kappa$. -/
theorem stopIndex_le_of_neg (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0) {lam₁ lam : ℝ}
    (hlam₁ : 0 < lam₁) (hle : ∀ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g, μ ≤ lam₁)
    (hlam : lam ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g) (hlam0 : lam < 0) {κ ν : ℝ}
    (hκ : κ = lam₁ / -lam)
    (hν : ν = (∑ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g with μ ≤ lam,
        ‖(Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g‖ ^ 2) /
      ∑ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g with μ ≠ 0,
        ‖(Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g‖ ^ 2) :
    stopIndex H g η + 1 ≤
      max 1 ⌈√(κ + 1) / 4 * Real.log (4 * κ * (1 - ν) / ν) + 1⌉₊ := by
  set T := max 1 ⌈√(κ + 1) / 4 * Real.log (4 * κ * (1 - ν) / ν) + 1⌉₊
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT : √(κ + 1) / 4 * Real.log (4 * κ * (1 - ν) / ν) + 1 ≤ T :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hritz := Lanczos.minRitz_nonpos_of_le hH hlam₁ hle hlam hlam0 hκ hν hT1 hT
  by_contra hlt
  have hpd := isStrictlyCopositiveOn_of_le_stopIndex (g := g) (η := η) hH (m := T) (by omega)
  exact absurd ((isStrictlyCopositiveOn_subspace_iff_minRitz_pos H hg hT1).1 hpd)
    (not_lt.2 hritz)

/-- Pythagoras for the relevant projection $P = U U^\top$:
$\|v\|^2 = \|P v\|^2 + \|v - P v\|^2$. -/
private theorem norm_sq_eq_relevantProjection (A : E →ₗ[ℝ] E) (b v : E) :
    ‖v‖ ^ 2 = ‖relevantProjection A b v‖ ^ 2 + ‖v - relevantProjection A b v‖ ^ 2 := by
  unfold relevantProjection
  set K := ⨆ (μ ∈ relevantEigenvalues A b) (_ : μ ≠ 0), Module.End.eigenspace A μ
  have h := K.starProjection_inner_eq_zero v (K.starProjection v)
    (Submodule.starProjection_apply_mem _ v)
  rw [real_inner_comm] at h
  have := norm_add_sq_eq_norm_sq_add_norm_sq_real h
  rw [add_sub_cancel] at this
  simpa only [sq] using this

/-- $U U^\top$ does not depend on the sign of $b$. -/
private theorem relevantProjection_neg (A : E →ₗ[ℝ] E) (b : E) :
    relevantProjection A (-b) = relevantProjection A b := by
  simp only [relevantProjection, relevantEigenvalues_neg]

/-- For symmetric $H$ and a set $S$ of nonzero relevant eigenvalues, given by a predicate $p$:
$\sum_{\mu \in S}\|P_\mu g\|^2 \le \|U U^\top g\|^2$. -/
private theorem sum_filter_le_norm_relevantProjection_sq (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (p : ℝ → Prop) [DecidablePred p] (hp : ∀ μ, p μ → μ ≠ 0) :
    ∑ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g with p μ,
        ‖(Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g‖ ^ 2 ≤
      ‖relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2 := by
  classical
  rw [norm_relevantProjection_sq hH]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun μ _ => hp μ) fun _ _ _ => by positivity

/-- If $H g \ne 0$ and $\nu\|U U^\top g\|^2 \le \sum_{\mu \in S}\|P_\mu g\|^2$ for a set $S$ of
nonzero relevant eigenvalues, then $\nu \le 1$. -/
private theorem le_one_of_mul_le_sum (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hHg : H g ≠ 0)
    (p : ℝ → Prop) [DecidablePred p] (hp : ∀ μ, p μ → μ ≠ 0) {ν : ℝ}
    (hν : ν * ‖relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2 ≤
      ∑ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g with p μ,
        ‖(Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g‖ ^ 2) : ν ≤ 1 := by
  have hW : 0 < ‖relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2 := by
    have : relevantProjection (H : E →ₗ[ℝ] E) g g ≠ 0 := fun h0 => hHg <| by
      have := apply_relevantProjection_of_mem_subspace hH
        (self_mem_subspace (A := (H : E →ₗ[ℝ] E)) (v := g) (m := 1) one_pos)
      rw [h0, map_zero] at this
      exact this.symm
    have := norm_pos_iff.2 this
    positivity
  have := hν.trans (sum_filter_le_norm_relevantProjection_sq hH p hp)
  nlinarith

/-- The common step of the iteration bounds: Lemma 5 of [liu2023newton] applied to a residual
bound. Let $H$ be symmetric, $\eta > 0$, $c \ge 0$ with $|\mu| \le c$ for every nonzero
$\mu \in \Psi(H, g)$, $S \subseteq \Psi \setminus \{0\}$ given by $p$ with complement given by $q$,
$\nu\|U U^\top g\|^2 \le \sum_{\mu \in S}\|P_\mu g\|^2$ and $\theta' = \frac{\eta^2}{c^2 + \eta^2}
- (1 - \nu) > 0$. If $\|r_m\|^2 \le \sum_{\mu \notin S}\|P_\mu g\|^2 + \theta' \sum_{\mu \in S}
\|P_\mu g\|^2$, then the inexactness test holds at $m$. -/
private theorem isSOLAt_of_norm_residual_sq_le (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hη : 0 < η)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g, μ ≠ 0 → |μ| ≤ c)
    (p q : ℝ → Prop) [DecidablePred p] [DecidablePred q] (hqp : ∀ μ, q μ ↔ ¬ p μ)
    (hp : ∀ μ, p μ → μ ≠ 0) {ν θ' : ℝ}
    (hθ' : θ' = η ^ 2 / (c ^ 2 + η ^ 2) - (1 - ν)) (hθ0 : 0 < θ')
    (hν : ν * ‖relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2 ≤
      ∑ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g with p μ,
        ‖(Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g‖ ^ 2)
    (hr : ‖residual H g m‖ ^ 2 ≤
      ∑ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g with q μ,
          ‖(Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g‖ ^ 2 +
        θ' * ∑ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g with p μ,
          ‖(Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g‖ ^ 2) :
    IsSOLAt H g η m := by
  set A : E →ₗ[ℝ] E := (H : E →ₗ[ℝ] E)
  set Ψ := relevantEigenvalues A g
  set w : ℝ → ℝ := fun μ => ‖(Module.End.eigenspace A μ).starProjection g‖ ^ 2
  set S := ∑ μ ∈ Ψ with p μ, w μ
  have hsplit : ∑ μ ∈ Ψ with q μ, w μ + S = ‖g‖ ^ 2 := by
    rw [norm_sq_eq_sum hH g, Finset.filter_congr fun μ _ => hqp μ, add_comm]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hSW : S ≤ ‖relevantProjection A g g‖ ^ 2 :=
    sum_filter_le_norm_relevantProjection_sq hH p hp
  have hPs : relevantProjection A g (A (iterate H g m)) = A (iterate H g m) :=
    relevantProjection_apply_of_mem_subspace hH iterate_mem_subspace
  have hdiff : residual H g m - relevantProjection A g (residual H g m) =
      -g - -relevantProjection A g g := by
    rw [residual_def, map_sub, map_neg]
    change -g - A (iterate H g m) - (-relevantProjection A g g -
      relevantProjection A g (A (iterate H g m))) = _
    rw [hPs]; abel
  have h1 := norm_sq_eq_relevantProjection A g (residual H g m)
  have h2 := norm_sq_eq_relevantProjection A g (-g)
  rw [hdiff] at h1
  rw [norm_neg, map_neg, norm_neg] at h2
  have hPr : ‖relevantProjection A g (residual H g m)‖ ^ 2 ≤
      η ^ 2 / (c ^ 2 + η ^ 2) * ‖relevantProjection A g (-g)‖ ^ 2 := by
    rw [map_neg, norm_neg]
    have : θ' * (S - ‖relevantProjection A g g‖ ^ 2) +
      (ν * ‖relevantProjection A g g‖ ^ 2 - S) ≤ 0 := by nlinarith
    rw [show η ^ 2 / (c ^ 2 + η ^ 2) = θ' + (1 - ν) by rw [hθ']; ring]
    nlinarith
  have hsol := norm_apply_residual_le_of_norm_relevantProjection_le hH (b := -g)
    (isMinResidualIterate_iterate (H := H) (g := g) (m := m)) hc0
    (by rwa [relevantEigenvalues_neg]) hη
    (by rw [relevantProjection_neg]; exact hPr)
  rw [isSOLAt_iff, residual_def]
  exact hsol

/-- **Iteration bound from the corrected Lemma 4 of [liu2023newton]** ((20) under case (i) of
Assumption 5). Let $H$ be symmetric with $H g \ne 0$, $\eta > 0$, $0 < a \le c$ with $|\mu| \le c$
for every $\mu \in \Psi(H, g)$, and let the eigenvalues of modulus at least $a$ carry the fraction
$\nu$ of $W = \|U U^\top g\|^2$: $\nu W \le \sum_{\mu \in \Psi, |\mu| \ge a}\|P_\mu g\|^2$. If
$\theta' = \frac{\eta^2}{c^2 + \eta^2} - (1 - \nu) > 0$, then
`stopIndex H g η ≤ ⌈c / a / 2 * log (4 / θ') + 1⌉₊`, so Algorithm 1 takes at most
$\lceil\frac{c}{2a}\log\frac4{\theta'} + 2\rceil$ iterations (`stopIndex + 1`).

The proof applies `Krylov.IsMinResidualIterate.norm_residual_sq_le_of_abs_le` with $\theta'$,
removes the kernel part of the residual and concludes with Lemma 5
(`Krylov.norm_apply_residual_le_of_norm_relevantProjection_le`). -/
theorem stopIndex_le_of_abs_le (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hHg : H g ≠ 0) (hη : 0 < η)
    {a c ν : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hc : ∀ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g, |μ| ≤ c)
    (hν : ν * ‖relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2 ≤
      ∑ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g with a ≤ |μ|,
        ‖(Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g‖ ^ 2)
    (hθ : 0 < η ^ 2 / (c ^ 2 + η ^ 2) - (1 - ν)) :
    stopIndex H g η ≤
      ⌈c / a / 2 * Real.log (4 / (η ^ 2 / (c ^ 2 + η ^ 2) - (1 - ν))) + 1⌉₊ := by
  set θ' := η ^ 2 / (c ^ 2 + η ^ 2) - (1 - ν) with hθ'
  have hp : ∀ μ : ℝ, a ≤ |μ| → μ ≠ 0 := fun μ h h0 => by
    rw [h0, abs_zero] at h; linarith
  have hν1 := le_one_of_mul_le_sum hH hHg _ hp hν
  have hθ1 : θ' ≤ 1 := by
    have : η ^ 2 / (c ^ 2 + η ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    linarith
  have hr := IsMinResidualIterate.norm_residual_sq_le_of_abs_le hH (b := -g) ha hac
    (by rwa [relevantEigenvalues_neg]) hθ hθ1 (Nat.le_ceil _)
    (isMinResidualIterate_iterate (H := H) (g := g))
  simp only [relevantEigenvalues_neg, map_neg, norm_neg] at hr
  exact stopIndex_le_of_isNPCAt_or_isSOLAt <| Or.inr <|
    isSOLAt_of_norm_residual_sq_le hH hη (ha.le.trans hac) (fun μ hμ _ => hc μ hμ)
      (fun μ => a ≤ |μ|) (fun μ => |μ| < a) (fun μ => not_le.symm) hp hθ' hθ hν hr

/-- **Iteration bound from Corollary 1 of [liu2023newton]** ((20) under case (ii) of
Assumption 5 when no relevant eigenvalue is negative). As `NewtonMR.stopIndex_le_of_abs_le`, with
$\Psi(H, g) \subseteq [0, c]$ and the eigenvalues at least $a$ in place of those of modulus at
least $a$: `stopIndex H g η ≤ ⌈√(c / a) / 4 * log (4 / θ')⌉₊`, so Algorithm 1 takes at most
$\lceil\frac{\sqrt{c/a}}4\log\frac4{\theta'} + 1\rceil$ iterations (`stopIndex + 1`). -/
theorem stopIndex_le_of_nonneg (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hHg : H g ≠ 0) (hη : 0 < η)
    {a c ν : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hnn : ∀ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g, 0 ≤ μ)
    (hc : ∀ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g, μ ≤ c)
    (hν : ν * ‖relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2 ≤
      ∑ μ ∈ relevantEigenvalues (H : E →ₗ[ℝ] E) g with a ≤ μ,
        ‖(Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g‖ ^ 2)
    (hθ : 0 < η ^ 2 / (c ^ 2 + η ^ 2) - (1 - ν)) :
    stopIndex H g η ≤
      ⌈√(c / a) / 4 * Real.log (4 / (η ^ 2 / (c ^ 2 + η ^ 2) - (1 - ν)))⌉₊ := by
  set θ' := η ^ 2 / (c ^ 2 + η ^ 2) - (1 - ν) with hθ'
  have hp : ∀ μ : ℝ, a ≤ μ → μ ≠ 0 := fun μ h h0 => by rw [h0] at h; linarith
  have hν1 := le_one_of_mul_le_sum hH hHg _ hp hν
  have hθ1 : θ' ≤ 1 := by
    have : η ^ 2 / (c ^ 2 + η ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    linarith
  have hr := IsMinResidualIterate.norm_residual_sq_le_of_nonneg hH (b := -g) ha hac
    (by rwa [relevantEigenvalues_neg]) (by rwa [relevantEigenvalues_neg]) hθ hθ1 (Nat.le_ceil _)
    (isMinResidualIterate_iterate (H := H) (g := g))
  simp only [relevantEigenvalues_neg, map_neg, norm_neg] at hr
  exact stopIndex_le_of_isNPCAt_or_isSOLAt <| Or.inr <|
    isSOLAt_of_norm_residual_sq_le hH hη (ha.le.trans hac)
      (fun μ hμ _ => abs_le.2 ⟨by linarith [hnn μ hμ, ha.le.trans hac], hc μ hμ⟩)
      (fun μ => a ≤ μ) (fun μ => μ < a) (fun μ => not_le.symm) hp hθ' hθ hν hr

end Spectral

end NewtonMR
