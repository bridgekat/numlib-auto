/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Hermitian
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Pseudoinverse

/-!
# MINRES with singular positive semidefinite preconditioners

Let $E$ and $F$ be finite-dimensional inner product spaces over $\mathbb{K} = \mathbb{R}$ or
$\mathbb{C}$, let $A : E \to E$ be symmetric, $b \in E$, and let the preconditioner be
$M = SS^*$ for a linear map $S : F \to E$, the **subpreconditioner** of §3.1 of
[liu2025obtaining]. Any $F$ is allowed, so $M$ is positive semidefinite and may be singular.
Preconditioned MINRES solves
$$x_t \in \operatorname*{arg\,min}_{x \in \mathcal{K}_t(MA, Mb)} \|b - Ax\|_M, \qquad
\|u\|_M^2 = \langle u, Mu \rangle = \|S^* u\|^2. \tag{3.6}$$
This is MINRES on the projected system $\tilde A = S^* A S$, $\tilde b = S^* b$ followed by
$x_t = S\tilde x_t$ (Algorithm 3.2). Algorithm 3.1 runs the same iteration in $E$ from $A$, $M$ and
$b$ alone: its Lanczos vectors $z_t$ satisfy $S^* z_t = \beta_t\tilde v_t$, and $w_t = Mz_t$.

At the grade $\tilde g$ of $\tilde b$ for $\tilde A$ the minimum-norm refinement of
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Pseudoinverse` transfers to the preconditioned
iterate, with the residual replaced by the two vectors $\hat r = Mr$ and $\check r$, $S^*\check r =
S^* r$, that Algorithm 3.1 updates by recurrences (Theorem 3.7). When
$\operatorname{range} M = \operatorname{range} A$, the iterate at the grade is $A^+ b$ itself
(Corollary 3.8).

## Main definitions

* `Krylov.subprecondLanczos`: the vectors $z_t$ of the preconditioned Lanczos recurrence (3.12),
  with `Krylov.subprecondLanczos.w`, `Krylov.subprecondLanczos.alpha` and
  `Krylov.subprecondLanczos.beta`.
* `Krylov.subprecondMinres`: the iterates $x_t$ of Algorithm 3.1, with the directions
  `Krylov.subprecondMinres.d`, the residual recurrences `Krylov.subprecondMinres.rHat` (3.17a) and
  `Krylov.subprecondMinres.rCheck` (3.18), and the vectors `Krylov.subprecondMinres.dCheck`,
  `Krylov.subprecondMinres.xCheck` of (3.15).

## Main results

* `Krylov.subspace_subpreconditioned_eq`: Lemma 3.1,
  $\mathcal{K}_t(\tilde A, \tilde b) = S^*\mathcal{K}_t(AM, b)$.
* `Krylov.isMinResidual_subpreconditioned_iff`: (3.6) is MINRES on the projected system.
* `Krylov.subpreconditioned_mnRefine`: Theorem 3.7, the minimum-norm refinement.
* `Krylov.subpreconditioned_isMinNormLeastSquaresSolution_of_range_eq`: Corollary 3.8.
* `Krylov.subprecondLanczos_eq`: (3.11) and Lemma 3.3, $S^* z_t = \beta_t\tilde v_t$; with it,
  `Krylov.subprecondMinres_eq` gives $x_t = S\tilde x_t$, so Algorithm 3.1 is Algorithm 3.2.
* `Krylov.isMinResidual_subprecondMinres`: for $t \le \tilde g$, $x_t$ solves (3.6).
* `Krylov.span_subprecondLanczos_eq`: Lemma 3.2.
* `Krylov.subprecondResidual_eq`: Lemma 3.4 and Remark 3.6, $\hat r_t = Mr_t$ and
  $S^*\check r_t = S^* r_t$.
* `Krylov.span_subprecondResidual_le`, `Krylov.span_subprecondResidual_eq`: Lemma 3.5, corrected.

## Implementation notes

* Everything is stated for the operator $S$, with `LinearMap.adjoint S` for $S^*$, and $M$ is an
  arbitrary operator with a hypothesis $M = SS^*$ where needed. The identities
  $\operatorname{range} M = \operatorname{range} S$ and $\|u\|_M = \|S^* u\|$ need no
  pseudoinverse, and the orthogonal projection $P$ onto $\operatorname{range} S$ enters only
  through $S^* u = S^* v \iff Pu = Pv$ (`Krylov.adjoint_apply_eq_iff_starProjection_eq`).
* Lemma 3.1 of [liu2025obtaining] reads $S^\dagger\mathcal{K}_t(MA, Mb)$, which equals
  $S^*\mathcal{K}_t(AM, b)$ since $S^\dagger M = S^*$.
* Algorithm 3.1 runs the recurrences of `Numlib.NumericalLinearAlgebra.Krylov.MINRES.Basic` with
  $u_t = w_t/\beta_t$ for the directions and iterates, $u'_t = w_t/\beta_t$ for $\hat r_t$ and
  $u'_t = z_t/\beta_t$ for $\check r_t$. These quantities depend on $M$ only, not on the factor $S$
  (Remark 3.6).
* Lemma 3.5 of [liu2025obtaining] claims
  $\operatorname{span}\{\hat r_0, \dots, \hat r_{t-1}\} = \mathcal{K}_t(MA, Mb)$. This fails when
  MINRES stagnates ($c_i = 0$); the inclusion holds, and equality holds when $c_i \ne 0$ for
  $1 \le i \le t - 1$.
* The definitions are total, with $x/0 = 0$; after breakdown the vectors vanish. The source sets
  $\beta_0 = \beta_1$, here $\beta_0 = 0$; since $z_0 = 0$ this changes nothing.
-/

open scoped InnerProductSpace

/-- Let $N : F \to E$ and $B : E \to G$ be linear, $c \in G$ and $K \subseteq F$ a subspace. A
vector $x$ minimizes $\|c - Bx\|$ over $NK$ if and only if $x = Ny$ for some $y$ that minimizes
$\|c - BNy\|$ over $K$. -/
theorem isMinResidual_map_iff {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 G] (N : F →ₗ[𝕜] E) (B : E →ₗ[𝕜] G) (c : G) (K : Submodule 𝕜 F)
    (x : E) : IsMinResidual B c 0 (K.map N) x ↔ ∃ y, IsMinResidual (B ∘ₗ N) c 0 K y ∧ N y = x := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ : x ∈ K.map N := by simpa using hx.mem
    refine ⟨y, ⟨by simpa using hy, fun z hz => ?_⟩, rfl⟩
    exact hx.min (N z) (by simpa using Submodule.mem_map_of_mem (f := N) (by simpa using hz))
  · rintro ⟨y, hy, rfl⟩
    refine ⟨by simpa using Submodule.mem_map_of_mem (f := N) (by simpa using hy.mem), ?_⟩
    intro w hw
    obtain ⟨z, hz, rfl⟩ : w ∈ K.map N := by simpa using hw
    exact hy.min z (by simpa using hz)

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace Krylov

open LinearMap

/-! ### The projected system -/

section Projected

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

variable (S : F →ₗ[𝕜] E) (A : E →ₗ[𝕜] E) (b : E)

/-- **Lemma 3.1** of [liu2025obtaining], abstract. Let $S : F \to E$ be linear, $A : E \to E$
linear and $b \in E$, and put $M = SS^*$, $\tilde A = S^* A S$ and $\tilde b = S^* b$. Then for
every $t$
$$\mathcal{K}_t(\tilde A, \tilde b) = S^*\,\mathcal{K}_t(AM, b).$$

The paper writes $S^\dagger \mathcal{K}_t(MA, Mb)$, which is the same space since
$S^\dagger M = S^*$. The companion lemmas `Krylov.map_subspace_subpreconditioned_eq` and
`Krylov.map_subspace_precond_eq` give
$S\,\mathcal{K}_t(\tilde A, \tilde b) = \mathcal{K}_t(MA, Mb) = M\,\mathcal{K}_t(AM, b)$. All
three are `Krylov.map_subspace_of_semiconj`. -/
theorem subspace_subpreconditioned_eq (t : ℕ) :
    subspace (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t =
      (subspace (A ∘ₗ S ∘ₗ adjoint S) b t).map (adjoint S) :=
  (map_subspace_of_semiconj (B := A ∘ₗ S ∘ₗ adjoint S) (C := adjoint S ∘ₗ A ∘ₗ S)
    (fun _ => rfl) b t).symm

/-- With $M = SS^*$, $\tilde A = S^* A S$ and $\tilde b = S^* b$:
$S\,\mathcal{K}_t(\tilde A, \tilde b) = \mathcal{K}_t(MA, Mb)$. -/
theorem map_subspace_subpreconditioned_eq (t : ℕ) :
    (subspace (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t).map S =
      subspace (S ∘ₗ adjoint S ∘ₗ A) ((S ∘ₗ adjoint S) b) t :=
  map_subspace_of_semiconj (B := adjoint S ∘ₗ A ∘ₗ S) (C := S ∘ₗ adjoint S ∘ₗ A)
    (fun _ => rfl) _ t

/-- With $M = SS^*$: $M\,\mathcal{K}_t(AM, b) = \mathcal{K}_t(MA, Mb)$. -/
theorem map_subspace_precond_eq (t : ℕ) :
    (subspace (A ∘ₗ S ∘ₗ adjoint S) b t).map (S ∘ₗ adjoint S) =
      subspace (S ∘ₗ adjoint S ∘ₗ A) ((S ∘ₗ adjoint S) b) t :=
  map_subspace_of_semiconj (B := A ∘ₗ S ∘ₗ adjoint S) (C := S ∘ₗ adjoint S ∘ₗ A)
    (fun _ => rfl) _ t

/-- The seminorm of $M = SS^*$: $\langle u, Mu \rangle = \|S^* u\|^2$. -/
theorem inner_self_comp_adjoint_apply (u : E) :
    ⟪u, (S ∘ₗ adjoint S) u⟫_𝕜 = ((‖adjoint S u‖ ^ 2 : ℝ) : 𝕜) := by
  rw [comp_apply, ← adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- **(3.9)** of [liu2025obtaining]: the residual of the projected system is
$\tilde b - \tilde A y = S^*(b - ASy)$. -/
theorem adjoint_sub_apply_eq (y : F) :
    adjoint S (b - A (S y)) = adjoint S b - (adjoint S ∘ₗ A ∘ₗ S) y := by
  rw [map_sub]
  rfl

/-- **(3.6) ⟺ (3.7)** of [liu2025obtaining]. Let $S : F \to E$, $A : E \to E$, $b \in E$,
$M = SS^*$, $\tilde A = S^* A S$ and $\tilde b = S^* b$. A vector $x \in E$ solves (3.6) at step
$t$,
$$x \in \mathcal{K}_t(MA, Mb), \qquad \|S^*(b - Ax)\| \le \|S^*(b - Ay)\| \quad
\text{for all } y \in \mathcal{K}_t(MA, Mb),$$
if and only if $x = S\tilde x$ for a minimal-residual iterate $\tilde x$ of
$(\tilde A, \tilde b)$ from $0$ at step $t$, the problem (3.7). The residuals are related by
$\tilde b - \tilde A \tilde x = S^*(b - Ax)$ (`Krylov.adjoint_sub_apply_eq`).

The objective $\|S^*(b - Ax)\|$ is the $M$-seminorm $\|b - Ax\|_M$
(`Krylov.inner_self_comp_adjoint_apply`). The proof is `isMinResidual_map_iff` and
`Krylov.map_subspace_subpreconditioned_eq`. -/
theorem isMinResidual_subpreconditioned_iff (t : ℕ) (x : E) :
    IsMinResidual (adjoint S ∘ₗ A) (adjoint S b) 0
        (subspace (S ∘ₗ adjoint S ∘ₗ A) ((S ∘ₗ adjoint S) b) t) x ↔
      ∃ y, IsMinResidualIterate (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) 0 t y ∧ S y = x := by
  rw [← map_subspace_subpreconditioned_eq, isMinResidual_map_iff]
  simp only [IsMinResidualIterate, map_zero, sub_zero]
  rfl

/-- $S^* u = S^* v$ if and only if $Pu = Pv$, where $P$ is the orthogonal projection onto
$\operatorname{range} S$ ($PP^*$ in (3.2) of [liu2025obtaining]): both say
$u - v \perp \operatorname{range} S$. -/
theorem adjoint_apply_eq_iff_starProjection_eq (u v : E) :
    adjoint S u = adjoint S v ↔ (range S).starProjection u = (range S).starProjection v := by
  rw [← sub_eq_zero, ← map_sub, ← mem_ker, ← orthogonal_range, ← sub_eq_zero, ← map_sub,
    Submodule.starProjection_apply_eq_zero_iff]

/-- With $M = SS^*$: $Mu = 0$ if and only if $S^* u = 0$. -/
theorem comp_adjoint_apply_eq_zero_iff (u : E) : (S ∘ₗ adjoint S) u = 0 ↔ adjoint S u = 0 := by
  rw [← mem_ker, ker_self_comp_adjoint, mem_ker]

/-- With $M = SS^*$: if $S^* r' = S^* r$, then $\langle Mr, r' \rangle = \|S^* r\|^2$. -/
theorem inner_comp_adjoint_apply_eq_norm_sq {r r' : E} (h : adjoint S r' = adjoint S r) :
    ⟪(S ∘ₗ adjoint S) r, r'⟫_𝕜 = ((‖adjoint S r‖ ^ 2 : ℝ) : 𝕜) := by
  rw [comp_apply, ← adjoint_inner_right, h, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

variable {S A b}

/-- **Theorem 3.7** of [liu2025obtaining], abstract (MN refinement for preconditioned Hermitian
systems). Let $E$ and $F$ be finite-dimensional, $S : F \to E$ linear, $A : E \to E$ symmetric,
$b \in E$, and put $M = SS^*$, $\tilde A = S^* A S$, $\tilde b = S^* b$. Let $m$ be at least the
grade of $\tilde b$ for $\tilde A$, let $\tilde x$ be a minimal-residual iterate of
$(\tilde A, \tilde b)$ from $0$ at step $m$, with residual $\tilde r = \tilde b - \tilde A\tilde x$,
and put $x = S\tilde x$, $r = b - Ax$, $\hat r = Mr = S\tilde r$. Let $\check r \in E$ satisfy
$S^*\check r = S^* r$, that is $P\check r = Pr$ for the orthogonal projection $P$ onto
$\operatorname{range} S$ (`Krylov.adjoint_apply_eq_iff_starProjection_eq`). Then
$\tilde x^+ = \tilde x - \frac{\langle \tilde r, \tilde x\rangle}{\|\tilde r\|^2}\tilde r$ is the
minimum-norm least-squares solution of $\tilde A y = \tilde b$, and
$$S\tilde x^+ = x - \frac{\langle \check r, x \rangle}{\langle \hat r, \check r \rangle}\,\hat r.$$

Both cases of the source are covered. If $\hat r = 0$, then $\tilde r = 0$
(`Krylov.comp_adjoint_apply_eq_zero_iff`), $\tilde x^+ = \tilde x$ and both sides are $x$. If
$\hat r \ne 0$, then $\langle \hat r, \check r \rangle = \|\tilde r\|^2 > 0$
(`Krylov.inner_comp_adjoint_apply_eq_norm_sq`). The vector $\tilde x^+$ is
`Krylov.mnRefine 𝕜 (b̃ - Ã x̃) x̃`, and the first claim is Theorem 2.2,
`Krylov.IsMinResidualIterate.isMinNormLeastSquaresSolution_mnRefine`, for the symmetric operator
$\tilde A$. -/
theorem subpreconditioned_mnRefine (hA : A.IsSymmetric) {m : ℕ} {y : F}
    (hm : grade (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) ≤ m)
    (hy : IsMinResidualIterate (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) 0 m y) {rc : E}
    (hrc : adjoint S rc = adjoint S (b - A (S y))) :
    (adjoint S ∘ₗ A ∘ₗ S).IsMinNormLeastSquaresSolution (adjoint S b)
        (mnRefine 𝕜 (adjoint S b - (adjoint S ∘ₗ A ∘ₗ S) y) y) ∧
      S (mnRefine 𝕜 (adjoint S b - (adjoint S ∘ₗ A ∘ₗ S) y) y) =
        S y - (⟪rc, S y⟫_𝕜 / ⟪(S ∘ₗ adjoint S) (b - A (S y)), rc⟫_𝕜) •
          (S ∘ₗ adjoint S) (b - A (S y)) := by
  refine ⟨hy.isMinNormLeastSquaresSolution_mnRefine (hA.adjoint_conj S) hm, ?_⟩
  rw [inner_comp_adjoint_apply_eq_norm_sq S hrc, ← adjoint_inner_left, hrc,
    adjoint_sub_apply_eq, mnRefine_eq]
  simp only [map_sub, map_smul, comp_apply]

variable (S A b) in
/-- Let $A$ be symmetric and $\operatorname{range} S = \operatorname{range} A$ (that is,
$\operatorname{range} M = \operatorname{range} A$ for $M = SS^*$). Then the projected system is
consistent: $\tilde b = S^* b \in \operatorname{range}(S^* A S)$. -/
theorem mem_range_subpreconditioned_of_range_eq (hA : A.IsSymmetric)
    (hS : range S = range A) : adjoint S b ∈ range (adjoint S ∘ₗ A ∘ₗ S) := by
  set P := (range A).starProjection
  have hq : adjoint S (b - P b) = 0 := by
    rw [← mem_ker, ← orthogonal_range, hS]
    exact (range A).sub_starProjection_mem_orthogonal b
  obtain ⟨u, hu, hAu⟩ : P b ∈ (range A).map A := by
    rw [hA.map_range_eq_range]
    exact (range A).starProjection_apply_mem b
  rw [← hS] at hu
  obtain ⟨w, rfl⟩ := hu
  refine ⟨w, ?_⟩
  rw [comp_apply, comp_apply, hAu, ← sub_eq_zero, ← map_sub, ← neg_sub, map_neg, hq, neg_zero]

/-- Let $A$ be symmetric and $\operatorname{range} S = \operatorname{range} A$. If $\tilde x$ is a
least-squares solution of $\tilde A y = \tilde b$ for $\tilde A = S^* A S$, $\tilde b = S^* b$,
then $S\tilde x$ is the minimum-norm least-squares solution of $Ax = b$, that is $A^+ b$. -/
theorem isMinNormLeastSquaresSolution_apply_of_range_eq (hA : A.IsSymmetric)
    (hS : range S = range A) {y : F}
    (hy : (adjoint S ∘ₗ A ∘ₗ S).IsLeastSquaresSolution (adjoint S b) y) :
    A.IsMinNormLeastSquaresSolution b (S y) := by
  obtain ⟨w, hw⟩ := mem_range_subpreconditioned_of_range_eq S A b hA hS
  have hexact : (adjoint S ∘ₗ A ∘ₗ S) y = adjoint S b := by
    have h := hy w
    rw [hw, sub_self, norm_zero] at h
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h)).symm
  refine isMinNormLeastSquaresSolution_iff.2 ⟨?_, ?_⟩
  · refine isLeastSquaresSolution_iff_residual_mem_orthogonal.2 ?_
    rw [← hS, orthogonal_range, mem_ker, adjoint_sub_apply_eq, hexact, sub_self]
  · rw [hA.orthogonal_ker_eq_range, ← hS]
    exact mem_range_self S y

/-- **Corollary 3.8** of [liu2025obtaining], abstract. Let $E$ and $F$ be finite-dimensional,
$S : F \to E$ linear, $A : E \to E$ symmetric with $\operatorname{range} S = \operatorname{range} A$
(that is, $\operatorname{range} M = \operatorname{range} A$ for $M = SS^*$), and $b \in E$; put
$\tilde A = S^* A S$ and $\tilde b = S^* b$. Let $m$ be at least the grade of $\tilde b$ for
$\tilde A$ and let $\tilde x$ be a minimal-residual iterate of $(\tilde A, \tilde b)$ from $0$ at
step $m$. Then
$$\hat r = M(b - AS\tilde x) = 0,$$
and $x = S\tilde x$ is the minimum-norm least-squares solution of $Ax = b$, that is $x = A^+ b$.

The projected system is consistent (`Krylov.mem_range_subpreconditioned_of_range_eq`), so
$\tilde r = 0$ at the grade; and $S$ maps every least-squares solution of the projected system to
$A^+ b$ (`Krylov.isMinNormLeastSquaresSolution_apply_of_range_eq`). This replaces the matrix
identity $S(S^* A S)^\dagger S^* = A^\dagger$ of the source. -/
theorem subpreconditioned_isMinNormLeastSquaresSolution_of_range_eq (hA : A.IsSymmetric)
    (hS : range S = range A) {m : ℕ} {y : F}
    (hm : grade (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) ≤ m)
    (hy : IsMinResidualIterate (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) 0 m y) :
    (S ∘ₗ adjoint S) (b - A (S y)) = 0 ∧ A.IsMinNormLeastSquaresSolution b (S y) := by
  have horth := hy.residual_mem_orthogonal_range_of_grade_le (hA.adjoint_conj S) hm
  obtain ⟨w, hw⟩ := mem_range_subpreconditioned_of_range_eq S A b hA hS
  have hr : adjoint S b - (adjoint S ∘ₗ A ∘ₗ S) y = 0 := by
    have hmem : adjoint S b - (adjoint S ∘ₗ A ∘ₗ S) y ∈ range (adjoint S ∘ₗ A ∘ₗ S) := by
      rw [← hw, ← map_sub]
      exact mem_range_self _ _
    exact (inner_self_eq_zero (𝕜 := 𝕜)).1 (Submodule.inner_right_of_mem_orthogonal hmem horth)
  refine ⟨?_, isMinNormLeastSquaresSolution_apply_of_range_eq hA hS ?_⟩
  · rw [comp_adjoint_apply_eq_zero_iff, adjoint_sub_apply_eq, hr]
  · exact isLeastSquaresSolution_iff_residual_mem_orthogonal.2 horth

end Projected

/-! ### The preconditioned Lanczos recurrence -/

section Algorithm

variable (A M : E →ₗ[𝕜] E) (b : E)

/-- The $M$-norm $\sqrt{\operatorname{Re}\langle z, Mz \rangle}$ of the preconditioned Lanczos
recurrence. -/
private noncomputable def mNorm (z : E) : ℝ := √(RCLike.re ⟪z, M z⟫_𝕜)

/-- The coefficient $\operatorname{Re}\langle Mz, AMz \rangle / \|z\|_M^2$ of the preconditioned
Lanczos recurrence. -/
private noncomputable def mAlpha (z : E) : ℝ := RCLike.re ⟪M z, A (M z)⟫_𝕜 / mNorm M z ^ 2

/-- The **preconditioned Lanczos recurrence** (3.12) of Algorithm 3.1 of [liu2025obtaining],
Hermitian column. Let $A, M : E \to E$ be linear and $b \in E$. The vectors $z_t$ are
$z_0 = 0$, $z_1 = b$ and
$$z_{t+1} = \frac{1}{\beta_t} A w_t - \frac{\alpha_t}{\beta_t} z_t
  - \frac{\beta_t}{\beta_{t-1}} z_{t-1} \qquad (t \ge 1),$$
where $w_t = Mz_t$, $\beta_t = \sqrt{\operatorname{Re}\langle z_t, w_t \rangle}$ and
$\alpha_t = \operatorname{Re}\langle w_t, A w_t \rangle / \beta_t^2$
(`Krylov.subprecondLanczos.w`, `Krylov.subprecondLanczos.beta`,
`Krylov.subprecondLanczos.alpha`; `Krylov.subprecondLanczos_add_two`). They depend on $A$, $M$ and
$b$ only. For $M = SS^*$ and symmetric $A$ they are the images of the Lanczos vectors of
$(S^* A S, S^* b)$: $S^* z_t = \beta_t \tilde v_t$ (`Krylov.subprecondLanczos_eq`).

The definition is total, with $x/0 = 0$: after breakdown ($\beta_t = 0$) the vectors are $0$. The
source sets $\beta_0 = \beta_1$; here $\beta_0 = 0$, which makes no difference since $z_0 = 0$. -/
noncomputable def subprecondLanczos : ℕ → E
  | 0 => 0
  | 1 => b
  | t + 2 =>
    ((mNorm M (subprecondLanczos (t + 1)))⁻¹ : 𝕜) • A (M (subprecondLanczos (t + 1))) -
      ((mAlpha A M (subprecondLanczos (t + 1)) / mNorm M (subprecondLanczos (t + 1)) : ℝ) : 𝕜) •
        subprecondLanczos (t + 1) -
      ((mNorm M (subprecondLanczos (t + 1)) / mNorm M (subprecondLanczos t) : ℝ) : 𝕜) •
        subprecondLanczos t

namespace subprecondLanczos

/-- The vectors $w_t = M z_t$ of Algorithm 3.1 of [liu2025obtaining]. -/
noncomputable def w (t : ℕ) : E := M (subprecondLanczos A M b t)

/-- The coefficients $\beta_t = \sqrt{\operatorname{Re}\langle z_t, w_t \rangle}$ of (3.12) and
Lemma 3.3 of [liu2025obtaining]; $\beta_0 = 0$. -/
noncomputable def beta (t : ℕ) : ℝ := √(RCLike.re ⟪subprecondLanczos A M b t, w A M b t⟫_𝕜)

/-- The coefficients $\alpha_t = \operatorname{Re}\langle w_t, A w_t \rangle / \beta_t^2$ of (3.12)
and Lemma 3.3 of [liu2025obtaining]. -/
noncomputable def alpha (t : ℕ) : ℝ := RCLike.re ⟪w A M b t, A (w A M b t)⟫_𝕜 / beta A M b t ^ 2

/-- The scalars of the reflector recurrence of Algorithm 3.1: `MINRES.qr` for the coefficients
$\alpha_t$ (coerced to $\mathbb{K}$) and $\beta_t$. -/
noncomputable abbrev coeffs (t : ℕ) : MINRES.QRCoeffs 𝕜 :=
  MINRES.qr (fun j => (alpha A M b j : 𝕜)) (beta A M b) t

/-- The normalized vectors $u_t = w_t / \beta_t$ of (3.14) ($u_t = 0$ if $\beta_t = 0$). -/
noncomputable def u (t : ℕ) : E := ((beta A M b t : 𝕜)⁻¹) • w A M b t

/-- The normalized vectors $z_t / \beta_t$ of (3.15) and (3.18) ($0$ if $\beta_t = 0$). -/
noncomputable def zNormed (t : ℕ) : E := ((beta A M b t : 𝕜)⁻¹) • subprecondLanczos A M b t

end subprecondLanczos

/-- $z_0 = 0$. -/
@[simp] theorem subprecondLanczos_zero : subprecondLanczos A M b 0 = 0 := rfl

/-- $z_1 = b$. -/
@[simp] theorem subprecondLanczos_one : subprecondLanczos A M b 1 = b := rfl

/-- The recurrence (3.12): $z_{t+2} = \beta_{t+1}^{-1} A w_{t+1} - (\alpha_{t+1}/\beta_{t+1})
z_{t+1} - (\beta_{t+1}/\beta_t) z_t$. -/
theorem subprecondLanczos_add_two (t : ℕ) : subprecondLanczos A M b (t + 2) =
    ((subprecondLanczos.beta A M b (t + 1))⁻¹ : 𝕜) • A (subprecondLanczos.w A M b (t + 1)) -
      ((subprecondLanczos.alpha A M b (t + 1) / subprecondLanczos.beta A M b (t + 1) : ℝ) : 𝕜) •
        subprecondLanczos A M b (t + 1) -
      ((subprecondLanczos.beta A M b (t + 1) / subprecondLanczos.beta A M b t : ℝ) : 𝕜) •
        subprecondLanczos A M b t := rfl

/-- The iterates $x_t$ of **preconditioned MINRES** (Algorithm 3.1 of [liu2025obtaining], Hermitian
column): $x_0 = 0$ and $x_t = x_{t-1} + \tau_t d_t$, with the directions (3.14)
$$d_t = \frac{1}{\gamma^{(2)}_t}\Bigl(\frac{w_t}{\beta_t} - \delta^{(2)}_t d_{t-1}
  - \epsilon_t d_{t-2}\Bigr)$$
and the scalars of the reflector recurrence for the coefficients of
`Krylov.subprecondLanczos A M b`. It is `MINRES.qrIterate` with $u_t = w_t/\beta_t$. The other
vectors of the algorithm are `Krylov.subprecondMinres.d`, `Krylov.subprecondMinres.rHat`,
`Krylov.subprecondMinres.rCheck`, `Krylov.subprecondMinres.dCheck` and
`Krylov.subprecondMinres.xCheck`. -/
noncomputable def subprecondMinres (t : ℕ) : E :=
  MINRES.qrIterate (fun j => (subprecondLanczos.alpha A M b j : 𝕜)) (subprecondLanczos.beta A M b)
    (subprecondLanczos.u A M b) t

namespace subprecondMinres

/-- The directions $d_t$ of (3.14) in Algorithm 3.1 of [liu2025obtaining]. -/
noncomputable def d (t : ℕ) : E :=
  MINRES.qrDirection (fun j => (subprecondLanczos.alpha A M b j : 𝕜))
    (subprecondLanczos.beta A M b) (subprecondLanczos.u A M b) t

/-- The vectors $\hat r_t$ of (3.17a) in Algorithm 3.1 of [liu2025obtaining]: $\hat r_0 = w_1$ and
$\hat r_t = s_t^2 \hat r_{t-1} - \phi_t c_t w_{t+1}/\beta_{t+1}$. -/
noncomputable def rHat (t : ℕ) : E :=
  MINRES.qrResidual (fun j => (subprecondLanczos.alpha A M b j : 𝕜))
    (subprecondLanczos.beta A M b) (subprecondLanczos.w A M b 1) (subprecondLanczos.u A M b) t

/-- The vectors $\check r_t$ of (3.18) in Algorithm 3.1 of [liu2025obtaining]: $\check r_0 = b$ and
$\check r_t = s_t^2 \check r_{t-1} - \phi_t c_t z_{t+1}/\beta_{t+1}$. -/
noncomputable def rCheck (t : ℕ) : E :=
  MINRES.qrResidual (fun j => (subprecondLanczos.alpha A M b j : 𝕜))
    (subprecondLanczos.beta A M b) b (subprecondLanczos.zNormed A M b) t

/-- The directions $\breve d_t$ of (3.15) of [liu2025obtaining], built from $z_t/\beta_t$. -/
noncomputable def dCheck (t : ℕ) : E :=
  MINRES.qrDirection (fun j => (subprecondLanczos.alpha A M b j : 𝕜))
    (subprecondLanczos.beta A M b) (subprecondLanczos.zNormed A M b) t

/-- The vectors $\breve x_t$ of (3.15) of [liu2025obtaining], with $M\breve x_t = x_t$. -/
noncomputable def xCheck (t : ℕ) : E :=
  MINRES.qrIterate (fun j => (subprecondLanczos.alpha A M b j : 𝕜))
    (subprecondLanczos.beta A M b) (subprecondLanczos.zNormed A M b) t

end subprecondMinres

/-- $M \breve x_t = x_t$ for every $t$: the iterate (3.4) of right-preconditioned MINRES. -/
theorem apply_xCheck (t : ℕ) : M (subprecondMinres.xCheck A M b t) = subprecondMinres A M b t := by
  rw [subprecondMinres.xCheck, MINRES.map_qrIterate]
  congr 1
  funext j
  simp [subprecondLanczos.zNormed, subprecondLanczos.u, subprecondLanczos.w]

/-- The span of $f_1, \dots, f_t$ contains only vectors of $\mathcal{K}_t$ when each $f_k$ lies in
$\mathcal{K}_k$. -/
private theorem span_image_Icc_le {G : Type*} [AddCommGroup G] [Module 𝕜 G] (B : G →ₗ[𝕜] G)
    (c : G) {f : ℕ → G} (hf : ∀ k, f k ∈ subspace B c k) (t : ℕ) :
    Submodule.span 𝕜 (f '' Set.Icc 1 t) ≤ subspace B c t :=
  Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact subspace_mono B c hk.2 (hf k))

/-- $z_t \in \mathcal{K}_t(AM, b)$ for every $t$ (Remark 3.6 of [liu2025obtaining]). -/
theorem subprecondLanczos_mem_subspace (t : ℕ) :
    subprecondLanczos A M b t ∈ subspace (A ∘ₗ M) b t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    match t, ih with
    | 0, _ => exact Submodule.zero_mem _
    | 1, _ => exact self_mem_subspace (A ∘ₗ M) b one_pos
    | t + 2, ih =>
      have h1 := ih (t + 1) (by omega)
      have h0 := subspace_mono (A ∘ₗ M) b (show t ≤ t + 2 by omega) (ih t (by omega))
      rw [subprecondLanczos_add_two]
      refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_)
        (Submodule.smul_mem _ _ (subspace_mono (A ∘ₗ M) b (show t + 1 ≤ t + 2 by omega) h1)))
        (Submodule.smul_mem _ _ h0)
      exact map_subspace_le (A ∘ₗ M) b (t + 1) (Submodule.mem_map_of_mem h1)

/-- $w_t \in \mathcal{K}_t(MA, Mb)$ for every $t$ (Remark 3.6 of [liu2025obtaining]). -/
theorem subprecondLanczos.w_mem_subspace (t : ℕ) :
    subprecondLanczos.w A M b t ∈ subspace (M ∘ₗ A) (M b) t :=
  apply_mem_subspace_of_semiconj (N := M) (B := A ∘ₗ M) (C := M ∘ₗ A) (fun _ => rfl)
    (subprecondLanczos_mem_subspace A M b t)

/-- $u_t = w_t / \beta_t \in \mathcal{K}_t(MA, Mb)$. -/
private theorem subprecondLanczos.u_mem_subspace (t : ℕ) :
    subprecondLanczos.u A M b t ∈ subspace (M ∘ₗ A) (M b) t :=
  Submodule.smul_mem _ _ (subprecondLanczos.w_mem_subspace A M b t)

/-- $z_t / \beta_t \in \mathcal{K}_t(AM, b)$. -/
private theorem subprecondLanczos.zNormed_mem_subspace (t : ℕ) :
    subprecondLanczos.zNormed A M b t ∈ subspace (A ∘ₗ M) b t :=
  Submodule.smul_mem _ _ (subprecondLanczos_mem_subspace A M b t)

/-- The iterate $x_t$ of Algorithm 3.1 lies in $\mathcal{K}_t(MA, Mb)$ (Lemma 3.5 of
[liu2025obtaining]). -/
theorem subprecondMinres_mem_subspace (t : ℕ) :
    subprecondMinres A M b t ∈ subspace (M ∘ₗ A) (M b) t :=
  span_image_Icc_le _ _ (subprecondLanczos.u_mem_subspace A M b) t
    (MINRES.qrIterate_mem_span _ _ _ _)

/-- The direction $d_t$ of Algorithm 3.1 lies in $\mathcal{K}_t(MA, Mb)$. -/
theorem subprecondMinres.d_mem_subspace (t : ℕ) :
    subprecondMinres.d A M b t ∈ subspace (M ∘ₗ A) (M b) t :=
  span_image_Icc_le _ _ (subprecondLanczos.u_mem_subspace A M b) t
    (MINRES.qrDirection_mem_span _ _ _ _)

/-- $\breve x_t \in \mathcal{K}_t(AM, b)$. -/
theorem subprecondMinres.xCheck_mem_subspace (t : ℕ) :
    subprecondMinres.xCheck A M b t ∈ subspace (A ∘ₗ M) b t :=
  span_image_Icc_le _ _ (subprecondLanczos.zNormed_mem_subspace A M b) t
    (MINRES.qrIterate_mem_span _ _ _ _)

/-- $\breve d_t \in \mathcal{K}_t(AM, b)$. -/
theorem subprecondMinres.dCheck_mem_subspace (t : ℕ) :
    subprecondMinres.dCheck A M b t ∈ subspace (A ∘ₗ M) b t :=
  span_image_Icc_le _ _ (subprecondLanczos.zNormed_mem_subspace A M b) t
    (MINRES.qrDirection_mem_span _ _ _ _)

/-- $\hat r_t \in \mathcal{K}_{t+1}(MA, Mb)$. -/
theorem subprecondMinres.rHat_mem_subspace (t : ℕ) :
    subprecondMinres.rHat A M b t ∈ subspace (M ∘ₗ A) (M b) (t + 1) :=
  MINRES.qrResidual_mem _ _
    (subspace_mono _ _ (by omega) (subprecondLanczos.w_mem_subspace A M b 1))
    fun k _ hk => subspace_mono _ _ hk (subprecondLanczos.u_mem_subspace A M b k)

/-- $\check r_t \in \mathcal{K}_{t+1}(AM, b)$. -/
theorem subprecondMinres.rCheck_mem_subspace (t : ℕ) :
    subprecondMinres.rCheck A M b t ∈ subspace (A ∘ₗ M) b (t + 1) :=
  MINRES.qrResidual_mem _ _ (self_mem_subspace (A ∘ₗ M) b (Nat.succ_pos t))
    fun k _ hk => subspace_mono _ _ hk (subprecondLanczos.zNormed_mem_subspace A M b k)

/-- **Lemma 3.5** of [liu2025obtaining], inclusion: for every $t$,
$$\operatorname{span}\{\hat r_0, \dots, \hat r_{t-1}\} \subseteq \mathcal{K}_t(MA, Mb).$$
The source claims equality, which fails when MINRES stagnates ($c_i = 0$); equality holds when
$c_i \ne 0$ for $1 \le i \le t - 1$ (`Krylov.span_subprecondResidual_eq`). The iterate $x_t$ lies in
$\mathcal{K}_t(MA, Mb)$ (`Krylov.subprecondMinres_mem_subspace`). -/
theorem span_subprecondResidual_le (t : ℕ) :
    Submodule.span 𝕜 (subprecondMinres.rHat A M b '' Set.Iio t) ≤ subspace (M ∘ₗ A) (M b) t :=
  Submodule.span_le.2 (by
    rintro _ ⟨k, hk, rfl⟩
    exact subspace_mono _ _ (Set.mem_Iio.1 hk) (subprecondMinres.rHat_mem_subspace A M b k))

/-! ### Algorithm 3.1 is Algorithm 3.2 -/

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] {A M b} {S : F →ₗ[𝕜] E}

/-- If $S^* z = \tilde\beta_k \tilde v_k$ for the Lanczos quantities of $(S^* A S, S^* b)$, then
$\sqrt{\operatorname{Re}\langle z, Mz\rangle} = \tilde\beta_k$ and
$\operatorname{Re}\langle Mz, AMz\rangle / \tilde\beta_k^2 = \tilde\alpha_k$. -/
private theorem mNorm_mAlpha_of_adjoint_eq (hM : M = S ∘ₗ adjoint S) {z : E} {k : ℕ}
    (hz : adjoint S z = (MINRES.beta (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) k : 𝕜) •
      MINRES.v (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) k) :
    mNorm M z = MINRES.beta (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) k ∧
      mAlpha A M z = MINRES.alpha (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) k := by
  subst hM
  set β := MINRES.beta (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) k
  set v := MINRES.v (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) k
  have hn : mNorm (S ∘ₗ adjoint S) z = β := by
    rw [mNorm, inner_self_comp_adjoint_apply, RCLike.ofReal_re, Real.sqrt_sq (norm_nonneg _), hz,
      MINRES.norm_beta_smul_v]
  refine ⟨hn, ?_⟩
  have hMz : (S ∘ₗ adjoint S) z = (β : 𝕜) • S v := by rw [comp_apply, hz, map_smul]
  rw [mAlpha, hn, hMz, map_smul, inner_smul_left, inner_smul_right, ← adjoint_inner_right,
    MINRES.alpha_eq_re_inner, RCLike.conj_ofReal, ← mul_assoc, ← RCLike.ofReal_mul,
    RCLike.re_ofReal_mul]
  by_cases hβ : β = 0
  · rw [(MINRES.beta_eq_zero_iff_v_eq_zero _ _ k).1 hβ, hβ]
    simp
  · field_simp
    rfl

/-- The pair of consecutive identities $S^* z_t = \beta_t \tilde v_t$. -/
private theorem adjoint_subprecondLanczos_pair (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S)
    (t : ℕ) :
    adjoint S (subprecondLanczos A M b t) =
        (MINRES.beta (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t : 𝕜) •
          MINRES.v (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t ∧
      adjoint S (subprecondLanczos A M b (t + 1)) =
        (MINRES.beta (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) (t + 1) : 𝕜) •
          MINRES.v (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) (t + 1) := by
  have hÃ : (adjoint S ∘ₗ A ∘ₗ S).IsSymmetric := hA.adjoint_conj S
  induction t with
  | zero =>
    refine ⟨by simp, ?_⟩
    simpa using MINRES.eq_beta_one_smul_v_one (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b)
  | succ t ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨h1, ?_⟩
    obtain ⟨hn0, -⟩ := mNorm_mAlpha_of_adjoint_eq hM h0
    obtain ⟨hn1, ha1⟩ := mNorm_mAlpha_of_adjoint_eq hM h1
    set B := adjoint S ∘ₗ A ∘ₗ S
    set c := adjoint S b
    have hAM : adjoint S (A (M (subprecondLanczos A M b (t + 1)))) =
        (MINRES.beta B c (t + 1) : 𝕜) • B (MINRES.v B c (t + 1)) := by
      rw [← map_smul, ← h1, hM]
      rfl
    change adjoint S (((mNorm M (subprecondLanczos A M b (t + 1)))⁻¹ : 𝕜) •
        A (M (subprecondLanczos A M b (t + 1))) -
      ((mAlpha A M (subprecondLanczos A M b (t + 1)) / mNorm M (subprecondLanczos A M b (t + 1))
        : ℝ) : 𝕜) • subprecondLanczos A M b (t + 1) -
      ((mNorm M (subprecondLanczos A M b (t + 1)) / mNorm M (subprecondLanczos A M b t) : ℝ) : 𝕜) •
        subprecondLanczos A M b t) = _
    rw [map_sub, map_sub, map_smul, map_smul, map_smul, hAM, h0, h1, hn0, hn1, ha1]
    by_cases hβ : MINRES.beta B c (t + 1) = 0
    · have hv : MINRES.v B c (t + 1) = 0 := (MINRES.beta_eq_zero_iff_v_eq_zero _ _ _).1 hβ
      have hβ' : MINRES.beta B c (t + 2) = 0 := by
        have := (MINRES.beta_eq_zero_iff_grade_lt B c (by omega : 1 ≤ t + 1)).1 hβ
        exact (MINRES.beta_eq_zero_iff_grade_lt B c (by omega : 1 ≤ t + 2)).2 (by omega)
      rw [show t + 1 + 1 = t + 2 from rfl, hβ', hβ, hv]
      simp
    · have hprev : ((MINRES.beta B c (t + 1) / MINRES.beta B c t : ℝ) : 𝕜) •
          ((MINRES.beta B c t : 𝕜) • MINRES.v B c t) =
          (MINRES.beta B c (t + 1) : 𝕜) • MINRES.v B c t := by
        by_cases h0' : MINRES.beta B c t = 0
        · simp [h0', (MINRES.beta_eq_zero_iff_v_eq_zero _ _ _).1 h0']
        · rw [smul_smul, ← RCLike.ofReal_mul, div_mul_cancel₀ _ h0']
      rw [hprev, MINRES.apply_v hÃ t, smul_smul, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.2 hβ),
        one_smul, smul_smul, ← RCLike.ofReal_mul, div_mul_cancel₀ _ hβ,
        show t + 1 + 1 = t + 2 from rfl]
      abel

/-- **(3.11) and Lemma 3.3** of [liu2025obtaining], abstract: Algorithm 3.1 is Algorithm 3.2. Let
$E$ and $F$ be finite-dimensional, $S : F \to E$ linear, $M = SS^*$, $A : E \to E$ symmetric and
$b \in E$, and let $\tilde v_t$, $\tilde\alpha_t$ and $\tilde\beta_t$ be the Lanczos vectors and
coefficients of $(\tilde A, \tilde b) = (S^* A S, S^* b)$ in paper indexing (`MINRES.v`,
`MINRES.alpha`, `MINRES.beta`). Then for every $t$ the vectors $z_t$ of
`Krylov.subprecondLanczos A M b` satisfy
$$S^* z_t = \tilde\beta_t \tilde v_t.$$
Consequently $\beta_t = \tilde\beta_t$, $\alpha_t = \tilde\alpha_t$, $w_t = \beta_t S\tilde v_t$ and
$u_t = S\tilde v_t$ (`Krylov.subprecondLanczos.beta_eq`, `Krylov.subprecondLanczos.alpha_eq`,
`Krylov.subprecondLanczos.w_eq`, `Krylov.subprecondLanczos.u_eq`), and the vectors of Algorithm 3.1
are the $S$-images of those of MINRES on $(\tilde A, \tilde b)$: $d_t = S\tilde d_t$ and
$x_t = S\tilde x_t$ (`Krylov.subprecondMinres.d_eq`, `Krylov.subprecondMinres_eq`), while
$S^*\breve d_t = \tilde d_t$ and $S^*\breve x_t = \tilde x_t$, $M\breve x_t = x_t$
(`Krylov.subprecondMinres.adjoint_dCheck`, `Krylov.subprecondMinres.adjoint_xCheck`,
`Krylov.apply_xCheck`). Past the grade $\tilde g$ of $(\tilde A, \tilde b)$, $w_{\tilde g + 1} = 0$,
that is $z_{\tilde g + 1} \in \ker M$ (`Krylov.subprecondLanczos.w_grade_add_one`).

Algorithm 3.1 uses only $A$, $M$ and $b$, so its output is the same for every factor $S$ of $M$
(Remark 3.6). The proof is an induction over consecutive pairs, with the three-term relation
`MINRES.apply_v` of $\tilde A$. -/
theorem subprecondLanczos_eq (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    adjoint S (subprecondLanczos A M b t) =
      (MINRES.beta (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t : 𝕜) •
        MINRES.v (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t :=
  (adjoint_subprecondLanczos_pair hA hM t).1

namespace subprecondLanczos

/-- $\beta_t = \tilde\beta_t$ (Lemma 3.3 of [liu2025obtaining]). -/
theorem beta_eq (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    beta A M b t = MINRES.beta (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t :=
  (mNorm_mAlpha_of_adjoint_eq hM (subprecondLanczos_eq hA hM t)).1

/-- $\alpha_t = \tilde\alpha_t$ (Lemma 3.3 of [liu2025obtaining]). -/
theorem alpha_eq (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    alpha A M b t = MINRES.alpha (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t :=
  (mNorm_mAlpha_of_adjoint_eq hM (subprecondLanczos_eq hA hM t)).2

/-- $w_t = \tilde\beta_t S\tilde v_t$ ((3.11) of [liu2025obtaining]). -/
theorem w_eq (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    w A M b t = (MINRES.beta (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t : 𝕜) •
      S (MINRES.v (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t) := by
  rw [w, LinearMap.congr_fun hM (subprecondLanczos A M b t), comp_apply,
    subprecondLanczos_eq hA hM, map_smul]

/-- $u_t = w_t/\beta_t = S\tilde v_t$. -/
theorem u_eq (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    u A M b t = S (MINRES.v (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t) := by
  rw [u, w_eq hA hM, beta_eq hA hM, smul_smul]
  by_cases h : MINRES.beta (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t = 0
  · rw [(MINRES.beta_eq_zero_iff_v_eq_zero _ _ t).1 h, map_zero, smul_zero]
  · rw [inv_mul_cancel₀ (RCLike.ofReal_ne_zero.2 h), one_smul]

/-- $S^*(z_t/\beta_t) = \tilde v_t$. -/
theorem adjoint_zNormed (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    adjoint S (zNormed A M b t) = MINRES.v (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t := by
  rw [zNormed, map_smul, subprecondLanczos_eq hA hM, beta_eq hA hM, smul_smul]
  by_cases h : MINRES.beta (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t = 0
  · rw [(MINRES.beta_eq_zero_iff_v_eq_zero _ _ t).1 h, smul_zero]
  · rw [inv_mul_cancel₀ (RCLike.ofReal_ne_zero.2 h), one_smul]

/-- $w_t = \beta_t u_t$. -/
theorem w_eq_beta_smul_u (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    w A M b t = (beta A M b t : 𝕜) • u A M b t := by
  rw [w_eq hA hM, u_eq hA hM, beta_eq hA hM]

/-- Past the grade $\tilde g$ of $(\tilde A, \tilde b) = (S^* A S, S^* b)$, Algorithm 3.1 breaks
down: $w_{\tilde g + 1} = M z_{\tilde g + 1} = 0$, that is $z_{\tilde g + 1} \in \ker M$. -/
theorem w_grade_add_one (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) :
    w A M b (grade (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) + 1) = 0 := by
  rw [w_eq hA hM, MINRES.beta_grade_add_one, RCLike.ofReal_zero, zero_smul]

/-- The coefficient sequences of Algorithm 3.1 are those of the Lanczos process of
$(\tilde A, \tilde b)$. -/
private theorem coe_alpha_beta_eq (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) :
    (fun j => (alpha A M b j : 𝕜)) =
        (fun j => (MINRES.alpha (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) j : 𝕜)) ∧
      beta A M b = MINRES.beta (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) :=
  ⟨funext fun j => by rw [alpha_eq hA hM], funext (beta_eq hA hM)⟩

/-- The scalars of the reflector recurrence of Algorithm 3.1 are those of MINRES on
$(\tilde A, \tilde b)$. -/
theorem coeffs_eq (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    coeffs A M b t = MINRES.qr (fun j => (MINRES.alpha (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) j : 𝕜))
      (MINRES.beta (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b)) t := by
  obtain ⟨ha, hb⟩ := coe_alpha_beta_eq (b := b) hA hM
  simp only [coeffs, ha, hb]

end subprecondLanczos

open subprecondLanczos in
/-- $x_t = S\tilde x_t$: the iterates of Algorithm 3.1 are the $S$-images of the MINRES iterates
$\tilde x_t$ of $(\tilde A, \tilde b)$ (Algorithm 3.2 of [liu2025obtaining]). -/
theorem subprecondMinres_eq (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    subprecondMinres A M b t = S (MINRES.iterate (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t) := by
  obtain ⟨ha, hb⟩ := coe_alpha_beta_eq (b := b) hA hM
  rw [subprecondMinres, MINRES.iterate, MINRES.map_qrIterate, ha, hb]
  exact congrArg (MINRES.qrIterate _ _ · t) (funext (u_eq hA hM))

namespace subprecondMinres

open subprecondLanczos

/-- $d_t = S\tilde d_t$ ((3.14) of [liu2025obtaining]). -/
theorem d_eq (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    d A M b t = S (MINRES.d (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t) := by
  obtain ⟨ha, hb⟩ := coe_alpha_beta_eq (b := b) hA hM
  rw [d, MINRES.d, MINRES.map_qrDirection, ha, hb]
  exact congrArg (MINRES.qrDirection _ _ · t) (funext (u_eq hA hM))

/-- $S^*\breve d_t = \tilde d_t$ ((3.15) of [liu2025obtaining]). -/
theorem adjoint_dCheck (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    adjoint S (dCheck A M b t) = MINRES.d (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t := by
  obtain ⟨ha, hb⟩ := coe_alpha_beta_eq (b := b) hA hM
  rw [dCheck, MINRES.d, MINRES.map_qrDirection, ha, hb]
  exact congrArg (MINRES.qrDirection _ _ · t) (funext (adjoint_zNormed hA hM))

/-- $S^*\breve x_t = \tilde x_t$ ((3.15) of [liu2025obtaining]). -/
theorem adjoint_xCheck (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    adjoint S (xCheck A M b t) = MINRES.iterate (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) t := by
  obtain ⟨ha, hb⟩ := coe_alpha_beta_eq (b := b) hA hM
  rw [xCheck, MINRES.iterate, MINRES.map_qrIterate, ha, hb]
  exact congrArg (MINRES.qrIterate _ _ · t) (funext (adjoint_zNormed hA hM))

/-- For every $t$, $\hat r_t$ is the $S$-image of the residual recurrence of MINRES on
$(\tilde A, \tilde b)$. -/
theorem rHat_eq_qrResidual (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    rHat A M b t = S (MINRES.qrResidual
      (fun j => (MINRES.alpha (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) j : 𝕜))
      (MINRES.beta (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b)) (adjoint S b)
      (MINRES.v (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b)) t) := by
  obtain ⟨ha, hb⟩ := coe_alpha_beta_eq (b := b) hA hM
  rw [rHat, MINRES.map_qrResidual, ha, hb]
  congr 1
  · rw [w, LinearMap.congr_fun hM, subprecondLanczos_one]
    rfl
  · exact funext (u_eq hA hM)

/-- For every $t$, $S^*\check r_t$ is the residual recurrence of MINRES on
$(\tilde A, \tilde b)$. -/
theorem adjoint_rCheck_eq_qrResidual (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    adjoint S (rCheck A M b t) = MINRES.qrResidual
      (fun j => (MINRES.alpha (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) j : 𝕜))
      (MINRES.beta (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b)) (adjoint S b)
      (MINRES.v (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b)) t := by
  obtain ⟨ha, hb⟩ := coe_alpha_beta_eq (b := b) hA hM
  rw [rCheck, MINRES.map_qrResidual, ha, hb]
  exact congrArg (MINRES.qrResidual _ _ _ · t) (funext (adjoint_zNormed hA hM))

end subprecondMinres

open subprecondLanczos subprecondMinres in
/-- **Lemma 3.4 and Remark 3.6** of [liu2025obtaining], abstract. Let $E$ and $F$ be
finite-dimensional, $S : F \to E$ linear, $M = SS^*$, $A$ symmetric, $b \in E$, and
$t \le \tilde g$, the grade of $\tilde b = S^* b$ for $\tilde A = S^* A S$. With $x_t$ the iterate
of Algorithm 3.1 and $r_t = b - Ax_t$:
$$\hat r_t = M r_t = S\tilde r_t, \qquad S^*\check r_t = S^* r_t = \tilde r_t,$$
where $\tilde r_t = \tilde b - \tilde A\tilde x_t$ is the residual of MINRES on
$(\tilde A, \tilde b)$. So the recurrences (3.17a) for $\hat r_t$ and (3.18) for $\check r_t$
track the preconditioned residual: $P\check r_t = Pr_t$ for the orthogonal projection $P$ onto
$\operatorname{range} S$ (`Krylov.adjoint_apply_eq_iff_starProjection_eq`), which is the
hypothesis of `Krylov.subpreconditioned_mnRefine`. The memberships of Remark 3.6 are
`Krylov.subprecondLanczos_mem_subspace`, `Krylov.subprecondLanczos.w_mem_subspace`,
`Krylov.subprecondMinres_mem_subspace`, `Krylov.subprecondMinres.d_mem_subspace`,
`Krylov.subprecondMinres.rHat_mem_subspace`, `Krylov.subprecondMinres.rCheck_mem_subspace`,
`Krylov.subprecondMinres.xCheck_mem_subspace` and `Krylov.subprecondMinres.dCheck_mem_subspace`.
-/
theorem subprecondResidual_eq (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) {t : ℕ}
    (ht : t ≤ grade (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b)) :
    rHat A M b t = M (b - A (subprecondMinres A M b t)) ∧
      adjoint S (rCheck A M b t) = adjoint S (b - A (subprecondMinres A M b t)) := by
  have hr := MINRES.residual_eq_qrResidual (hA.adjoint_conj S) ht
  rw [MINRES.residual] at hr
  rw [rHat_eq_qrResidual hA hM, adjoint_rCheck_eq_qrResidual hA hM, ← hr, subprecondMinres_eq hA hM,
    adjoint_sub_apply_eq, LinearMap.congr_fun hM]
  exact ⟨by simp only [comp_apply, map_sub], rfl⟩

/-- The vectors $x_t$ of Algorithm 3.1 solve the preconditioned problem (3.6) of
[liu2025obtaining] for $t \le \tilde g$: they minimize $\|b - Ax\|_M = \|S^*(b - Ax)\|$ over
$\mathcal{K}_t(MA, Mb)$. -/
theorem isMinResidual_subprecondMinres (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) {t : ℕ}
    (ht : t ≤ grade (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b)) :
    IsMinResidual (adjoint S ∘ₗ A) (adjoint S b) 0 (subspace (M ∘ₗ A) (M b) t)
      (subprecondMinres A M b t) := by
  subst hM
  exact (isMinResidual_subpreconditioned_iff S A b t _).2
    ⟨_, MINRES.isMinResidualIterate (hA.adjoint_conj S) ht, (subprecondMinres_eq hA rfl t).symm⟩

/-- $\operatorname{span}\{u_1, \dots, u_t\} = \mathcal{K}_t(MA, Mb)$ for every $t$. -/
private theorem span_u_eq (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    Submodule.span 𝕜 (subprecondLanczos.u A M b '' Set.Icc 1 t) = subspace (M ∘ₗ A) (M b) t := by
  rw [funext (subprecondLanczos.u_eq (b := b) hA hM)]
  change Submodule.span 𝕜 ((S ∘ MINRES.v _ _) '' _) = _
  rw [Set.image_comp, Submodule.span_image, MINRES.span_v, map_subspace_subpreconditioned_eq]
  subst hM
  rfl

/-- If $a_k \ne 0$ for $1 \le k \le t$, then
$\operatorname{span}\{a_1 f_1, \dots, a_t f_t\} = \operatorname{span}\{f_1, \dots, f_t\}$. -/
theorem span_smul_image_Icc {G : Type*} [AddCommGroup G] [Module 𝕜 G] {a : ℕ → 𝕜}
    {f : ℕ → G} {t : ℕ} (ha : ∀ k, 1 ≤ k → k ≤ t → a k ≠ 0) :
    Submodule.span 𝕜 ((fun k => a k • f k) '' Set.Icc 1 t) =
      Submodule.span 𝕜 (f '' Set.Icc 1 t) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨k, hk, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  · rintro _ ⟨k, hk, rfl⟩
    have h : f k = (a k)⁻¹ • (a k • f k) := by
      rw [smul_smul, inv_mul_cancel₀ (ha k hk.1 hk.2), one_smul]
    rw [SetLike.mem_coe, h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)

/-- **Lemma 3.2** of [liu2025obtaining], abstract. Let $E$ and $F$ be finite-dimensional,
$S : F \to E$ linear, $M = SS^*$, $A$ symmetric, $b \in E$, and $t \le \tilde g$, the grade of
$S^* b$ for $S^* A S$. Then
$$\operatorname{span}\{w_1, \dots, w_t\} = \mathcal{K}_t(MA, Mb), \qquad
S^*\operatorname{span}\{z_1, \dots, z_t\} = S^*\mathcal{K}_t(AM, b).$$
The second identity says $P\operatorname{span}\{z_1, \dots, z_t\} = P\mathcal{K}_t(AM, b)$ for the
orthogonal projection $P$ onto $\operatorname{range} S$, since $S^*$ and $P$ have the same kernel
$(\operatorname{range} S)^\perp$ (`Krylov.adjoint_apply_eq_iff_starProjection_eq`). Also
$z_t \in \mathcal{K}_t(AM, b)$ for every $t$ (`Krylov.subprecondLanczos_mem_subspace`). -/
theorem span_subprecondLanczos_eq (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) {t : ℕ}
    (ht : t ≤ grade (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b)) :
    Submodule.span 𝕜 (subprecondLanczos.w A M b '' Set.Icc 1 t) = subspace (M ∘ₗ A) (M b) t ∧
      (Submodule.span 𝕜 (subprecondLanczos A M b '' Set.Icc 1 t)).map (adjoint S) =
        (subspace (A ∘ₗ M) b t).map (adjoint S) := by
  have hβ : ∀ k, 1 ≤ k → k ≤ t →
      (MINRES.beta (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b) k : 𝕜) ≠ 0 := fun k hk hkt =>
    RCLike.ofReal_ne_zero.2 (MINRES.beta_pos_of_le_grade hk (hkt.trans ht)).ne'
  constructor
  · rw [funext (subprecondLanczos.w_eq_beta_smul_u (b := b) hA hM),
      funext (subprecondLanczos.beta_eq (b := b) hA hM),
      span_smul_image_Icc hβ, span_u_eq hA hM]
  · rw [← Submodule.span_image, ← Set.image_comp]
    change Submodule.span 𝕜 ((fun k => adjoint S (subprecondLanczos A M b k)) '' _) = _
    rw [funext (subprecondLanczos_eq (b := b) hA hM), span_smul_image_Icc hβ, MINRES.span_v,
      subspace_subpreconditioned_eq]
    subst hM
    rfl

open subprecondLanczos in
/-- **Lemma 3.5** of [liu2025obtaining], corrected. Let $E$ and $F$ be finite-dimensional,
$S : F \to E$ linear, $M = SS^*$, $A$ symmetric, $b \in E$, $t \le \tilde g$, and let the cosines
$c_i$ of Algorithm 3.1 be nonzero for $1 \le i \le t - 1$. Then
$$\operatorname{span}\{\hat r_0, \dots, \hat r_{t-1}\} = \mathcal{K}_t(MA, Mb).$$
Without the hypothesis on the $c_i$ only the inclusion `Krylov.span_subprecondResidual_le` holds:
when MINRES stagnates, $c_i = 0$ and $\hat r_i = \hat r_{i-1}$. The proof is
`MINRES.span_qrResidual_eq`: each step adds $u_{i+1}$ with the coefficient $\phi_i\bar c_i \ne 0$,
where $\phi_i > 0$ before the grade. -/
theorem span_subprecondResidual_eq (hA : A.IsSymmetric) (hM : M = S ∘ₗ adjoint S) {t : ℕ}
    (ht : t ≤ grade (adjoint S ∘ₗ A ∘ₗ S) (adjoint S b))
    (hc : ∀ i, 1 ≤ i → i < t → (coeffs A M b i).c ≠ 0) :
    Submodule.span 𝕜 (subprecondMinres.rHat A M b '' Set.Iio t) = subspace (M ∘ₗ A) (M b) t := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · simp [subspace_zero]
  have hβ1 : beta A M b 1 ≠ 0 := by
    rw [beta_eq hA hM]
    exact (MINRES.beta_pos_of_le_grade le_rfl (by omega)).ne'
  have hr : subprecondMinres.rHat A M b = MINRES.qrResidual (fun j => (alpha A M b j : 𝕜))
      (beta A M b) (w A M b 1) (u A M b) := rfl
  rw [hr, MINRES.span_qrResidual_eq _ _ ?_ hβ1 ?_, span_u_eq hA hM]
  · rw [w_eq_beta_smul_u hA hM]
  · intro k hk hkt
    refine ⟨hc k hk hkt, ?_⟩
    rw [← coeffs, coeffs_eq hA hM, MINRES.qr_coe]
    exact (MINRES.phi_pos_of_lt_grade (by omega)).ne'

end Algorithm

end Krylov
