/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Subpreconditioned

/-!
# Subpreconditioned MINRES for complex-symmetric systems

Let $E$ and $F$ be finite-dimensional inner product spaces over $\mathbb{K} = \mathbb{R}$ or
$\mathbb{C}$ with conjugations $C$ and $C_F$, let $A : E \to E$ be complex symmetric with respect to
$C$, $b \in E$, and let the preconditioner be $M = SS^*$ for a linear map $S : F \to E$. This is the
complex-symmetric counterpart of `Numlib.NumericalLinearAlgebra.Krylov.MINRES.Subpreconditioned`
(§3.2 and Appendix B of [liu2025obtaining]). The projected system is
$$\tilde A = S^\top A S, \qquad \tilde b = S^\top b, \qquad S^\top = C_F S^* C \tag{B.1}$$
(`LinearMap.transposeWith`); $\tilde A$ is complex symmetric with respect to $C_F$, so
complex-symmetric MINRES (`Numlib.NumericalLinearAlgebra.Krylov.MINRES.ComplexSymmetric`) applies to
it, and the preconditioned iterate is $x_t = S\tilde x_t$. It minimizes $\|S^\top(b - Ax)\|$, the
$\bar M$-seminorm of the residual for matrices, over $M\,C\,\mathcal{S}_t(AM, b)$.

Algorithm 3.1 (complex-symmetric column) runs the same iteration in $E$ from $C$, $A$, $M$ and $b$
alone: its vectors $z_t$ satisfy $S^\top z_t = \beta_t\tilde v_t$, and $w_t = M(Cz_t)$. At the
Saunders grade the minimum-norm refinement transfers (Theorem 3.9), and when
$C\operatorname{range} S = \operatorname{range} A$ the iterate is $A^+ b$ (Corollary 3.10).

## Main definitions

* `Krylov.subprecondSaunders`: the vectors $z_t$ of the preconditioned Saunders recurrence (B.5),
  with `Krylov.subprecondSaunders.w`, `Krylov.subprecondSaunders.alpha` and
  `Krylov.subprecondSaunders.beta`.
* `Krylov.subprecondSaundersMinres`: the iterates $x_t$ of Algorithm 3.1 (complex-symmetric column),
  with the directions `Krylov.subprecondSaundersMinres.d` and the residual recurrences
  `Krylov.subprecondSaundersMinres.rHat` (B.8a) and `Krylov.subprecondSaundersMinres.rCheck` (B.9).

## Main results

* `Krylov.saundersSubspace_subpreconditioned_eq`: Lemma B.1,
  $\mathcal{S}_t(\tilde A, \tilde b) = S^\top\mathcal{S}_t(AM, b)$.
* `Krylov.isMinResidual_subpreconditionedCS_iff`: the corrected first display of Appendix B.
* `Krylov.subpreconditionedCS_mnRefine`: Theorem 3.9, the minimum-norm refinement.
* `Krylov.subpreconditionedCS_isMinNormLeastSquaresSolution_of_range_eq`: Corollary 3.10.
* `Krylov.subprecondSaunders_eq`: Lemmas B.2 and B.3, $S^\top z_t = \beta_t\tilde v_t$; with it,
  `Krylov.subprecondSaundersMinres_eq` gives $x_t = S\tilde x_t$.
* `Krylov.isMinResidual_subprecondSaundersMinres`: for $t \le \tilde g$, $x_t$ is the
  preconditioned iterate.
* `Krylov.span_subprecondSaunders_eq`: Lemma B.2.
* `Krylov.subprecondSaundersResidual_eq`: Lemma B.4 and Remark B.6, $\hat r_t = CMCr_t$ and
  $S^\top\check r_t = S^\top r_t$.
* `Krylov.span_subprecondSaundersResidual_le`, `Krylov.span_subprecondSaundersResidual_eq`:
  Lemma B.5, corrected.

## Implementation notes

* For matrices and entrywise conjugations, $C\,\mathcal{S}_t(AM, b) = \mathcal{S}_t(\bar A\bar M,
  \bar b)$ and $CMC = \bar M$. The search space of the iterates is
  $S\,C_F\,\mathcal{S}_t(\tilde A, \tilde b) = M\,C\,\mathcal{S}_t(AM, b)$
  (`Krylov.map_conj_saundersSubspace_subpreconditioned_eq`); the first display of Appendix B of
  [liu2025obtaining] prints its conjugate, in both forms $\mathcal{S}_t(\bar M A, \bar M b)$ and
  $\bar S\,\mathcal{S}_t(\tilde A, \tilde b)$.
* The recurrences (B.8a) and (B.9) use $\bar c_t$, so both are `MINRES.qrResidual`, with
  $u'_t = Cw_t/\beta_t$ and $u'_t = z_t/\beta_t$. The vector $\hat r_t$ is the image of the
  residual $\tilde r_t$ under the linear map $C S C_F$ (`MINRES.conj_qrResidual`).
* Lemma B.5 of [liu2025obtaining] claims equality of
  $\operatorname{span}\{\hat r_0, \dots, \hat r_{t-1}\}$ with $\bar M\mathcal{S}_t(AM, b)$. This
  fails when MINRES stagnates ($c_i = 0$); the inclusion holds, and equality holds when
  $c_i \ne 0$ for $1 \le i \le t - 1$.
* The definitions are total, with $x/0 = 0$, and take any conjugate-linear $C$ and linear $A$, $M$;
  $\beta_0 = 0$.
-/

open scoped InnerProductSpace

open LinearMap InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace Krylov

/-! ### The projected system -/

section Projected

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] {CE : E →ₗ⋆[𝕜] E} {CF : F →ₗ⋆[𝕜] F}
  (S : F →ₗ[𝕜] E) (A : E →ₗ[𝕜] E) (b : E)

/-- With $S^\top = C_F S^* C_E$: $C_F(S^\top x) = S^*(C_E x)$. -/
theorem conj_transposeWith_apply (hCF : IsConjugation CF) (x : E) :
    CF (transposeWith CF CE S x) = adjoint S (CE x) := by
  rw [transposeWith_apply, hCF.apply_apply]

/-- **Lemma B.1** of [liu2025obtaining], abstract. Let $C_E$, $C_F$ be conjugations, $S : F \to E$
linear, $A : E \to E$ linear, $b \in E$, $M = SS^*$, $S^\top = C_F S^* C_E$
(`LinearMap.transposeWith`), $\tilde A = S^\top A S$ and $\tilde b = S^\top b$. Then for every $t$
$$\mathcal{S}_t(\tilde A, \tilde b) = S^\top\mathcal{S}_t(AM, b),$$
for the Saunders subspaces of $(C_F, \tilde A, \tilde b)$ and $(C_E, AM, b)$. The companion
`Krylov.map_conj_saundersSubspace_subpreconditioned_eq` gives the search space
$S\,C_F\,\mathcal{S}_t(\tilde A, \tilde b) = M\,C_E\,\mathcal{S}_t(AM, b)$ of the iterates. The
proof is `Krylov.map_saundersSubspace_of_semiconj`: $S^\top(AM(C_E x)) = \tilde A(C_F(S^\top x))$.
-/
theorem saundersSubspace_subpreconditioned_eq (hCF : IsConjugation CF) (t : ℕ) :
    saundersSubspace CF (transposeWith CF CE S ∘ₗ A ∘ₗ S) (transposeWith CF CE S b) t =
      (saundersSubspace CE (A ∘ₗ S ∘ₗ adjoint S) b t).map (transposeWith CF CE S) :=
  (map_saundersSubspace_of_semiconj CF (transposeWith CF CE S ∘ₗ A ∘ₗ S)
    (fun x => by simp only [comp_apply, conj_transposeWith_apply S hCF]) b t).symm

/-- The search space of the iterates: with $M = SS^*$ and $S^\top = C_F S^* C_E$,
$$S\,C_F\,\mathcal{S}_t(\tilde A, \tilde b) = M\,C_E\,\mathcal{S}_t(AM, b).$$
For matrices and entrywise conjugations this is
$S\,\overline{\mathcal{S}_t(\tilde A, \tilde b)} = M\mathcal{S}_t(\bar A\bar M, \bar b)$. -/
theorem map_conj_saundersSubspace_subpreconditioned_eq (hCF : IsConjugation CF) (t : ℕ) :
    ((saundersSubspace CF (transposeWith CF CE S ∘ₗ A ∘ₗ S) (transposeWith CF CE S b) t).map
        CF).map S =
      ((saundersSubspace CE (A ∘ₗ S ∘ₗ adjoint S) b t).map CE).map (S ∘ₗ adjoint S) := by
  rw [saundersSubspace_subpreconditioned_eq S A b hCF]
  ext x
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
    exact ⟨CE k, ⟨k, hk, rfl⟩, by rw [conj_transposeWith_apply S hCF, comp_apply]⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, by rw [conj_transposeWith_apply S hCF, comp_apply]⟩

/-- **Appendix B, first display** of [liu2025obtaining], corrected, with (B.2). Let $C_E$, $C_F$
be conjugations, $S : F \to E$, $A : E \to E$ linear, $b \in E$, $M = SS^*$,
$S^\top = C_F S^* C_E$, $\tilde A = S^\top A S$ and $\tilde b = S^\top b$. A vector $x \in E$
minimizes $\|S^\top(b - Ax)\|$ over $M\,C_E\,\mathcal{S}_t(AM, b)$ if and only if $x = S\tilde x$
for a complex-symmetric minimal-residual iterate $\tilde x$ of $(\tilde A, \tilde b)$ at step $t$.
The residuals are related by $\tilde b - \tilde A\tilde x = S^\top(b - Ax)$.

The objective is the $\bar M$-seminorm: $\|S^\top u\| = \|S^*(C_E u)\|$. For matrices and entrywise
conjugations the search space is $M\mathcal{S}_t(\bar A\bar M, \bar b)$; [liu2025obtaining] prints
its conjugate $\mathcal{S}_t(\bar M A, \bar M b)$. -/
theorem isMinResidual_subpreconditionedCS_iff (hCF : IsConjugation CF) (t : ℕ) (x : E) :
    IsMinResidual (transposeWith CF CE S ∘ₗ A) (transposeWith CF CE S b) 0
        (((saundersSubspace CE (A ∘ₗ S ∘ₗ adjoint S) b t).map CE).map (S ∘ₗ adjoint S)) x ↔
      ∃ y, IsSaundersMinResidualIterate CF (transposeWith CF CE S ∘ₗ A ∘ₗ S)
        (transposeWith CF CE S b) t y ∧ S y = x := by
  rw [← map_conj_saundersSubspace_subpreconditioned_eq S A b hCF, isMinResidual_map_iff]
  rfl

variable {S A b}

/-- **Theorem 3.9** of [liu2025obtaining], abstract (MN refinement for preconditioned
complex-symmetric systems). Let $E$ and $F$ be finite-dimensional with conjugations $C_E$, $C_F$,
let $A : E \to E$ be complex symmetric with respect to $C_E$, $S : F \to E$ linear, $b \in E$,
$M = SS^*$, $S^\top = C_F S^* C_E$, $\tilde A = S^\top A S$ and $\tilde b = S^\top b$. Let $m$ be
at least the Saunders grade of $\tilde b$ for $\tilde A$, let $\tilde x$ be a complex-symmetric
minimal-residual iterate of $(\tilde A, \tilde b)$ at step $m$, with residual
$\tilde r = \tilde b - \tilde A\tilde x$, and put $x = S\tilde x$, $r = b - Ax$. Let
$\check r \in E$ satisfy $S^\top\check r = S^\top r$. Then
$\tilde x^+ = \tilde x - \frac{\langle C_F\tilde r, \tilde x\rangle}{\|\tilde r\|^2} C_F\tilde r$
is the minimum-norm least-squares solution of $\tilde A y = \tilde b$, and
$$S\tilde x^+ = x - \frac{\langle C_E\check r, x \rangle}{\langle C_E\hat r, C_E\check r \rangle}
  C_E\hat r,$$
where $\hat r = C_E S C_F\tilde r$, so that $C_E\hat r = M C_E r$.

The hypothesis on $\check r$ says $\bar P\check r = \bar P r$ for the orthogonal projection
$\bar P$ onto $C_E\operatorname{range} S$. If $\hat r = 0$, then $\tilde r = 0$ and both sides are
$x$; otherwise $\langle C_E\hat r, C_E\check r\rangle = \|\tilde r\|^2 > 0$. The first claim is
`Krylov.IsSaundersMinResidualIterate.isMinNormLeastSquaresSolution_mnRefine` for the
complex-symmetric operator $\tilde A$ (`LinearMap.IsComplexSymmetric.transposeWith_comp_comp`). -/
theorem subpreconditionedCS_mnRefine (hCE : IsConjugation CE) (hCF : IsConjugation CF)
    (hA : A.IsComplexSymmetric CE) {m : ℕ} {y : F}
    (hm : saundersGrade CF (transposeWith CF CE S ∘ₗ A ∘ₗ S) (transposeWith CF CE S b) ≤ m)
    (hy : IsSaundersMinResidualIterate CF (transposeWith CF CE S ∘ₗ A ∘ₗ S)
      (transposeWith CF CE S b) m y) {rc : E}
    (hrc : transposeWith CF CE S rc = transposeWith CF CE S (b - A (S y))) :
    (transposeWith CF CE S ∘ₗ A ∘ₗ S).IsMinNormLeastSquaresSolution (transposeWith CF CE S b)
        (mnRefine 𝕜 (CF (transposeWith CF CE S b - (transposeWith CF CE S ∘ₗ A ∘ₗ S) y)) y) ∧
      S (mnRefine 𝕜 (CF (transposeWith CF CE S b - (transposeWith CF CE S ∘ₗ A ∘ₗ S) y)) y) =
        S y - (⟪CE rc, S y⟫_𝕜 / ⟪(S ∘ₗ adjoint S) (CE (b - A (S y))), CE rc⟫_𝕜) •
          (S ∘ₗ adjoint S) (CE (b - A (S y))) := by
  refine ⟨hy.isMinNormLeastSquaresSolution_mnRefine hCF (hA.transposeWith_comp_comp hCE hCF S) hm,
    ?_⟩
  have hu : CF (transposeWith CF CE S b - (transposeWith CF CE S ∘ₗ A ∘ₗ S) y) =
      adjoint S (CE (b - A (S y))) := by
    rw [← conj_transposeWith_apply S hCF]
    simp only [map_sub, comp_apply]
  have hrc' : adjoint S (CE rc) = adjoint S (CE (b - A (S y))) := by
    rw [← conj_transposeWith_apply S hCF, hrc, conj_transposeWith_apply S hCF]
  rw [hu, inner_comp_adjoint_apply_eq_norm_sq S hrc', ← adjoint_inner_left, hrc', mnRefine_eq,
    map_sub, map_smul]
  rfl

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- If $C_E\operatorname{range} S = \operatorname{range} A$, then
$\operatorname{range} S = C_E\operatorname{range} A$. -/
private theorem range_eq_map_range (hCE : IsConjugation CE) (hS : (range S).map CE = range A) :
    range S = (range A).map CE := by
  rw [← hS, hCE.map_map]

/-- $S^\top u = 0$ if and only if $C_E u \perp \operatorname{range} S$. -/
private theorem transposeWith_apply_eq_zero_iff (hCF : IsConjugation CF) (u : E) :
    transposeWith CF CE S u = 0 ↔ CE u ∈ (range S)ᗮ := by
  rw [orthogonal_range, mem_ker, ← conj_transposeWith_apply S hCF, map_eq_zero_iff _ hCF.injective]

variable (S A b) in
/-- Let $A$ be complex symmetric with respect to $C_E$ and
$C_E\operatorname{range} S = \operatorname{range} A$ (for matrices,
$\operatorname{range}\bar M = \operatorname{range} A$). Then the projected system is consistent:
$\tilde b = S^\top b \in \operatorname{range}(S^\top A S)$. -/
theorem mem_range_subpreconditionedCS_of_range_eq (hCE : IsConjugation CE)
    (hCF : IsConjugation CF) (hA : A.IsComplexSymmetric CE) (hS : (range S).map CE = range A) :
    transposeWith CF CE S b ∈ range (transposeWith CF CE S ∘ₗ A ∘ₗ S) := by
  set P := (range A).starProjection
  have hq : transposeWith CF CE S (b - P b) = 0 := by
    rw [transposeWith_apply_eq_zero_iff (S := S) hCF, ← hCE.mem_map_iff, hCE.map_orthogonal, hS]
    exact (range A).sub_starProjection_mem_orthogonal b
  obtain ⟨u, hu, hAu⟩ : P b ∈ (ker A)ᗮ.map A := by
    rw [LinearMap.map_orthogonal_ker_eq_range]
    exact (range A).starProjection_apply_mem b
  rw [hA.orthogonal_ker_eq_map_range hCE, ← range_eq_map_range hCE hS] at hu
  obtain ⟨w, rfl⟩ := hu
  refine ⟨w, ?_⟩
  rw [comp_apply, comp_apply, hAu, ← sub_eq_zero, ← map_sub, ← neg_sub, map_neg, hq, neg_zero]

/-- Let $A$ be complex symmetric with respect to $C_E$ and
$C_E\operatorname{range} S = \operatorname{range} A$. If $\tilde x$ is a least-squares solution of
$\tilde A y = \tilde b$ for $\tilde A = S^\top A S$, $\tilde b = S^\top b$, then $S\tilde x$ is the
minimum-norm least-squares solution of $Ax = b$. -/
theorem isMinNormLeastSquaresSolution_apply_of_map_range_eq (hCE : IsConjugation CE)
    (hCF : IsConjugation CF) (hA : A.IsComplexSymmetric CE) (hS : (range S).map CE = range A)
    {y : F} (hy : (transposeWith CF CE S ∘ₗ A ∘ₗ S).IsLeastSquaresSolution
      (transposeWith CF CE S b) y) :
    A.IsMinNormLeastSquaresSolution b (S y) := by
  obtain ⟨w, hw⟩ := mem_range_subpreconditionedCS_of_range_eq S A b hCE hCF hA hS
  have hexact : (transposeWith CF CE S ∘ₗ A ∘ₗ S) y = transposeWith CF CE S b := by
    have h := hy w
    rw [hw, sub_self, norm_zero] at h
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h)).symm
  refine isMinNormLeastSquaresSolution_iff.2 ⟨?_, ?_⟩
  · refine isLeastSquaresSolution_iff_residual_mem_orthogonal.2 ?_
    rw [← hS, ← hCE.map_orthogonal, hCE.mem_map_iff, ← transposeWith_apply_eq_zero_iff (S := S) hCF,
      map_sub]
    exact sub_eq_zero.2 hexact.symm
  · rw [hA.orthogonal_ker_eq_map_range hCE, ← range_eq_map_range hCE hS]
    exact mem_range_self S y

/-- **Corollary 3.10** of [liu2025obtaining], abstract. Let $E$ and $F$ be finite-dimensional
with conjugations $C_E$, $C_F$, let $A$ be complex symmetric with respect to $C_E$, $S : F \to E$
linear with $C_E\operatorname{range} S = \operatorname{range} A$ (for matrices,
$\operatorname{range}\bar M = \operatorname{range} A$), and $b \in E$; put $M = SS^*$,
$S^\top = C_F S^* C_E$, $\tilde A = S^\top A S$, $\tilde b = S^\top b$. Let $m$ be at least the
Saunders grade of $\tilde b$ for $\tilde A$ and $\tilde x$ a complex-symmetric minimal-residual
iterate of $(\tilde A, \tilde b)$ at step $m$. Then
$$C_E\hat r = M C_E(b - AS\tilde x) = 0,$$
and $x = S\tilde x$ is the minimum-norm least-squares solution of $Ax = b$, that is $x = A^+ b$.

The projected system is consistent (`Krylov.mem_range_subpreconditionedCS_of_range_eq`), which uses
that $A$ maps $(\ker A)^\perp = C_E\operatorname{range} A$ onto $\operatorname{range} A$. -/
theorem subpreconditionedCS_isMinNormLeastSquaresSolution_of_range_eq (hCE : IsConjugation CE)
    (hCF : IsConjugation CF) (hA : A.IsComplexSymmetric CE) (hS : (range S).map CE = range A)
    {m : ℕ} {y : F}
    (hm : saundersGrade CF (transposeWith CF CE S ∘ₗ A ∘ₗ S) (transposeWith CF CE S b) ≤ m)
    (hy : IsSaundersMinResidualIterate CF (transposeWith CF CE S ∘ₗ A ∘ₗ S)
      (transposeWith CF CE S b) m y) :
    (S ∘ₗ adjoint S) (CE (b - A (S y))) = 0 ∧ A.IsMinNormLeastSquaresSolution b (S y) := by
  have hÃ := hA.transposeWith_comp_comp hCE hCF S
  have hexact := hy.apply_eq_of_mem_range_of_grade_le hCF hÃ
    (mem_range_subpreconditionedCS_of_range_eq S A b hCE hCF hA hS) hm
  refine ⟨?_, isMinNormLeastSquaresSolution_apply_of_map_range_eq hCE hCF hA hS ?_⟩
  · have h0 : transposeWith CF CE S (b - A (S y)) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 hexact.symm
    rw [comp_apply, ← conj_transposeWith_apply S hCF, h0, map_zero, map_zero]
  · intro w
    rw [hexact, sub_self, norm_zero]
    exact norm_nonneg _

end Projected

/-! ### The preconditioned Saunders recurrence -/

section Algorithm

variable (C : E →ₗ⋆[𝕜] E) (A M : E →ₗ[𝕜] E) (b : E)

/-- The seminorm $\sqrt{\operatorname{Re}\langle Cz, M(Cz) \rangle}$ of the preconditioned Saunders
recurrence. -/
private noncomputable def csNorm (z : E) : ℝ := √(RCLike.re ⟪C z, M (C z)⟫_𝕜)

/-- The coefficient $\langle C(M(Cz)), AM(Cz) \rangle / \|Cz\|_M^2$ of the preconditioned Saunders
recurrence. -/
private noncomputable def csAlpha (z : E) : 𝕜 :=
  ⟪C (M (C z)), A (M (C z))⟫_𝕜 / ((csNorm C M z ^ 2 : ℝ) : 𝕜)

/-- The **preconditioned Saunders recurrence** (B.5) of Algorithm 3.1 of [liu2025obtaining],
complex-symmetric column. Let $C : E \to E$ be conjugate-linear, $A, M : E \to E$ linear and
$b \in E$. The vectors $z_t$ are $z_0 = 0$, $z_1 = b$ and
$$z_{t+1} = \frac{1}{\beta_t} A w_t - \frac{\alpha_t}{\beta_t} z_t
  - \frac{\beta_t}{\beta_{t-1}} z_{t-1} \qquad (t \ge 1),$$
where $w_t = M(Cz_t)$, $\beta_t = \sqrt{\operatorname{Re}\langle Cz_t, w_t \rangle}$ and
$\alpha_t = \langle Cw_t, Aw_t \rangle / \beta_t^2$ (`Krylov.subprecondSaunders.w`,
`Krylov.subprecondSaunders.beta`, `Krylov.subprecondSaunders.alpha`;
`Krylov.subprecondSaunders_add_two`). For $M = SS^*$, a conjugation $C$ and complex-symmetric $A$
they are the images of the Saunders vectors of $(S^\top A S, S^\top b)$:
$S^\top z_t = \beta_t\tilde v_t$ (`Krylov.subprecondSaunders_eq`).

The definition is total, with $x/0 = 0$: after breakdown the vectors are $0$. Here $\beta_0 = 0$,
which makes no difference since $z_0 = 0$. -/
noncomputable def subprecondSaunders : ℕ → E
  | 0 => 0
  | 1 => b
  | t + 2 =>
    ((csNorm C M (subprecondSaunders (t + 1)))⁻¹ : 𝕜) • A (M (C (subprecondSaunders (t + 1)))) -
      (csAlpha C A M (subprecondSaunders (t + 1)) /
        (csNorm C M (subprecondSaunders (t + 1)) : 𝕜)) • subprecondSaunders (t + 1) -
      ((csNorm C M (subprecondSaunders (t + 1)) / csNorm C M (subprecondSaunders t) : ℝ) : 𝕜) •
        subprecondSaunders t

namespace subprecondSaunders

/-- The vectors $w_t = M(Cz_t)$ of (B.4) in [liu2025obtaining]. -/
noncomputable def w (t : ℕ) : E := M (C (subprecondSaunders C A M b t))

/-- The coefficients $\beta_t = \sqrt{\operatorname{Re}\langle Cz_t, w_t \rangle}$ of (B.5) and
Lemma B.3 of [liu2025obtaining]; $\beta_0 = 0$. -/
noncomputable def beta (t : ℕ) : ℝ := √(RCLike.re ⟪C (subprecondSaunders C A M b t), w C A M b t⟫_𝕜)

/-- The coefficients $\alpha_t = \langle Cw_t, Aw_t \rangle / \beta_t^2$ of (B.5) and Lemma B.3 of
[liu2025obtaining]. -/
noncomputable def alpha (t : ℕ) : 𝕜 :=
  ⟪C (w C A M b t), A (w C A M b t)⟫_𝕜 / ((beta C A M b t ^ 2 : ℝ) : 𝕜)

/-- The scalars of the reflector recurrence of Algorithm 3.1 (complex-symmetric column):
`MINRES.qr` for the coefficients $\alpha_t$ and $\beta_t$. -/
noncomputable abbrev coeffs (t : ℕ) : MINRES.QRCoeffs 𝕜 :=
  MINRES.qr (alpha C A M b) (beta C A M b) t

/-- The normalized vectors $u_t = w_t / \beta_t$ of (B.7) ($u_t = 0$ if $\beta_t = 0$). -/
noncomputable def u (t : ℕ) : E := ((beta C A M b t : 𝕜)⁻¹) • w C A M b t

/-- The normalized vectors $z_t / \beta_t$ of (B.9) ($0$ if $\beta_t = 0$). -/
noncomputable def zNormed (t : ℕ) : E := ((beta C A M b t : 𝕜)⁻¹) • subprecondSaunders C A M b t

end subprecondSaunders

/-- $z_0 = 0$. -/
@[simp] theorem subprecondSaunders_zero : subprecondSaunders C A M b 0 = 0 := rfl

/-- $z_1 = b$. -/
@[simp] theorem subprecondSaunders_one : subprecondSaunders C A M b 1 = b := rfl

/-- The recurrence (B.5): $z_{t+2} = \beta_{t+1}^{-1} A w_{t+1} - (\alpha_{t+1}/\beta_{t+1})
z_{t+1} - (\beta_{t+1}/\beta_t) z_t$. -/
theorem subprecondSaunders_add_two (t : ℕ) : subprecondSaunders C A M b (t + 2) =
    ((subprecondSaunders.beta C A M b (t + 1))⁻¹ : 𝕜) • A (subprecondSaunders.w C A M b (t + 1)) -
      (subprecondSaunders.alpha C A M b (t + 1) / (subprecondSaunders.beta C A M b (t + 1) : 𝕜)) •
        subprecondSaunders C A M b (t + 1) -
      ((subprecondSaunders.beta C A M b (t + 1) / subprecondSaunders.beta C A M b t : ℝ) : 𝕜) •
        subprecondSaunders C A M b t := rfl

/-- The iterates $x_t$ of **preconditioned complex-symmetric MINRES** (Algorithm 3.1 of
[liu2025obtaining], complex-symmetric column): `MINRES.qrIterate` for the coefficients of
`Krylov.subprecondSaunders C A M b` with $u_t = w_t/\beta_t$ (B.7). The other vectors of the
algorithm are `Krylov.subprecondSaundersMinres.d`, `Krylov.subprecondSaundersMinres.rHat` and
`Krylov.subprecondSaundersMinres.rCheck`. -/
noncomputable def subprecondSaundersMinres (t : ℕ) : E :=
  MINRES.qrIterate (subprecondSaunders.alpha C A M b) (subprecondSaunders.beta C A M b)
    (subprecondSaunders.u C A M b) t

namespace subprecondSaundersMinres

/-- The directions $d_t$ of (B.7) in Algorithm 3.1 of [liu2025obtaining]. -/
noncomputable def d (t : ℕ) : E :=
  MINRES.qrDirection (subprecondSaunders.alpha C A M b) (subprecondSaunders.beta C A M b)
    (subprecondSaunders.u C A M b) t

/-- The vectors $\hat r_t$ of (B.8a) in Algorithm 3.1 of [liu2025obtaining]: $\hat r_0 = Cw_1$ and
$\hat r_t = s_t^2 \hat r_{t-1} - \phi_t \bar c_t\, Cw_{t+1}/\beta_{t+1}$. -/
noncomputable def rHat (t : ℕ) : E :=
  MINRES.qrResidual (subprecondSaunders.alpha C A M b) (subprecondSaunders.beta C A M b)
    (C (subprecondSaunders.w C A M b 1)) (fun j => C (subprecondSaunders.u C A M b j)) t

/-- The vectors $\check r_t$ of (B.9) in Algorithm 3.1 of [liu2025obtaining]: $\check r_0 = b$ and
$\check r_t = s_t^2 \check r_{t-1} - \phi_t \bar c_t z_{t+1}/\beta_{t+1}$. -/
noncomputable def rCheck (t : ℕ) : E :=
  MINRES.qrResidual (subprecondSaunders.alpha C A M b) (subprecondSaunders.beta C A M b) b
    (subprecondSaunders.zNormed C A M b) t

end subprecondSaundersMinres

variable {C A M b} in
/-- If $x \in \mathcal{S}_k(AM, b)$ and $k \le t$, then $M(Cx) \in M\,C\,\mathcal{S}_t(AM, b)$. -/
private theorem apply_conj_mem_map_map {x : E} {k t : ℕ}
    (hx : x ∈ saundersSubspace C (A ∘ₗ M) b k) (hk : k ≤ t) :
    M (C x) ∈ ((saundersSubspace C (A ∘ₗ M) b t).map C).map M :=
  Submodule.mem_map_of_mem (Submodule.mem_map_of_mem (saundersSubspace_mono _ _ _ hk hx))

/-- $z_t \in \mathcal{S}_t(AM, b)$ for every $t$ (Remark B.6 of [liu2025obtaining]). -/
theorem subprecondSaunders_mem_saundersSubspace (t : ℕ) :
    subprecondSaunders C A M b t ∈ saundersSubspace C (A ∘ₗ M) b t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    match t, ih with
    | 0, _ => exact Submodule.zero_mem _
    | 1, _ => exact self_mem_saundersSubspace C (A ∘ₗ M) b one_pos
    | t + 2, ih =>
      have h1 := ih (t + 1) (by omega)
      have h0 := saundersSubspace_mono C (A ∘ₗ M) b (show t ≤ t + 2 by omega) (ih t (by omega))
      rw [subprecondSaunders_add_two]
      refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_)
        (Submodule.smul_mem _ _
          (saundersSubspace_mono C (A ∘ₗ M) b (show t + 1 ≤ t + 2 by omega) h1)))
        (Submodule.smul_mem _ _ h0)
      exact map_saundersSubspace_le C (A ∘ₗ M) b (t + 1) (Submodule.mem_map_of_mem h1)

/-- $w_t \in M\,C\,\mathcal{S}_t(AM, b)$ for every $t$ (Remark B.6 of [liu2025obtaining]). -/
theorem subprecondSaunders.w_mem (t : ℕ) :
    subprecondSaunders.w C A M b t ∈ ((saundersSubspace C (A ∘ₗ M) b t).map C).map M :=
  apply_conj_mem_map_map (subprecondSaunders_mem_saundersSubspace C A M b t) le_rfl

/-- $u_t \in M\,C\,\mathcal{S}_k(AM, b)$ for $t \le k$. -/
private theorem subprecondSaunders.u_mem {t k : ℕ} (h : t ≤ k) :
    subprecondSaunders.u C A M b t ∈ ((saundersSubspace C (A ∘ₗ M) b k).map C).map M :=
  Submodule.smul_mem _ _
    (apply_conj_mem_map_map (subprecondSaunders_mem_saundersSubspace C A M b t) h)

/-- The span of $u_1, \dots, u_t$ lies in $M\,C\,\mathcal{S}_t(AM, b)$. -/
private theorem span_u_le (t : ℕ) :
    Submodule.span 𝕜 (subprecondSaunders.u C A M b '' Set.Icc 1 t) ≤
      ((saundersSubspace C (A ∘ₗ M) b t).map C).map M :=
  Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact subprecondSaunders.u_mem C A M b hk.2)

/-- The iterate $x_t$ of Algorithm 3.1 (complex-symmetric column) lies in
$M\,C\,\mathcal{S}_t(AM, b)$ (Lemma B.5 of [liu2025obtaining]). -/
theorem subprecondSaundersMinres_mem (t : ℕ) :
    subprecondSaundersMinres C A M b t ∈ ((saundersSubspace C (A ∘ₗ M) b t).map C).map M :=
  span_u_le C A M b t (MINRES.qrIterate_mem_span _ _ _ _)

/-- The direction $d_t$ lies in $M\,C\,\mathcal{S}_t(AM, b)$. -/
theorem subprecondSaundersMinres.d_mem (t : ℕ) :
    subprecondSaundersMinres.d C A M b t ∈ ((saundersSubspace C (A ∘ₗ M) b t).map C).map M :=
  span_u_le C A M b t (MINRES.qrDirection_mem_span _ _ _ _)

/-- $\hat r_t \in C\,M\,C\,\mathcal{S}_{t+1}(AM, b)$, that is $\bar M\mathcal{S}_{t+1}(AM, b)$ for
matrices. -/
theorem subprecondSaundersMinres.rHat_mem (t : ℕ) :
    subprecondSaundersMinres.rHat C A M b t ∈
      (((saundersSubspace C (A ∘ₗ M) b (t + 1)).map C).map M).map C :=
  MINRES.qrResidual_mem _ _ (Submodule.mem_map_of_mem (apply_conj_mem_map_map
      (subprecondSaunders_mem_saundersSubspace C A M b 1) (by omega)))
    fun k _ hk => Submodule.mem_map_of_mem (subprecondSaunders.u_mem C A M b hk)

/-- $\check r_t \in \mathcal{S}_{t+1}(AM, b)$. -/
theorem subprecondSaundersMinres.rCheck_mem (t : ℕ) :
    subprecondSaundersMinres.rCheck C A M b t ∈ saundersSubspace C (A ∘ₗ M) b (t + 1) :=
  MINRES.qrResidual_mem _ _ (self_mem_saundersSubspace C (A ∘ₗ M) b (Nat.succ_pos t))
    fun k _ hk => Submodule.smul_mem _ _
      (saundersSubspace_mono _ _ _ hk (subprecondSaunders_mem_saundersSubspace C A M b k))

/-- **Lemma B.5** of [liu2025obtaining], inclusion: for every $t$,
$$\operatorname{span}\{\hat r_0, \dots, \hat r_{t-1}\} \subseteq C\,M\,C\,\mathcal{S}_t(AM, b),$$
which is $\bar M\mathcal{S}_t(AM, b)$ for matrices. The source claims equality, which fails when
MINRES stagnates; equality holds when $c_i \ne 0$ for $1 \le i \le t - 1$
(`Krylov.span_subprecondSaundersResidual_eq`). The iterate $x_t$ lies in
$M\,C\,\mathcal{S}_t(AM, b)$ (`Krylov.subprecondSaundersMinres_mem`). -/
theorem span_subprecondSaundersResidual_le (t : ℕ) :
    Submodule.span 𝕜 (subprecondSaundersMinres.rHat C A M b '' Set.Iio t) ≤
      (((saundersSubspace C (A ∘ₗ M) b t).map C).map M).map C :=
  Submodule.span_le.2 (by
    rintro _ ⟨k, hk, rfl⟩
    exact Submodule.map_mono (Submodule.map_mono (Submodule.map_mono
      (saundersSubspace_mono _ _ _ (Set.mem_Iio.1 hk))))
      (subprecondSaundersMinres.rHat_mem C A M b k))

/-! ### Algorithm 3.1 is Algorithm 3.2 -/

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] {C A M b} {CF : F →ₗ⋆[𝕜] F}
  {S : F →ₗ[𝕜] E}

/-- If $S^\top z = \tilde\beta_k\tilde v_k$ for the Saunders quantities of $(S^\top A S, S^\top b)$
and $M = SS^*$, then $M(Cz) = \tilde\beta_k S(C_F\tilde v_k)$. -/
private theorem apply_conj_of_transposeWith_eq (hCF : IsConjugation CF) (hM : M = S ∘ₗ adjoint S)
    {z : E} {k : ℕ} (hz : transposeWith CF C S z =
      (csMinres.beta CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) k : 𝕜) •
        csMinres.v CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) k) :
    M (C z) = (csMinres.beta CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) k : 𝕜) •
      S (CF (csMinres.v CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) k)) := by
  rw [LinearMap.congr_fun hM, comp_apply, ← conj_transposeWith_apply S hCF, hz, map_smulₛₗ,
    RCLike.conj_ofReal, map_smul]

/-- If $S^\top z = \tilde\beta_k\tilde v_k$, then $\sqrt{\operatorname{Re}\langle Cz, M(Cz)\rangle}
= \tilde\beta_k$ and $\langle C(M(Cz)), AM(Cz)\rangle / \tilde\beta_k^2 = \tilde\alpha_k$. -/
private theorem csNorm_csAlpha_of_transposeWith_eq (hC : IsConjugation C)
    (hCF : IsConjugation CF) (hM : M = S ∘ₗ adjoint S) {z : E} {k : ℕ}
    (hz : transposeWith CF C S z =
      (csMinres.beta CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) k : 𝕜) •
        csMinres.v CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) k) :
    csNorm C M z = csMinres.beta CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) k ∧
      csAlpha C A M z =
        csMinres.alpha CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) k := by
  set β := csMinres.beta CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) k
  set v := csMinres.v CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) k
  have hMz := apply_conj_of_transposeWith_eq hCF hM hz
  have hn : csNorm C M z = β := by
    rw [csNorm, LinearMap.congr_fun hM, inner_self_comp_adjoint_apply, RCLike.ofReal_re,
      Real.sqrt_sq (norm_nonneg _), ← conj_transposeWith_apply S hCF, hz, hCF.norm_apply,
      csMinres.norm_beta_smul_v]
  refine ⟨hn, ?_⟩
  have key : ⟪C (S (CF v)), A (S (CF v))⟫_𝕜 =
      csMinres.alpha CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) k := by
    rw [hC.inner_apply_left, ← inner_conj_transposeWith hCF, hCF.apply_apply,
      csMinres.alpha_eq_inner]
    rfl
  rw [csAlpha, hn, hMz, map_smulₛₗ C, RCLike.conj_ofReal, map_smul A, inner_smul_left,
    inner_smul_right, RCLike.conj_ofReal, key]
  by_cases hβ : β = 0
  · rw [csMinres.alpha_eq_inner, (csMinres.beta_eq_zero_iff_v_eq_zero _ _ _ k).1 hβ, hβ]
    simp
  · have : (β : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hβ
    push_cast
    field_simp
    exact mul_comm _ _

/-- The pair of consecutive identities $S^\top z_t = \tilde\beta_t \tilde v_t$. -/
private theorem transposeWith_subprecondSaunders_pair (hC : IsConjugation C)
    (hCF : IsConjugation CF) (hA : A.IsComplexSymmetric C) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    transposeWith CF C S (subprecondSaunders C A M b t) =
        (csMinres.beta CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) t : 𝕜) •
          csMinres.v CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) t ∧
      transposeWith CF C S (subprecondSaunders C A M b (t + 1)) =
        (csMinres.beta CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) (t + 1) :
          𝕜) • csMinres.v CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) (t + 1) := by
  have hÃ := hA.transposeWith_comp_comp hC hCF S
  induction t with
  | zero =>
    refine ⟨by simp, ?_⟩
    simpa using csMinres.eq_beta_one_smul_v_one CF (transposeWith CF C S ∘ₗ A ∘ₗ S)
      (transposeWith CF C S b)
  | succ t ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨h1, ?_⟩
    obtain ⟨hn0, -⟩ := csNorm_csAlpha_of_transposeWith_eq hC hCF hM h0
    obtain ⟨hn1, ha1⟩ := csNorm_csAlpha_of_transposeWith_eq hC hCF hM h1
    set B := transposeWith CF C S ∘ₗ A ∘ₗ S
    set c := transposeWith CF C S b
    have hAM : transposeWith CF C S (A (M (C (subprecondSaunders C A M b (t + 1))))) =
        (csMinres.beta CF B c (t + 1) : 𝕜) • B (CF (csMinres.v CF B c (t + 1))) := by
      rw [apply_conj_of_transposeWith_eq hCF hM h1, map_smul, map_smul]
      rfl
    change transposeWith CF C S
      (((csNorm C M (subprecondSaunders C A M b (t + 1)))⁻¹ : 𝕜) •
        A (M (C (subprecondSaunders C A M b (t + 1)))) -
      (csAlpha C A M (subprecondSaunders C A M b (t + 1)) /
        (csNorm C M (subprecondSaunders C A M b (t + 1)) : 𝕜)) •
          subprecondSaunders C A M b (t + 1) -
      ((csNorm C M (subprecondSaunders C A M b (t + 1)) /
        csNorm C M (subprecondSaunders C A M b t) : ℝ) : 𝕜) • subprecondSaunders C A M b t) = _
    rw [map_sub, map_sub, map_smul, map_smul, map_smul, hAM, h0, h1, hn0, hn1, ha1]
    by_cases hβ : csMinres.beta CF B c (t + 1) = 0
    · have hv : csMinres.v CF B c (t + 1) = 0 :=
        (csMinres.beta_eq_zero_iff_v_eq_zero _ _ _ _).1 hβ
      have hβ' : csMinres.beta CF B c (t + 2) = 0 :=
        csMinres.beta_succ_eq_zero CF B c (by omega) hβ
      rw [show t + 1 + 1 = t + 2 from rfl, hβ', hβ, hv]
      simp
    · have hprev : ((csMinres.beta CF B c (t + 1) / csMinres.beta CF B c t : ℝ) : 𝕜) •
          ((csMinres.beta CF B c t : 𝕜) • csMinres.v CF B c t) =
          (csMinres.beta CF B c (t + 1) : 𝕜) • csMinres.v CF B c t := by
        by_cases h0' : csMinres.beta CF B c t = 0
        · simp [h0', (csMinres.beta_eq_zero_iff_v_eq_zero _ _ _ _).1 h0']
        · rw [smul_smul, ← RCLike.ofReal_mul, div_mul_cancel₀ _ h0']
      have hβ𝕜 : (csMinres.beta CF B c (t + 1) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hβ
      rw [hprev, csMinres.apply_conj_v (C := CF) (A := B) (b := c) hCF hÃ t, smul_smul,
        inv_mul_cancel₀ hβ𝕜, one_smul, smul_smul, div_mul_cancel₀ _ hβ𝕜,
        show t + 1 + 1 = t + 2 from rfl]
      abel

/-- **Lemmas B.2 and B.3, (B.3)–(B.7)** of [liu2025obtaining], abstract: Algorithm 3.1
(complex-symmetric column) is Algorithm 3.2. Let $E$ and $F$ be finite-dimensional with
conjugations $C$, $C_F$, let $A$ be complex symmetric with respect to $C$, $S : F \to E$ linear,
$M = SS^*$, $b \in E$, $S^\top = C_F S^* C$, $\tilde A = S^\top A S$, $\tilde b = S^\top b$, and let
$\tilde v_t$, $\tilde\alpha_t$, $\tilde\beta_t$ be the Saunders vectors and coefficients of
$(C_F, \tilde A, \tilde b)$ in paper indexing (`Krylov.csMinres.v`, `Krylov.csMinres.alpha`,
`Krylov.csMinres.beta`). Then for every $t$ the vectors $z_t$ of
`Krylov.subprecondSaunders C A M b` satisfy
$$S^\top z_t = \tilde\beta_t\tilde v_t.$$
Consequently $\beta_t = \tilde\beta_t$, $\alpha_t = \tilde\alpha_t$,
$w_t = \beta_t S(C_F\tilde v_t)$ and $u_t = S(C_F\tilde v_t)$ (`Krylov.subprecondSaunders.beta_eq`,
`Krylov.subprecondSaunders.alpha_eq`, `Krylov.subprecondSaunders.w_eq`,
`Krylov.subprecondSaunders.u_eq`), and $d_t = S\tilde d_t$, $x_t = S\tilde x_t$ for the directions
and iterates of complex-symmetric MINRES on $(\tilde A, \tilde b)$
(`Krylov.subprecondSaundersMinres.d_eq`, `Krylov.subprecondSaundersMinres_eq`). Past the Saunders
grade $\tilde g$, $w_{\tilde g + 1} = 0$, that is $Cz_{\tilde g + 1} \in \ker M$
(`Krylov.subprecondSaunders.w_saundersGrade_add_one`).
The spans of Lemma B.2 are `Krylov.span_subprecondSaunders_eq`.

The proof is an induction over consecutive pairs with the three-term recurrence (A.2) of
$\tilde A$, `Krylov.csMinres.apply_conj_v`. -/
theorem subprecondSaunders_eq (hC : IsConjugation C) (hCF : IsConjugation CF)
    (hA : A.IsComplexSymmetric C) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    transposeWith CF C S (subprecondSaunders C A M b t) =
      (csMinres.beta CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) t : 𝕜) •
        csMinres.v CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) t :=
  (transposeWith_subprecondSaunders_pair hC hCF hA hM t).1

namespace subprecondSaunders

/-- $\beta_t = \tilde\beta_t$ (Lemma B.3 of [liu2025obtaining]). -/
theorem beta_eq (hC : IsConjugation C) (hCF : IsConjugation CF) (hA : A.IsComplexSymmetric C)
    (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    beta C A M b t = csMinres.beta CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) t :=
  (csNorm_csAlpha_of_transposeWith_eq hC hCF hM (subprecondSaunders_eq hC hCF hA hM t)).1

/-- $\alpha_t = \tilde\alpha_t$ (Lemma B.3 of [liu2025obtaining]). -/
theorem alpha_eq (hC : IsConjugation C) (hCF : IsConjugation CF) (hA : A.IsComplexSymmetric C)
    (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    alpha C A M b t =
      csMinres.alpha CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) t :=
  (csNorm_csAlpha_of_transposeWith_eq hC hCF hM (subprecondSaunders_eq hC hCF hA hM t)).2

/-- $w_t = \tilde\beta_t S(C_F\tilde v_t)$ ((B.4) of [liu2025obtaining]). -/
theorem w_eq (hC : IsConjugation C) (hCF : IsConjugation CF) (hA : A.IsComplexSymmetric C)
    (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    w C A M b t =
      (csMinres.beta CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) t : 𝕜) •
        S (CF (csMinres.v CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) t)) :=
  apply_conj_of_transposeWith_eq hCF hM (subprecondSaunders_eq hC hCF hA hM t)

/-- $u_t = w_t/\beta_t = S(C_F\tilde v_t)$. -/
theorem u_eq (hC : IsConjugation C) (hCF : IsConjugation CF) (hA : A.IsComplexSymmetric C)
    (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    u C A M b t =
      S (CF (csMinres.v CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) t)) := by
  rw [u, w_eq hC hCF hA hM, beta_eq hC hCF hA hM, smul_smul]
  by_cases h : csMinres.beta CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) t = 0
  · rw [(csMinres.beta_eq_zero_iff_v_eq_zero _ _ _ t).1 h, map_zero, map_zero, smul_zero]
  · rw [inv_mul_cancel₀ (RCLike.ofReal_ne_zero.2 h), one_smul]

/-- $S^\top(z_t/\beta_t) = \tilde v_t$. -/
theorem transposeWith_zNormed (hC : IsConjugation C) (hCF : IsConjugation CF)
    (hA : A.IsComplexSymmetric C) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    transposeWith CF C S (zNormed C A M b t) =
      csMinres.v CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) t := by
  rw [zNormed, map_smul, subprecondSaunders_eq hC hCF hA hM, beta_eq hC hCF hA hM, smul_smul]
  by_cases h : csMinres.beta CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) t = 0
  · rw [(csMinres.beta_eq_zero_iff_v_eq_zero _ _ _ t).1 h, smul_zero]
  · rw [inv_mul_cancel₀ (RCLike.ofReal_ne_zero.2 h), one_smul]

/-- $w_t = \beta_t u_t$. -/
theorem w_eq_beta_smul_u (hC : IsConjugation C) (hCF : IsConjugation CF)
    (hA : A.IsComplexSymmetric C) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    w C A M b t = (beta C A M b t : 𝕜) • u C A M b t := by
  rw [w_eq hC hCF hA hM, u_eq hC hCF hA hM, beta_eq hC hCF hA hM]

/-- Past the Saunders grade $\tilde g$ of $(\tilde A, \tilde b) = (S^\top A S, S^\top b)$,
Algorithm 3.1 breaks down: $w_{\tilde g + 1} = M C z_{\tilde g + 1} = 0$, that is
$C z_{\tilde g + 1} \in \ker M$. -/
theorem w_saundersGrade_add_one (hC : IsConjugation C) (hCF : IsConjugation CF)
    (hA : A.IsComplexSymmetric C) (hM : M = S ∘ₗ adjoint S) :
    w C A M b (saundersGrade CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) + 1) =
      0 := by
  rw [w_eq hC hCF hA hM, csMinres.beta_saundersGrade_add_one, RCLike.ofReal_zero, zero_smul]

/-- The coefficient sequences of Algorithm 3.1 are those of the Saunders process of
$(\tilde A, \tilde b)$. -/
private theorem alpha_beta_eq (hC : IsConjugation C) (hCF : IsConjugation CF)
    (hA : A.IsComplexSymmetric C) (hM : M = S ∘ₗ adjoint S) :
    alpha C A M b = csMinres.alpha CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) ∧
      beta C A M b = csMinres.beta CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) :=
  ⟨funext (alpha_eq hC hCF hA hM), funext (beta_eq hC hCF hA hM)⟩

/-- The scalars of the reflector recurrence of Algorithm 3.1 are those of complex-symmetric
MINRES on $(\tilde A, \tilde b)$. -/
theorem coeffs_eq (hC : IsConjugation C) (hCF : IsConjugation CF) (hA : A.IsComplexSymmetric C)
    (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    coeffs C A M b t =
      csMinres.coeffs CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) t := by
  obtain ⟨ha, hb⟩ := alpha_beta_eq (b := b) hC hCF hA hM
  simp only [coeffs, csMinres.coeffs, ha, hb]

end subprecondSaunders

open subprecondSaunders in
/-- $x_t = S\tilde x_t$: the iterates of Algorithm 3.1 (complex-symmetric column) are the
$S$-images of the iterates $\tilde x_t$ of complex-symmetric MINRES on $(\tilde A, \tilde b)$
(Algorithm 3.2 and (B.7) of [liu2025obtaining]). -/
theorem subprecondSaundersMinres_eq (hC : IsConjugation C) (hCF : IsConjugation CF)
    (hA : A.IsComplexSymmetric C) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    subprecondSaundersMinres C A M b t =
      S (csMinres CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) t) := by
  obtain ⟨ha, hb⟩ := alpha_beta_eq (b := b) hC hCF hA hM
  rw [subprecondSaundersMinres, csMinres, MINRES.map_qrIterate, ha, hb]
  exact congrArg (MINRES.qrIterate _ _ · t) (funext (u_eq hC hCF hA hM))

namespace subprecondSaundersMinres

open subprecondSaunders

/-- $d_t = S\tilde d_t$ for the directions $\tilde d_t$ of complex-symmetric MINRES on
$(\tilde A, \tilde b)$ ((B.6)–(B.7) of [liu2025obtaining]). -/
theorem d_eq (hC : IsConjugation C) (hCF : IsConjugation CF) (hA : A.IsComplexSymmetric C)
    (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    d C A M b t = S (MINRES.qrDirection
      (csMinres.alpha CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b))
      (csMinres.beta CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b))
      (fun j => CF (csMinres.v CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) j))
      t) := by
  obtain ⟨ha, hb⟩ := alpha_beta_eq (b := b) hC hCF hA hM
  rw [d, MINRES.map_qrDirection, ha, hb]
  exact congrArg (MINRES.qrDirection _ _ · t) (funext (u_eq hC hCF hA hM))

/-- For every $t$, $\hat r_t = C\,S\,C_F\,\tilde r_t$, where $\tilde r_t$ is the residual
recurrence of complex-symmetric MINRES on $(\tilde A, \tilde b)$ (Lemma B.4 of
[liu2025obtaining]: $\hat r_t = \bar S\tilde r_t$ for matrices). -/
theorem rHat_eq (hC : IsConjugation C) (hCF : IsConjugation CF) (hA : A.IsComplexSymmetric C)
    (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    rHat C A M b t = C (S (CF
      (csMinresResidual CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) t))) := by
  obtain ⟨ha, hb⟩ := alpha_beta_eq (b := b) hC hCF hA hM
  rw [rHat, csMinresResidual, MINRES.conj_qrResidual, MINRES.map_qrConjResidual,
    MINRES.conj_qrConjResidual, ha, hb]
  congr 1
  · rw [w, LinearMap.congr_fun hM, subprecondSaunders_one, conj_transposeWith_apply S hCF]
    rfl
  · funext j
    simp only [Function.comp_apply, u_eq hC hCF hA hM]

/-- For every $t$, $S^\top\check r_t$ is the residual recurrence of complex-symmetric MINRES on
$(\tilde A, \tilde b)$. -/
theorem transposeWith_rCheck (hC : IsConjugation C) (hCF : IsConjugation CF)
    (hA : A.IsComplexSymmetric C) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    transposeWith CF C S (rCheck C A M b t) =
      csMinresResidual CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b) t := by
  obtain ⟨ha, hb⟩ := alpha_beta_eq (b := b) hC hCF hA hM
  rw [rCheck, csMinresResidual, MINRES.map_qrResidual, ha, hb]
  exact congrArg (MINRES.qrResidual _ _ _ · t) (funext (transposeWith_zNormed hC hCF hA hM))

end subprecondSaundersMinres

open subprecondSaundersMinres in
/-- **Lemma B.4 and Remark B.6** of [liu2025obtaining], abstract. Let $E$ and $F$ be
finite-dimensional with conjugations $C$, $C_F$, let $A$ be complex symmetric with respect to $C$,
$S : F \to E$ linear, $M = SS^*$, $b \in E$, and $t \le \tilde g$, the Saunders grade of
$\tilde b = S^\top b$ for $\tilde A = S^\top A S$. With $x_t$ the iterate of Algorithm 3.1
(complex-symmetric column) and $r_t = b - Ax_t$:
$$\hat r_t = C M C r_t, \qquad S^\top\check r_t = S^\top r_t = \tilde r_t.$$
For matrices $CMC = \bar M$, so (B.8a) tracks $\bar M r_t$, and $S^\top\check r_t = S^\top r_t$ says
$\bar P\check r_t = \bar P r_t$ for the orthogonal projection $\bar P$ onto
$C\operatorname{range} S$ ((B.8b) and (B.9)); this is the hypothesis of
`Krylov.subpreconditionedCS_mnRefine`. The memberships of Remark B.6 are
`Krylov.subprecondSaunders_mem_saundersSubspace`, `Krylov.subprecondSaunders.w_mem`,
`Krylov.subprecondSaundersMinres_mem`, `Krylov.subprecondSaundersMinres.d_mem`,
`Krylov.subprecondSaundersMinres.rHat_mem` and `Krylov.subprecondSaundersMinres.rCheck_mem`. -/
theorem subprecondSaundersResidual_eq (hC : IsConjugation C) (hCF : IsConjugation CF)
    (hA : A.IsComplexSymmetric C) (hM : M = S ∘ₗ adjoint S) {t : ℕ}
    (ht : t ≤ saundersGrade CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b)) :
    rHat C A M b t = C (M (C (b - A (subprecondSaundersMinres C A M b t)))) ∧
      transposeWith CF C S (rCheck C A M b t) =
        transposeWith CF C S (b - A (subprecondSaundersMinres C A M b t)) := by
  have hr := sub_apply_csMinres_eq hCF (hA.transposeWith_comp_comp hC hCF S) ht
  rw [rHat_eq hC hCF hA hM, transposeWith_rCheck hC hCF hA hM, ← hr,
    subprecondSaundersMinres_eq hC hCF hA hM, LinearMap.congr_fun hM]
  refine ⟨?_, ?_⟩
  · simp only [comp_apply]
    rw [← conj_transposeWith_apply S hCF, map_sub (transposeWith CF C S)]
  · rw [map_sub]
    rfl

/-- The vectors $x_t$ of Algorithm 3.1 (complex-symmetric column) solve the corrected first display
of Appendix B of [liu2025obtaining] for $t \le \tilde g$: they minimize $\|S^\top(b - Ax)\|$ over
$M\,C\,\mathcal{S}_t(AM, b)$. -/
theorem isMinResidual_subprecondSaundersMinres (hC : IsConjugation C) (hCF : IsConjugation CF)
    (hA : A.IsComplexSymmetric C) (hM : M = S ∘ₗ adjoint S) {t : ℕ}
    (ht : t ≤ saundersGrade CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b)) :
    IsMinResidual (transposeWith CF C S ∘ₗ A) (transposeWith CF C S b) 0
      (((saundersSubspace C (A ∘ₗ M) b t).map C).map M) (subprecondSaundersMinres C A M b t) := by
  subst hM
  exact (isMinResidual_subpreconditionedCS_iff S A b hCF t _).2
    ⟨_, isSaundersMinResidualIterate_csMinres hCF (hA.transposeWith_comp_comp hC hCF S) ht,
      (subprecondSaundersMinres_eq hC hCF hA rfl t).symm⟩

open subprecondSaunders in
/-- $\operatorname{span}\{u_1, \dots, u_t\} = M\,C\,\mathcal{S}_t(AM, b)$ for every $t$. -/
private theorem span_u_eq (hC : IsConjugation C) (hCF : IsConjugation CF)
    (hA : A.IsComplexSymmetric C) (hM : M = S ∘ₗ adjoint S) (t : ℕ) :
    Submodule.span 𝕜 (u C A M b '' Set.Icc 1 t) =
      ((saundersSubspace C (A ∘ₗ M) b t).map C).map M := by
  rw [funext (u_eq (b := b) hC hCF hA hM), ← Set.image_image (g := S), ← Set.image_image (g := CF),
    Submodule.span_image, Submodule.span_image, csMinres.span_v]
  subst hM
  exact map_conj_saundersSubspace_subpreconditioned_eq S A b hCF t

open subprecondSaunders in
/-- **Lemma B.2** of [liu2025obtaining], abstract. Let $E$ and $F$ be finite-dimensional with
conjugations $C$, $C_F$, let $A$ be complex symmetric with respect to $C$, $S : F \to E$ linear,
$M = SS^*$, $b \in E$, and $t \le \tilde g$, the Saunders grade of $S^\top b$ for $S^\top A S$.
Then
$$\operatorname{span}\{w_1, \dots, w_t\} = M\,C\,\mathcal{S}_t(AM, b), \qquad
S^\top\operatorname{span}\{z_1, \dots, z_t\} = S^\top\mathcal{S}_t(AM, b).$$
For matrices the first space is $M\mathcal{S}_t(\bar A\bar M, \bar b)$, and the second identity
says $\bar P\operatorname{span}\{z_1, \dots, z_t\} = \bar P\mathcal{S}_t(AM, b)$, since $S^\top$
and $\bar P$ have the same kernel $C(\operatorname{range} S)^\perp$. Also
$z_t \in \mathcal{S}_t(AM, b)$ for every $t$ (`Krylov.subprecondSaunders_mem_saundersSubspace`).
-/
theorem span_subprecondSaunders_eq (hC : IsConjugation C) (hCF : IsConjugation CF)
    (hA : A.IsComplexSymmetric C) (hM : M = S ∘ₗ adjoint S) {t : ℕ}
    (ht : t ≤ saundersGrade CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b)) :
    Submodule.span 𝕜 (w C A M b '' Set.Icc 1 t) =
        ((saundersSubspace C (A ∘ₗ M) b t).map C).map M ∧
      (Submodule.span 𝕜 (subprecondSaunders C A M b '' Set.Icc 1 t)).map (transposeWith CF C S) =
        (saundersSubspace C (A ∘ₗ M) b t).map (transposeWith CF C S) := by
  have hβ : ∀ k, 1 ≤ k → k ≤ t → (csMinres.beta CF (transposeWith CF C S ∘ₗ A ∘ₗ S)
      (transposeWith CF C S b) k : 𝕜) ≠ 0 := fun k hk hkt =>
    RCLike.ofReal_ne_zero.2
      (csMinres.beta_pos_of_le_saundersGrade (C := CF) (b := _) hk (hkt.trans ht)).ne'
  constructor
  · rw [funext (w_eq_beta_smul_u (b := b) hC hCF hA hM), funext (beta_eq (b := b) hC hCF hA hM),
      span_smul_image_Icc hβ, span_u_eq hC hCF hA hM]
  · rw [← Submodule.span_image, Set.image_image,
      funext (subprecondSaunders_eq (b := b) hC hCF hA hM),
      span_smul_image_Icc (𝕜 := 𝕜) hβ, csMinres.span_v]
    subst hM
    exact saundersSubspace_subpreconditioned_eq S A b hCF t

open subprecondSaunders in
/-- **Lemma B.5** of [liu2025obtaining], corrected. Let $E$ and $F$ be finite-dimensional with
conjugations $C$, $C_F$, let $A$ be complex symmetric with respect to $C$, $S : F \to E$ linear,
$M = SS^*$, $b \in E$, $t \le \tilde g$, and let the cosines $c_i$ of Algorithm 3.1 be nonzero for
$1 \le i \le t - 1$. Then
$$\operatorname{span}\{\hat r_0, \dots, \hat r_{t-1}\} = C\,M\,C\,\mathcal{S}_t(AM, b).$$
Without the hypothesis on the $c_i$ only the inclusion
`Krylov.span_subprecondSaundersResidual_le` holds. -/
theorem span_subprecondSaundersResidual_eq (hC : IsConjugation C) (hCF : IsConjugation CF)
    (hA : A.IsComplexSymmetric C) (hM : M = S ∘ₗ adjoint S) {t : ℕ}
    (ht : t ≤ saundersGrade CF (transposeWith CF C S ∘ₗ A ∘ₗ S) (transposeWith CF C S b))
    (hc : ∀ i, 1 ≤ i → i < t → (coeffs C A M b i).c ≠ 0) :
    Submodule.span 𝕜 (subprecondSaundersMinres.rHat C A M b '' Set.Iio t) =
      (((saundersSubspace C (A ∘ₗ M) b t).map C).map M).map C := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · simp [saundersSubspace_zero]
  have hβ1 : beta C A M b 1 ≠ 0 := by
    rw [beta_eq hC hCF hA hM]
    exact (csMinres.beta_pos_of_le_saundersGrade (C := CF) (b := _) le_rfl (by omega)).ne'
  have hr : subprecondSaundersMinres.rHat C A M b = MINRES.qrResidual (alpha C A M b)
      (beta C A M b) (C (w C A M b 1)) (fun j => C (u C A M b j)) := rfl
  have hrel := csMinres.tridiagRelation (C := CF) (A := transposeWith CF C S ∘ₗ A ∘ₗ S)
    (b := transposeWith CF C S b) hCF (hA.transposeWith_comp_comp hC hCF S)
  rw [hr, MINRES.span_qrResidual_eq _ _ ?_ hβ1 ?_, ← Set.image_image (g := C),
    Submodule.span_image, span_u_eq hC hCF hA hM]
  · rw [w_eq_beta_smul_u hC hCF hA hM, map_smulₛₗ, RCLike.conj_ofReal]
  · intro k hk hkt
    refine ⟨hc k hk hkt, ?_⟩
    rw [← coeffs, coeffs_eq hC hCF hA hM]
    exact (hrel.phi_pos (by omega)).ne'

end Algorithm

end Krylov
