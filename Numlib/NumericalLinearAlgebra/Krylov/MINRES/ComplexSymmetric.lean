/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.LeastSquares
import Numlib.NumericalLinearAlgebra.Krylov.Saunders
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Residual

/-!
# Minimal-residual iterates for complex-symmetric systems

Let $E$ be an inner product space over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, let
$C : E \to E$ be a conjugation and $A : E \to E$ linear, and let $b \in E$. Complex-symmetric
MINRES ([choi2013minimal]; §2.2 and Appendix A of [liu2025obtaining]) does not search the Krylov
subspaces of $A$ but the conjugated Saunders subspaces
$C\,\mathcal{S}_m(A, b)$, where $\mathcal{S}_m(A, b)$ is spanned by $b, Tb, \dots, T^{m-1} b$ for
$T x = A(Cx)$ (`Numlib.NumericalLinearAlgebra.Krylov.Saunders`). For matrices and entrywise
conjugation, $C\,\mathcal{S}_m(A, b) = \mathcal{S}_m(\bar A, \bar b)$, and the iterate is
$$x_m \in \operatorname*{arg\,min}_{x \in C\,\mathcal{S}_m(A, b)} \|b - Ax\|.$$

This module states this specification and its properties. Every such iterate satisfies the
Petrov–Galerkin condition $b - Ax_m \perp A\,C\,\mathcal{S}_m(A, b)$ (the third claim of Lemma 2.8
of [liu2025obtaining]). When $A$ is complex symmetric with respect to $C$ and $m$ is at least the
grade, the residual is orthogonal to the range of $A$, so the iterate is a least-squares solution
of $Ax = b$, and it solves $Ax = b$ exactly when $b \in \operatorname{range} A$.

The algorithm of [choi2013minimal] (Algorithm 2.1 of [liu2025obtaining], complex-symmetric column)
runs the MINRES recurrences of `Numlib.NumericalLinearAlgebra.Krylov.MINRES.Basic` on the
coefficients $\alpha_t$, $\beta_t$ of the Saunders process, with directions built from the
conjugated Saunders vectors $C v_t$. In 1-based indexing the Saunders vectors satisfy (A.2),
$A(C v_t) = \beta_t v_{t-1} + \alpha_t v_t + \beta_{t+1} v_{t+1}$, which is an orthonormal
three-term relation in the sense of `Numlib.NumericalLinearAlgebra.Krylov.MINRES.Residual`. So for
$t \le g$ the iterate $x_t$ is a complex-symmetric minimal-residual iterate, its residual satisfies
$r_t = s_t^2 r_{t-1} - \phi_t \bar c_t v_{t+1}$ (Lemma 2.6), $\|r_t\| = \phi_t$, and
$A \bar r_t = \phi_t(\gamma^{(1)}_{t+1} v_{t+1} + \delta^{(1)}_{t+2} v_{t+2})$ (Lemma 2.8).

## Main definitions

* `Krylov.IsSaundersMinResidualIterate`: $x \in C\,\mathcal{S}_m(A, b)$ minimizes $\|b - Ax\|$
  there.
* `Krylov.csMinres.v`, `Krylov.csMinres.alpha`, `Krylov.csMinres.beta`: the Saunders vectors and
  coefficients in 1-based indexing.
* `Krylov.csMinres`, `Krylov.csMinresResidual`: the iterates $x_t$ of complex-symmetric MINRES
  and the residual recurrence $r_t$.

## Main results

* `Krylov.IsSaundersMinResidualIterate.residual_mem_orthogonal`: the Petrov–Galerkin condition
  $b - Ax \perp A\,C\,\mathcal{S}_m(A, b)$.
* `Krylov.IsSaundersMinResidualIterate.apply_conj_residual_eq_zero_of_saundersGrade_le`: at the
  grade, $A(C(b - Ax)) = 0$.
* `Krylov.IsSaundersMinResidualIterate.residual_mem_orthogonal_range_of_grade_le`: at the grade,
  $b - Ax \in (\operatorname{range} A)^\perp$.
* `Krylov.IsSaundersMinResidualIterate.apply_eq_of_mem_range_of_grade_le`: at the grade, if
  $b \in \operatorname{range} A$ then $Ax = b$.
* `Krylov.csMinres.tridiagRelation`: the Saunders process is an orthonormal three-term relation.
* `Krylov.isSaundersMinResidualIterate_csMinres`: for $t \le g$, $x_t$ is a complex-symmetric
  minimal-residual iterate; `Krylov.sub_apply_csMinres_eq` and `Krylov.norm_csMinresResidual`
  give $b - Ax_t = r_t$ and $\|r_t\| = \phi_t$.
* `Krylov.apply_conj_csMinresResidual`,
  `Krylov.inner_conj_csMinres_apply_conj_csMinresResidual`: the first two claims of Lemma 2.8.

## Proof outline

At the grade $g \le m$ the Saunders subspace $\mathcal{S} = \mathcal{S}_m(A, b)$ contains $b$ and
is invariant under $T$. Writing $x = Cy$ with $y \in \mathcal{S}$, the residual $r = b - Ty$ lies
in $\mathcal{S}$, hence so does $Tr = A(Cr)$. Complex symmetry gives
$\langle A(Cr), w \rangle = \langle A(Cw), r \rangle$, which vanishes for $w \in \mathcal{S}$ by
the Petrov–Galerkin condition. So $A(Cr) \in \mathcal{S} \cap \mathcal{S}^\perp = 0$, and then
$\langle Au, r \rangle = \langle A(Cr), Cu \rangle = 0$ for every $u$.

## Implementation notes

* The starting point is $x_0 = 0$, as in [liu2025obtaining]. The specification is
  `IsMinResidual` over the subspace `(saundersSubspace C A b m).map C`.
* The results at the grade assume only that the full Saunders space is finite-dimensional, not
  that $E$ is.
* The Saunders vectors of `Numlib.NumericalLinearAlgebra.Krylov.Saunders` are 0-based; the vector
  $v_t$ of [liu2025obtaining] is `Krylov.csMinres.v C A b t` = `Krylov.Saunders.vec C A b (t - 1)`
  for $t \ge 1$, and $\beta_{t+2}$ = `Krylov.Saunders.beta C A b t`.
* The residual recurrence of Lemma 2.6 uses $\bar c_t$, so it is `MINRES.qrResidual`; its
  conjugate $C r_t$ is `MINRES.qrConjResidual` of the vectors $C v_t$ (`MINRES.conj_qrResidual`).
* The definitions are total and take any conjugate-linear $C$ and linear $A$; beyond the grade the
  recurrences keep producing well-defined values.
-/

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

namespace MINRES

variable {M N : Type*} [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N]

/-- The residual recurrence under a conjugate-linear map: for a conjugate-linear $L : M \to N$,
$$L(\rho_t[\rho_0, u']) = \tilde\rho_t[L\rho_0, L \circ u'],$$
where $\rho_t$ is `MINRES.qrResidual`, with $\bar c_t$, and
$\tilde\rho_t$ is `MINRES.qrConjResidual`, with $c_t$: $L$ conjugates the scalars, and $s_t$,
$\phi_t$ are real. -/
theorem conj_qrResidual (α : ℕ → 𝕜) (β : ℕ → ℝ) (L : M →ₗ⋆[𝕜] N) (ρ₀ : M) (u' : ℕ → M)
    (t : ℕ) : L (qrResidual α β ρ₀ u' t) = qrConjResidual α β (L ρ₀) (L ∘ u') t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [qrResidual_succ, qrConjResidual_succ, ih]

/-- The conjugate residual recurrence under a conjugate-linear map: for a conjugate-linear
$L : M \to N$, $L(\tilde\rho_t[\rho_0, u']) = \rho_t[L\rho_0, L \circ u']$. -/
theorem conj_qrConjResidual (α : ℕ → 𝕜) (β : ℕ → ℝ) (L : M →ₗ⋆[𝕜] N) (ρ₀ : M) (u' : ℕ → M)
    (t : ℕ) : L (qrConjResidual α β ρ₀ u' t) = qrResidual α β (L ρ₀) (L ∘ u') t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [qrResidual_succ, qrConjResidual_succ, ih]

end MINRES

namespace Krylov

open InnerProductSpace

/-- The **complex-symmetric minimal-residual iterate** at step $m$. Let $C : E \to E$ be
conjugate-linear, $A : E \to E$ linear and $b \in E$. A vector $x$ is such an iterate if
$x \in C\,\mathcal{S}_m(A, b)$ and
$$\|b - Ax\| \le \|b - Ay\| \qquad \text{for all } y \in C\,\mathcal{S}_m(A, b),$$
where $\mathcal{S}_m(A, b)$ is the Saunders subspace `Krylov.saundersSubspace C A b m`.

For matrices and entrywise conjugation, $C\,\mathcal{S}_m(A, b) = \mathcal{S}_m(\bar A, \bar b)$,
and this is the iterate of complex-symmetric MINRES of §2.2 and (A.3) of [liu2025obtaining], with
starting point $x_0 = 0$. The definition is `IsMinResidual A b 0` over the subspace
`(saundersSubspace C A b m).map C`. -/
abbrev IsSaundersMinResidualIterate (C : E →ₗ⋆[𝕜] E) (A : E →ₗ[𝕜] E) (b : E) (m : ℕ) (x : E) :
    Prop :=
  IsMinResidual A b 0 ((saundersSubspace C A b m).map C) x

namespace IsSaundersMinResidualIterate

variable {C : E →ₗ⋆[𝕜] E} {A : E →ₗ[𝕜] E} {b : E} {m : ℕ} {x : E}

/-- A complex-symmetric minimal-residual iterate at step $m$ lies in $C\,\mathcal{S}_m(A, b)$. -/
theorem mem (hx : IsSaundersMinResidualIterate C A b m x) :
    x ∈ (saundersSubspace C A b m).map C := by
  simpa using hx.1

/-- **Lemma 2.8** of [liu2025obtaining], third claim. Let $x$ be a complex-symmetric
minimal-residual iterate at step $m$. Then its residual is orthogonal to $A\,C\,\mathcal{S}_m(A,b)$:
$$b - Ax \in \bigl(A\,C\,\mathcal{S}_m(A, b)\bigr)^\perp.$$
For matrices and entrywise conjugation this is $r_m \perp A\,\mathcal{S}_m(\bar A, \bar b)$.

No hypothesis on $C$, $A$ or $m$ is needed: this is the Petrov–Galerkin form of the
minimal-residual condition, `IsMinResidual.iff_isPetrovGalerkin`. -/
theorem residual_mem_orthogonal (hx : IsSaundersMinResidualIterate C A b m x) :
    b - A x ∈ (((saundersSubspace C A b m).map C).map A)ᗮ :=
  hx.isPetrovGalerkin.orth

/-- Let $x$ be a complex-symmetric minimal-residual iterate at step $m$. Then
$\langle A(Cw), b - Ax \rangle = 0$ for every $w \in \mathcal{S}_m(A, b)$. -/
theorem inner_apply_conj_residual_eq_zero (hx : IsSaundersMinResidualIterate C A b m x) {w : E}
    (hw : w ∈ saundersSubspace C A b m) : ⟪A (C w), b - A x⟫_𝕜 = 0 :=
  (Submodule.mem_orthogonal _ _).1 hx.residual_mem_orthogonal _
    (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hw))

section Grade

variable [FiniteDimensional 𝕜 (saundersFullSubspace C A b)]

/-- Let the full Saunders space be finite-dimensional, let $C$ be a conjugation, and let $m$ be at
least the grade $g$. Then the residual of a complex-symmetric minimal-residual iterate at step $m$
lies in the Saunders subspace: $b - Ax \in \mathcal{S}_m(A, b)$. -/
theorem residual_mem_saundersSubspace (hC : IsConjugation C) (hm : saundersGrade C A b ≤ m)
    (hx : IsSaundersMinResidualIterate C A b m x) : b - A x ∈ saundersSubspace C A b m := by
  have hb : b ∈ saundersSubspace C A b m := by
    rcases m with _ | m
    · simpa using (saundersGrade_le_iff C A b).1 hm
    · exact self_mem_saundersSubspace C A b m.succ_pos
  have hCx : C x ∈ saundersSubspace C A b m := hC.mem_map_iff.1 hx.mem
  have hAx : A x ∈ saundersSubspace C A b m := by
    rw [saundersSubspace_eq_of_saundersGrade_le C A b hm] at hCx ⊢
    have h := map_saundersSubspace_saundersGrade_le C A b ⟨C x, hCx, rfl⟩
    simpa [hC.apply_apply] using h
  exact Submodule.sub_mem _ hb hAx

/-- Let the full Saunders space be finite-dimensional, let $C$ be a conjugation, let $A$ be complex
symmetric with respect to $C$, and let $m$ be at least the grade $g$. If $x$ is a complex-symmetric
minimal-residual iterate at step $m$, then the conjugate of its residual is in the kernel of $A$:
$$A\,\overline{(b - Ax)} = A(C(b - Ax)) = 0.$$

The vector $A(Cr)$, $r = b - Ax$, lies in the $T$-invariant space $\mathcal{S}_g(A, b)$, and by
complex symmetry $\langle A(Cr), w \rangle = \langle A(Cw), r \rangle = 0$ for
$w \in \mathcal{S}_g(A, b)$. -/
theorem apply_conj_residual_eq_zero_of_saundersGrade_le (hC : IsConjugation C)
    (hA : A.IsComplexSymmetric C) (hm : saundersGrade C A b ≤ m)
    (hx : IsSaundersMinResidualIterate C A b m x) : A (C (b - A x)) = 0 := by
  have hr := hx.residual_mem_saundersSubspace hC hm
  have hTr : A (C (b - A x)) ∈ saundersSubspace C A b m := by
    rw [saundersSubspace_eq_of_saundersGrade_le C A b hm] at hr ⊢
    exact map_saundersSubspace_saundersGrade_le C A b ⟨_, hr, rfl⟩
  have horth : A (C (b - A x)) ∈ (saundersSubspace C A b m)ᗮ := by
    refine (Submodule.mem_orthogonal' _ _).2 fun w hw => ?_
    rw [hA.inner_apply_apply_left hC]
    exact hx.inner_apply_conj_residual_eq_zero hw
  exact (inner_self_eq_zero (𝕜 := 𝕜)).1 (Submodule.inner_right_of_mem_orthogonal hTr horth)

/-- **Theorem 2.7** of [liu2025obtaining], the least-squares property of the final iterate. Let
the full Saunders space be finite-dimensional, let $C$ be a conjugation, let $A$ be complex
symmetric with respect to $C$, and let $m$ be at least the grade `Krylov.saundersGrade C A b`. If
$x$ is a complex-symmetric minimal-residual iterate at step $m$, then
$$b - Ax \in (\operatorname{range} A)^\perp.$$
So $x$ satisfies the normal equations of $\min_y \|b - Ay\|$, whether or not $Ax = b$ is
solvable; for finite-dimensional $E$ this says that $x$ is a least-squares solution
(`Krylov.IsSaundersMinResidualIterate.isLeastSquaresSolution_of_grade_le`).

This is the complex-symmetric counterpart of
`Krylov.IsMinResidualIterate.residual_mem_orthogonal_range_of_grade_le`. The proof uses
$\langle Au, r \rangle = \langle A(Cr), Cu \rangle$ and
`Krylov.IsSaundersMinResidualIterate.apply_conj_residual_eq_zero_of_saundersGrade_le`. -/
theorem residual_mem_orthogonal_range_of_grade_le (hC : IsConjugation C)
    (hA : A.IsComplexSymmetric C) (hm : saundersGrade C A b ≤ m)
    (hx : IsSaundersMinResidualIterate C A b m x) : b - A x ∈ (LinearMap.range A)ᗮ := by
  refine (Submodule.mem_orthogonal _ _).2 ?_
  rintro _ ⟨u, rfl⟩
  rw [← hC.apply_apply u, hA.inner_apply_apply_left hC,
    hx.apply_conj_residual_eq_zero_of_saundersGrade_le hC hA hm, inner_zero_left]

/-- Let $E$ be finite-dimensional, let $C$ be a conjugation, let $A$ be complex symmetric with
respect to $C$, and let $m$ be at least the grade. Then a complex-symmetric minimal-residual
iterate at step $m$ is a least-squares solution of $Ax = b$. -/
theorem isLeastSquaresSolution_of_grade_le [FiniteDimensional 𝕜 E] (hC : IsConjugation C)
    (hA : A.IsComplexSymmetric C) (hm : saundersGrade C A b ≤ m)
    (hx : IsSaundersMinResidualIterate C A b m x) : A.IsLeastSquaresSolution b x :=
  LinearMap.isLeastSquaresSolution_iff_residual_mem_orthogonal.2
    (hx.residual_mem_orthogonal_range_of_grade_le hC hA hm)

/-- The **consistent case at the grade**, used in the proofs of Theorem 2.7(1) and Corollary 3.10
of [liu2025obtaining]. Let the full Saunders space be
finite-dimensional, let $C$ be a conjugation, let $A$ be complex symmetric with respect to $C$, let
$m$ be at least the grade `Krylov.saundersGrade C A b`, and let $b \in \operatorname{range} A$. If
$x$ is a complex-symmetric minimal-residual iterate at step $m$, then
$$Ax = b.$$

The residual lies in $\operatorname{range} A$ and, by
`Krylov.IsSaundersMinResidualIterate.residual_mem_orthogonal_range_of_grade_le`, in
$(\operatorname{range} A)^\perp$. -/
theorem apply_eq_of_mem_range_of_grade_le (hC : IsConjugation C) (hA : A.IsComplexSymmetric C)
    (hb : b ∈ LinearMap.range A) (hm : saundersGrade C A b ≤ m)
    (hx : IsSaundersMinResidualIterate C A b m x) : A x = b := by
  have h1 : b - A x ∈ LinearMap.range A :=
    Submodule.sub_mem _ hb (LinearMap.mem_range_self A x)
  have h2 := hx.residual_mem_orthogonal_range_of_grade_le hC hA hm
  have h0 : b - A x = 0 :=
    (inner_self_eq_zero (𝕜 := 𝕜)).1 (Submodule.inner_right_of_mem_orthogonal h1 h2)
  exact (sub_eq_zero.1 h0).symm

end Grade

end IsSaundersMinResidualIterate

/-! ### The algorithm -/

namespace csMinres

variable (C : E →ₗ⋆[𝕜] E) (A : E →ₗ[𝕜] E) (b : E)

/-- The **Saunders vectors** in the 1-based indexing of [liu2025obtaining]: $v_0 = 0$ and
$v_{k+1}$ = `Krylov.Saunders.vec C A b k`. So $v_1 = b / \|b\|$ (for $b \ne 0$), $v_1, \dots,
v_g$ are orthonormal and $v_k = 0$ for $k > g$, where $g$ is the Saunders grade. -/
noncomputable def v : ℕ → E
  | 0 => 0
  | k + 1 => Saunders.vec C A b k

/-- The **diagonal Saunders coefficients** in 1-based indexing: $\alpha_0 = 0$ and $\alpha_{k+1}$ =
`Krylov.Saunders.alpha C A b k` $= \langle v_{k+1}, A(C v_{k+1}) \rangle$. -/
noncomputable def alpha : ℕ → 𝕜
  | 0 => 0
  | k + 1 => Saunders.alpha C A b k

/-- The **off-diagonal Saunders coefficients** in 1-based indexing: $\beta_0 = 0$,
$\beta_1 = \|b\|$ and $\beta_{k+2}$ = `Krylov.Saunders.beta C A b k`, so that $\beta_{k+1}$
couples $v_k$ and $v_{k+1}$ in (A.2) of [liu2025obtaining]. -/
noncomputable def beta : ℕ → ℝ
  | 0 => 0
  | 1 => ‖b‖
  | k + 2 => Saunders.beta C A b k

/-- The scalars of step $t$ of complex-symmetric MINRES: the record `MINRES.qr α β t` of
$c_t, s_t, \delta^{(1)}_t, \gamma^{(1)}_t, \delta^{(2)}_t, \epsilon_t, \gamma^{(2)}_t, \tau_t,
\phi_t$ for the Saunders coefficients $\alpha = $ `Krylov.csMinres.alpha C A b` and
$\beta = $ `Krylov.csMinres.beta C A b`. -/
noncomputable abbrev coeffs (t : ℕ) : MINRES.QRCoeffs 𝕜 := MINRES.qr (alpha C A b) (beta C A b) t

/-- $v_0 = 0$. -/
@[simp] theorem v_zero : v C A b 0 = 0 := rfl
/-- $v_{k+1}$ is the Saunders vector of index $k$. -/
@[simp] theorem v_succ (k : ℕ) : v C A b (k + 1) = Saunders.vec C A b k := rfl
/-- $\alpha_0 = 0$. -/
@[simp] theorem alpha_zero : alpha C A b 0 = 0 := rfl
/-- $\alpha_{k+1}$ is the Saunders coefficient of index $k$. -/
@[simp] theorem alpha_succ (k : ℕ) : alpha C A b (k + 1) = Saunders.alpha C A b k := rfl
/-- $\beta_0 = 0$. -/
@[simp] theorem beta_zero : beta C A b 0 = 0 := rfl
/-- $\beta_1 = \|b\|$. -/
@[simp] theorem beta_one : beta C A b 1 = ‖b‖ := rfl
/-- $\beta_{k+2}$ is the Saunders coefficient of index $k$. -/
@[simp] theorem beta_add_two (k : ℕ) : beta C A b (k + 2) = Saunders.beta C A b k := rfl

/-- $\beta_k \ge 0$. -/
theorem beta_nonneg (k : ℕ) : 0 ≤ beta C A b k := by
  match k with
  | 0 => exact le_rfl
  | 1 => exact norm_nonneg b
  | k + 2 => exact Saunders.beta_nonneg C A b k

/-- $b = \beta_1 v_1$. -/
theorem eq_beta_one_smul_v_one : b = (beta C A b 1 : 𝕜) • v C A b 1 :=
  Saunders.eq_norm_smul_vec_zero C A b

/-- The vectors $v_1, \dots, v_t$ span the Saunders subspace $\mathcal{S}_t(A, b)$. -/
theorem span_v (t : ℕ) : Submodule.span 𝕜 (v C A b '' Set.Icc 1 t) = saundersSubspace C A b t := by
  rw [← MINRES.image_add_one_Iio, ← Saunders.span_vec]
  rfl

/-- The vectors $C v_1, \dots, C v_t$ span the conjugated Saunders subspace
$C\,\mathcal{S}_t(A, b)$. -/
theorem span_conj_v (t : ℕ) :
    Submodule.span 𝕜 ((fun j => C (v C A b j)) '' Set.Icc 1 t) =
      (saundersSubspace C A b t).map C := by
  rw [← span_v, Submodule.map_span, ← Set.image_comp]
  rfl

/-- $\alpha_t = \langle v_t, A(Cv_t) \rangle$ for every $t$ (both sides are $0$ at $t = 0$). -/
theorem alpha_eq_inner (t : ℕ) : alpha C A b t = ⟪v C A b t, A (C (v C A b t))⟫_𝕜 := by
  rcases t with _ | t
  · simp
  · rfl

variable {C A}

/-- The **three-term recurrence (A.2)** of [liu2025obtaining] in 1-based indexing. Let $C$ be a
conjugation and $A$ complex symmetric with respect to $C$. For every $k \in \mathbb{N}$,
$$A(C v_{k+1}) = \beta_{k+1} v_k + \alpha_{k+1} v_{k+1} + \beta_{k+2} v_{k+2}.$$
At $k = 0$ the first term is $0$ because $v_0 = 0$. -/
theorem apply_conj_v (hC : IsConjugation C) (hA : A.IsComplexSymmetric C) (k : ℕ) :
    A (C (v C A b (k + 1))) = (beta C A b (k + 1) : 𝕜) • v C A b k +
      alpha C A b (k + 1) • v C A b (k + 1) + (beta C A b (k + 2) : 𝕜) • v C A b (k + 2) := by
  rcases k with _ | k
  · simpa using Saunders.apply_conj_vec_zero (C := C) (A := A) b
  · exact Saunders.apply_conj_vec b hC hA k

/-- Let $C$ be a conjugation and $A$ complex symmetric. The three-term recurrence (A.2), as the
Hessenberg relation of the shifted families $(C v_{j+1})_j$, $(v_{j+1})_j$ with the coefficients
`MINRES.tridiagCoeff α β`. -/
theorem hessenbergRelation₂ (hC : IsConjugation C) (hA : A.IsComplexSymmetric C) :
    HessenbergRelation₂ A (fun j => C (v C A b (j + 1))) (fun j => v C A b (j + 1))
      (MINRES.tridiagCoeff (alpha C A b) (beta C A b)) :=
  MINRES.hessenbergRelation₂_tridiagCoeff (z := fun j => C (v C A b j)) _ _ (v_zero C A b)
    (apply_conj_v b hC hA)

section Grade

variable [FiniteDimensional 𝕜 (saundersFullSubspace C A b)]

/-- If the Saunders grade is $0$, then $b = 0$. -/
private theorem eq_zero_of_saundersGrade_eq_zero (h : saundersGrade C A b = 0) : b = 0 := by
  have := (saundersGrade_le_iff C A b (m := 0)).1 h.le
  simpa using this

/-- With $g$ the Saunders grade, $\beta_k > 0$ for $1 \le k \le g$. -/
theorem beta_pos_of_le_saundersGrade {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ saundersGrade C A b) :
    0 < beta C A b k := by
  refine (beta_nonneg C A b k).lt_of_ne' ?_
  match k, hk1 with
  | 1, _ =>
    rw [beta_one, norm_ne_zero_iff]
    intro hb
    have := saundersGrade_pos_of_ne_zero C A b
    subst hb
    have h0 : saundersGrade C A (0 : E) = 0 := Nat.le_zero.1 ((saundersGrade_le_iff C A 0).2
      (by simp))
    omega
  | k + 2, _ =>
    rw [beta_add_two, Ne, Saunders.beta_eq_zero_iff]
    omega

variable (C A) in
/-- $\beta_{g+1} = 0$ for the Saunders grade $g$. -/
theorem beta_saundersGrade_add_one : beta C A b (saundersGrade C A b + 1) = 0 := by
  rcases h : saundersGrade C A b with _ | n
  · rw [zero_add, beta_one, norm_eq_zero]
    exact eq_zero_of_saundersGrade_eq_zero b h
  · rw [beta_add_two, Saunders.beta_eq_zero_iff, h]

variable (C A) in
/-- $v_{g+1} = 0$ for the Saunders grade $g$. -/
theorem v_saundersGrade_add_one : v C A b (saundersGrade C A b + 1) = 0 :=
  (Saunders.vec_eq_zero_iff C A b _).2 le_rfl

/-- Let $C$ be a conjugation, $A$ complex symmetric with respect to $C$, and let the full Saunders
space of $b$ be finite-dimensional, with grade $g$. Then the Saunders quantities satisfy
`MINRES.TridiagRelation` with $z_t = C v_t$: the three-term recurrence (A.2), orthonormality of
$v_1, \dots, v_g$, $v_{g+1} = 0$, $b = \beta_1 v_1$, $\beta_k > 0$ for $1 \le k \le g$ and
$\beta_{g+1} = 0$. -/
theorem tridiagRelation (hC : IsConjugation C) (hA : A.IsComplexSymmetric C) :
    MINRES.TridiagRelation A b (alpha C A b) (beta C A b) (fun j => C (v C A b j)) (v C A b)
      (saundersGrade C A b) where
  hessenbergRelation₂ := hessenbergRelation₂ b hC hA
  orthonormal := Saunders.orthonormal C A b
  v_grade_add_one := v_saundersGrade_add_one C A b
  eq_smul_v_one := eq_beta_one_smul_v_one C A b
  beta_pos _ := beta_pos_of_le_saundersGrade b
  beta_grade_add_one := beta_saundersGrade_add_one C A b

variable (C A) in
/-- $v_t = 0$ if and only if $t = 0$ or $t > g$, the Saunders grade. -/
theorem v_eq_zero_iff (t : ℕ) : v C A b t = 0 ↔ t = 0 ∨ saundersGrade C A b < t := by
  rcases t with _ | t
  · simp
  · rw [v_succ, Saunders.vec_eq_zero_iff]
    omega

variable (C A) in
/-- $\beta_t = 0$ if and only if $v_t = 0$. -/
theorem beta_eq_zero_iff_v_eq_zero (t : ℕ) : beta C A b t = 0 ↔ v C A b t = 0 := by
  rw [v_eq_zero_iff]
  match t with
  | 0 => simp
  | 1 =>
    constructor
    · intro h
      by_contra hg
      exact (beta_pos_of_le_saundersGrade (C := C) (A := A) (b := b) le_rfl (by omega)).ne' h
    · rintro (h | h)
      · omega
      · have : saundersGrade C A b = 0 := by omega
        have hb := (saundersGrade_le_iff C A b (m := 0)).1 this.le
        rw [beta_one, norm_eq_zero]
        simpa using hb
  | k + 2 =>
    rw [beta_add_two, Saunders.beta_eq_zero_iff]
    omega

variable (C A) in
/-- $\|\beta_t v_t\| = \beta_t$: either $v_t$ is a unit vector or both vanish. -/
theorem norm_beta_smul_v (t : ℕ) : ‖(beta C A b t : 𝕜) • v C A b t‖ = beta C A b t := by
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (beta_nonneg C A b t)]
  by_cases h : v C A b t = 0
  · rw [(beta_eq_zero_iff_v_eq_zero C A b t).2 h, zero_mul]
  · rcases t with _ | t
    · exact absurd rfl h
    · rw [v_succ] at h ⊢
      rw [Saunders.norm_vec_eq_one_of_ne_zero C A b h, mul_one]

variable (C A) in
/-- For $1 \le t$, $\beta_{t+1} = 0$ when $\beta_t = 0$. -/
theorem beta_succ_eq_zero {t : ℕ} (ht : 1 ≤ t) (h : beta C A b t = 0) : beta C A b (t + 1) = 0 := by
  rw [beta_eq_zero_iff_v_eq_zero, v_eq_zero_iff] at h ⊢
  omega

end Grade

end csMinres

variable (C : E →ₗ⋆[𝕜] E) (A : E →ₗ[𝕜] E) (b : E)

/-- **Complex-symmetric MINRES** (Algorithm 2.1 of [liu2025obtaining], complex-symmetric column;
[choi2013minimal]). Let $C : E \to E$ be conjugate-linear, $A : E \to E$ linear and $b \in E$,
and let $v_t$, $\alpha_t$, $\beta_t$ be the Saunders vectors and coefficients in 1-based indexing
(`Krylov.csMinres.v`, `Krylov.csMinres.alpha`, `Krylov.csMinres.beta`; $\beta_1 = \|b\|$). The
iterate $x_t$ is given by the MINRES recurrences with the directions built from $u_t = C v_t$
($\bar v_t$ for matrices):
$$d_t = \frac{1}{\gamma^{(2)}_t}\bigl(C v_t - \delta^{(2)}_t d_{t-1} - \epsilon_t d_{t-2}\bigr),
\qquad x_t = x_{t-1} + \tau_t d_t, \qquad x_0 = 0,$$
with the scalars of the reflector recurrence (`Krylov.csMinres.coeffs`), where $\tau_t =
\bar c_t \phi_{t-1}$.

The definition is `MINRES.qrIterate` for these inputs. For a conjugation $C$ and complex-symmetric
$A$, $x_t$ is the complex-symmetric minimal-residual iterate for $t \le g$
(`Krylov.isSaundersMinResidualIterate_csMinres`), and its residual is
`Krylov.csMinresResidual C A b t`. -/
noncomputable def csMinres (t : ℕ) : E :=
  MINRES.qrIterate (csMinres.alpha C A b) (csMinres.beta C A b) (fun j => C (csMinres.v C A b j)) t

/-- The **residual recurrence of complex-symmetric MINRES** (Lemma 2.6 of [liu2025obtaining]):
$r_0 = b$ and
$$r_t = s_t^2 r_{t-1} - \phi_t \bar c_t v_{t+1} \qquad (t \ge 1),$$
with the Saunders vectors $v_t$ = `Krylov.csMinres.v C A b t` and the scalars of
`Krylov.csMinres.coeffs C A b t`. It is `MINRES.qrResidual` with $\rho_0 = b$ and $u' = v$. For
$t \le g$ it is the residual $b - Ax_t$ of `Krylov.csMinres` (`Krylov.sub_apply_csMinres_eq`). -/
noncomputable def csMinresResidual (t : ℕ) : E :=
  MINRES.qrResidual (csMinres.alpha C A b) (csMinres.beta C A b) b (csMinres.v C A b) t

/-- $x_0 = 0$. -/
@[simp] theorem csMinres_zero : csMinres C A b 0 = 0 := rfl

/-- $r_0 = b$. -/
@[simp] theorem csMinresResidual_zero : csMinresResidual C A b 0 = b := rfl

/-- **Lemma 2.6** of [liu2025obtaining], as a recurrence: $r_{t+1} = s_{t+1}^2 r_t -
\phi_{t+1}\bar c_{t+1} v_{t+2}$ for every $t$. -/
theorem csMinresResidual_succ (t : ℕ) : csMinresResidual C A b (t + 1) =
    ((csMinres.coeffs C A b (t + 1)).s : 𝕜) ^ 2 • csMinresResidual C A b t -
      (((csMinres.coeffs C A b (t + 1)).phi : 𝕜) *
        starRingEnd 𝕜 (csMinres.coeffs C A b (t + 1)).c) • csMinres.v C A b (t + 2) := rfl

/-- The complex-symmetric MINRES iterate lies in the conjugated Saunders subspace:
$x_t \in C\,\mathcal{S}_t(A, b)$, for every $C$, $A$, $b$ and $t$. -/
theorem csMinres_mem (t : ℕ) : csMinres C A b t ∈ (saundersSubspace C A b t).map C := by
  rw [← csMinres.span_conj_v]
  exact MINRES.qrIterate_mem_span (u := fun j => C (csMinres.v C A b j)) _ _ _

variable {C A b} [FiniteDimensional 𝕜 (saundersFullSubspace C A b)]

/-- **Complex-symmetric MINRES computes the minimal-residual iterates** (§2.2, Lemma 2.6 and
Appendix A of [liu2025obtaining]). Let $C$ be a conjugation of $E$, let $A : E \to E$ be complex
symmetric with respect to $C$, let $b \in E$ have a finite-dimensional full Saunders space with
grade $g$ (`Krylov.saundersGrade C A b`), and let $t \le g$. Then
$x_t$ = `Krylov.csMinres C A b t` is a complex-symmetric minimal-residual iterate at step $t$:
$x_t \in C\,\mathcal{S}_t(A, b)$ and
$$\|b - Ax_t\| \le \|b - Ay\| \qquad \text{for all } y \in C\,\mathcal{S}_t(A, b).$$

The companion lemmas are `Krylov.sub_apply_csMinres_eq` (the residual is
`Krylov.csMinresResidual C A b t`, which satisfies $r_t = s_t^2 r_{t-1} - \phi_t \bar c_t v_{t+1}$)
and `Krylov.norm_csMinresResidual` ($\|r_t\| = \phi_t$). The proof is
`MINRES.isMinResidual_qrIterate` for the three-term relation of the Saunders process
(`Krylov.csMinres.tridiagRelation`). -/
theorem isSaundersMinResidualIterate_csMinres (hC : IsConjugation C)
    (hA : A.IsComplexSymmetric C) {t : ℕ} (ht : t ≤ saundersGrade C A b) :
    IsSaundersMinResidualIterate C A b t (csMinres C A b t) := by
  have h := MINRES.isMinResidual_qrIterate (csMinres.tridiagRelation b hC hA) ht
  rwa [csMinres.span_conj_v] at h

/-- Under the hypotheses of `Krylov.isSaundersMinResidualIterate_csMinres`, for $t \le g$ the
residual of the complex-symmetric MINRES iterate is the vector of the residual recurrence:
$b - Ax_t = r_t$ = `Krylov.csMinresResidual C A b t`. -/
theorem sub_apply_csMinres_eq (hC : IsConjugation C) (hA : A.IsComplexSymmetric C) {t : ℕ}
    (ht : t ≤ saundersGrade C A b) : b - A (csMinres C A b t) = csMinresResidual C A b t :=
  MINRES.sub_apply_qrIterate_eq (csMinres.tridiagRelation b hC hA) ht

/-- Under the hypotheses of `Krylov.isSaundersMinResidualIterate_csMinres`, for $t \le g$ the
residual norm is $\|r_t\| = \phi_t$. -/
theorem norm_csMinresResidual (hC : IsConjugation C) (hA : A.IsComplexSymmetric C) {t : ℕ}
    (ht : t ≤ saundersGrade C A b) :
    ‖csMinresResidual C A b t‖ = (csMinres.coeffs C A b t).phi := by
  rw [← sub_apply_csMinres_eq hC hA ht]
  exact MINRES.norm_sub_apply_qrIterate (csMinres.tridiagRelation b hC hA) ht

omit [FiniteDimensional 𝕜 (saundersFullSubspace C A b)]

/-- **Lemma 2.8** of [liu2025obtaining], first claim. Let $C$ be a conjugation and $A$ complex
symmetric with respect to $C$, let $b \in E$, and let $r_t$ = `Krylov.csMinresResidual C A b t` be
the residual of complex-symmetric MINRES. Then for every $t \in \mathbb{N}$
$$A\bar r_t = A(C r_t)
  = \phi_t\bigl(\gamma^{(1)}_{t+1} v_{t+1} + \delta^{(1)}_{t+2} v_{t+2}\bigr),$$
with the Saunders vectors $v_t$ = `Krylov.csMinres.v C A b t` (which vanish beyond the grade) and
the scalars of `Krylov.csMinres.coeffs`; the paper writes $\gamma_{t+1}$ and $\delta_{t+2}$ for
$\gamma^{(1)}_{t+1}$ and $\delta^{(1)}_{t+2}$.

For $t \le g$, $r_t = b - Ax_t$ (`Krylov.sub_apply_csMinres_eq`). The vector $C r_t$ is
`MINRES.qrConjResidual` of the vectors $z_t = C v_t$ (`MINRES.conj_qrResidual`), and the proof is
`MINRES.apply_qrConjResidual_eq`. No finite dimension and no bound on $t$ are needed. -/
theorem apply_conj_csMinresResidual (hC : IsConjugation C) (hA : A.IsComplexSymmetric C)
    (t : ℕ) :
    A (C (csMinresResidual C A b t)) = ((csMinres.coeffs C A b t).phi : 𝕜) •
      ((csMinres.coeffs C A b (t + 1)).gamma1 • csMinres.v C A b (t + 1) +
        (csMinres.coeffs C A b (t + 2)).delta1 • csMinres.v C A b (t + 2)) := by
  have hb : C b = (csMinres.beta C A b 1 : 𝕜) • C (csMinres.v C A b 1) := by
    conv_lhs => rw [csMinres.eq_beta_one_smul_v_one C A b]
    rw [LinearMap.map_smulₛₗ, RCLike.conj_ofReal]
  rw [csMinresResidual, MINRES.conj_qrResidual, hb]
  exact MINRES.apply_qrConjResidual_eq (z := fun j => C (csMinres.v C A b j))
    (v := csMinres.v C A b) _ _ (csMinres.hessenbergRelation₂ b hC hA) t

/-- **Lemma 2.8** of [liu2025obtaining], second claim. Let $C$ be a conjugation and $A$ complex
symmetric with respect to $C$. For $i \le t$,
$$\langle \bar x_i, A \bar r_t \rangle = \langle C x_i, A(C r_t) \rangle = 0,$$
where $x_i$ = `Krylov.csMinres C A b i` and $r_t$ = `Krylov.csMinresResidual C A b t`. Indeed
$C x_i \in \mathcal{S}_i(A, b) \le \operatorname{span}\{v_1, \dots, v_t\}$, while $A(C r_t)$ is a
combination of $v_{t+1}$ and $v_{t+2}$ (`Krylov.apply_conj_csMinresResidual`). -/
theorem inner_conj_csMinres_apply_conj_csMinresResidual (hC : IsConjugation C)
    (hA : A.IsComplexSymmetric C) {i t : ℕ} (hi : i ≤ t) :
    ⟪C (csMinres C A b i), A (C (csMinresResidual C A b t))⟫_𝕜 = 0 := by
  have hx : C (csMinres C A b i) ∈ saundersSubspace C A b t :=
    saundersSubspace_mono C A b hi (hC.mem_map_iff.1 (csMinres_mem C A b i))
  refine Submodule.inner_right_of_mem_orthogonal hx ?_
  rw [apply_conj_csMinresResidual hC hA]
  refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
    (Submodule.smul_mem _ _ ?_))
  · exact Saunders.vec_mem_orthogonal C A b t
  · exact Submodule.orthogonal_le (saundersSubspace_mono C A b t.le_succ)
      (Saunders.vec_mem_orthogonal C A b (t + 1))

end Krylov
