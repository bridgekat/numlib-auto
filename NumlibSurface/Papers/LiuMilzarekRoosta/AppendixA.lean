/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.LanczosTridiag
import NumlibSurface.Papers.LiuMilzarekRoosta.Section02

/-!
# Liu, Milzarek and Roosta, Appendix A: MINRES for complex-symmetric systems

This module formalizes Appendix A of [liu2025obtaining], the derivation of the complex-symmetric
column of Algorithm 2.1. For $A \in \mathbb{C}^{d \times d}$ with $A^\top = A$ and
$b \in \mathbb{C}^d$, the Saunders process produces orthonormal vectors $v_1, \dots, v_g$ with
$A\bar V_t = V_{t+1}\hat T_t$ ((A.1)–(A.2)); for $x = \bar V_ty$ the residual is
$V_{t+1}(\beta_1e_1 - \hat T_ty)$, so the iterate solves the small problem (A.3). The QR
factorization $Q_t\hat T_t = \hat R_t$ with complex-symmetric reflectors (A.4) gives
$\|r_t\| = \phi_t$ and the short-recurrence updates of the iterates.

The proofs specialize `Numlib.NumericalLinearAlgebra.Krylov.Saunders`,
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Basic`,
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Residual` and
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.ComplexSymmetric` to `Matrix.toEuclideanLin A` and
`EuclideanSpace.conj`.

## Main results

* (A.1)–(A.2), `LiuMilzarekRoosta.eq_A_2`: the Saunders vectors, their span, the three-term
  recurrence and the symmetry of $T_t$.
* (A.3), `LiuMilzarekRoosta.eq_A_3`: the residual of $x = \bar V_ty$ in the Saunders basis, its
  norm, and the reduction of the iterate to (A.3).
* (A.4), `LiuMilzarekRoosta.eq_A_4`: the reflector scalars, $Q_t\hat T_t = \hat R_t$ and the
  transformed right-hand side $Q_t\beta_1e_1 = (\tau_1, \dots, \tau_t, \phi_t)$.
* Remark A.2, `LiuMilzarekRoosta.remark_A_2`: for Hermitian $A$ the tridiagonal matrix is real
  symmetric and $\bar c_t = c_t$.
* `LiuMilzarekRoosta.norm_residual_eq_phi`: $\|r_t\| = \phi_t$ and $\beta_1 = \phi_0 = \|b\|$.
* `LiuMilzarekRoosta.updates`: $x_t = x_{t-1} + \tau_td_t$ and
  $\bar v_t = \epsilon_td_{t-2} + \delta^{[2]}_td_{t-1} + \gamma^{[2]}_td_t$.

## Conventions

* As in `NumlibSurface.Papers.LiuMilzarekRoosta.Section02`: $v_t$ is
  `Krylov.csMinres.v EuclideanSpace.conj (Matrix.toEuclideanLin A) b t`, with $v_0 = 0$;
  $\alpha_t$, $\beta_t$ are `Krylov.csMinres.alpha`, `Krylov.csMinres.beta`; the scalars of the QR
  factorization are the fields of `Krylov.csMinres.coeffs` (`MINRES.qr`), with $\gamma_t$ the field
  `gamma1`. The grade $g$ is `Krylov.saundersGrade`.
* $\hat T_t$ is `Krylov.hessenbergOf (MINRES.tridiagCoeff α β) t`, $Q_t$ is `MINRES.reflectorQ`,
  $R_t$ is `MINRES.rMatrix`, $\beta_1e_1$ is `Krylov.firstVec`, and the directions $d_t$ are
  `MINRES.qrDirection` of the vectors $\bar v_t$, with $d_t = 0$ for $t \le 0$.
* A vector $y \in \mathbb{C}^t$ is a function `Fin t → ℂ`, and $\bar V_ty$ is
  $\sum_j y_j\bar v_{j+1}$.

## Deviations from the source

* **(A.1)–(A.2)** (generalization). No hypothesis $b \ne 0$ is needed; for $b = 0$ the grade is
  $0$.
* **(A.4)** (reading). The formula $s_i = \beta_{i+1}/\gamma^{[2]}_i$ is stated for
  $\gamma^{[2]}_i \ne 0$; the display for $Q_t\beta_1e_1$ writes $k$ for $t$.
* **Updates** (typo, generalization). "$D_t \in \mathbb{C}^{m \times t}$" should be
  $\mathbb{C}^{d \times t}$. The updates hold for every $t$, and the relation for $\bar v_t$ for
  every $t$ with $\gamma^{[2]}_t \ne 0$, not only for $t < g$.
* **Remark A.2** (reading). "Preconditioned MINRES" is read as MINRES of Algorithm 2.1 on a
  Hermitian matrix; the preconditioned case is the same statement for $S^*AS$.

## Not formalized

* **Remark A.1.** The adaptation of the Saunders process to general square $A$ is a pointer to the
  literature without a statement.
-/

open scoped InnerProductSpace Matrix
open Matrix (toEuclideanLin)

namespace LiuMilzarekRoosta

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {b : EuclideanSpace ℂ (Fin d)}

private theorem isComplexSymmetric' (hA : Aᵀ = A) :
    (toEuclideanLin A).IsComplexSymmetric EuclideanSpace.conj :=
  (Matrix.isComplexSymmetric_toEuclideanLin_iff A).2 hA

/-- **Equations (A.1)–(A.2)** of [liu2025obtaining] (the Saunders process). Let
$A \in \mathbb{C}^{d \times d}$ with $A^\top = A$, $b \in \mathbb{C}^d$ and $g$ the Saunders grade
of $b$. Then:
* $v_1, \dots, v_g$ are orthonormal, and $\operatorname{span}\{v_1, \dots, v_t\} =
  \mathcal{S}_t(A, b)$ for every $t$;
* for $t \ge 1$, (A.2) holds:
  $A\bar v_t = \beta_tv_{t-1} + \alpha_tv_t + \beta_{t+1}v_{t+1}$;
* $\alpha_t = \langle v_t, A\bar v_t\rangle$ for every $t$, and
  $\langle v_i, A\bar v_j\rangle = \langle v_j, A\bar v_i\rangle$, so $T_t = V_t^*A\bar V_t$ is
  complex symmetric;
* $\beta_{t+1} > 0$ for $t < g$, $\beta_{g+1} = 0$ and $v_{g+1} = 0$.

**Generalization.** The hypothesis $b \ne 0$ is not needed.

The vectors are `Krylov.csMinres.v` with $v_0 = 0$. The proof specializes
`MINRES.TridiagRelation`, `Krylov.csMinres.span_v` and `Saunders.coeff_comm`. -/
theorem eq_A_2 (hA : Aᵀ = A) :
    Orthonormal ℂ (fun i : Fin (Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b) =>
      Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b (i + 1)) ∧
    (∀ t, Submodule.span ℂ (Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b ''
      Set.Icc 1 t) = Krylov.saundersSubspace EuclideanSpace.conj (toEuclideanLin A) b t) ∧
    (∀ t, 1 ≤ t → toEuclideanLin A (EuclideanSpace.conj
        (Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b t)) =
      (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b t : ℂ) •
          Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b (t - 1) +
        Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b t •
          Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b t +
        (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b (t + 1) : ℂ) •
          Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b (t + 1)) ∧
    (∀ t, Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b t =
      ⟪Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b t,
        toEuclideanLin A (EuclideanSpace.conj
          (Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b t))⟫_ℂ) ∧
    (∀ i j, ⟪Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b (i + 1),
        toEuclideanLin A (EuclideanSpace.conj
          (Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b (j + 1)))⟫_ℂ =
      ⟪Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b (j + 1),
        toEuclideanLin A (EuclideanSpace.conj
          (Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b (i + 1)))⟫_ℂ) ∧
    (∀ t < Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b,
      0 < Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b (t + 1)) ∧
    Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b
        (Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b + 1) = 0 ∧
    Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b
        (Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b + 1) = 0 := by
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin d)
  have hT := Krylov.csMinres.tridiagRelation b hC (isComplexSymmetric' hA)
  refine ⟨hT.orthonormal, Krylov.csMinres.span_v _ _ b, fun t ht => ?_, fun t => ?_,
    fun i j => ?_, fun t ht => Krylov.csMinres.beta_pos_of_le_saundersGrade b (by omega) ht,
    hT.beta_grade_add_one, hT.v_grade_add_one⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Nat.add_sub_cancel]
    exact Krylov.csMinres.apply_conj_v b hC (isComplexSymmetric' hA) k
  · cases t with
    | zero => simp
    | succ k => rfl
  · exact Saunders.coeff_comm b hC (isComplexSymmetric' hA) i j

/-- The orthonormality hypothesis of the residual norm identity for $1 \le t \le g$. -/
private theorem orthonormal_or {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {T : E →ₗ[ℂ] F} {c : F}
    {α : ℕ → ℂ} {β : ℕ → ℝ} {z : ℕ → E} {v : ℕ → F} {g : ℕ}
    (h : MINRES.TridiagRelation T c α β z v g)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ g) :
    Orthonormal ℂ (fun i : Fin (t + 1) => (fun j => v (j + 1)) (i : ℕ)) ∨
      (Orthonormal ℂ (fun i : Fin t => (fun j => v (j + 1)) (i : ℕ)) ∧ 0 < t ∧
        (fun j => v (j + 1)) t = 0 ∧ MINRES.tridiagCoeff α β t (t - 1) = 0) := by
  rcases ht.lt_or_eq with ht' | rfl
  · exact Or.inl (h.orthonormal.comp _ (Fin.castLE_injective (by omega : t + 1 ≤ g)))
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
    refine Or.inr ⟨h.orthonormal, by omega, h.v_grade_add_one, ?_⟩
    rw [Nat.add_sub_cancel, MINRES.tridiagCoeff_succ_self, h.beta_grade_add_one,
      RCLike.ofReal_zero]

/-- **Equation (A.3)** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ with
$A^\top = A$, $b \in \mathbb{C}^d$, $g$ the Saunders grade of $b$, and $1 \le t \le g$. For every
$y \in \mathbb{C}^t$,
$$b - A\bar V_ty = V_{t+1}(\beta_1e_1 - \hat T_ty), \qquad
\|b - A\bar V_ty\| = \|\beta_1e_1 - \hat T_ty\|,$$
and the iterate $x_t$ of Algorithm 2.1 is $\bar V_ty_t$ for a minimizer $y_t$ of (A.3),
$$\min_{y \in \mathbb{C}^t} \|\beta_1e_1 - \hat T_ty\|.$$

$\hat T_t$ is `Krylov.hessenbergOf (MINRES.tridiagCoeff α β) t`, and $\beta_1e_1$ is
`Krylov.firstVec`. The proof specializes `Krylov.HessenbergRelation₂.residual_eq`,
`Krylov.HessenbergRelation₂.norm_residual_eq_norm_firstVec_sub_mulVec` and
`Krylov.isSaundersMinResidualIterate_csMinres`. -/
theorem eq_A_3 (hA : Aᵀ = A) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : t ≤ Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b) :
    (∀ y : Fin t → ℂ,
      b - toEuclideanLin A (∑ j, y j • EuclideanSpace.conj
          (Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b (j + 1))) =
        ∑ i : Fin (t + 1), (Krylov.firstVec
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b 1 : ℂ) (t + 1) -
          (Krylov.hessenbergOf (MINRES.tridiagCoeff
            (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b)) t) *ᵥ y) i •
          Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b (i + 1) ∧
      ‖b - toEuclideanLin A (∑ j, y j • EuclideanSpace.conj
          (Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b (j + 1)))‖ =
        ‖(WithLp.toLp 2 (Krylov.firstVec
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b 1 : ℂ) (t + 1) -
          (Krylov.hessenbergOf (MINRES.tridiagCoeff
            (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b)) t) *ᵥ y) :
          EuclideanSpace ℂ (Fin (t + 1)))‖) ∧
    ∃ yt : Fin t → ℂ, minresCS A b t = ∑ j, yt j • EuclideanSpace.conj
        (Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b (j + 1)) ∧
      ∀ y : Fin t → ℂ,
        ‖(WithLp.toLp 2 (Krylov.firstVec
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b 1 : ℂ) (t + 1) -
          (Krylov.hessenbergOf (MINRES.tridiagCoeff
            (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b)) t) *ᵥ yt) :
          EuclideanSpace ℂ (Fin (t + 1)))‖ ≤
        ‖(WithLp.toLp 2 (Krylov.firstVec
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b 1 : ℂ) (t + 1) -
          (Krylov.hessenbergOf (MINRES.tridiagCoeff
            (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b)) t) *ᵥ y) :
          EuclideanSpace ℂ (Fin (t + 1)))‖ := by
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin d)
  have hT := Krylov.csMinres.tridiagRelation b hC (isComplexSymmetric' hA)
  have hr : b - toEuclideanLin A 0 =
      (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b 1 : ℂ) •
        (fun j => Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b (j + 1)) 0 := by
    rw [map_zero, sub_zero]
    exact hT.eq_smul_v_one
  have hnorm := fun y : Fin t → ℂ =>
    hT.hessenbergRelation₂.norm_residual_eq_norm_firstVec_sub_mulVec hr
      (orthonormal_or hT ht1 ht) y
  simp only [zero_add] at hnorm
  refine ⟨fun y => ⟨by simpa using hT.hessenbergRelation₂.residual_eq hr t y, hnorm y⟩,
    ?_⟩
  obtain ⟨yt, -, hyt⟩ := hT.exists_qrIterate_eq_sum ht
  have hmin := Krylov.isSaundersMinResidualIterate_csMinres hC (isComplexSymmetric' hA) ht
  refine ⟨yt, hyt, fun y => ?_⟩
  rw [← hnorm, ← hnorm, ← hyt]
  refine hmin.min _ ?_
  rw [sub_zero, ← Krylov.csMinres.span_conj_v]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨j + 1, ⟨by omega, by omega⟩, rfl⟩

/-- **Equation (A.4)** of [liu2025obtaining], with the display after it. Let
$A \in \mathbb{C}^{d \times d}$ and $b \in \mathbb{C}^d$, and let $\gamma_i$, $c_i$, $s_i$,
$\gamma^{[2]}_i$, $\epsilon_i$, $\tau_i$, $\phi_i$ be the scalars of the complex-symmetric column of
Algorithm 2.1. For every $i \ge 1$:
$$\gamma^{[2]}_i \ge 0, \quad \epsilon_i \ge 0, \quad 0 \le s_i \le 1, \quad
|c_i|^2 + s_i^2 = 1, \quad c_i = \frac{\gamma_i}{\gamma^{[2]}_i},$$
$$s_i = \frac{\beta_{i+1}}{\gamma^{[2]}_i} \ (\gamma^{[2]}_i \ne 0), \quad
\gamma^{[2]}_i = \bar c_i\gamma_i + s_i\beta_{i+1} = \sqrt{|\gamma_i|^2 + \beta_{i+1}^2}, \quad
\tau_i = \beta_1 s_1 \cdots s_{i-1}\bar c_i.$$
For every $t$, $\phi_t = \beta_1 s_1 \cdots s_t$, the product $Q_t$ of the reflectors is unitary,
$$Q_t\hat T_t = \begin{bmatrix} R_t \\ 0^\top \end{bmatrix}, \qquad
Q_t\beta_1e_1 = (\tau_1, \dots, \tau_t, \phi_t).$$

**Reading.** The formula for $s_i$ is stated where $\gamma^{[2]}_i \ne 0$; at $\gamma^{[2]}_i = 0$,
$c_i = 0$ and $s_i = 1$, as in Algorithm 2.1. In the display for $Q_t\beta_1e_1$ the source
writes $k$ for $t$.

No hypothesis on $A$ is needed. The scalars are the fields of `Krylov.csMinres.coeffs`; $Q_t$ is
`MINRES.reflectorQ` and $R_t$ is `MINRES.rMatrix`. The proof specializes the lemmas on `MINRES.qr`
and `MINRES.reflectorQ_mul_hessenbergOf`. -/
theorem eq_A_4 (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d)) :
    (∀ k : ℕ,
      0 ≤ (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).gamma2 ∧
      0 ≤ (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).epsilon ∧
      0 ≤ (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).s ∧
      (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).s ≤ 1 ∧
      ‖(Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).c‖ ^ 2 +
        (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).s ^ 2 = 1 ∧
      (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).c =
        (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).gamma1 /
          ((Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).gamma2 :
            ℂ) ∧
      ((Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).gamma2 ≠ 0 →
        (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).s =
          Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b (k + 2) /
            (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).gamma2) ∧
      ((Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).gamma2 : ℂ) =
        starRingEnd ℂ (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b
            (k + 1)).c *
          (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).gamma1 +
        ((Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).s : ℂ) *
          (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b (k + 2) : ℂ) ∧
      (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).gamma2 =
        √(‖(Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b
            (k + 1)).gamma1‖ ^ 2 +
          Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b (k + 2) ^ 2) ∧
      (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (k + 1)).tau =
        starRingEnd ℂ (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b
            (k + 1)).c *
          ((Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b 1 *
            ∏ j ∈ Finset.Icc 1 k,
              (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b j).s : ℝ) :
            ℂ)) ∧
    ∀ t : ℕ,
      (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b t).phi =
        Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b 1 *
          ∏ j ∈ Finset.Icc 1 t,
            (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b j).s ∧
      MINRES.reflectorQ (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
          (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b) t ∈
        Matrix.unitaryGroup (Fin (t + 1)) ℂ ∧
      (∀ i j : Fin t,
        (MINRES.reflectorQ (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b) t *
          Krylov.hessenbergOf (MINRES.tridiagCoeff
            (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b)) t) i.castSucc j =
          MINRES.rMatrix (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b) t i j) ∧
      (∀ j : Fin t,
        (MINRES.reflectorQ (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b) t *
          Krylov.hessenbergOf (MINRES.tridiagCoeff
            (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b)) t) (Fin.last t) j =
          0) ∧
      (∀ i : Fin t,
        (MINRES.reflectorQ (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b) t *ᵥ
          Krylov.firstVec
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b 1 : ℂ) (t + 1))
            i.castSucc =
          (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (i + 1)).tau) ∧
      (MINRES.reflectorQ (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b) t *ᵥ
          Krylov.firstVec
            (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b 1 : ℂ) (t + 1))
          (Fin.last t) =
        (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b t).phi := by
  set α := Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b
  set β := Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b
  have hβ : ∀ j, 0 ≤ β j := Krylov.csMinres.beta_nonneg _ _ b
  refine ⟨fun k => ⟨MINRES.qr.gamma2_nonneg α β _,
    MINRES.qr.epsilon_nonneg α β _ fun j _ _ => hβ j, MINRES.qr.s_nonneg α β _ (hβ _),
    MINRES.qr.s_le_one α β _, MINRES.norm_c_sq_add_s_sq α β _, MINRES.qr.c_succ α β k,
    fun h => by rw [MINRES.qr.s_succ, ite_eq_right h], MINRES.gamma2_eq α β k,
    MINRES.qr.gamma2_succ α β k, ?_⟩, fun t => ⟨MINRES.qr.phi_eq_prod α β t,
    MINRES.reflectorQ_mul_hessenbergOf α β t⟩⟩
  rw [MINRES.qr.tau_succ, MINRES.qr.phi_eq_prod]
  rfl

/-- **Remark A.2** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ be Hermitian and
$b \in \mathbb{C}^d$. Then the Lanczos matrix $T_t = V_t^*AV_t$ is the complex image of a real
symmetric tridiagonal matrix, the QR scalars of Algorithm 2.1 are the real scalars computed from the
real Lanczos coefficients, and in particular $\bar c_t = c_t$.

**Reading.** "Preconditioned MINRES" is read as MINRES of Algorithm 2.1 on a Hermitian matrix.

$T_t$ is `Arnoldi.hessenbergSq`, the real tridiagonal matrix is `Lanczos.tridiag`, and the real
scalars are `MINRES.QRCoeffs.ofReal` of `MINRES.qr` over $\mathbb{R}$. The proof specializes
`Lanczos.hessenbergSq_eq_map_tridiag` and `MINRES.qr_ofReal`. -/
theorem remark_A_2 (hA : A.IsHermitian) (t : ℕ) :
    Arnoldi.hessenbergSq (toEuclideanLin A) b t =
        (Lanczos.tridiag (toEuclideanLin A) b t).map (algebraMap ℝ ℂ) ∧
      (Lanczos.tridiag (toEuclideanLin A) b t).IsSymm ∧
      MINRES.qr (fun j => (MINRES.alpha (toEuclideanLin A) b j : ℂ))
          (MINRES.beta (toEuclideanLin A) b) t =
        (MINRES.qr (MINRES.alpha (toEuclideanLin A) b) (MINRES.beta (toEuclideanLin A) b)
          t).ofReal ∧
      starRingEnd ℂ (MINRES.qr (fun j => (MINRES.alpha (toEuclideanLin A) b j : ℂ))
          (MINRES.beta (toEuclideanLin A) b) t).c =
        (MINRES.qr (fun j => (MINRES.alpha (toEuclideanLin A) b j : ℂ))
          (MINRES.beta (toEuclideanLin A) b) t).c := by
  have hq := MINRES.qr_ofReal (𝕜 := ℂ) (MINRES.beta (toEuclideanLin A) b) (t := t)
    (MINRES.alpha (toEuclideanLin A) b)
  refine ⟨Lanczos.hessenbergSq_eq_map_tridiag b (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) t,
    Lanczos.tridiag_isSymm _ b t, hq, ?_⟩
  exact (congrArg (fun q : MINRES.QRCoeffs ℂ => starRingEnd ℂ q.c = q.c) hq).mpr
    (Complex.conj_ofReal _)

/-- **Appendix A** of [liu2025obtaining], the residual norm after Remark A.2. Let
$A \in \mathbb{C}^{d \times d}$ with $A^\top = A$, $b \in \mathbb{C}^d$, $g$ the Saunders grade of
$b$, and $t \le g$. Then the iterate $x_t$ of the complex-symmetric column of Algorithm 2.1 has
$$\|b - Ax_t\| = \phi_t,$$
and $\beta_1 = \phi_0 = \|b\|$.

The proof specializes `Krylov.sub_apply_csMinres_eq` and `Krylov.norm_csMinresResidual`. -/
theorem norm_residual_eq_phi (hA : Aᵀ = A) {t : ℕ}
    (ht : t ≤ Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b) :
    ‖b - toEuclideanLin A (minresCS A b t)‖ =
        (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b t).phi ∧
      Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b 1 = ‖b‖ ∧
      (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b 0).phi = ‖b‖ := by
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin d)
  refine ⟨?_, Krylov.csMinres.beta_one _ _ b, by simp⟩
  rw [Krylov.sub_apply_csMinres_eq hC (isComplexSymmetric' hA) ht]
  exact Krylov.norm_csMinresResidual hC (isComplexSymmetric' hA) ht

/-- **Appendix A** of [liu2025obtaining], the updates. Let $A \in \mathbb{C}^{d \times d}$ with
$A^\top = A$, $b \in \mathbb{C}^d$ and $g$ the Saunders grade of $b$, and let $d_t$ be the
directions of the complex-symmetric column of Algorithm 2.1 ($d_t = 0$ for $t \le 0$). Then
$x_0 = 0$ and:
* $x_t = x_{t-1} + \tau_td_t$ for $t \ge 1$, so $x_t = \sum_{j=1}^t \tau_jd_j$;
* for $t \ge 1$ with $\gamma^{[2]}_t \ne 0$,
  $\bar v_t = \epsilon_td_{t-2} + \delta^{[2]}_td_{t-1} + \gamma^{[2]}_td_t$, which is
  $\bar V_t = D_tR_t$ column by column;
* $\gamma^{[2]}_t > 0$ for $1 \le t < g$;
* for $t \le g$, $x_t = \bar V_ty_t$ with $R_ty_t = (\tau_1, \dots, \tau_t)$.

**Typo.** The source writes $D_t \in \mathbb{C}^{m \times t}$; it is $\mathbb{C}^{d \times t}$.

**Generalization.** The source assumes $t < g$. The updates hold for every $t$, and the relation
for $\bar v_t$ wherever $\gamma^{[2]}_t \ne 0$.

The directions are `MINRES.qrDirection` of the vectors $\bar v_t$. The proof specializes
`MINRES.qrIterate_succ`, `MINRES.qrIterate_eq_sum`, `MINRES.eq_add_qrDirection` and
`MINRES.TridiagRelation.exists_qrIterate_eq_sum`. -/
theorem updates (hA : Aᵀ = A) :
    minresCS A b 0 = 0 ∧
    (∀ t, 1 ≤ t → minresCS A b t = minresCS A b (t - 1) +
      (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b t).tau •
        MINRES.qrDirection (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
          (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b)
          (fun j => EuclideanSpace.conj
            (Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b j)) t) ∧
    (∀ t, minresCS A b t = ∑ j ∈ Finset.Icc 1 t,
      (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b j).tau •
        MINRES.qrDirection (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
          (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b)
          (fun j => EuclideanSpace.conj
            (Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b j)) j) ∧
    (∀ t, 1 ≤ t →
      (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b t).gamma2 ≠ 0 →
      EuclideanSpace.conj (Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b t) =
        ((Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b t).epsilon : ℂ) •
            MINRES.qrDirection (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
              (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b)
              (fun j => EuclideanSpace.conj
                (Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b j)) (t - 2) +
          (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b t).delta2 •
            MINRES.qrDirection (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
              (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b)
              (fun j => EuclideanSpace.conj
                (Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b j)) (t - 1) +
          ((Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b t).gamma2 : ℂ) •
            MINRES.qrDirection (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
              (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b)
              (fun j => EuclideanSpace.conj
                (Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b j)) t) ∧
    (∀ t, 1 ≤ t → t < Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b →
      0 < (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b t).gamma2) ∧
    ∀ t ≤ Krylov.saundersGrade EuclideanSpace.conj (toEuclideanLin A) b,
      ∃ y : Fin t → ℂ,
        (∀ i, (MINRES.rMatrix (Krylov.csMinres.alpha EuclideanSpace.conj (toEuclideanLin A) b)
          (Krylov.csMinres.beta EuclideanSpace.conj (toEuclideanLin A) b) t *ᵥ y) i =
            (Krylov.csMinres.coeffs EuclideanSpace.conj (toEuclideanLin A) b (i + 1)).tau) ∧
        minresCS A b t = ∑ j, y j • EuclideanSpace.conj
          (Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b (j + 1)) := by
  have hT := Krylov.csMinres.tridiagRelation b EuclideanSpace.isConjugation_conj
    (isComplexSymmetric' hA)
  refine ⟨Krylov.csMinres_zero _ _ b, fun t ht => ?_, fun t => MINRES.qrIterate_eq_sum _ _ t _,
    fun t ht hγ => ?_, fun t ht1 ht => hT.gamma2_pos ht1 ht,
    fun t ht => hT.exists_qrIterate_eq_sum ht⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact MINRES.qrIterate_succ _ _ k _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have h := MINRES.eq_add_qrDirection _ _ k (fun j => EuclideanSpace.conj
      (Krylov.csMinres.v EuclideanSpace.conj (toEuclideanLin A) b j)) hγ
    rwa [show k + 1 - 2 = k - 1 by omega, Nat.add_sub_cancel]

end LiuMilzarekRoosta
