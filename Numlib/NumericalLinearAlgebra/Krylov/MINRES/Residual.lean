/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Basic

/-!
# MINRES computes minimal-residual iterates

This file proves that the recurrences of `Numlib.NumericalLinearAlgebra.Krylov.MINRES.Basic`
compute minimal-residual iterates for any orthonormal three-term relation. Let $A : E \to F$ be a
linear map between inner product spaces over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, let
$b \in F$, $\alpha_t \in \mathbb{K}$, $\beta_t \in \mathbb{R}$, $z_t \in E$, $v_t \in F$ and
$g \in \mathbb{N}$, with the 1-based indices of [liu2022minres] and [liu2025obtaining], and assume
`MINRES.TridiagRelation`:
$$A z_t = \beta_t v_{t-1} + \alpha_t v_t + \beta_{t+1} v_{t+1} \quad (t \ge 1,\ v_0 = 0),$$
$v_1, \dots, v_g$ orthonormal, $v_{g+1} = 0$, $b = \beta_1 v_1$, $\beta_t > 0$ for
$1 \le t \le g$ and $\beta_{g+1} = 0$. Then for $t \le g$ the iterate
$x_t$ = `MINRES.qrIterate α β z t` minimizes $\|b - Ax\|$ over
$\operatorname{span}\{z_1, \dots, z_t\}$, its residual is the vector $\rho_t$ of the residual
recurrence with $\rho_0 = b$, and $\|b - Ax_t\| = \phi_t$. The conjugate residual
$\tilde\rho_t$, which starts from $\beta_1 z_1$, satisfies
$A\tilde\rho_t = \phi_t(\gamma^{(1)}_{t+1} v_{t+1} + \delta^{(1)}_{t+2} v_{t+2})$.

Hermitian MINRES ($z = v$ the Lanczos vectors, real coefficients) and complex-symmetric MINRES
($z_t = \bar v_t$ with the Saunders vectors) are instances.

## Main definitions

* `MINRES.TridiagRelation`: the orthonormal three-term relation up to the index $g$.

## Main results

* `MINRES.hessenbergRelation₂_tridiagCoeff`: a three-term relation is the two-family Hessenberg
  relation of the shifted families with the coefficients `MINRES.tridiagCoeff α β`.
* `MINRES.isMinResidual_qrIterate`: for $t \le g$, $x_t$ minimizes $\|b - Ax\|$ over
  $\operatorname{span}\{z_1, \dots, z_t\}$.
* `MINRES.sub_apply_qrIterate_eq`: for $t \le g$, $b - Ax_t = \rho_t$, where
  $\rho_t = s_t^2 \rho_{t-1} - \phi_t \bar c_t v_{t+1}$.
* `MINRES.norm_sub_apply_qrIterate`: for $t \le g$, $\|b - Ax_t\| = \phi_t$.
* `MINRES.apply_qrConjResidual_eq`: for every $t$,
  $A\tilde\rho_t = \phi_t(\gamma^{(1)}_{t+1} v_{t+1} + \delta^{(1)}_{t+2} v_{t+2})$; only the
  three-term relation is needed.
* `MINRES.apply_qrConjResidual_grade`: $A\tilde\rho_g = 0$.
* `MINRES.span_qrResidual_eq`: for the residual recurrence driven by vectors $u'_k$ with
  $\rho_0 = \beta_1 u'_1$, if $c_k \ne 0$ and $\phi_k \ne 0$ for $1 \le k < t$, then
  $\operatorname{span}\{\rho_0, \dots, \rho_{t-1}\} = \operatorname{span}\{u'_1, \dots, u'_t\}$.

## Proof outline

`MINRES.reflectorQ_mul_hessenbergOf` gives a unitary $Q_t$ with $Q_t \hat T_t = [R_t; 0]$ and
$Q_t \beta_1 e_1 = (\tau_1, \dots, \tau_t, \phi_t)$. For $j < g$ the diagonal entry
$\gamma^{(2)}_j \ge \beta_{j+1}$ of $R_t$ is positive, so $R_t y = (\tau_1, \dots, \tau_t)$ has
a solution; if $\gamma^{(2)}_g = 0$, then $\tau_g = 0$ and the solution for $t = g - 1$ extended
by $0$ serves. The relation $z_j = \epsilon_j d_{j-2} + \delta^{(2)}_j d_{j-1} +
\gamma^{(2)}_j d_j$ ($Z_t = D_t R_t$) turns $x_t = \sum_j \tau_j d_j$ into
$x_t = \sum_j y_j z_{j+1}$, and
`Krylov.HessenbergRelation₂.isMinResidual_of_unitary_mul_hessenbergOf` applies. Moreover
$\beta_1 e_1 - \hat T_t y = Q_t^*(0, \dots, 0, \phi_t)$, which gives
$b - Ax_t = \phi_t V_{t+1} Q_t^* e_{t+1} = \rho_t$ by `MINRES.qrResidual_eq_sum`. For
$\tilde\rho_t = \phi_t Z_{t+1} Q_t^T e_{t+1}$ the relation $A Z_{t+1} = V_{t+2} \hat T_{t+1}$
and the symmetry of the tridiagonal array give
$A\tilde\rho_t = \phi_t V_{t+2} \hat T_{t+1} Q_t^T e_{t+1}$; the first $t$ entries of
$\hat T_{t+1} Q_t^T e_{t+1}$ are the last row of $Q_t \hat T_t$, which is zero, and the last two
are $\gamma^{(1)}_{t+1}$ and $\delta^{(1)}_{t+2}$.

## Implementation notes

* The three-term relation is `Krylov.HessenbergRelation₂ A (fun j => z (j + 1))
  (fun j => v (j + 1)) (MINRES.tridiagCoeff α β)`, required for every index $j$, not only for
  $j < g$. The Lanczos and Saunders processes satisfy it for every $j$, because their vectors
  vanish beyond the grade.
* At $t = g$ the minimal-residual property uses the case $v_{g+1} = 0$, $\beta_{g+1} = 0$ of
  `Krylov.HessenbergRelation₂.isMinResidual_of_unitary_mul_hessenbergOf`. In the degenerate case
  $\gamma^{(2)}_g = 0$ (equivalently $\gamma^{(1)}_g = 0$) the recurrences give $c_g = 0$,
  $s_g = 1$, $\tau_g = 0$ and $x_g = x_{g-1}$, and the results hold unchanged.
* The reflectors are never compared with the Givens rotations of
  `Numlib.NumericalLinearAlgebra.Krylov.Hessenberg`; the Givens-form residual identities of
  `Numlib.NumericalLinearAlgebra.Krylov.Singular` are the same facts for the Lanczos basis in
  the rotation convention.
-/

open Finset ComplexConjugate
open scoped Matrix

namespace MINRES

variable {𝕜 : Type*} [RCLike 𝕜] (α : ℕ → 𝕜) (β : ℕ → ℝ)

/-! ### The triangular system -/

section Algebra

variable {M : Type*} [AddCommGroup M] [Module 𝕜 M] (u : ℕ → M)

private theorem sum_Icc_one_eq_sum_fin (f : ℕ → M) (t : ℕ) :
    ∑ j ∈ Icc 1 t, f j = ∑ i : Fin t, f (i + 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_Icc_succ_top (by omega), ih, Fin.sum_univ_castSucc]; rfl

/-- The term $(R)_{ij}\, d_{i+1}$ of column $j$ of $D R$, with the entries of $R$ indexed by
$\mathbb{N}$. -/
private noncomputable def colTerm (j i : ℕ) : M :=
  (if j = i then ((qr α β (i + 1)).gamma2 : 𝕜)
    else if j = i + 1 then (qr α β (i + 2)).delta2
    else if j = i + 2 then ((qr α β (i + 3)).epsilon : 𝕜) else 0) • qrDirection α β u (i + 1)

private theorem colTerm_eq_zero {j i : ℕ} (h : j < i ∨ i + 2 < j) : colTerm α β u j i = 0 := by
  rw [colTerm, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    zero_smul]

/-- The relation $Z_t = D_t R_t$ for one column: if $j < t$ and $\gamma^{(2)}_{j+1} \ne 0$, then
$u_{j+1} = \sum_{i < t} (R_t)_{ij}\, d_{i+1}$ (0-based indices of $R_t$). -/
theorem eq_sum_rMatrix_smul_qrDirection {t j : ℕ} (hj : j < t)
    (h : (qr α β (j + 1)).gamma2 ≠ 0) :
    u (j + 1) = ∑ i : Fin t, rMatrix α β t i ⟨j, hj⟩ • qrDirection α β u (i + 1) := by
  have hsum : ∑ i : Fin t, rMatrix α β t i ⟨j, hj⟩ • qrDirection α β u (i + 1) =
      ∑ i ∈ range (j + 1), colTerm α β u j i := by
    calc _ = ∑ i : Fin t, colTerm α β u j i := sum_congr rfl fun i _ => by
            rw [rMatrix_apply, colTerm]
      _ = ∑ i ∈ range t, colTerm α β u j i := Fin.sum_univ_eq_sum_range _ _
      _ = _ := (sum_subset (range_mono (by omega : j + 1 ≤ t)) fun i _ hi' =>
            colTerm_eq_zero α β u (Or.inl (by simp only [mem_range] at hi'; omega))).symm
  rw [hsum, eq_add_qrDirection α β j u h]
  match j with
  | 0 => simp [colTerm]
  | 1 => simp [colTerm, sum_range_succ]
  | k + 2 =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ,
      sum_eq_zero fun i hi =>
        colTerm_eq_zero α β u (Or.inr (by simp only [mem_range] at hi; omega))]
    simp [colTerm]

/-- If $y$ solves $R_t y = (\tau_1, \dots, \tau_t)$, and $y_j = 0$ whenever
$\gamma^{(2)}_{j+1} = 0$, then $x_t = \sum_{j < t} y_j u_{j+1}$. -/
theorem qrIterate_eq_sum_smul {t : ℕ} {y : Fin t → 𝕜}
    (hy : ∀ i, (rMatrix α β t *ᵥ y) i = (qr α β (i + 1)).tau)
    (hy0 : ∀ j : Fin t, (qr α β (j + 1)).gamma2 = 0 → y j = 0) :
    qrIterate α β u t = ∑ j, y j • u (j + 1) := by
  have hcol : ∀ j : Fin t, y j • u (j + 1) =
      y j • ∑ i : Fin t, rMatrix α β t i j • qrDirection α β u (i + 1) := by
    intro j
    by_cases h : (qr α β (j + 1)).gamma2 = 0
    · simp [hy0 j h]
    · rw [← eq_sum_rMatrix_smul_qrDirection α β u j.isLt h]
  rw [sum_congr rfl fun j _ => hcol j, qrIterate_eq_sum, sum_Icc_one_eq_sum_fin]
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_smul, ← hy i]
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- $R_t$ is upper triangular. -/
theorem rMatrix_isUpperTriangular (t : ℕ) : (rMatrix α β t).IsUpperTriangular :=
  fun _ _ h => rMatrix_apply_of_lt α β t h

/-- If $\gamma^{(2)}_j \ne 0$ for $1 \le j < t$, then $R_t y = (\tau_1, \dots, \tau_t)$ has a
solution $y$ with $y_j = 0$ whenever $\gamma^{(2)}_{j+1} = 0$. When also
$\gamma^{(2)}_t \ne 0$, $R_t$ is invertible; otherwise $\tau_t = 0$ and the solution for $t - 1$
extended by $0$ serves. -/
theorem exists_rMatrix_mulVec_eq {t : ℕ} (hγ : ∀ j, 1 ≤ j → j < t → (qr α β j).gamma2 ≠ 0) :
    ∃ y : Fin t → 𝕜, (∀ i, (rMatrix α β t *ᵥ y) i = (qr α β (i + 1)).tau) ∧
      ∀ j : Fin t, (qr α β (j + 1)).gamma2 = 0 → y j = 0 := by
  have hinv : ∀ n, (∀ j, 1 ≤ j → j ≤ n → (qr α β j).gamma2 ≠ 0) →
      ∃ y : Fin n → 𝕜, ∀ i, (rMatrix α β n *ᵥ y) i = (qr α β (i + 1)).tau := by
    intro n hn
    have hdet : IsUnit (rMatrix α β n).det := by
      rw [Matrix.det_of_isUpperTriangular (rMatrix_isUpperTriangular α β n), isUnit_iff_ne_zero,
        prod_ne_zero_iff]
      intro i _
      rw [rMatrix_apply, ite_eq_left rfl]
      exact RCLike.ofReal_ne_zero.2 (hn _ (by omega) i.isLt)
    refine ⟨(rMatrix α β n)⁻¹ *ᵥ fun i => (qr α β (i + 1)).tau, fun i => ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rcases t with _ | n
  · exact ⟨0, fun i => i.elim0, fun j => j.elim0⟩
  by_cases hn : (qr α β (n + 1)).gamma2 = 0
  · obtain ⟨y, hy⟩ := hinv n fun j h1 h2 => hγ j h1 (by omega)
    refine ⟨Fin.snoc y 0, fun i => ?_, fun j hj => ?_⟩
    · induction i using Fin.lastCases with
      | last =>
        rw [Fin.val_last, qr.tau_succ, qr.c_eq_zero_of_gamma2_eq_zero α β n hn, map_zero,
          zero_mul]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_last, mul_zero,
          add_zero]
        refine sum_eq_zero fun j _ => ?_
        rw [rMatrix_apply_of_lt α β _ (Fin.castSucc_lt_last j), zero_mul]
      | cast i =>
        rw [Fin.val_castSucc, ← hy i]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_last, mul_zero,
          add_zero, Fin.snoc_castSucc]
        refine sum_congr rfl fun j _ => ?_
        simp only [rMatrix_apply, Fin.val_castSucc]
    · induction j using Fin.lastCases with
      | last => exact Fin.snoc_last _ _
      | cast j => exact absurd hj (hγ _ (by omega) (by simp))
  · obtain ⟨y, hy⟩ := hinv (n + 1) fun j h1 h2 => by
      rcases h2.lt_or_eq with h2 | rfl
      · exact hγ j h1 h2
      · exact hn
    exact ⟨y, hy, fun j hj => absurd hj (by
      rcases (Nat.lt_succ_iff.1 j.isLt).lt_or_eq with h | h
      · exact hγ _ (by omega) (by omega)
      · rw [h]; exact hn)⟩

/-- If $y$ solves $R_t y = (\tau_1, \dots, \tau_t)$, then
$\beta_1 e_1 - \hat T_t y = \phi_t Q_t^* e_{t+1}$: the entry $i$ is
$\phi_t \overline{(Q_t)_{t,i}}$. -/
theorem firstVec_sub_mulVec_eq {t : ℕ} {y : Fin t → 𝕜}
    (hy : ∀ i, (rMatrix α β t *ᵥ y) i = (qr α β (i + 1)).tau) (i : Fin (t + 1)) :
    (Krylov.firstVec (β 1 : 𝕜) (t + 1) - Krylov.hessenbergOf (tridiagCoeff α β) t *ᵥ y) i =
      ((qr α β t).phi : 𝕜) * conj (reflectorQ α β t (Fin.last t) i) := by
  set Q := reflectorQ α β t
  set w := Krylov.firstVec (β 1 : 𝕜) (t + 1) - Krylov.hessenbergOf (tridiagCoeff α β) t *ᵥ y
  have hQw : Q *ᵥ w = Pi.single (Fin.last t) ((qr α β t).phi : 𝕜) := by
    ext k
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Pi.sub_apply]
    induction k using Fin.lastCases with
    | last =>
      rw [reflectorQ_mulVec_firstVec_last, Pi.single_eq_same]
      simp [Matrix.mulVec, dotProduct, reflectorQ_mul_hessenbergOf_apply_last, Q]
    | cast k =>
      rw [reflectorQ_mulVec_firstVec_castSucc, Pi.single_eq_of_ne (Fin.castSucc_lt_last k).ne,
        ← hy k, sub_eq_zero]
      simp [Matrix.mulVec, dotProduct, reflectorQ_mul_hessenbergOf_apply_castSucc, Q]
  have hw : w = star Q *ᵥ (Q *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, (Matrix.mem_unitaryGroup_iff').1 (reflectorQ_mem_unitaryGroup α β t),
      Matrix.one_mulVec]
  rw [hw, hQw]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.star_apply, mul_comm]

end Algebra

/-! ### The three-term relation -/

section Relation

variable {E F : Type*} [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  {A : E →ₗ[𝕜] F} {z : ℕ → E} {v : ℕ → F}

/-- A three-term relation $A z_t = \beta_t v_{t-1} + \alpha_t v_t + \beta_{t+1} v_{t+1}$ for all
$t \ge 1$, with $v_0 = 0$, is the two-family Hessenberg relation
`Krylov.HessenbergRelation₂ A (fun j => z (j + 1)) (fun j => v (j + 1)) (MINRES.tridiagCoeff α β)`
of the shifted families. -/
theorem hessenbergRelation₂_tridiagCoeff (hv0 : v 0 = 0)
    (h : ∀ k, A (z (k + 1)) = (β (k + 1) : 𝕜) • v k + α (k + 1) • v (k + 1) +
      (β (k + 2) : 𝕜) • v (k + 2)) :
    Krylov.HessenbergRelation₂ A (fun j => z (j + 1)) (fun j => v (j + 1)) (tridiagCoeff α β) where
  apply_eq j := by
    rw [h j]
    rcases j with _ | k
    · simp [sum_range_succ, hv0, tridiagCoeff_self, tridiagCoeff_succ_self]
    · rw [sum_range_succ, sum_range_succ, sum_range_succ,
        sum_eq_zero fun i hi => by
          rw [tridiagCoeff_eq_zero α β (Or.inl (by simp only [mem_range] at hi; omega)),
            zero_smul]]
      rw [tridiagCoeff_self_succ, tridiagCoeff_self, tridiagCoeff_succ_self]
      simp only [zero_add]
  eq_zero_of_lt i j hij := tridiagCoeff_eq_zero α β (Or.inr hij)

/-- The last row of $Q_t$ applied to column $t$ of the tridiagonal array:
$\sum_{j \le t} (Q_t)_{t,j} (\hat T)_{j,t} = \gamma^{(1)}_{t+1}$. -/
private theorem sum_reflectorQ_mul_tridiagCoeff_self (t : ℕ) :
    ∑ j : Fin (t + 1), reflectorQ α β t (Fin.last t) j * tridiagCoeff α β j t =
      (qr α β (t + 1)).gamma1 := by
  rw [Fin.sum_univ_castSucc, reflectorQ_apply_last_last, Fin.val_last, tridiagCoeff_self,
    qr.gamma1_succ]
  rcases t with _ | n
  · simp [qr.delta1_one]
  · rw [Fin.sum_univ_castSucc, sum_eq_zero fun j _ => by
      rw [Fin.val_castSucc, Fin.val_castSucc,
        tridiagCoeff_eq_zero α β (Or.inl (by have := j.isLt; omega)), mul_zero]]
    rw [Fin.val_castSucc, Fin.val_last, tridiagCoeff_self_succ, reflectorQ_succ_apply_last_castSucc,
      reflectorQ_apply_last_last, qr.delta1_add_two]
    ring

/-- $\sum_{j \le t} (Q_t)_{t,j} (\hat T)_{j,t+1} = \delta^{(1)}_{t+2}$. -/
private theorem sum_reflectorQ_mul_tridiagCoeff_succ (t : ℕ) :
    ∑ j : Fin (t + 1), reflectorQ α β t (Fin.last t) j * tridiagCoeff α β j (t + 1) =
      (qr α β (t + 2)).delta1 := by
  rw [Fin.sum_univ_castSucc, reflectorQ_apply_last_last, Fin.val_last, tridiagCoeff_self_succ,
    qr.delta1_add_two, sum_eq_zero fun j _ => by
      rw [Fin.val_castSucc, tridiagCoeff_eq_zero α β (Or.inl (by have := j.isLt; omega)),
        mul_zero]]
  ring

/-- **The conjugate residual under $A$.** Let $A z_t = \beta_t v_{t-1} + \alpha_t v_t +
\beta_{t+1} v_{t+1}$ for all $t \ge 1$ ($v_0 = 0$), in the form of the Hessenberg relation of the
shifted families. Then for every $t \in \mathbb{N}$ the conjugate residual
$\tilde\rho_t$ = `MINRES.qrConjResidual α β (β 1 • z 1) z t` satisfies
$$A\tilde\rho_t = \phi_t\left(\gamma^{(1)}_{t+1} v_{t+1} + \delta^{(1)}_{t+2} v_{t+2}\right).$$
-/
theorem apply_qrConjResidual_eq
    (hrel : Krylov.HessenbergRelation₂ A (fun j => z (j + 1)) (fun j => v (j + 1))
      (tridiagCoeff α β)) (t : ℕ) :
    A (qrConjResidual α β ((β 1 : 𝕜) • z 1) z t) = ((qr α β t).phi : 𝕜) •
      ((qr α β (t + 1)).gamma1 • v (t + 1) + (qr α β (t + 2)).delta1 • v (t + 2)) := by
  rw [qrConjResidual_eq_sum, map_smul, hrel.apply_sum (t + 1)]
  congr 1
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, sum_eq_zero fun i _ => ?_]
  · simp only [Matrix.mulVec, dotProduct, Krylov.hessenbergOf, Matrix.of_apply, Fin.val_last,
      Fin.val_castSucc, zero_add]
    rw [show ∑ x : Fin (t + 1), tridiagCoeff α β (t + 1) x * reflectorQ α β t (Fin.last t) x =
        (qr α β (t + 2)).delta1 by
          rw [← sum_reflectorQ_mul_tridiagCoeff_succ]
          exact sum_congr rfl fun j _ => by rw [tridiagCoeff_comm, mul_comm],
      show ∑ x : Fin (t + 1), tridiagCoeff α β t x * reflectorQ α β t (Fin.last t) x =
        (qr α β (t + 1)).gamma1 by
          rw [← sum_reflectorQ_mul_tridiagCoeff_self]
          exact sum_congr rfl fun j _ => by rw [tridiagCoeff_comm, mul_comm]]
  · have h := reflectorQ_mul_hessenbergOf_apply_last α β t i
    simp only [Matrix.mul_apply, Krylov.hessenbergOf, Matrix.of_apply] at h
    simp only [Matrix.mulVec, dotProduct, Krylov.hessenbergOf, Matrix.of_apply, Fin.val_castSucc]
    convert zero_smul 𝕜 (v (i + 1))
    rw [← h]
    exact sum_congr rfl fun j _ => by rw [tridiagCoeff_comm, mul_comm]

end Relation

/-! ### Orthonormal three-term relations -/

section Orthonormal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 F]

/-- An **orthonormal three-term relation up to the index $g$** for a linear map $A : E \to F$, a
right-hand side $b \in F$, coefficients $\alpha_t \in \mathbb{K}$, $\beta_t \in \mathbb{R}$ and
sequences $z_t \in E$, $v_t \in F$, read with 1-based indices:
* $A z_t = \beta_t v_{t-1} + \alpha_t v_t + \beta_{t+1} v_{t+1}$ for every $t \ge 1$ (with the
  term $\beta_1 v_0$ absent);
* $v_1, \dots, v_g$ are orthonormal and $v_{g+1} = 0$;
* $b = \beta_1 v_1$;
* $\beta_t > 0$ for $1 \le t \le g$, and $\beta_{g+1} = 0$.
These are the hypotheses under which `MINRES.qrIterate α β z` computes the minimal-residual
iterates over $\operatorname{span}\{z_1, \dots, z_t\}$. -/
structure TridiagRelation (A : E →ₗ[𝕜] F) (b : F) (α : ℕ → 𝕜) (β : ℕ → ℝ) (z : ℕ → E)
    (v : ℕ → F) (g : ℕ) : Prop where
  /-- The three-term relation $A z_{j+1} = \beta_{j+1} v_j + \alpha_{j+1} v_{j+1} +
  \beta_{j+2} v_{j+2}$ ($j \ge 0$, without the first term at $j = 0$), as a Hessenberg relation
  of the shifted families. -/
  hessenbergRelation₂ :
    Krylov.HessenbergRelation₂ A (fun j => z (j + 1)) (fun j => v (j + 1)) (tridiagCoeff α β)
  /-- The vectors $v_1, \dots, v_g$ are orthonormal. -/
  orthonormal : Orthonormal 𝕜 fun i : Fin g => v (i + 1)
  /-- The vector after the last one vanishes: $v_{g+1} = 0$. -/
  v_grade_add_one : v (g + 1) = 0
  /-- The right-hand side is $b = \beta_1 v_1$. -/
  eq_smul_v_one : b = (β 1 : 𝕜) • v 1
  /-- The coefficients $\beta_1, \dots, \beta_g$ are positive. -/
  beta_pos : ∀ k, 1 ≤ k → k ≤ g → 0 < β k
  /-- The process breaks down after $g$ steps: $\beta_{g+1} = 0$. -/
  beta_grade_add_one : β (g + 1) = 0

variable {A : E →ₗ[𝕜] F} {b : F} {α β} {z : ℕ → E} {v : ℕ → F} {g : ℕ}

omit [RCLike 𝕜] in
/-- The images $\{z_{j+1} : j < t\} = \{z_k : 1 \le k \le t\}$. -/
theorem image_add_one_Iio {X : Type*} (z : ℕ → X) (t : ℕ) :
    (fun j => z (j + 1)) '' Set.Iio t = z '' Set.Icc 1 t := by
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, ⟨by omega, by simp only [Set.mem_Iio] at hj; omega⟩, rfl⟩
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    exact ⟨k - 1, by simp only [Set.mem_Iio]; omega, by simp only; congr; omega⟩

namespace TridiagRelation

variable (h : TridiagRelation A b α β z v g)
include h

/-- For $1 \le t < g$, $\gamma^{(2)}_t > 0$, since $\gamma^{(2)}_t \ge \beta_{t+1} > 0$. -/
theorem gamma2_pos {t : ℕ} (ht1 : 1 ≤ t) (ht : t < g) : 0 < (qr α β t).gamma2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  rw [qr.gamma2_succ]
  have := h.beta_pos (n + 2) (by omega) (by omega)
  positivity

/-- $\beta_t \ge 0$ for $1 \le t \le g + 1$. -/
theorem beta_nonneg {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ g + 1) : 0 ≤ β t := by
  rcases ht.lt_or_eq with ht | rfl
  · exact (h.beta_pos t ht1 (by omega)).le
  · rw [h.beta_grade_add_one]

/-- For $t \le g$, $\phi_t \ge 0$. -/
theorem phi_nonneg {t : ℕ} (ht : t ≤ g) : 0 ≤ (qr α β t).phi :=
  qr.phi_nonneg α β t fun _ h1 h2 => h.beta_nonneg h1 (by omega)

/-- At the grade, $\gamma^{(2)}_g \ne 0$ if and only if $\gamma^{(1)}_g \ne 0$, since
$\beta_{g+1} = 0$. -/
theorem gamma2_grade_ne_zero_iff : (qr α β g).gamma2 ≠ 0 ↔ (qr α β g).gamma1 ≠ 0 := by
  rcases g with _ | n
  · simp
  · rw [Ne, qr.gamma2_eq_zero_iff, and_iff_left h.beta_grade_add_one]

/-- At the grade, $s_g c_g = 0$: either $\gamma^{(2)}_g \ne 0$ and $s_g = \beta_{g+1} /
\gamma^{(2)}_g = 0$, or $c_g = 0$. -/
theorem s_mul_c_grade : ((qr α β g).s : 𝕜) * (qr α β g).c = 0 := by
  rcases g with _ | n
  · simp
  · by_cases hγ : (qr α β (n + 1)).gamma2 = 0
    · rw [qr.c_eq_zero_of_gamma2_eq_zero α β n hγ, mul_zero]
    · rw [qr.s_succ, ite_eq_right hγ, h.beta_grade_add_one, zero_div, RCLike.ofReal_zero,
        zero_mul]

/-- At the grade, $\phi_g c_g = 0$. -/
theorem phi_mul_c_grade : ((qr α β g).phi : 𝕜) * (qr α β g).c = 0 := by
  rcases g with _ | n
  · simp [h.beta_grade_add_one]
  · have := h.s_mul_c_grade
    rw [qr.phi_succ, RCLike.ofReal_mul, mul_right_comm, this, zero_mul]

/-- The coefficients of $x_t$ in $z_1, \dots, z_t$ solve $R_t y = (\tau_1, \dots, \tau_t)$. -/
theorem exists_qrIterate_eq_sum {t : ℕ} (ht : t ≤ g) :
    ∃ y : Fin t → 𝕜, (∀ i, (rMatrix α β t *ᵥ y) i = (qr α β (i + 1)).tau) ∧
      qrIterate α β z t = ∑ j, y j • z (j + 1) := by
  obtain ⟨y, hy, hy0⟩ := exists_rMatrix_mulVec_eq α β (t := t) fun j h1 h2 =>
    (h.gamma2_pos h1 (by omega)).ne'
  exact ⟨y, hy, qrIterate_eq_sum_smul α β z hy hy0⟩

/-- The minimal-residual property and the residual norm for $1 \le t \le g$. -/
private theorem isMinResidual_and_norm {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ g) :
    IsMinResidual A b 0 (Submodule.span 𝕜 (z '' Set.Icc 1 t)) (qrIterate α β z t) ∧
      ‖b - A (qrIterate α β z t)‖ = (qr α β t).phi := by
  obtain ⟨y, hy, hx⟩ := h.exists_qrIterate_eq_sum ht
  have hr : b - A 0 = (β 1 : 𝕜) • (fun j => v (j + 1)) 0 := by
    rw [map_zero, sub_zero, h.eq_smul_v_one]
  have hon : Orthonormal 𝕜 (fun i : Fin (t + 1) => (fun j => v (j + 1)) (i : ℕ)) ∨
      (Orthonormal 𝕜 (fun i : Fin t => (fun j => v (j + 1)) (i : ℕ)) ∧ 0 < t ∧
        (fun j => v (j + 1)) t = 0 ∧ tridiagCoeff α β t (t - 1) = 0) := by
    rcases ht.lt_or_eq with ht' | rfl
    · exact Or.inl (h.orthonormal.comp _ (Fin.castLE_injective (by omega : t + 1 ≤ g)))
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
      refine Or.inr ⟨h.orthonormal, by omega, h.v_grade_add_one, ?_⟩
      rw [Nat.add_sub_cancel, tridiagCoeff_succ_self, h.beta_grade_add_one, RCLike.ofReal_zero]
  have hy' : ∀ i : Fin t, ((reflectorQ α β t * Krylov.hessenbergOf (tridiagCoeff α β) t) *ᵥ y)
      i.castSucc = (reflectorQ α β t *ᵥ Krylov.firstVec (β 1 : 𝕜) (t + 1)) i.castSucc := by
    intro i
    rw [reflectorQ_mulVec_firstVec_castSucc, ← hy i]
    simp [Matrix.mulVec, dotProduct, reflectorQ_mul_hessenbergOf_apply_castSucc]
  obtain ⟨hmin, hnorm⟩ := h.hessenbergRelation₂.isMinResidual_of_unitary_mul_hessenbergOf hr hon
    (reflectorQ_mem_unitaryGroup α β t) (reflectorQ_mul_hessenbergOf_apply_last α β t) hy'
  rw [zero_add, ← hx, image_add_one_Iio] at hmin
  rw [zero_add, ← hx] at hnorm
  refine ⟨hmin, ?_⟩
  rw [hnorm, reflectorQ_mulVec_firstVec_last, RCLike.norm_ofReal, abs_of_nonneg (h.phi_nonneg ht)]

/-- For an orthonormal three-term relation with grade $g$, $\phi_t > 0$ for $t < g$: the residual
norm of the reflector recurrence does not vanish before the grade. -/
theorem phi_pos {t : ℕ} (ht : t < g) : 0 < (qr α β t).phi := by
  rw [qr.phi_eq_prod]
  refine mul_pos (h.beta_pos 1 le_rfl (by omega)) (Finset.prod_pos fun j hj => ?_)
  rw [Finset.mem_Icc] at hj
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj.1
  have hγ := h.gamma2_pos hj.1 (by omega)
  rw [qr.s_succ, ite_eq_right hγ.ne']
  exact div_pos (h.beta_pos _ (by omega) (by omega)) hγ

end TridiagRelation

/-- **MINRES computes minimal-residual iterates.** Let $A : E \to F$ be a linear map between
inner product spaces over $\mathbb{K}$, and let $b$, $\alpha$, $\beta$, $z$, $v$ and $g$ satisfy
`MINRES.TridiagRelation`: $A z_t = \beta_t v_{t-1} + \alpha_t v_t + \beta_{t+1} v_{t+1}$ for
$t \ge 1$, $v_1, \dots, v_g$ orthonormal, $v_{g+1} = 0$, $b = \beta_1 v_1$, $\beta_t > 0$ for
$1 \le t \le g$ and $\beta_{g+1} = 0$. Then for every $t \le g$ the iterate
$x_t$ = `MINRES.qrIterate α β z t` minimizes $\|b - Ax\|$ over
$x \in \operatorname{span}\{z_1, \dots, z_t\}$.

This is the correctness of MINRES in the form of §2 of [liu2022minres] and Appendix A of
[liu2025obtaining]. The companion lemmas are `MINRES.norm_sub_apply_qrIterate`
($\|b - Ax_t\| = \phi_t$), `MINRES.TridiagRelation.gamma2_pos` ($\gamma^{(2)}_t > 0$ for
$1 \le t < g$) and `MINRES.TridiagRelation.gamma2_grade_ne_zero_iff`
($\gamma^{(2)}_g \ne 0 \iff \gamma^{(1)}_g \ne 0$).

The proof writes $x_t = \sum_j y_j z_{j+1}$ with $R_t y = (\tau_1, \dots, \tau_t)$ (in the
degenerate case $\gamma^{(2)}_g = 0$ the last coefficient is $0$, since $\tau_g = 0$ and
$x_g = x_{g-1}$), and applies
`Krylov.HessenbergRelation₂.isMinResidual_of_unitary_mul_hessenbergOf` to the unitary
$Q_t$ = `MINRES.reflectorQ α β t`; at $t = g$ it uses the case $v_{g+1} = 0$, $\beta_{g+1} = 0$
of that theorem. -/
theorem isMinResidual_qrIterate (h : TridiagRelation A b α β z v g) {t : ℕ} (ht : t ≤ g) :
    IsMinResidual A b 0 (Submodule.span 𝕜 (z '' Set.Icc 1 t)) (qrIterate α β z t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · refine ⟨by simp, fun y hy => ?_⟩
    rw [Set.Icc_eq_empty (by omega), Set.image_empty, Submodule.span_empty,
      Submodule.mem_bot, sub_zero] at hy
    simp [hy]
  · exact (h.isMinResidual_and_norm ht1 ht).1

/-- Under `MINRES.TridiagRelation`, for $t \le g$ the residual norm of the MINRES iterate is
$\|b - Ax_t\| = \phi_t$. -/
theorem norm_sub_apply_qrIterate (h : TridiagRelation A b α β z v g) {t : ℕ} (ht : t ≤ g) :
    ‖b - A (qrIterate α β z t)‖ = (qr α β t).phi := by
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · rw [qrIterate_zero, map_zero, sub_zero, qr_zero, h.eq_smul_v_one, norm_smul,
      RCLike.norm_ofReal]
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp [h.beta_grade_add_one]
    · rw [h.orthonormal.1 ⟨0, hg⟩, mul_one, abs_of_pos (h.beta_pos 1 le_rfl hg)]
  · exact (h.isMinResidual_and_norm ht1 ht).2

/-- **The residual recurrence.** Under `MINRES.TridiagRelation`, for $t \le g$ the residual of the
MINRES iterate $x_t$ = `MINRES.qrIterate α β z t` is the vector of the residual recurrence:
$$b - A x_t = \rho_t, \qquad \rho_0 = b, \quad
\rho_t = s_t^2 \rho_{t-1} - \phi_t \bar c_t v_{t+1},$$
with $\rho_t$ = `MINRES.qrResidual α β b v t`. In matrix form $b - Ax_t = \phi_t V_{t+1} Q_t^*
e_{t+1}$, and $\|b - Ax_t\| = \phi_t$ (`MINRES.norm_sub_apply_qrIterate`). This is the generic
form of Lemma 2.18 of [choi2006iterative], of the first half of (3.2) of [liu2022minres] and of
Lemma 2.6 of [liu2025obtaining]. -/
theorem sub_apply_qrIterate_eq (h : TridiagRelation A b α β z v g) {t : ℕ} (ht : t ≤ g) :
    b - A (qrIterate α β z t) = qrResidual α β b v t := by
  obtain ⟨y, hy, hx⟩ := h.exists_qrIterate_eq_sum ht
  have hr : b - A 0 = (β 1 : 𝕜) • (fun j => v (j + 1)) 0 := by
    rw [map_zero, sub_zero, h.eq_smul_v_one]
  have hres := h.hessenbergRelation₂.residual_eq hr t y
  rw [zero_add, ← hx] at hres
  rw [hres]
  conv_rhs => rw [h.eq_smul_v_one]
  rw [qrResidual_eq_sum, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [firstVec_sub_mulVec_eq α β hy, smul_smul]

/-- At the grade, the conjugate residual is annihilated by $A$: under `MINRES.TridiagRelation`,
$A\tilde\rho_g = 0$ for $\tilde\rho_g$ = `MINRES.qrConjResidual α β (β 1 • z 1) z g`. This is the
case $t = g$ of `MINRES.apply_qrConjResidual_eq`, read with $v_{g+1} = 0$ and
$\phi_g c_g = 0$. -/
theorem apply_qrConjResidual_grade (h : TridiagRelation A b α β z v g) :
    A (qrConjResidual α β ((β 1 : 𝕜) • z 1) z g) = 0 := by
  rw [apply_qrConjResidual_eq α β h.hessenbergRelation₂, h.v_grade_add_one, smul_zero, zero_add,
    qr.delta1_add_two, smul_smul, neg_mul, mul_neg, ← mul_assoc, h.phi_mul_c_grade]
  simp

end Orthonormal

/-! ### Spans of the residuals -/

section Span

variable {M : Type*} [AddCommGroup M] [Module 𝕜 M] {ρ₀ : M} {u' : ℕ → M}

/-- The residual recurrence stays in a subspace $K$ that contains $\rho_0$ and the vectors
$u'_2, \dots, u'_{t+1}$ it uses up to step $t$. -/
theorem qrResidual_mem {K : Submodule 𝕜 M} {t : ℕ} (h₀ : ρ₀ ∈ K)
    (hu : ∀ k, 2 ≤ k → k ≤ t + 1 → u' k ∈ K) : qrResidual α β ρ₀ u' t ∈ K := by
  induction t with
  | zero => exact h₀
  | succ t ih =>
    rw [qrResidual_succ]
    exact K.sub_mem (K.smul_mem _ (ih fun k hk hkt => hu k hk (by omega)))
      (K.smul_mem _ (hu _ le_add_self le_rfl))

/-- The span of the residuals of the reflector recurrence. Let $\rho_0 = \beta_1 u'_1$ with
$\beta_1 \ne 0$, and let $c_k \ne 0$ and $\phi_k \ne 0$ for $1 \le k < t$. Then
$$\operatorname{span}\{\rho_0, \dots, \rho_{t-1}\} = \operatorname{span}\{u'_1, \dots, u'_t\}.$$
Each step $\rho_k = s_k^2 \rho_{k-1} - \phi_k \bar c_k u'_{k+1}$ adds the new vector $u'_{k+1}$
with a nonzero coefficient. -/
theorem span_qrResidual_eq {t : ℕ} (h₀ : ρ₀ = (β 1 : 𝕜) • u' 1) (hβ : β 1 ≠ 0)
    (hc : ∀ k, 1 ≤ k → k < t → (qr α β k).c ≠ 0 ∧ (qr α β k).phi ≠ 0) :
    Submodule.span 𝕜 (qrResidual α β ρ₀ u' '' Set.Iio t) =
      Submodule.span 𝕜 (u' '' Set.Icc 1 t) := by
  rw [← image_add_one_Iio]
  induction t with
  | zero => simp
  | succ t ih =>
    have hI : Set.Iio (t + 1) = insert t (Set.Iio t) := by
      ext; simp only [Set.mem_Iio, Set.mem_insert_iff]; omega
    rw [hI, Set.image_insert_eq, Set.image_insert_eq, Submodule.span_insert,
      Submodule.span_insert, ih fun k hk hkt => hc k hk (by omega)]
    rcases t with _ | t
    · have h0 : Set.Iio 0 = (∅ : Set ℕ) := Set.Iio_eq_empty_iff.2 isMin_bot
      simp only [h0, Set.image_empty, Submodule.span_empty, sup_bot_eq, h₀, qrResidual_zero]
      exact Submodule.span_singleton_smul_eq
        (IsUnit.mk0 _ (RCLike.ofReal_ne_zero.2 hβ) : IsUnit (β 1 : 𝕜)) _
    · obtain ⟨hct, hpt⟩ := hc (t + 1) le_add_self (by omega)
      set U := Submodule.span 𝕜 ((fun j => u' (j + 1)) '' Set.Iio (t + 1))
      have hr : qrResidual α β ρ₀ u' t ∈ U := by
        rw [← ih fun k hk hkt => hc k hk (by omega)]
        exact Submodule.subset_span ⟨t, by simp, rfl⟩
      have hγ : ((qr α β (t + 1)).phi : 𝕜) * (starRingEnd 𝕜) (qr α β (t + 1)).c ≠ 0 :=
        mul_ne_zero (RCLike.ofReal_ne_zero.2 hpt) ((map_ne_zero _).2 hct)
      rw [qrResidual_succ]
      set γ : 𝕜 := ((qr α β (t + 1)).phi : 𝕜) * (starRingEnd 𝕜) (qr α β (t + 1)).c
      set r' := ((qr α β (t + 1)).s : 𝕜) ^ 2 • qrResidual α β ρ₀ u' t - γ • u' (t + 2) with hr'
      have hu : u' (t + 1 + 1) = γ⁻¹ • (((qr α β (t + 1)).s : 𝕜) ^ 2 • qrResidual α β ρ₀ u' t - r')
          := by rw [hr', sub_sub_cancel, smul_smul, inv_mul_cancel₀ hγ, one_smul]
      refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right (U.smul_mem _ hr))
          (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      · rw [Submodule.span_singleton_le_iff_mem, hu]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.mem_sup_right (U.smul_mem _ hr))
          (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))

end Span

end MINRES
