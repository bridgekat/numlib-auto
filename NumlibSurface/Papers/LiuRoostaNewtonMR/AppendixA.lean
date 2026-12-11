/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.Monotonicity
import NumlibSurface.Papers.LiuRoostaNewtonMR.Section02

/-!
# Liu and Roosta, Appendix A: MINRES, review and further details

Appendix A of [liu2023newton] reviews MINRES on $\min_{\mathbf{s}}\|\mathbf{H}\mathbf{s} +
\mathbf{g}\|$: the Lanczos relation (25), the subproblems (26) in the Lanczos basis, their QR
factorization by $2 \times 2$ reflections (27)–(28), and the properties of the iterates used in
the paper: Lemma 11 ((29a)–(29e)), the NPC test (30) with Lemma 12, and the descent property of
Lemma 13. The MINRES scalars $c_t$, $s_t$, $\gamma_t$, $\delta_t$, $\phi_t$ are those of the
recurrence `MINRES.qr` for the Lanczos process started at $\mathbf{r}_0 = -\mathbf{g}$, in 1-based
indexing (`MINRES.c (H : E →ₗ[ℝ] E) (-g) t`, …); the paper's $\gamma_t$ is `MINRES.gamma1`,
$\gamma^{[2]}_t$ is `MINRES.gamma2` and $\delta_t$ is `MINRES.delta1`.

## Main results

* (25), `LiuRoostaNewtonMR.equation_25`: the Lanczos basis and $\mathbf{H}\mathbf{V}_t =
  \mathbf{V}_{t+1}\bar{\mathbf{T}}_t$.
* (26), `LiuRoostaNewtonMR.equation_26`: the MINRES subproblem in the Lanczos basis.
* (27)–(28), `LiuRoostaNewtonMR.equation_28`: the QR factorization of $\bar{\mathbf{T}}_t$ and
  $\phi_t = \|\mathbf{r}_t\|$.
* Lemma 11, `LiuRoostaNewtonMR.lemma_11`: the identities (29a)–(29e).
* The tests of Algorithm 1 in MINRES scalars, `LiuRoostaNewtonMR.algorithm_1_tests`.
* Lemma 12, `LiuRoostaNewtonMR.lemma_12`: (30) is detected as soon as $\mathbf{T}_t \not\succ 0$.
* Lemma 13, `LiuRoostaNewtonMR.lemma_13`: $\langle \mathbf{s}_t, \mathbf{g}\rangle + \langle
  \mathbf{s}_t, \mathbf{H}\mathbf{s}_t\rangle \le 0$ before (30) is detected.

## Conventions

The Lanczos vectors are $\mathbf{v}_{j+1}$ = `Arnoldi.vec (H : E →ₗ[ℝ] E) (-g) j` (0-based in
Lean), $\mathbf{T}_t$ = `Lanczos.tridiag (H : E →ₗ[ℝ] E) (-g) t` and $\bar{\mathbf{T}}_t$ =
`Lanczos.tridiagExt (H : E →ₗ[ℝ] E) (-g) t`. The iterates $\mathbf{s}_t$ and residuals
$\mathbf{r}_t = -\mathbf{g} - \mathbf{H}\mathbf{s}_t$ are `NewtonMR.iterate H g t` and
`NewtonMR.residual H g t`. $\mathbf{T}_t \succ 0$ is `LinearMap.IsStrictlyCopositiveOn` on
$\mathcal{K}_t(\mathbf{H}, \mathbf{g})$.

## Deviations from the source

* **(25), (26)** (reading). The Lanczos process starts at
  $\mathbf{v}_1 = -\mathbf{g}/\|\mathbf{g}\|$ as in Algorithm 1, not at
  $\mathbf{g}/\|\mathbf{g}\|$; the scalars are the same, and (26) reads
  $\|\tilde\beta_1\mathbf{e}_1 - \bar{\mathbf{T}}_t\mathbf{y}\|$.
* **Lemma 11** (generalization). (29a) holds for all $i \ne t$, not only $1 \le i \le
  \mathfrak g$.
* **Lemma 12** (typo). "If $\mathbf{T}_t \not\succ 0$" is "If $\mathbf{T}_k \not\succ 0$".
* **Lemma 13** (reading). "As long as (30) has not been detected for $1 \le t \le \mathfrak g$" is
  the hypothesis that (7) fails at the iterations $1, \dots, t$, for the iterate $\mathbf{s}_t$.
-/

open scoped RealInnerProductSpace
open Finset

namespace LiuRoostaNewtonMR

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : E →L[ℝ] E} {g : E}

/-- **Equation (25)** of [liu2023newton] (the Lanczos relation). Let `H : E →L[ℝ] E` be symmetric,
$\mathbf{g} \in E$ and $t < \mathfrak g$. The Lanczos vectors $\mathbf{v}_1, \dots,
\mathbf{v}_{t+1}$ are orthonormal and span $\mathcal{K}_{t+1}(\mathbf{H}, \mathbf{g})$,
$$\mathbf{H}\mathbf{V}_t\mathbf{y} = \mathbf{V}_{t+1}\bar{\mathbf{T}}_t\mathbf{y}
\quad (\mathbf{y} \in \mathbb{R}^t), \qquad
\mathbf{T}_t = \mathbf{V}_t^\top\mathbf{H}\mathbf{V}_t,$$
with $\bar{\mathbf{T}}_t$ the $(t+1) \times t$ tridiagonal matrix of (25) and $\mathbf{T}_t$ its
first $t$ rows.

**Reading.** The Lanczos process starts at $\mathbf{v}_1 = -\mathbf{g}/\|\mathbf{g}\|$, the vector
$\mathbf{r}_0/\phi_0$ of Algorithm 1. -/
theorem equation_25 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {t : ℕ}
    (ht : t < Krylov.grade (H : E →ₗ[ℝ] E) g) :
    Orthonormal ℝ (fun i : Fin (t + 1) => Arnoldi.vec (H : E →ₗ[ℝ] E) (-g) i) ∧
      Submodule.span ℝ (Arnoldi.vec (H : E →ₗ[ℝ] E) (-g) '' Set.Iio (t + 1)) =
        Krylov.subspace (H : E →ₗ[ℝ] E) g (t + 1) ∧
      (∀ y : Fin t → ℝ, H (∑ j, y j • Arnoldi.vec (H : E →ₗ[ℝ] E) (-g) j) =
        ∑ i : Fin (t + 1), (Lanczos.tridiagExt (H : E →ₗ[ℝ] E) (-g) t).mulVec y i •
          Arnoldi.vec (H : E →ₗ[ℝ] E) (-g) i) ∧
      ∀ i j : Fin t, Lanczos.tridiag (H : E →ₗ[ℝ] E) (-g) t i j =
        ⟪Arnoldi.vec (H : E →ₗ[ℝ] E) (-g) i, H (Arnoldi.vec (H : E →ₗ[ℝ] E) (-g) j)⟫ := by
  have ht' : t + 1 ≤ Krylov.grade (H : E →ₗ[ℝ] E) (-g) := by
    rw [NewtonMR.grade_neg_eq]; omega
  refine ⟨(Arnoldi.orthonormal (H : E →ₗ[ℝ] E) (-g)).comp _ (Fin.castLE_injective ht'), ?_,
    fun y => ?_, fun i j => ?_⟩
  · rw [Arnoldi.span_vec, NewtonMR.subspace_neg_eq]
  · have h := Arnoldi.apply_sum (H : E →ₗ[ℝ] E) (-g) t y
    rw [Lanczos.hessenberg_eq_map_tridiagExt (-g) hH t] at h
    simpa using h
  · have h := congrFun (congrFun (Lanczos.hessenbergSq_eq_map_tridiag (-g) hH t) i) j
    simp only [Arnoldi.hessenbergSq, Arnoldi.coeff, Matrix.of_apply, Matrix.map_apply,
      Algebra.algebraMap_self, RingHom.id_apply, ContinuousLinearMap.coe_coe] at h
    exact h.symm

/-- **Equation (26)** of [liu2023newton] (the MINRES subproblem). Let `H : E →L[ℝ] E` be
symmetric, $\mathbf{g} \in E$ and $t \le \mathfrak g$. For $\mathbf{s} = \mathbf{V}_t\mathbf{y}$,
$$\|-\mathbf{g} - \mathbf{H}\mathbf{s}\| = \|\tilde\beta_1\mathbf{e}_1 -
\bar{\mathbf{T}}_t\mathbf{y}\|, \qquad \tilde\beta_1 = \|\mathbf{g}\|,$$
so $\mathbf{V}_t\mathbf{y}$ is a minimal-residual iterate (5) if and only if $\mathbf{y}$ solves
the subproblem $\min_{\mathbf{y}}\|\tilde\beta_1\mathbf{e}_1 - \bar{\mathbf{T}}_t\mathbf{y}\|$.

**Reading.** With $\mathbf{v}_1 = -\mathbf{g}/\|\mathbf{g}\|$ (Algorithm 1) the sign in front of
$\bar{\mathbf{T}}_t\mathbf{y}$ is $-$; the source writes $+$ for $\mathbf{v}_1 =
\mathbf{g}/\|\mathbf{g}\|$. The proof specializes
`Krylov.norm_residual_eq_norm_firstVec_sub_mulVec`. -/
theorem equation_26 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {t : ℕ}
    (ht : t ≤ Krylov.grade (H : E →ₗ[ℝ] E) g) :
    (∀ y : Fin t → ℝ, ‖-g - H (∑ j, y j • Arnoldi.vec (H : E →ₗ[ℝ] E) (-g) j)‖ =
      ‖(WithLp.toLp 2 (Krylov.firstVec ‖g‖ (t + 1) -
        (Lanczos.tridiagExt (H : E →ₗ[ℝ] E) (-g) t).mulVec y) : EuclideanSpace ℝ (Fin (t + 1)))‖) ∧
    ∀ y : Fin t → ℝ,
      Krylov.IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 t
          (∑ j, y j • Arnoldi.vec (H : E →ₗ[ℝ] E) (-g) j) ↔
        ∀ y' : Fin t → ℝ,
          ‖(WithLp.toLp 2 (Krylov.firstVec ‖g‖ (t + 1) -
            (Lanczos.tridiagExt (H : E →ₗ[ℝ] E) (-g) t).mulVec y) :
              EuclideanSpace ℝ (Fin (t + 1)))‖ ≤
          ‖(WithLp.toLp 2 (Krylov.firstVec ‖g‖ (t + 1) -
            (Lanczos.tridiagExt (H : E →ₗ[ℝ] E) (-g) t).mulVec y') :
              EuclideanSpace ℝ (Fin (t + 1)))‖ := by
  have ht' : t ≤ Krylov.grade (H : E →ₗ[ℝ] E) (-g - (H : E →ₗ[ℝ] E) 0) := by
    rwa [map_zero, sub_zero, NewtonMR.grade_neg_eq]
  have key : ∀ y : Fin t → ℝ, ‖-g - H (∑ j, y j • Arnoldi.vec (H : E →ₗ[ℝ] E) (-g) j)‖ =
      ‖(WithLp.toLp 2 (Krylov.firstVec ‖g‖ (t + 1) -
        (Lanczos.tridiagExt (H : E →ₗ[ℝ] E) (-g) t).mulVec y) :
          EuclideanSpace ℝ (Fin (t + 1)))‖ := fun y => by
    have h := Krylov.norm_residual_eq_norm_firstVec_sub_mulVec (A := (H : E →ₗ[ℝ] E))
      (b := -g) (x₀ := 0) ht' y
    rw [Lanczos.hessenberg_eq_map_tridiagExt _ hH] at h
    simpa using h
  have hmem : ∀ y : Fin t → ℝ, ∑ j, y j • Arnoldi.vec (H : E →ₗ[ℝ] E) (-g) j ∈
      Krylov.subspace (H : E →ₗ[ℝ] E) (-g - (H : E →ₗ[ℝ] E) 0) t := fun y => by
    rw [map_zero, sub_zero]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Arnoldi.vec_mem_subspace_of_lt _ _ j.isLt)
  refine ⟨key, fun y => ⟨fun hs y' => ?_, fun h => ⟨by simpa using hmem y, fun z hz => ?_⟩⟩⟩
  · rw [← key, ← key]
    exact hs.min _ (by simpa using hmem y')
  · rw [sub_zero, map_zero, sub_zero] at hz
    have hz' := Arnoldi.eq_sum_inner_smul_vec (A := (H : E →ₗ[ℝ] E)) (b := -g) hz
    set y' : Fin t → ℝ := fun j => ⟪Arnoldi.vec (H : E →ₗ[ℝ] E) (-g) j, z⟫
    have hz'' : z = ∑ j, y' j • Arnoldi.vec (H : E →ₗ[ℝ] E) (-g) j := by
      rw [hz', ← Fin.sum_univ_eq_sum_range (fun i => ⟪Arnoldi.vec (H : E →ₗ[ℝ] E) (-g) i, z⟫ •
        Arnoldi.vec (H : E →ₗ[ℝ] E) (-g) i) t]
    have := h y'
    rw [← key, ← key, ← hz''] at this
    simpa using this

omit [FiniteDimensional ℝ E] in
/-- The residual of a minimal-residual iterate does not depend on the iterate. -/
theorem residual_eq_of_isMinResidualIterate {A : E →ₗ[ℝ] E} {b : E} {m : ℕ} {x y : E}
    (hx : Krylov.IsMinResidualIterate A b 0 m x) (hy : Krylov.IsMinResidualIterate A b 0 m y) :
    b - A x = b - A y := by
  have hd : A y - A x ∈ (Krylov.subspace A (b - A 0) m).map A := by
    rw [← map_sub]
    exact Submodule.mem_map_of_mem (by simpa using Submodule.sub_mem _ hy.mem hx.mem)
  have ho : (b - A x) - (b - A y) ∈ ((Krylov.subspace A (b - A 0) m).map A)ᗮ :=
    Submodule.sub_mem _ hx.residual_mem_orthogonal hy.residual_mem_orthogonal
  rw [sub_sub_sub_cancel_left] at ho
  rw [(sub_eq_zero.1 (inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hd ho))).symm]

/-- The MINRES residual of the recurrence is the residual $\mathbf{r}_t$ of
`NewtonMR.residual`, for $t \le \mathfrak g$. -/
theorem minres_residual_eq (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {t : ℕ}
    (ht : t ≤ Krylov.grade (H : E →ₗ[ℝ] E) g) :
    MINRES.residual (H : E →ₗ[ℝ] E) (-g) t = NewtonMR.residual H g t := by
  have h := MINRES.isMinResidualIterate (b := -g) hH (k := t) (by rwa [NewtonMR.grade_neg_eq])
  exact residual_eq_of_isMinResidualIterate h NewtonMR.isMinResidualIterate_iterate

/-- $\phi_t = \|\mathbf{r}_t\|$ for $t \le \mathfrak g$. -/
theorem phi_eq_norm_residual (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {t : ℕ}
    (ht : t ≤ Krylov.grade (H : E →ₗ[ℝ] E) g) :
    MINRES.phi (H : E →ₗ[ℝ] E) (-g) t = ‖NewtonMR.residual H g t‖ := by
  rw [← minres_residual_eq hH ht, MINRES.norm_residual hH (by rwa [NewtonMR.grade_neg_eq])]

omit [FiniteDimensional ℝ E] in
/-- The $(t+1) \times t$ tridiagonal matrix $\bar{\mathbf{T}}_t$ built by the MINRES recurrence
from the Lanczos coefficients of $\mathbf{H}$ and $\mathbf{r}_0 = -\mathbf{g}$ in 1-based indexing
(`Krylov.hessenbergOf (MINRES.tridiagCoeff α β) t`) is the Lanczos matrix
`Lanczos.tridiagExt (H : E →ₗ[ℝ] E) (-g) t` of (25). -/
theorem hessenbergOf_tridiagCoeff_eq_tridiagExt (H : E →L[ℝ] E) (g : E) (t : ℕ) :
    Krylov.hessenbergOf (MINRES.tridiagCoeff (MINRES.alpha (H : E →ₗ[ℝ] E) (-g))
      (MINRES.beta (H : E →ₗ[ℝ] E) (-g))) t = Lanczos.tridiagExt (H : E →ₗ[ℝ] E) (-g) t := by
  ext i j
  simp only [Krylov.hessenbergOf, Lanczos.tridiagExt, MINRES.tridiagCoeff, Matrix.of_apply]
  by_cases h1 : (i : ℕ) = j
  · simp [h1]
  · by_cases h2 : (i : ℕ) + 1 = j
    · have hm : max (i : ℕ) j + 1 = (i : ℕ) + 2 := by omega
      simp only [h1, h2, ite_false, ite_true, or_true, hm]
      rfl
    · by_cases h3 : (j : ℕ) + 1 = i
      · have hm : max (i : ℕ) j + 1 = (j : ℕ) + 2 := by omega
        simp only [h1, h2, h3, ite_false, ite_true, hm]
        rfl
      · simp [h1, h2, h3]; omega

/-- **Equations (27)–(28)** of [liu2023newton] (the QR factorization). Let `H : E →L[ℝ] E` be
symmetric, $\mathbf{g} \in E$ and $t \in \mathbb{N}$, and let $\alpha$, $\beta$ be the Lanczos
coefficients of $\mathbf{H}$ and $\mathbf{r}_0 = -\mathbf{g}$ in 1-based indexing, so that
$\tilde\beta_1 = \|\mathbf{g}\|$. The product $\mathbf{Q}_t$ of the reflections
$\begin{psmallmatrix} c_j & s_j \\ s_j & -c_j\end{psmallmatrix}$ is orthogonal and
$$\mathbf{Q}_t\bar{\mathbf{T}}_t = \begin{bmatrix}\mathbf{R}_t \\ \mathbf{0}^\top\end{bmatrix},
\qquad \mathbf{Q}_t\tilde\beta_1\mathbf{e}_1 = (\tau_1, \dots, \tau_t, \phi_t),$$
where $c_j\gamma^{[2]}_j = \gamma_j$ and $s_j\gamma^{[2]}_j = \tilde\beta_{j+1}$ (27) for $1 \le j
< \mathfrak g$, with $\gamma^{[2]}_j > 0$; moreover $\phi_t = \tilde\beta_1 s_1 \cdots s_t$, and
$\phi_t = \|\mathbf{r}_t\|$ for $t \le \mathfrak g$.

Here $\bar{\mathbf{T}}_t$ is `Lanczos.tridiagExt (H : E →ₗ[ℝ] E) (-g) t`, the matrix of (25)
and (26), and $\mathbf{R}_t$ is `MINRES.rMatrix α β t`. The proof specializes
`MINRES.reflectorQ_mul_hessenbergOf`, which is stated for the matrix
`Krylov.hessenbergOf (MINRES.tridiagCoeff α β) t` of the recurrence, equal to
$\bar{\mathbf{T}}_t$ by `LiuRoostaNewtonMR.hessenbergOf_tridiagCoeff_eq_tridiagExt`, together
with `MINRES.c_mul_gamma2`, `MINRES.s_mul_gamma2`, `MINRES.qr.phi_eq_prod` and
`MINRES.norm_residual`. -/
theorem equation_28 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (t : ℕ) :
    let α := MINRES.alpha (H : E →ₗ[ℝ] E) (-g)
    let β := MINRES.beta (H : E →ₗ[ℝ] E) (-g)
    MINRES.reflectorQ α β t ∈ Matrix.unitaryGroup (Fin (t + 1)) ℝ ∧
      (∀ i j : Fin t, (MINRES.reflectorQ α β t *
          Lanczos.tridiagExt (H : E →ₗ[ℝ] E) (-g) t) i.castSucc j =
        MINRES.rMatrix α β t i j) ∧
      (∀ j : Fin t, (MINRES.reflectorQ α β t *
          Lanczos.tridiagExt (H : E →ₗ[ℝ] E) (-g) t) (Fin.last t) j = 0) ∧
      (∀ i : Fin t, (MINRES.reflectorQ α β t).mulVec (Krylov.firstVec ‖g‖ (t + 1)) i.castSucc =
        MINRES.tau (H : E →ₗ[ℝ] E) (-g) (i + 1)) ∧
      (MINRES.reflectorQ α β t).mulVec (Krylov.firstVec ‖g‖ (t + 1)) (Fin.last t) =
        MINRES.phi (H : E →ₗ[ℝ] E) (-g) t ∧
      (∀ j, 1 ≤ j → j < Krylov.grade (H : E →ₗ[ℝ] E) g →
        0 < MINRES.gamma2 (H : E →ₗ[ℝ] E) (-g) j ∧
        MINRES.c (H : E →ₗ[ℝ] E) (-g) j * MINRES.gamma2 (H : E →ₗ[ℝ] E) (-g) j =
          MINRES.gamma1 (H : E →ₗ[ℝ] E) (-g) j ∧
        MINRES.s (H : E →ₗ[ℝ] E) (-g) j * MINRES.gamma2 (H : E →ₗ[ℝ] E) (-g) j = β (j + 1)) ∧
      MINRES.phi (H : E →ₗ[ℝ] E) (-g) t = ‖g‖ * ∏ j ∈ Icc 1 t, MINRES.s (H : E →ₗ[ℝ] E) (-g) j ∧
      (t ≤ Krylov.grade (H : E →ₗ[ℝ] E) g →
        MINRES.phi (H : E →ₗ[ℝ] E) (-g) t = ‖NewtonMR.residual H g t‖) := by
  intro α β
  have hβ : (β 1 : ℝ) = ‖g‖ := by simp [β]
  obtain ⟨h1, h2, h3, h4, h5⟩ := MINRES.reflectorQ_mul_hessenbergOf (𝕜 := ℝ) α β t
  rw [hessenbergOf_tridiagCoeff_eq_tridiagExt] at h2 h3
  rw [hβ] at h4 h5
  refine ⟨h1, h2, h3, h4, h5, fun j hj1 hj => ?_, ?_, phi_eq_norm_residual hH⟩
  · have hj' : j < Krylov.grade (H : E →ₗ[ℝ] E) (-g) := by rwa [NewtonMR.grade_neg_eq]
    have hpos := MINRES.gamma2_pos_of_lt_grade hj1 hj'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    exact ⟨hpos, MINRES.c_mul_gamma2 _ _ hpos.ne', MINRES.s_mul_gamma2 _ _ hpos.ne'⟩
  · rw [MINRES.phi, MINRES.qr.phi_eq_prod, MINRES.beta_one, norm_neg]

/-- **Lemma 11** of [liu2023newton]. Let `H : E →L[ℝ] E` be symmetric, $\mathbf{g} \in E$ and
$1 \le t \le \mathfrak g$. Then
* (29a) $\langle \mathbf{r}_t, \mathbf{H}\mathbf{r}_i\rangle = 0$ for $i \ne t$;
* (29b) $\langle \mathbf{r}_t, \mathbf{g}\rangle = -\|\mathbf{r}_t\|^2$;
* (29c) $\langle \mathbf{r}_{t-1}, \mathbf{H}\mathbf{r}_{t-1}\rangle = -c_{t-1}\gamma_t
  \|\mathbf{r}_{t-1}\|^2$;
* (29d) $\|\mathbf{H}\mathbf{s}_{t-1}\| = \sqrt{\phi_0^2 - \phi_{t-1}^2}$;
* (29e) $\|\mathbf{H}\mathbf{r}_{t-1}\| = \phi_{t-1}\sqrt{\gamma_t^2 + \delta_{t+1}^2}$.

**Generalization.** The source states (29a) for $1 \le i \le \mathfrak g$; it holds for every
$i \ne t$.

The proof specializes `NewtonMR.inner_apply_residual_residual_eq_zero`,
`NewtonMR.inner_residual_eq_neg_norm_sq`, `MINRES.inner_residual_apply_residual_eq`,
`NewtonMR.norm_apply_iterate_sq_add_norm_residual_sq` and `MINRES.norm_apply_residual`. -/
theorem lemma_11 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : t ≤ Krylov.grade (H : E →ₗ[ℝ] E) g) :
    (∀ i, i ≠ t → ⟪NewtonMR.residual H g t, H (NewtonMR.residual H g i)⟫ = 0) ∧
      ⟪NewtonMR.residual H g t, g⟫ = -‖NewtonMR.residual H g t‖ ^ 2 ∧
      ⟪NewtonMR.residual H g (t - 1), H (NewtonMR.residual H g (t - 1))⟫ =
        -(MINRES.c (H : E →ₗ[ℝ] E) (-g) (t - 1) * MINRES.gamma1 (H : E →ₗ[ℝ] E) (-g) t) *
          ‖NewtonMR.residual H g (t - 1)‖ ^ 2 ∧
      ‖H (NewtonMR.iterate H g (t - 1))‖ =
        √(MINRES.phi (H : E →ₗ[ℝ] E) (-g) 0 ^ 2 - MINRES.phi (H : E →ₗ[ℝ] E) (-g) (t - 1) ^ 2) ∧
      ‖H (NewtonMR.residual H g (t - 1))‖ = MINRES.phi (H : E →ₗ[ℝ] E) (-g) (t - 1) *
        √(MINRES.gamma1 (H : E →ₗ[ℝ] E) (-g) t ^ 2 +
          MINRES.delta1 (H : E →ₗ[ℝ] E) (-g) (t + 1) ^ 2) := by
  have ht' : t ≤ Krylov.grade (H : E →ₗ[ℝ] E) (-g) := by rwa [NewtonMR.grade_neg_eq]
  have hr := minres_residual_eq hH (g := g) (t := t - 1) (by omega)
  have hφ := phi_eq_norm_residual hH (g := g) (t := t - 1) (by omega)
  have hφ0 := phi_eq_norm_residual hH (g := g) (t := 0) (by omega)
  rw [NewtonMR.residual_zero, norm_neg] at hφ0
  refine ⟨fun i hi => ?_, NewtonMR.inner_residual_eq_neg_norm_sq, ?_, ?_, ?_⟩
  · rw [real_inner_comm]
    exact NewtonMR.inner_apply_residual_residual_eq_zero hH hi
  · have h := MINRES.inner_residual_apply_residual_eq (𝕜 := ℝ) hH ht1 ht'
    rw [hr] at h
    simp only [ContinuousLinearMap.coe_coe, RCLike.ofReal_real_eq_id, id_eq] at h
    rw [h, ← hφ]
    ring
  · have h := NewtonMR.norm_apply_iterate_sq_add_norm_residual_sq (H := H) (g := g) (m := t - 1)
    rw [hφ0, hφ, ← Real.sqrt_sq (norm_nonneg (H (NewtonMR.iterate H g (t - 1))))]
    congr 1
    linarith
  · have h := MINRES.norm_apply_residual (𝕜 := ℝ) (b := -g) hH (k := t - 1) (by omega)
    rw [hr, show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega] at h
    simpa using h

/-- **The tests of Algorithm 1** of [liu2023newton] in MINRES scalars. Let `H : E →L[ℝ] E` be
symmetric, $\mathbf{g} \in E$, $\eta \in \mathbb{R}$ and $1 \le t \le \mathfrak g$. The NPC
condition (7) at iteration $t$ holds if and only if $c_{t-1}\gamma_t \ge 0$ (Step 4, the
condition (30)), and the inexactness condition (6) holds if and only if
$$\phi_{t-1}\sqrt{\gamma_t^2 + \delta_{t+1}^2} \le \eta\sqrt{\phi_0^2 - \phi_{t-1}^2}$$
(Step 7). The proof specializes `MINRES.nonposCurvatureCondition_iff` and
`LiuRoostaNewtonMR.lemma_11`. -/
theorem algorithm_1_tests (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (η : ℝ) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : t ≤ Krylov.grade (H : E →ₗ[ℝ] E) g) :
    (NewtonMR.IsNPCAt H g (t - 1) ↔
      0 ≤ MINRES.c (H : E →ₗ[ℝ] E) (-g) (t - 1) * MINRES.gamma1 (H : E →ₗ[ℝ] E) (-g) t) ∧
    (NewtonMR.IsSOLAt H g η (t - 1) ↔
      MINRES.phi (H : E →ₗ[ℝ] E) (-g) (t - 1) *
          √(MINRES.gamma1 (H : E →ₗ[ℝ] E) (-g) t ^ 2 +
            MINRES.delta1 (H : E →ₗ[ℝ] E) (-g) (t + 1) ^ 2) ≤
        η * √(MINRES.phi (H : E →ₗ[ℝ] E) (-g) 0 ^ 2 -
          MINRES.phi (H : E →ₗ[ℝ] E) (-g) (t - 1) ^ 2)) := by
  obtain ⟨-, -, -, hd, he⟩ := lemma_11 hH ht1 ht
  have ht' : t ≤ Krylov.grade (H : E →ₗ[ℝ] E) (-g) := by rwa [NewtonMR.grade_neg_eq]
  refine ⟨?_, by rw [NewtonMR.isSOLAt_iff, hd, he]⟩
  have h := MINRES.nonposCurvatureCondition_iff (𝕜 := ℝ) hH ht1 ht'
  rw [MINRES.nonposCurvatureCondition_def, minres_residual_eq hH (by omega)] at h
  simp only [ContinuousLinearMap.coe_coe, RCLike.re_to_real] at h
  have hne := NewtonMR.residual_ne_zero_of_lt_grade (H := H) (g := g) (m := t - 1) (by omega)
  rw [NewtonMR.isNPCAt_iff, h, real_inner_comm (NewtonMR.residual H g (t - 1))]
  exact ⟨fun h' => h'.2, fun h' => ⟨hne, h'⟩⟩

/-- **Lemma 12** of [liu2023newton] (Theorem 3.3 of [liu2022minres]). Let `H : E →L[ℝ] E` be
symmetric and $\mathbf{g} \in E$.
* If $k \le \mathfrak g$ and $\mathbf{T}_k \not\succ 0$, then the NPC condition (7)
  (equivalently (30)) holds at some iteration $1 \le t \le k$.
* If $1 \le t \le \mathfrak g$ is the first iteration with $\mathbf{T}_t \not\succ 0$, then (7)
  holds at $t$.
* Conversely, (7) fails at every iteration $t \ge 1$ with $\mathbf{T}_t \succ 0$.

**Typo.** The source writes "if $\mathbf{T}_t \not\succ 0$" for "if $\mathbf{T}_k \not\succ 0$".
The proof specializes `NewtonMR.isStrictlyCopositiveOn_of_forall_not_isNPCAt` and
`Krylov.IsMinResidualIterate.isStrictlyCopositiveOn_succ_iff`. -/
theorem lemma_12 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) :
    (∀ k ≤ Krylov.grade (H : E →ₗ[ℝ] E) g,
      ¬ (H : E →ₗ[ℝ] E).IsStrictlyCopositiveOn (Krylov.subspace (H : E →ₗ[ℝ] E) g k) →
        ∃ t, 1 ≤ t ∧ t ≤ k ∧ NewtonMR.IsNPCAt H g (t - 1)) ∧
    (∀ t, 1 ≤ t → t ≤ Krylov.grade (H : E →ₗ[ℝ] E) g →
      (H : E →ₗ[ℝ] E).IsStrictlyCopositiveOn (Krylov.subspace (H : E →ₗ[ℝ] E) g (t - 1)) →
      ¬ (H : E →ₗ[ℝ] E).IsStrictlyCopositiveOn (Krylov.subspace (H : E →ₗ[ℝ] E) g t) →
        NewtonMR.IsNPCAt H g (t - 1)) ∧
    (∀ t, 1 ≤ t →
      (H : E →ₗ[ℝ] E).IsStrictlyCopositiveOn (Krylov.subspace (H : E →ₗ[ℝ] E) g t) →
        ¬ NewtonMR.IsNPCAt H g (t - 1)) := by
  refine ⟨fun k _ hk => ?_, fun t ht1 ht hpd hnpd => ?_, fun t ht1 hpd hN => ?_⟩
  · by_contra hne
    exact hk (NewtonMR.isStrictlyCopositiveOn_of_forall_not_isNPCAt hH fun i hi hN =>
      hne ⟨i + 1, by omega, by omega, by simpa using hN⟩)
  · have hx : Krylov.IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 (t - 1)
        (NewtonMR.iterate H g (t - 1)) := NewtonMR.isMinResidualIterate_iterate
    have h := hx.isStrictlyCopositiveOn_succ_iff hH
      (by rw [NewtonMR.grade_neg_eq]; omega) (by rwa [NewtonMR.subspace_neg_eq])
    rw [NewtonMR.subspace_neg_eq, show t - 1 + 1 = t by omega] at h
    refine ⟨NewtonMR.residual_ne_zero_of_lt_grade (by omega), ?_⟩
    have := mt h.2 hnpd
    simp only [not_lt, ContinuousLinearMap.coe_coe] at this
    exact this
  · have := hpd _ (by simpa [show t - 1 + 1 = t by omega] using
      NewtonMR.residual_mem_subspace_succ (H := H) (g := g) (m := t - 1)) hN.1
    simp only [ContinuousLinearMap.coe_coe] at this
    linarith [hN.2]

/-- **Lemma 13** of [liu2023newton] (Theorems 3.8 and 3.11 of [liu2022minres]). Let
`H : E →L[ℝ] E` be symmetric, $\mathbf{g} \in E$ and $t \in \mathbb{N}$ such that the NPC
condition (7) holds at none of the iterations $1, \dots, t$. Then
$$\langle \mathbf{s}_t, \mathbf{g}\rangle + \langle \mathbf{s}_t, \mathbf{H}\mathbf{s}_t\rangle
\le 0,$$
and $\langle \mathbf{s}_t, \mathbf{g}\rangle < 0$ if $\mathbf{s}_t \ne \mathbf{0}$. Moreover
$\|\mathbf{H}\mathbf{s}_t\|$ is nondecreasing in $t$ and bounded by $\|\mathbf{g}\|$ (Lemma 3.11 of
[liu2022minres], used before Algorithm 4).

**Reading.** "As long as (30) has not been detected" is the hypothesis that (7) fails at the
iterations $1, \dots, t$; by `LiuRoostaNewtonMR.lemma_12` this gives $\mathbf{T}_t \succ 0$. The
proof specializes `NewtonMR.inner_iterate_add_inner_apply_iterate_nonpos`,
`Krylov.IsMinResidualIterate.inner_sub_inner_apply_nonneg` and
`Krylov.IsMinResidualIterate.norm_apply_monotone`. -/
theorem lemma_13 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {t : ℕ}
    (h : ∀ t', 1 ≤ t' → t' ≤ t → ¬ NewtonMR.IsNPCAt H g (t' - 1)) :
    ⟪NewtonMR.iterate H g t, g⟫ + ⟪NewtonMR.iterate H g t, H (NewtonMR.iterate H g t)⟫ ≤ 0 ∧
      (NewtonMR.iterate H g t ≠ 0 → ⟪NewtonMR.iterate H g t, g⟫ < 0) ∧
      Monotone (fun t => ‖H (NewtonMR.iterate H g t)‖) ∧
      ‖H (NewtonMR.iterate H g t)‖ ≤ ‖g‖ := by
  have hpd := NewtonMR.isStrictlyCopositiveOn_of_forall_not_isNPCAt (m := t) hH fun i hi => by
    simpa using h (i + 1) (by omega) (by omega)
  have h1 := NewtonMR.inner_iterate_add_inner_apply_iterate_nonpos hH hpd
  have h2 := (Krylov.IsMinResidualIterate.inner_sub_inner_apply_nonneg hH
    (NewtonMR.isMinResidualIterate_iterate (H := H) (g := g) (m := t))
    (by rwa [NewtonMR.subspace_neg_eq])).2
  have hmono := Krylov.IsMinResidualIterate.norm_apply_monotone
    (fun k => NewtonMR.isMinResidualIterate_iterate (H := H) (g := g) (m := k))
  refine ⟨by linarith [real_inner_comm (NewtonMR.iterate H g t) (H (NewtonMR.iterate H g t))],
    fun hs => ?_, ?_,
    NewtonMR.norm_apply_iterate_le⟩
  · have := h2 hs
    rw [inner_neg_right] at this
    linarith
  · simpa using hmono

end LiuRoostaNewtonMR
