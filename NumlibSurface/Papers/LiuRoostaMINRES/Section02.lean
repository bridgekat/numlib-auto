/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.NonpositiveCurvature
import NumlibSurface.Papers.LiuRoostaMINRES.Section01

/-!
# Liu and Roosta, Section 2: MINRES: Review

This module formalizes Section 2 of [liu2022minres], the review of MINRES for a real symmetric
$A \in \mathbb{R}^{d \times d}$ and $b \in \mathbb{R}^d$ with grade $g$. The Lanczos process
gives orthonormal vectors $v_1, \dots, v_g$ with $A V_k = V_{k+1} \bar T_k$ (2.1)–(2.2); the
iterate $x_k = V_k y_k$ minimizes $\|b - Ax\|$ over $\mathcal{K}_k(A, b)$, which is the
subproblem (2.3) in $y_k$; the subproblem is solved by the QR factorization
$Q_k \bar T_k = [R_k; 0]$ by $2 \times 2$ reflectors (2.4)–(2.5), which also gives
$\|r_k\| = \phi_k$; and Algorithm 2.1 returns either an NPC direction or, after the lucky
breakdown $\beta_{g+1} = 0$, a solution of (1.1). The quantities of Algorithm 2.1 are the
backbone definitions of `Numlib.NumericalLinearAlgebra.Krylov.MINRES.Hermitian` applied to
`Matrix.toEuclideanLin A`, and the theorems specialize that module and
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Basic`.

## Main definitions

* Algorithm 2.1, `LiuRoostaMINRES.Output`: the output, an NPC direction or a solution.
* Algorithm 2.1, `LiuRoostaMINRES.algorithm_2_1`: MINRES with its early returns (NPC detection,
  $\beta_{k+1} = 0$, $\gamma^{(2)}_k = 0$).

## Main results

* Equations (2.1)–(2.2), `LiuRoostaMINRES.eq_2_1`: the three-term recurrence, orthonormality and
  span of the Lanczos vectors.
* Equation (2.3), `LiuRoostaMINRES.eq_2_3`: $V_k y$ minimizes the residual over
  $\mathcal{K}_k(A, b)$ if and only if $y$ minimizes $\|\beta_1 e_1 - \bar T_k y\|$.
* Equation (2.4), `LiuRoostaMINRES.eq_2_4`: the formulas for $c_j$, $s_j$, $\gamma^{(2)}_j$.
* Equation (2.5), `LiuRoostaMINRES.eq_2_5`: $Q_k$ is orthogonal, $Q_k \bar T_k = [R_k; 0]$ and
  $Q_k \beta_1 e_1 = [t_k; \phi_k]$.
* §2, `LiuRoostaMINRES.isMinResidual_iterate`: $x_k$ minimizes $\|b - Ax\|$ over
  $\mathcal{K}_k(A, b)$ for $k \le g$.
* §2, `LiuRoostaMINRES.norm_residual`: $\|r_k\| = \phi_k \ge 0$ for $k \le g$.
* §2, `LiuRoostaMINRES.lucky_breakdown`: $\beta_{g+1} = 0$, $\beta_k > 0$ for $1 \le k \le g$,
  and $x_g$ solves (1.1).
* Algorithm 2.1, `LiuRoostaMINRES.algorithm_2_1_spec`: the algorithm returns within $g$
  iterations, an NPC direction $r_{k-1}$ at the first detection, or $x_g$ otherwise.

## Conventions

* The real scalars act on `EuclideanSpace ℝ (Fin d)` directly; the backbone statements over
  $\mathbb{K}$ are specialized to $\mathbb{K} = \mathbb{R}$.

## Deviations from the source

* **Equations (2.1)–(2.2)** (generalization). The three-term recursion holds for every $j \ge 1$,
  with $v_0 = 0$, and needs no bound by $g$.
* **Equation (2.4)** (generalization). The identity $c_j^2 + s_j^2 = 1$ is also stated.
* **Equation (2.4)** (reading). The hypothesis $\gamma^{(2)}_j \ne 0$, implicit in the
  divisions, is stated. See `LiuRoostaMINRES.eq_2_4`.

## Not formalized

* **Remark 2.1.** It makes no mathematical claim: the NPC return of Algorithm 2.1 is optional,
  and the library takes it.
* **The derivation of the update $x_k = x_{k-1} + \tau_k d_k$ from $V_k = D_k R_k$.** The update
  is the definition `MINRES.iterate` of the backbone, whose correctness is
  `LiuRoostaMINRES.isMinResidual_iterate`.
-/

open scoped RealInnerProductSpace Matrix

namespace LiuRoostaMINRES

variable {d : ℕ}

/-! ### The Lanczos process -/

/-- **Equations (2.1)–(2.2)** of [liu2022minres] (the Lanczos process). Let
$A \in \mathbb{R}^{d \times d}$ be symmetric, let $b \in \mathbb{R}^d$, and let $g$ be the grade
of $b$ with respect to $A$. The Lanczos vectors $v_j$ and coefficients $\alpha_j$, $\beta_j$
satisfy, for every $j \ge 1$,
$$A v_j = \beta_j v_{j-1} + \alpha_j v_j + \beta_{j+1} v_{j+1}, \qquad v_0 = 0,$$
which is $A V_k = V_{k+1} \bar T_k$ column by column; moreover $v_1, \dots, v_g$ are
orthonormal, $\operatorname{span}\{v_1, \dots, v_k\} = \mathcal{K}_k(A, b)$ for every $k$, and
$b = \beta_1 v_1$.

**Generalization.** The source states the three-term recursion for $j \ge 2$ and $j \le g$
implicitly. Here it holds for every $j \ge 1$: at $j = 1$ the first term vanishes since
$v_0 = 0$, and beyond the grade both sides vanish.

The recurrence is stated for $j + 1$ with $j \in \mathbb{N}$. $v_j$, $\alpha_j$, $\beta_j$ are
`MINRES.v`, `MINRES.alpha` and `MINRES.beta` of `Matrix.toEuclideanLin A`; the proof specializes
`MINRES.apply_v`, `MINRES.orthonormal_v`, `MINRES.span_v` and `MINRES.eq_beta_one_smul_v_one`. -/
theorem eq_2_1 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (b : EuclideanSpace ℝ (Fin d)) :
    (∀ j : ℕ, Matrix.toEuclideanLin A (MINRES.v (Matrix.toEuclideanLin A) b (j + 1)) =
      MINRES.beta (Matrix.toEuclideanLin A) b (j + 1) • MINRES.v (Matrix.toEuclideanLin A) b j +
        MINRES.alpha (Matrix.toEuclideanLin A) b (j + 1) •
          MINRES.v (Matrix.toEuclideanLin A) b (j + 1) +
        MINRES.beta (Matrix.toEuclideanLin A) b (j + 2) •
          MINRES.v (Matrix.toEuclideanLin A) b (j + 2)) ∧
    Orthonormal ℝ (fun i : Fin (Krylov.grade (Matrix.toEuclideanLin A) b) =>
      MINRES.v (Matrix.toEuclideanLin A) b (i + 1)) ∧
    (∀ k : ℕ, Submodule.span ℝ (MINRES.v (Matrix.toEuclideanLin A) b '' Set.Icc 1 k) =
      Krylov.subspace (Matrix.toEuclideanLin A) b k) ∧
    b = MINRES.beta (Matrix.toEuclideanLin A) b 1 • MINRES.v (Matrix.toEuclideanLin A) b 1 := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  refine ⟨fun j => by simpa using MINRES.apply_v hT j, MINRES.orthonormal_v,
    MINRES.span_v _ b, by simpa using MINRES.eq_beta_one_smul_v_one (𝕜 := ℝ) _ b⟩

/-- **Equation (2.3)** of [liu2022minres] (the MINRES subproblem). Let
$A \in \mathbb{R}^{d \times d}$ be symmetric, let $b \in \mathbb{R}^d$ with grade $g$, let
$k \le g$ and $y \in \mathbb{R}^k$. Then $x = V_k y = \sum_{j=1}^k y_j v_j$ minimizes
$\|b - Ax\|$ over $\mathcal{K}_k(A, b)$ if and only if $y$ minimizes
$$\|\beta_1 e_1 - \bar T_k z\| \quad \text{over } z \in \mathbb{R}^k.$$

$\bar T_k$ is `Krylov.hessenbergOf (MINRES.tridiagCoeff α β) k` for the Lanczos coefficients, and
$\beta_1 e_1 \in \mathbb{R}^{k+1}$ is `Krylov.firstVec`. The proof specializes
`Krylov.isMinResidualIterate_iff_isMinOn` with
`MINRES.hessenberg_eq_hessenbergOf_tridiagCoeff`. -/
theorem eq_2_3 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) {b : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} (hk : k ≤ Krylov.grade (Matrix.toEuclideanLin A) b) (y : Fin k → ℝ) :
    IsMinOn (fun x => ‖b - Matrix.toEuclideanLin A x‖)
        (Krylov.subspace (Matrix.toEuclideanLin A) b k)
        (∑ j, y j • MINRES.v (Matrix.toEuclideanLin A) b (j + 1)) ↔
      IsMinOn (fun z : Fin k → ℝ => ‖WithLp.toLp 2 (Krylov.firstVec
          (MINRES.beta (Matrix.toEuclideanLin A) b 1) (k + 1) -
        Krylov.hessenbergOf (MINRES.tridiagCoeff (MINRES.alpha (Matrix.toEuclideanLin A) b)
          (MINRES.beta (Matrix.toEuclideanLin A) b)) k *ᵥ z)‖) Set.univ y := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  have h := Krylov.isMinResidualIterate_iff_isMinOn (A := Matrix.toEuclideanLin A) (b := b)
    (x₀ := 0) (by simpa using hk) y
  simp only [map_zero, sub_zero, zero_add, MINRES.hessenberg_eq_hessenbergOf_tridiagCoeff b hT,
    RCLike.ofReal_real_eq_id, id] at h
  rw [Krylov.isMinResidualIterate_zero_iff] at h
  have hmem : ∑ j, y j • MINRES.v (Matrix.toEuclideanLin A) b (j + 1) ∈
      Krylov.subspace (Matrix.toEuclideanLin A) b k :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Krylov.subspace_mono _ _ (by omega : (j : ℕ) + 1 ≤ k) (MINRES.v_mem_subspace _ b _))
  simp only [MINRES.v_succ, MINRES.beta_one] at hmem ⊢
  rw [← h]
  exact ⟨fun hmin => ⟨hmem, hmin⟩, fun h => h.2⟩

/-! ### The QR decomposition -/

/-- **Equation (2.4)** of [liu2022minres] (the reflector parameters). Let
$A \in \mathbb{R}^{d \times d}$, $b \in \mathbb{R}^d$ and $j \ge 1$ with $\gamma^{(2)}_j \ne 0$.
Then
$$c_j = \frac{\gamma^{(1)}_j}{\gamma^{(2)}_j}, \quad s_j = \frac{\beta_{j+1}}{\gamma^{(2)}_j},
\quad \gamma^{(2)}_j = \sqrt{(\gamma^{(1)}_j)^2 + \beta_{j+1}^2} = c_j\gamma^{(1)}_j +
s_j\beta_{j+1}, \quad c_j^2 + s_j^2 = 1.$$

**Reading.** The source divides by $\gamma^{(2)}_j$ without stating $\gamma^{(2)}_j \ne 0$; the
statement assumes it. It holds for $1 \le j < g$ (`MINRES.gamma2_pos_of_lt_grade`). In the
degenerate branch $\gamma^{(2)}_j = 0$, Algorithm 2.1 sets $c_j = 0$ and $s_j = 1$.

**Generalization.** The identity $c_j^2 + s_j^2 = 1$, which the source uses without display (the
matrices $Q_{j,j+1}$ of (2.5b) are reflectors), is also stated.

No symmetry of $A$ is needed: these are identities of the scalar recurrence `MINRES.qr`. -/
theorem eq_2_4 (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) {j : ℕ}
    (hj : 1 ≤ j) (hγ : MINRES.gamma2 (Matrix.toEuclideanLin A) b j ≠ 0) :
    MINRES.c (Matrix.toEuclideanLin A) b j =
        MINRES.gamma1 (Matrix.toEuclideanLin A) b j / MINRES.gamma2 (Matrix.toEuclideanLin A) b j ∧
      MINRES.s (Matrix.toEuclideanLin A) b j =
        MINRES.beta (Matrix.toEuclideanLin A) b (j + 1) /
          MINRES.gamma2 (Matrix.toEuclideanLin A) b j ∧
      MINRES.gamma2 (Matrix.toEuclideanLin A) b j =
        √(MINRES.gamma1 (Matrix.toEuclideanLin A) b j ^ 2 +
          MINRES.beta (Matrix.toEuclideanLin A) b (j + 1) ^ 2) ∧
      MINRES.gamma2 (Matrix.toEuclideanLin A) b j =
        MINRES.c (Matrix.toEuclideanLin A) b j * MINRES.gamma1 (Matrix.toEuclideanLin A) b j +
          MINRES.s (Matrix.toEuclideanLin A) b j * MINRES.beta (Matrix.toEuclideanLin A) b (j + 1) ∧
      MINRES.c (Matrix.toEuclideanLin A) b j ^ 2 + MINRES.s (Matrix.toEuclideanLin A) b j ^ 2 =
        1 := by
  obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
  set α := MINRES.alpha (Matrix.toEuclideanLin A) b
  set β := MINRES.beta (Matrix.toEuclideanLin A) b
  refine ⟨by simpa using MINRES.qr.c_succ α β t, ?_, by simpa using MINRES.qr.gamma2_succ α β t,
    by simpa using MINRES.gamma2_eq α β t, by simpa using MINRES.norm_c_sq_add_s_sq α β (t + 1)⟩
  rw [MINRES.s, MINRES.qr.s_succ, ite_eq_right_iff.2 fun h => absurd h hγ]

/-- **Equation (2.5)** of [liu2022minres] (the QR decomposition). Let
$A \in \mathbb{R}^{d \times d}$, $b \in \mathbb{R}^d$ and $k \in \mathbb{N}$. The product
$Q_k = Q_{k,k+1} \operatorname{diag}(Q_{k-1}, 1)$ of the reflectors (2.5b) is an orthogonal
$(k+1) \times (k+1)$ matrix, and
$$Q_k \bar T_k = \begin{bmatrix} R_k \\ 0 \end{bmatrix}, \qquad
Q_k \beta_1 e_1 = \begin{bmatrix} t_k \\ \phi_k \end{bmatrix}, \quad
t_k = (\tau_1, \dots, \tau_k),$$
with $R_k$ the upper triangular matrix (2.5a).

$Q_k$ is `MINRES.reflectorQ`, $R_k$ is `MINRES.rMatrix` and $\bar T_k$ is
`Krylov.hessenbergOf (MINRES.tridiagCoeff α β) k`, for the Lanczos coefficients
`MINRES.alpha` and `MINRES.beta` of `Matrix.toEuclideanLin A`. Rows are
0-based: row `Fin.castSucc i` is row $i + 1$ and `Fin.last k` is row $k + 1$. The statement holds
for every $k$ and needs no symmetry of $A$; it specializes `MINRES.reflectorQ_mul_hessenbergOf`. -/
theorem eq_2_5 (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    MINRES.reflectorQ (MINRES.alpha (Matrix.toEuclideanLin A) b)
        (MINRES.beta (Matrix.toEuclideanLin A) b) k ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ ∧
      (∀ i j : Fin k, (MINRES.reflectorQ (MINRES.alpha (Matrix.toEuclideanLin A) b)
          (MINRES.beta (Matrix.toEuclideanLin A) b) k *
        Krylov.hessenbergOf (MINRES.tridiagCoeff (MINRES.alpha (Matrix.toEuclideanLin A) b)
          (MINRES.beta (Matrix.toEuclideanLin A) b)) k) i.castSucc j =
        MINRES.rMatrix (MINRES.alpha (Matrix.toEuclideanLin A) b)
          (MINRES.beta (Matrix.toEuclideanLin A) b) k i j) ∧
      (∀ j : Fin k, (MINRES.reflectorQ (MINRES.alpha (Matrix.toEuclideanLin A) b)
          (MINRES.beta (Matrix.toEuclideanLin A) b) k *
        Krylov.hessenbergOf (MINRES.tridiagCoeff (MINRES.alpha (Matrix.toEuclideanLin A) b)
          (MINRES.beta (Matrix.toEuclideanLin A) b)) k) (Fin.last k) j = 0) ∧
      (∀ i : Fin k, (MINRES.reflectorQ (MINRES.alpha (Matrix.toEuclideanLin A) b)
          (MINRES.beta (Matrix.toEuclideanLin A) b) k *ᵥ
        Krylov.firstVec (MINRES.beta (Matrix.toEuclideanLin A) b 1) (k + 1)) i.castSucc =
        MINRES.tau (Matrix.toEuclideanLin A) b (i + 1)) ∧
      (MINRES.reflectorQ (MINRES.alpha (Matrix.toEuclideanLin A) b)
          (MINRES.beta (Matrix.toEuclideanLin A) b) k *ᵥ
        Krylov.firstVec (MINRES.beta (Matrix.toEuclideanLin A) b 1) (k + 1)) (Fin.last k) =
        MINRES.phi (Matrix.toEuclideanLin A) b k := by
  simpa using MINRES.reflectorQ_mul_hessenbergOf (MINRES.alpha (Matrix.toEuclideanLin A) b)
    (MINRES.beta (Matrix.toEuclideanLin A) b) k

/-! ### The iterates and the residual norm -/

/-- **Section 2** of [liu2022minres], first display (MINRES minimizes the residual). Let
$A \in \mathbb{R}^{d \times d}$ be symmetric, let $b \in \mathbb{R}^d$ with grade $g$, and let
$k \le g$. The iterate $x_k$ of Algorithm 2.1 satisfies
$$x_k = \operatorname*{arg\,min}_{x \in \mathcal{K}_k(A, b)} \|b - Ax\|,$$
that is, $x_k \in \mathcal{K}_k(A, b)$ and $\|b - Ax_k\| \le \|b - Ax\|$ for every
$x \in \mathcal{K}_k(A, b)$.

$x_k$ is `MINRES.iterate`. The proof specializes `MINRES.isMinResidualIterate`. -/
theorem isMinResidual_iterate {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : k ≤ Krylov.grade (Matrix.toEuclideanLin A) b) :
    MINRES.iterate (Matrix.toEuclideanLin A) b k ∈ Krylov.subspace (Matrix.toEuclideanLin A) b k ∧
      IsMinOn (fun x => ‖b - Matrix.toEuclideanLin A x‖)
        (Krylov.subspace (Matrix.toEuclideanLin A) b k)
        (MINRES.iterate (Matrix.toEuclideanLin A) b k) :=
  Krylov.isMinResidualIterate_zero_iff.1
    (MINRES.isMinResidualIterate (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hk)

/-- **Section 2** of [liu2022minres], the residual norm. Let $A \in \mathbb{R}^{d \times d}$ be
symmetric, let $b \in \mathbb{R}^d$ with grade $g$, and let $k \le g$. Then
$$\|r_k\| = \phi_k \quad \text{and} \quad \phi_k \ge 0.$$

$r_k = b - Ax_k$ is `MINRES.residual`. The value at $k = 0$,
$\phi_0 = \beta_1 = \|b\|$, is `MINRES.qr_zero`.
The proof specializes `MINRES.norm_residual` and `MINRES.qr.phi_nonneg`. -/
theorem norm_residual {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : k ≤ Krylov.grade (Matrix.toEuclideanLin A) b) :
    ‖MINRES.residual (Matrix.toEuclideanLin A) b k‖ = MINRES.phi (Matrix.toEuclideanLin A) b k ∧
      0 ≤ MINRES.phi (Matrix.toEuclideanLin A) b k :=
  ⟨MINRES.norm_residual (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) hk,
    MINRES.qr.phi_nonneg _ _ k fun j _ _ => MINRES.beta_nonneg _ b j⟩

/-- **Section 2** of [liu2022minres], the lucky breakdown. Let $A \in \mathbb{R}^{d \times d}$ be
symmetric, let $b \in \mathbb{R}^d$, and let $g$ be the grade of $b$. The Lanczos process breaks
down after exactly $g$ iterations: $\beta_{g+1} = 0$ and $\beta_k > 0$ for $1 \le k \le g$.
Then $x_g$ is a solution of (1.1):
$$\|b - Ax_g\| \le \|b - Ay\| \quad \text{for every } y \in \mathbb{R}^d,$$
and $Ax_g = b$ if $b \in \operatorname{range} A$.

The proof specializes `MINRES.beta_grade_add_one`, `MINRES.beta_pos_of_le_grade`,
`Krylov.IsMinResidualIterate.norm_residual_le_of_grade_le` and
`MINRES.residual_grade_eq_zero_iff_mem_range`. -/
theorem lucky_breakdown {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (b : EuclideanSpace ℝ (Fin d)) :
    MINRES.beta (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b + 1) = 0 ∧
      (∀ k, 1 ≤ k → k ≤ Krylov.grade (Matrix.toEuclideanLin A) b →
        0 < MINRES.beta (Matrix.toEuclideanLin A) b k) ∧
      (∀ y, ‖b - Matrix.toEuclideanLin A
          (MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b))‖ ≤
        ‖b - Matrix.toEuclideanLin A y‖) ∧
      (b ∈ LinearMap.range (Matrix.toEuclideanLin A) → Matrix.toEuclideanLin A
          (MINRES.iterate (Matrix.toEuclideanLin A) b (Krylov.grade (Matrix.toEuclideanLin A) b)) =
        b) := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  refine ⟨MINRES.beta_grade_add_one _ b, fun k hk1 hk => MINRES.beta_pos_of_le_grade hk1 hk,
    Krylov.IsMinResidualIterate.norm_residual_le_of_grade_le hT le_rfl
      (MINRES.isMinResidualIterate hT le_rfl), fun hb => ?_⟩
  exact (sub_eq_zero.1 ((MINRES.residual_grade_eq_zero_iff_mem_range hT).2 hb)).symm

/-! ### Algorithm 2.1 -/

/-- **Algorithm 2.1** of [liu2022minres], the output: either an **NPC direction**
$r = r_{k-1}$ returned at iteration $k$ (`LiuRoostaMINRES.Output.npc`), or a **solution** $x = x_k$
of (1.1) returned at iteration $k$ (`LiuRoostaMINRES.Output.solution`). The vectors are in $E$. -/
inductive Output (E : Type*) where
  /-- The NPC direction $r = r_{k-1}$, returned at iteration $k$. -/
  | npc (k : ℕ) (r : E)
  /-- The solution $x = x_k$ of (1.1), returned at iteration $k$. -/
  | solution (k : ℕ) (x : E)

/-- Algorithm 2.1 of [liu2022minres] **returns at iteration $k$** if $k \ge 1$ and either the NPC
condition (3.3), $c_{k-1}\gamma^{(1)}_k \ge 0$, holds at $k$, or $\beta_{k+1} = 0$. The return
on $\gamma^{(2)}_k = 0$ is included, since $\gamma^{(2)}_k = 0$ forces $\beta_{k+1} = 0$. -/
def IsReturnIndex (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) (k : ℕ) : Prop :=
  1 ≤ k ∧ (MINRES.NonposCurvatureCondition (Matrix.toEuclideanLin A) b k ∨
    MINRES.beta (Matrix.toEuclideanLin A) b (k + 1) = 0)

/-- Algorithm 2.1 returns at some iteration: the NPC condition holds at $g + 1$
(`MINRES.nonposCurvatureCondition_grade_add_one`). -/
theorem exists_isReturnIndex (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    ∃ k, IsReturnIndex A b k :=
  ⟨_, by omega, Or.inl (MINRES.nonposCurvatureCondition_grade_add_one _ b)⟩

/-- The iteration at which Algorithm 2.1 of [liu2022minres] returns: the least $k$ such that
`LiuRoostaMINRES.IsReturnIndex A b k`. -/
noncomputable def returnIndex (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) : ℕ :=
  sInf {k | IsReturnIndex A b k}

/-- Algorithm 2.1 returns at `LiuRoostaMINRES.returnIndex A b`. -/
theorem isReturnIndex_returnIndex (A : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : IsReturnIndex A b (returnIndex A b) :=
  let ⟨_, hk⟩ := exists_isReturnIndex A b
  Nat.sInf_mem (s := {k | IsReturnIndex A b k}) ⟨_, hk⟩

/-- Algorithm 2.1 does not return before `LiuRoostaMINRES.returnIndex A b`. -/
theorem not_isReturnIndex_of_lt {A : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} (hk : k < returnIndex A b) : ¬ IsReturnIndex A b k :=
  Nat.notMem_of_lt_sInf hk

/-- If Algorithm 2.1 can return at $k$, it returns at an iteration at most $k$. -/
theorem returnIndex_le {A : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hk : IsReturnIndex A b k) : returnIndex A b ≤ k :=
  Nat.sInf_le hk

open Classical in
/-- **Algorithm 2.1** of [liu2022minres] (MINRES with built-in NPC detection). Let
$A \in \mathbb{R}^{d \times d}$ and $b \in \mathbb{R}^d$. The algorithm runs the iterations
$k = 1, 2, \dots$ and returns at the first $k$ at which
* the NPC condition (3.3), $c_{k-1}\gamma^{(1)}_k \ge 0$, holds: then it returns $r_{k-1}$ as an
  NPC direction; or else
* $\beta_{k+1} = 0$ (which includes the branch $\gamma^{(2)}_k = 0$): then it returns $x_k$ as a
  solution of (1.1).

The iteration $k$ is `LiuRoostaMINRES.returnIndex A b`; the quantities are the backbone
definitions `MINRES.residual`, `MINRES.iterate`, … of `Matrix.toEuclideanLin A`, which are total
functions of $k$, so the algorithm is the choice of the stopping index and of the branch. The
optional NPC return of the source is taken. Correctness is
`LiuRoostaMINRES.algorithm_2_1_spec`. -/
noncomputable def algorithm_2_1 (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    Output (EuclideanSpace ℝ (Fin d)) :=
  if MINRES.NonposCurvatureCondition (Matrix.toEuclideanLin A) b (returnIndex A b) then
    .npc (returnIndex A b) (MINRES.residual (Matrix.toEuclideanLin A) b (returnIndex A b - 1))
  else .solution (returnIndex A b) (MINRES.iterate (Matrix.toEuclideanLin A) b (returnIndex A b))

/-- If the NPC condition holds at the return iteration $k$, Algorithm 2.1 returns the NPC
direction $r_{k-1}$. -/
theorem algorithm_2_1_of_nonposCurvatureCondition {A : Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d)}
    (h : MINRES.NonposCurvatureCondition (Matrix.toEuclideanLin A) b (returnIndex A b)) :
    algorithm_2_1 A b =
      .npc (returnIndex A b)
        (MINRES.residual (Matrix.toEuclideanLin A) b (returnIndex A b - 1)) := by
  simp [algorithm_2_1, h]

/-- If the NPC condition fails at the return iteration $k$, Algorithm 2.1 returns the solution
$x_k$. -/
theorem algorithm_2_1_of_not_nonposCurvatureCondition {A : Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d)}
    (h : ¬ MINRES.NonposCurvatureCondition (Matrix.toEuclideanLin A) b (returnIndex A b)) :
    algorithm_2_1 A b =
      .solution (returnIndex A b)
        (MINRES.iterate (Matrix.toEuclideanLin A) b (returnIndex A b)) := by
  simp [algorithm_2_1, h]

/-- Before its return iteration $k$, Algorithm 2.1 detects no nonpositive curvature: (3.3) fails
at $1, \dots, k - 1$. -/
theorem posCurvaturePrefix_returnIndex_sub_one (A : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b (returnIndex A b - 1) :=
  MINRES.posCurvaturePrefix_iff_forall_not.2 fun i hi1 hi h =>
    not_isReturnIndex_of_lt (by omega) ⟨hi1, Or.inl h⟩

/-- For $b \ne 0$, Algorithm 2.1 returns within $g$ iterations, where $g$ is the grade of $b$. -/
theorem returnIndex_le_grade {A : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)}
    (hb : b ≠ 0) : returnIndex A b ≤ Krylov.grade (Matrix.toEuclideanLin A) b :=
  returnIndex_le ⟨Krylov.grade_pos_of_ne_zero _ _ hb, Or.inr (MINRES.beta_grade_add_one _ b)⟩

/-- **Algorithm 2.1** of [liu2022minres], correctness (Output). Let
$A \in \mathbb{R}^{d \times d}$ be symmetric, let $b \in \mathbb{R}^d$ with $b \ne 0$, and let
$g$ be the grade of $b$. Algorithm 2.1 terminates within $g$ iterations, and:
* if it returns an NPC direction $r$ at iteration $k$, then $1 \le k \le g$, the NPC condition
  (3.3) fails at $1, \dots, k - 1$ and holds at $k$, $r = r_{k-1}$, and $r$ is an NPC direction
  of $A$ (Definition 1.2);
* if it returns $x$ at iteration $k$, then $k = g$, the NPC condition fails at $1, \dots, g$,
  $x = x_g$, $x$ solves (1.1), i.e. $\|b - Ax\| \le \|b - Ay\|$ for all $y \in \mathbb{R}^d$, and
  $Ax = b$ if $b \in \operatorname{range} A$.

"The NPC condition fails at $1, \dots, k$" is `MINRES.PosCurvaturePrefix _ b k`. Since the
output is one of the two constructors of `LiuRoostaMINRES.Output`, termination within $g$
iterations is the bound on $k$ in both cases. -/
theorem algorithm_2_1_spec {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {b : EuclideanSpace ℝ (Fin d)} (hb : b ≠ 0) :
    (∀ k r, algorithm_2_1 A b = .npc k r →
      1 ≤ k ∧ k ≤ Krylov.grade (Matrix.toEuclideanLin A) b ∧
        MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b (k - 1) ∧
        MINRES.NonposCurvatureCondition (Matrix.toEuclideanLin A) b k ∧
        r = MINRES.residual (Matrix.toEuclideanLin A) b (k - 1) ∧ IsNPCDirection A r) ∧
    (∀ k x, algorithm_2_1 A b = .solution k x →
      k = Krylov.grade (Matrix.toEuclideanLin A) b ∧
        MINRES.PosCurvaturePrefix (Matrix.toEuclideanLin A) b k ∧
        x = MINRES.iterate (Matrix.toEuclideanLin A) b k ∧
        (∀ y, ‖b - Matrix.toEuclideanLin A x‖ ≤ ‖b - Matrix.toEuclideanLin A y‖) ∧
        (b ∈ LinearMap.range (Matrix.toEuclideanLin A) → Matrix.toEuclideanLin A x = b)) := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  have hret := isReturnIndex_returnIndex A b
  have hle := returnIndex_le_grade (A := A) hb
  have hpre := posCurvaturePrefix_returnIndex_sub_one A b
  refine ⟨fun k r h => ?_, fun k x h => ?_⟩
  · by_cases hn : MINRES.NonposCurvatureCondition (Matrix.toEuclideanLin A) b (returnIndex A b)
    · rw [algorithm_2_1_of_nonposCurvatureCondition hn, Output.npc.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hret.1, hle, hpre, hn, rfl, ?_, ?_⟩
      · exact MINRES.residual_ne_zero_of_lt_grade hT (by have := hret.1; omega)
      · simpa using (MINRES.nonposCurvatureCondition_iff hT hret.1 hle).1 hn
    · rw [algorithm_2_1_of_not_nonposCurvatureCondition hn] at h
      cases h
  · by_cases hn : MINRES.NonposCurvatureCondition (Matrix.toEuclideanLin A) b (returnIndex A b)
    · rw [algorithm_2_1_of_nonposCurvatureCondition hn] at h
      cases h
    rw [algorithm_2_1_of_not_nonposCurvatureCondition hn, Output.solution.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hg : returnIndex A b = Krylov.grade (Matrix.toEuclideanLin A) b := by
      refine le_antisymm hle (not_lt.1 fun hlt => ?_)
      have hβ := MINRES.beta_pos_of_le_grade (A := Matrix.toEuclideanLin A) (b := b)
        (k := returnIndex A b + 1) (by omega) hlt
      exact hβ.ne' (hret.2.resolve_left hn)
    obtain ⟨-, hmin, hrange⟩ := (lucky_breakdown hA b).2
    refine ⟨hg, ?_, rfl, ?_, ?_⟩
    · refine MINRES.posCurvaturePrefix_iff_forall_not.2 fun i hi1 hi => ?_
      rcases hi.lt_or_eq with hi | rfl
      · exact MINRES.posCurvaturePrefix_iff_forall_not.1 hpre i hi1 (by omega)
      · exact hn
    · rw [hg]; exact hmin
    · rw [hg]; exact hrange

end LiuRoostaMINRES
