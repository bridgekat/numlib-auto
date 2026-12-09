/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.Convergence.CG.Spectrum
import Numlib.NumericalLinearAlgebra.Krylov.Moments
import NumlibSurface.GouldSimoncini.Section03.Residual

/-!
# Gould and Simoncini, Appendix B: Lanczos moments and the residual polynomial

This module formalizes Appendix B of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be
symmetric, let $g$ have grade $m$, and let $v_1, v_2, \dots$, $T_k$ and $\gamma_k$ be the Lanczos
vectors, the Lanczos matrices and their off-diagonal entries of §3.2
(`GouldSimoncini.lanczosVec`, `GouldSimoncini.lanczosT`, `GouldSimoncini.lanczosGamma`). The
shifted Lanczos relation $(H + \lambda I) V_k = V_k (T_k + \lambda I) + \gamma_k v_{k+1} e_k^T$
(B.3) gives a power form (B.2), and from it the moment identity of Lemma 5.1,
$V_k^T (H + \lambda I)^j V_k e_1 = (T_k + \lambda I)^j e_1$ for $j \le k$. The residual
$r_k = g + H x_k + \mu_k x_k$ of a Galerkin iterate is $\psi_k(H + \mu_k I) g$ for the polynomial
$\psi_k = \phi_k / \phi_k(0)$, where $\phi_k$ is the characteristic polynomial of $T_k + \mu_k I$;
expanding $g$ in the eigenvectors of $H$ gives $\|r_k\|^2$ (B.4)–(B.5), the basis of the estimate
(3.35).

The proofs specialize `Subproblem.lanczos_apply_add_smul`,
`Lanczos.inner_vec_pow_add_smul_apply_vec_zero` and
`Krylov.IsGalerkinIterate.residual_eq_aeval_normalizedCharpoly_of_isUnit` to the operator
$x \mapsto H x$ on `EuclideanSpace ℝ (Fin n)`.

## Main results

* Equations (B.2)–(B.3), `GouldSimoncini.eq_B_2`: the power form of the shifted Lanczos relation.
* Lemma 5.1, `GouldSimoncini.lemma_5_1`: $V_k^T (H + \lambda I)^j V_k e_1 = (T_k + \lambda I)^j e_1$
  for $j \le k \le m$.
* Equations (B.4)–(B.5), `GouldSimoncini.eq_B_4`: $r_k = \psi_k(H + \mu_k I) g$ with
  $\psi_k(0) = 1$ and $\deg \psi_k = k$, and
  $\|r_k\|^2 = \sum_{j \in \mathcal{I}_+} \psi_k(\lambda_j + \mu_k)^2 (g^T u_j)^2$.

## Conventions

* The operator $H + \lambda I$ is `Ĥ + λ • 1` in `Module.End ℝ (EuclideanSpace ℝ (Fin n))`, where
  `Ĥ` is the linear map of `Matrix.toEuclideanCLM H`. A vector $V_k y$ is
  $\sum_l y_l v_{l+1}$, and indices start at $0$.

## Deviations from the source

* **Lemma 5.1** (generalization). The identity holds for $0 \le j \le k$, not only
  $1 \le j \le k$, and without $g \ne 0$. See `GouldSimoncini.lemma_5_1`.
* **Equations (B.4)–(B.5)** (reading). The source derives $\psi_k = \phi_k / \phi_k(0)$ from the
  orthogonality of $r_k$; the statement assumes $T_k + \mu_k I$ invertible, which holds for the
  GLTR and GLRT iterates by (3.13). See `GouldSimoncini.eq_B_4`.
-/

open Matrix Polynomial
open scoped RealInnerProductSpace Krylov

noncomputable section

namespace GouldSimoncini

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ}

/-- The operator $\hat H : x \mapsto H x$ of a matrix $H$ on `EuclideanSpace ℝ (Fin n)`. -/
local notation "Ĥ" => (Matrix.toEuclideanCLM (𝕜 := ℝ) H :
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- The linear map $x \mapsto H x$ on `EuclideanSpace ℝ (Fin n)`. -/
local notation "Ĥₗ" => ((Matrix.toEuclideanCLM (𝕜 := ℝ) H :
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))

/-- **Equations (B.2)–(B.3)** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be
symmetric, $k \ge 1$, $\lambda \in \mathbb{R}$, $y \in \mathbb{R}^k$ and $j \in \mathbb{N}$. Then
$$(H + \lambda I)^j V_k y = V_k (T_k + \lambda I)^j y + \gamma_k \sum_{i=0}^{j-1}
  \bigl(e_k^T (T_k + \lambda I)^i y\bigr) (H + \lambda I)^{j-i-1} v_{k+1}.$$
For $j = 1$ this is the shifted Lanczos relation
$$(H + \lambda I) V_k = V_k (T_k + \lambda I) + \gamma_k v_{k+1} e_k^T. \tag{B.3}$$

The source states (B.2) as an identity of matrices; it is stated here applied to $y$, with
$V_k y = \sum_l y_l v_{l+1}$. The $k$-th coordinate $e_k^T z$ is `z ⟨k - 1, _⟩`. The proof is the
induction of the source, from `Subproblem.lanczos_apply_add_smul`. -/
theorem eq_B_2 (hH : H.IsHermitian) {k : ℕ} (hk : 1 ≤ k) (c : ℝ) (y : Fin k → ℝ) (j : ℕ) :
    ((Ĥₗ + c • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin n)))) ^ j)
        (∑ l : Fin k, y l • lanczosVec g H l) =
      ∑ i : Fin k, (((lanczosT g H k + c • (1 : Matrix (Fin k) (Fin k) ℝ)) ^ j) *ᵥ y) i •
          lanczosVec g H i +
        ∑ i ∈ Finset.range j, (lanczosGamma g H k *
          (((lanczosT g H k + c • (1 : Matrix (Fin k) (Fin k) ℝ)) ^ i) *ᵥ y) ⟨k - 1, by omega⟩) •
          ((Ĥₗ + c • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin n)))) ^ (j - 1 - i))
            (lanczosVec g H k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set S := Ĥₗ + c • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin n)))
  set M := lanczosT g H (m + 1) + c • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  have hrel : ∀ z : Fin (m + 1) → ℝ, S (∑ l, z l • lanczosVec g H l) =
      ∑ i, (M *ᵥ z) i • lanczosVec g H i +
        (lanczosGamma g H (m + 1) * z ⟨m + 1 - 1, by omega⟩) • lanczosVec g H (m + 1) :=
    fun z => Subproblem.lanczos_apply_add_smul (isSymmetric_toEuclideanCLM hH) m z c
  induction j with
  | zero => simp
  | succ j ih =>
    have hsum : ∑ i ∈ Finset.range j, S ((lanczosGamma g H (m + 1) *
        ((M ^ i) *ᵥ y) ⟨m + 1 - 1, by omega⟩) • (S ^ (j - 1 - i)) (lanczosVec g H (m + 1))) =
        ∑ i ∈ Finset.range j, (lanczosGamma g H (m + 1) *
        ((M ^ i) *ᵥ y) ⟨m + 1 - 1, by omega⟩) • (S ^ (j + 1 - 1 - i)) (lanczosVec g H (m + 1)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [map_smul, ← Module.End.mul_apply, ← pow_succ']
      congr 3
      omega
    rw [pow_succ', Module.End.mul_apply, ih, map_add, hrel, map_sum, Finset.sum_range_succ,
      pow_succ', ← Matrix.mulVec_mulVec, show j + 1 - 1 - j = 0 by omega, pow_zero,
      Module.End.one_apply, hsum]
    abel

/-- **Lemma 5.1** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be symmetric, let $g$
have grade $m$, $k \le m$, $\lambda \in \mathbb{R}$ and $j \le k$. Then
$$V_k^T (H + \lambda I)^j V_k e_1 = (T_k + \lambda I)^j e_1, \tag{B.1}$$
that is, $v_{i+1}^T (H + \lambda I)^j v_1 = \bigl((T_k + \lambda I)^j\bigr)_{i+1, 1}$ for $i < k$.

**Generalization.** The source states the identity for $1 \le j \le k$; it also holds for $j = 0$,
and $g \ne 0$ is not needed.

Indices start at $0$: $v_1$ is `GouldSimoncini.lanczosVec g H 0` and the entry $(i + 1, 1)$ is the
entry $(i, 0)$ of the Lean matrix. The proof specializes
`Lanczos.inner_vec_pow_add_smul_apply_vec_zero`. -/
theorem lemma_5_1 (hH : H.IsHermitian) {k : ℕ} (hkm : k ≤ grade g H) (c : ℝ) {j : ℕ} (hj : j ≤ k)
    (i : Fin k) :
    ⟪lanczosVec g H i, ((Ĥₗ + c • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin n)))) ^ j)
        (lanczosVec g H 0)⟫ =
      ((lanczosT g H k + c • (1 : Matrix (Fin k) (Fin k) ℝ)) ^ j) i ⟨0, i.pos⟩ := by
  have h := Lanczos.inner_vec_pow_add_smul_apply_vec_zero (isSymmetric_toEuclideanCLM hH)
    (b := g) hkm c hj i
  simpa using h

/-- **Equations (B.4)–(B.5)** of [gould2020error]. Let $H \in \mathbb{R}^{n \times n}$ be
symmetric with eigenvalues $\lambda_j$ and orthonormal eigenvectors $u_j$, let $g$ have grade $m$,
$k \le m$, and let $x_k \in \mathcal{K}_k$ be such that the residual
$r_k = g + H x_k + \mu_k x_k$ is orthogonal to $\mathcal{K}_k$, with $T_k + \mu_k I$ invertible.
Let $\phi_k$ be the characteristic polynomial of $T_k + \mu_k I$, that is,
$\phi_k(\lambda) = \prod_{i=1}^k (\lambda - \theta_{i,k} - \mu_k)$, and
$\psi_k = \phi_k / \phi_k(0)$. Then
$$r_k = \psi_k(H + \mu_k I) g, \qquad \psi_k(0) = 1, \qquad \deg \psi_k = k,$$
and
$$\|r_k\|^2 = \sum_{j \in \mathcal{I}_+} \psi_k(\lambda_j + \mu_k)^2 (g^T u_j)^2.$$

**Reading.** The source obtains $\psi_k = \phi_k / \phi_k(0)$ from the orthogonality of $r_k$ and
the irreducibility of $T_k$; it needs $\phi_k(0) \ne 0$, which is the invertibility of
$T_k + \mu_k I$. That holds for the GLTR and GLRT iterates by (3.13)
(`GouldSimoncini.eq_3_13`).

The polynomial $\psi_k$ is `C (φ.eval 0)⁻¹ * φ` for `φ = (T_k + μ_k • 1).charpoly`, and
$\psi_k(H + \mu_k I) g$ is `Polynomial.aeval`. The proof specializes
`Krylov.IsGalerkinIterate.residual_eq_aeval_normalizedCharpoly_of_isUnit` to
$A = H + \mu_k I$, $b = g$, $x_0 = 0$ and the iterate $-x_k$, with
$T_k(H + \mu_k I) = T_k + \mu_k I$ (`Lanczos.tridiag_add_algebraMap`). -/
theorem eq_B_4 (hH : H.IsHermitian) {k : ℕ} (hkm : k ≤ grade g H) {μ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ krylovSpace g H k)
    (hgal : ∀ v ∈ krylovSpace g H k, ⟪lagrangianGradient g H μ x, v⟫ = 0)
    (hT : IsUnit (lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ))) :
    lagrangianGradient g H μ x =
        aeval (Ĥₗ + μ • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin n))))
          (C ((lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).charpoly.eval 0)⁻¹ *
            (lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).charpoly) g ∧
      (C ((lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).charpoly.eval 0)⁻¹ *
          (lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).charpoly).eval 0 = 1 ∧
      (C ((lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).charpoly.eval 0)⁻¹ *
          (lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).charpoly).natDegree = k ∧
      ‖lagrangianGradient g H μ x‖ ^ 2 = ∑ j ∈ IPlus hH g,
        ((C ((lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).charpoly.eval 0)⁻¹ *
          (lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).charpoly).eval
            (hH.eigenvalues j + μ)) ^ 2 * ⟪hH.eigenvectorBasis j, g⟫ ^ 2 := by
  set φ := (lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).charpoly
  set ψ := C (φ.eval 0)⁻¹ * φ
  set A := Ĥₗ + μ • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin n)))
  have hA : A = Ĥₗ + algebraMap ℝ (Module.End ℝ (EuclideanSpace ℝ (Fin n))) μ := by
    rw [Algebra.algebraMap_eq_smul_one]
  have hsym : A.IsSymmetric := fun u v => by
    simp only [A, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [isSymmetric_toEuclideanCLM hH u v]
  have hφ0 : φ.eval 0 ≠ 0 := by
    have hnd := isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hT)
    rw [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.diagonal_zero, zero_sub,
      Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hnd
  have hgr : grade g H = Krylov.grade A g := by
    rw [hA, Krylov.grade_add_algebraMap]
  have hsub : Krylov.subspace A g k = krylovSpace g H k := by
    rw [hA, Krylov.subspace_add_algebraMap]
  have hTA : Lanczos.tridiag A g k = lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    have := Lanczos.tridiag_add_algebraMap (A := Ĥₗ) (b := g) μ hkm
    simpa [hA] using this
  have hy : Krylov.IsGalerkinIterate A g 0 k (-x) := by
    refine ⟨?_, ?_⟩
    · simpa [hsub] using hx
    · simp only [map_zero, sub_zero, hsub, map_neg, sub_neg_eq_add]
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [real_inner_comm]
      have := hgal u hu
      rwa [lagrangianGradient_def, add_assoc] at this
  have hres := hy.residual_eq_aeval_normalizedCharpoly_of_isUnit hsym
    (by simpa [← hgr] using hkm) (by simpa [hTA] using hT)
  simp only [map_zero, sub_zero, map_neg, sub_neg_eq_add, Lanczos.normalizedCharpoly, hTA,
    Algebra.algebraMap_self, Polynomial.map_id] at hres
  have hr : lagrangianGradient g H μ x = aeval A ψ g := by
    rw [← hres, lagrangianGradient_def, add_assoc]
    rfl
  refine ⟨hr, ?_, ?_, ?_⟩
  · rw [eval_mul, eval_C, inv_mul_cancel₀ hφ0]
  · rw [natDegree_C_mul (inv_ne_zero hφ0), Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · -- expand in the eigenbasis
    have hu : ∀ j, A (hH.eigenvectorBasis j) = (hH.eigenvalues j + μ) • hH.eigenvectorBasis j :=
      fun j => by
        change Ĥ (hH.eigenvectorBasis j) + μ • hH.eigenvectorBasis j = _
        rw [toEuclideanCLM_eigenvectorBasis, add_smul]
    have hexp : lagrangianGradient g H μ x = ∑ j ∈ IPlus hH g,
        (ψ.eval (hH.eigenvalues j + μ) * ⟪hH.eigenvectorBasis j, g⟫) •
          hH.eigenvectorBasis j := by
      rw [hr]
      conv_lhs => rw [(eq_2_3 hH g).1]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Polynomial.aeval_apply_of_apply_eq_smul (hu j), smul_smul, mul_comm]
    rw [← real_inner_self_eq_norm_sq, hexp,
      (hH.eigenvectorBasis.orthonormal).inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [conj_trivial]
    ring

end GouldSimoncini
