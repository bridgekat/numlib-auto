/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.GouldSimoncini.AppendixB
import NumlibSurface.Papers.GouldSimoncini.Section03.ObjectiveDecrease

/-!
# Gould and Simoncini, Section 3.3: Comments

This module formalizes the claims of Section 3.3 of [gould2020error]. The section compares the
bounds of Sections 3.1 and 3.2 with the classical bounds for conjugate gradients on a symmetric
positive definite system $A x = b$ ([liesen2013krylov], §5.6.2): the polynomial bound (3.31) and
the residual bound
$$\|r_k\| \le 2 \sqrt{\kappa(A)} \Bigl(\frac{\sqrt{\kappa(A)} - 1}{\sqrt{\kappa(A)} + 1}\Bigr)^k
  \|b\|.$$
It notes that $\kappa_m \le \lambda_+^{\max} / \lambda_+^{\min}$ when $H$ is positive definite, and
records two further estimates of the residual $r_k = g + H x_k + \mu_k x_k$: the bound (3.34) in
terms of the objective decrease $q(x_k) - q(x_m)$, derived in Appendix A, and the Ritz-polynomial
bound (3.35), derived in Appendix B.

The inverse $(H + \mu_m I)^{-1}$ in (3.34) is taken on the last Krylov space $\mathcal{K}_m$, where
$H + \mu_m I$ is positive definite by (2.10): it is `GouldSimoncini.krylovInverse`, built from the
compression `Subproblem.compressionL` and `Ring.inverse`. The proofs specialize
`Numlib.NumericalLinearAlgebra.Krylov.Convergence.CG`,
`Numlib.Optimization.Subproblem.KrylovObjective` (`Subproblem.inner_residual_inverse_eq`,
`Subproblem.norm_sq_le_mul_inner_inverse`) and the residual polynomial (B.4) of
`NumlibSurface.Papers.GouldSimoncini.AppendixB`.

## Main definitions

* Equation (3.34), `GouldSimoncini.krylovInverse`: the inverse of $H + \mu I$ on $\mathcal{K}_m$,
  extended by $0$ on the orthogonal complement.

## Main results

* Equation (3.31), `GouldSimoncini.eq_3_31`: the polynomial bound on the energy-norm error of
  conjugate gradients.
* Section 3.3, `GouldSimoncini.eq_3_31_residual`: the Chebyshev bound on the conjugate gradient
  residual.
* Section 3.3, `GouldSimoncini.kappaM_le_kappaStar`: $\kappa_m(\mu_m) \le \kappa_*$.
* Section 3.3, `GouldSimoncini.kappaM_le_of_posDef`: for positive definite $H$ and $\mu \ge 0$,
  $\kappa_m(\mu) \le \lambda_+^{\max} / \lambda_+^{\min}$.
* Equations (3.32)–(3.33), `GouldSimoncini.eq_3_33`: $x_m$ is critical and
  $r_k = (H + \mu_m I)(x_k - x_m) + (\mu_k - \mu_m) x_k$.
* Equation (3.34), `GouldSimoncini.eq_3_34`: $H + \mu_m I$ is positive definite on
  $\mathcal{K}_m$, $r_k \in \mathcal{K}_m$, and
  $\|r_k\|^2 / (\lambda_+^{\max} + \mu_m) \le 2 [q(x_k) - q(x_m)] + \rho_k$.
* Equation (3.35), `GouldSimoncini.eq_3_35` and `GouldSimoncini.eq_3_35_regularization`:
  $\|r_k\| \le \max_{j \in \mathcal{I}_+} |\psi_k(\lambda_j + \mu_k)| \|g\|$ for the GLTR and
  the GLRT iterates.

## Conventions

* The conjugate gradient iterate from $x_0 = 0$ is `Krylov.IsGalerkinIterate` of the operator
  `Matrix.toEuclideanLin A`.
* The energy norm $\|\cdot\|_A$ is `energyNorm`.
* The Ritz values $\theta_{i,k}$ are `GouldSimoncini.ritz`.

## Deviations from the source

* **Equation (3.31)** (reading). The source takes the maximum over a subset of the eigenvalues
  of $A$; the statement takes all of them, the weaker reading. See `GouldSimoncini.eq_3_31`.
* **Equation (3.34)** (reading). The inverse $(H + \mu_m I)^{-1}$ is taken on $\mathcal{K}_m$,
  since $H + \mu_m I$ can be singular on $\mathbb{R}^n$. See `GouldSimoncini.eq_3_34`.
* **Equations (3.33)–(3.34)** (generalization). The vector $x_k$ and the scalar $\mu_k$ need not
  come from (1.4). See `GouldSimoncini.eq_3_33` and `GouldSimoncini.eq_3_34`.

## Not formalized

* Footnote 5 and the surrounding text pose an open question (whether $\kappa_k$ increases with
  $k$); they contain no claim.
* The conjugate gradient facts $\|r_k\|_{A^{-1}} = \|x_k - x_*\|_A$, the Chebyshev bound on
  $\|x_k - x_*\|_A$ and $\|x_0 - x_*\|_A \le \|r_0\| / \sqrt{\lambda_{\min}(A)}$ are not stated
  separately; they are steps of the proof of `GouldSimoncini.eq_3_31_residual`.
* The remark that $\rho_k = 0$ when $\mu_m = 0$ is not stated separately; it is a step of the
  bounds of Appendix A (`GouldSimoncini.eq_A_5`, `GouldSimoncini.eq_A_6`).
-/

open Metric Set Polynomial
open scoped RealInnerProductSpace Krylov

noncomputable section

namespace GouldSimoncini

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ}

/-- The operator $\hat H : x \mapsto H x$ of a matrix $H$ on `EuclideanSpace ℝ (Fin n)`. -/
local notation "Ĥ" => (Matrix.toEuclideanCLM (𝕜 := ℝ) H :
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- The last Krylov space $\mathcal{K}_m$, $m = \operatorname{grade}(H, g)$. -/
local notation "𝒦ₘ" => krylovSpace g H (grade g H)

/-! ### The last Krylov space and the inverse of $H + \mu I$ on it -/

section KrylovInverse

variable (g H) in
/-- The vector $g$ lies in the last Krylov space $\mathcal{K}_m$. -/
theorem self_mem_krylovSpace_grade : g ∈ 𝒦ₘ := by
  rcases eq_or_ne g 0 with rfl | hg
  · exact zero_mem _
  · exact mem_krylovSpace_grade hg

variable (g H) in
/-- Every Krylov space lies in the last one: $\mathcal{K}_k \subseteq \mathcal{K}_m$. -/
theorem krylovSpace_le_grade (k : ℕ) : krylovSpace g H k ≤ 𝒦ₘ :=
  (Krylov.subspace_le_fullSubspace _ _ k).trans (Krylov.subspace_grade_eq_fullSubspace _ _).ge

/-- For $x \in \mathcal{K}_m$, the gradient $g + H x + \mu x$ of the Lagrangian lies in
$\mathcal{K}_m$. -/
theorem lagrangianGradient_mem_krylovSpace_grade {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ 𝒦ₘ)
    (μ : ℝ) : lagrangianGradient g H μ x ∈ 𝒦ₘ :=
  add_mem (add_mem (self_mem_krylovSpace_grade g H) (apply_mem_krylovSpace_grade hx))
    (Submodule.smul_mem _ _ hx)

variable (g H) in
/-- The compression $P (H + \mu I)|_{\mathcal{K}_m}$ of $H + \mu I$ to the last Krylov space. -/
abbrev shiftedCompression (μ : ℝ) : 𝒦ₘ →L[ℝ] 𝒦ₘ :=
  Subproblem.compressionL Ĥ 𝒦ₘ + μ • (1 : 𝒦ₘ →L[ℝ] 𝒦ₘ)

/-- On the invariant space $\mathcal{K}_m$ the compression of $H + \mu I$ acts as $H + \mu I$. -/
theorem coe_shiftedCompression_apply (μ : ℝ) (x : 𝒦ₘ) :
    (shiftedCompression g H μ x : EuclideanSpace ℝ (Fin n)) = Ĥ x + μ • (x : _) := by
  simp only [add_apply, smul_apply, one_apply_eq_self, Submodule.coe_add, Submodule.coe_smul]
  congr 1
  exact compression.apply_of_invt _ _ (Krylov.subspace_grade_mem_invtSubmodule _ _) x

variable (g H) in
/-- The inverse $(H + \mu I)^{-1}$ on the last Krylov space $\mathcal{K}_m$, extended by $0$ on
its orthogonal complement: $B = \iota\, C^{-1} P$, where $P$ is the orthogonal projection onto
$\mathcal{K}_m$, $C$ the compression of $H + \mu I$ to $\mathcal{K}_m$, $C^{-1}$ its inverse
(`Ring.inverse`, which is $0$ if $C$ is singular), and $\iota$ the inclusion. -/
def krylovInverse (μ : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (𝒦ₘ).subtypeL ∘L Ring.inverse (shiftedCompression g H μ) ∘L (𝒦ₘ).orthogonalProjectionOnto

/-- The value of the inverse on $\mathcal{K}_m$ at a vector of $\mathcal{K}_m$. -/
theorem krylovInverse_of_mem (μ : ℝ) {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ 𝒦ₘ) :
    krylovInverse g H μ v = (Ring.inverse (shiftedCompression g H μ) ⟨v, hv⟩ : _) := by
  simp only [krylovInverse, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hv⟩]

/-- The inverse on $\mathcal{K}_m$ takes values in $\mathcal{K}_m$. -/
theorem krylovInverse_mem (μ : ℝ) (v : EuclideanSpace ℝ (Fin n)) : krylovInverse g H μ v ∈ 𝒦ₘ :=
  Submodule.coe_mem _

/-- For $g \neq 0$ and $\mu > -\lambda_+^{\min}$, the compression of $H + \mu I$ to
$\mathcal{K}_m$ is invertible. -/
theorem isUnit_shiftedCompression (hH : H.IsHermitian) {μ : ℝ}
    (hμ : -lambdaPlusMin hH g < μ) : IsUnit (shiftedCompression g H μ) := by
  rw [← (leftmost_rightmost_compressionL_grade (g := g) hH).1] at hμ
  exact Subproblem.isUnit_add_smul hμ

/-- For every $\mu$, the quadratic form of $H + \mu I$ is bounded on $\mathcal{K}_m$:
$(\lambda_+^{\min} + \mu) \|v\|^2 \le \langle v, (H + \mu I) v \rangle \le
(\lambda_+^{\max} + \mu) \|v\|^2$. -/
theorem inner_shifted_mem_Icc (hH : H.IsHermitian) (μ : ℝ) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ 𝒦ₘ) :
    (lambdaPlusMin hH g + μ) * ‖v‖ ^ 2 ≤ ⟪v, Ĥ v + μ • v⟫ ∧
      ⟪v, Ĥ v + μ • v⟫ ≤ (lambdaPlusMax hH g + μ) * ‖v‖ ^ 2 := by
  have hb := Subproblem.isSymmetricBoundedBy_add_smul_one
    (Subproblem.isSymmetric_compressionL (K := 𝒦ₘ) (isSymmetric_toEuclideanCLM hH)) μ
  obtain ⟨h1, h2⟩ := leftmost_rightmost_compressionL_grade (g := g) hH
  rw [h1, h2] at hb
  have hlo := hb.le_re_inner ⟨v, hv⟩
  have hhi := hb.re_inner_le ⟨v, hv⟩
  simp only [ContinuousLinearMap.coe_coe, RCLike.re_to_real,
    Subproblem.inner_compressionL_add_smul_apply] at hlo hhi
  exact ⟨hlo, hhi⟩

variable {μ : ℝ}

/-- $C^{-1} C x = x$ for an invertible compression $C$ of $H + \mu I$. -/
theorem inverse_shiftedCompression_apply (hu : IsUnit (shiftedCompression g H μ)) (x : 𝒦ₘ) :
    Ring.inverse (shiftedCompression g H μ) (shiftedCompression g H μ x) = x :=
  congrArg (fun T : 𝒦ₘ →L[ℝ] 𝒦ₘ => T x) (Ring.inverse_mul_cancel _ hu)

/-- $C C^{-1} x = x$ for an invertible compression $C$ of $H + \mu I$. -/
theorem shiftedCompression_inverse_apply (hu : IsUnit (shiftedCompression g H μ)) (x : 𝒦ₘ) :
    shiftedCompression g H μ (Ring.inverse (shiftedCompression g H μ) x) = x :=
  congrArg (fun T : 𝒦ₘ →L[ℝ] 𝒦ₘ => T x) (Ring.mul_inverse_cancel _ hu)

/-- If the compression $C$ of $H + \mu I$ is invertible, then $B (H x + \mu x) = x$ for
$x \in \mathcal{K}_m$. -/
theorem krylovInverse_shifted (hu : IsUnit (shiftedCompression g H μ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ 𝒦ₘ) :
    krylovInverse g H μ (Ĥ x + μ • x) = x := by
  have hmem : Ĥ x + μ • x ∈ 𝒦ₘ :=
    add_mem (apply_mem_krylovSpace_grade hx) (Submodule.smul_mem _ _ hx)
  have heq : (⟨Ĥ x + μ • x, hmem⟩ : 𝒦ₘ) = shiftedCompression g H μ ⟨x, hx⟩ :=
    Subtype.ext (coe_shiftedCompression_apply μ ⟨x, hx⟩).symm
  rw [krylovInverse_of_mem μ hmem, heq, inverse_shiftedCompression_apply hu]

/-- If the compression $C$ of $H + \mu I$ is invertible, then $(H + \mu I) B v = v$ for
$v \in \mathcal{K}_m$. -/
theorem shifted_krylovInverse (hu : IsUnit (shiftedCompression g H μ))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ 𝒦ₘ) :
    Ĥ (krylovInverse g H μ v) + μ • krylovInverse g H μ v = v := by
  rw [krylovInverse_of_mem μ hv, ← coe_shiftedCompression_apply,
    shiftedCompression_inverse_apply hu]

/-- For symmetric $H$ and invertible compression $C$, the inverse on $\mathcal{K}_m$ is
symmetric: $\langle B u, v \rangle = \langle u, B v \rangle$. -/
theorem inner_krylovInverse_left (hH : H.IsHermitian) (hu : IsUnit (shiftedCompression g H μ))
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪krylovInverse g H μ u, v⟫ = ⟪u, krylovInverse g H μ v⟫ := by
  have hC : ((shiftedCompression g H μ : 𝒦ₘ →L[ℝ] 𝒦ₘ) : 𝒦ₘ →ₗ[ℝ] 𝒦ₘ).IsSymmetric :=
    ContinuousLinearMap.isSymmetric_add_smul_one
      (Subproblem.isSymmetric_compressionL (isSymmetric_toEuclideanCLM hH)) μ
  have hsym : ∀ a b : 𝒦ₘ, ⟪Ring.inverse (shiftedCompression g H μ) a, b⟫ =
      ⟪a, Ring.inverse (shiftedCompression g H μ) b⟫ := fun a b => by
    have h := hC (Ring.inverse (shiftedCompression g H μ) a)
      (Ring.inverse (shiftedCompression g H μ) b)
    simp only [ContinuousLinearMap.coe_coe, shiftedCompression_inverse_apply hu] at h
    exact h.symm
  have hl : ∀ (w : 𝒦ₘ) (x : EuclideanSpace ℝ (Fin n)), ⟪(w : EuclideanSpace ℝ (Fin n)), x⟫ =
      ⟪w, (𝒦ₘ).orthogonalProjectionOnto x⟫ := fun w x =>
    (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left w x).symm
  simp only [krylovInverse, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [hl, ← real_inner_comm u, hl, hsym, real_inner_comm]

end KrylovInverse

/-! ### Equations (3.32)–(3.34) -/

section Residual

/-- **Equations (3.32)–(3.33)** of [gould2020error]. Let $m = \operatorname{grade}(H, g)$ and let
$x_m$ be a GLTR iterate (1.4) for $k = m$ with Lagrange multiplier $\mu_m$
(`GouldSimoncini.IsKrylovTrustRegionMultiplier`). Then
$$g + H x_m + \mu_m x_m = 0, \tag{3.32}$$
and for every $x_k \in \mathbb{R}^n$ and $\mu_k \in \mathbb{R}$ the residual
$r_k = g + H x_k + \mu_k x_k$ satisfies
$$r_k = (H + \mu_m I)(x_k - x_m) + (\mu_k - \mu_m) x_k. \tag{3.33}$$

**Generalization.** The source takes $g \neq 0$, $\delta > 0$, and $x_k$, $\mu_k$ from (1.4); the
identities need none of this. The first part is `GouldSimoncini.krylov_grade_isCritical`. -/
theorem eq_3_33 {δ : ℝ} {xm : EuclideanSpace ℝ (Fin n)} {μm : ℝ}
    (hm : IsKrylovTrustRegionMultiplier g H δ (grade g H) xm μm) :
    lagrangianGradient g H μm xm = 0 ∧ ∀ (μk : ℝ) (xk : EuclideanSpace ℝ (Fin n)),
      lagrangianGradient g H μk xk = Ĥ (xk - xm) + μm • (xk - xm) + (μk - μm) • xk := by
  have h := krylov_grade_isCritical hm
  refine ⟨h, fun μk xk => ?_⟩
  rw [lagrangianGradient_def] at h ⊢
  have hg : g = -(Ĥ xm) - μm • xm := by
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, add_assoc, add_comm (μm • xm), ← add_assoc, h]
  rw [hg, map_sub, smul_sub, sub_smul]
  abel

/-- The compression of $H$ to $\mathcal{K}_m$ acts as $H$: $P H x = H x$ for
$x \in \mathcal{K}_m$. -/
theorem coe_compressionL_grade_apply (x : 𝒦ₘ) :
    (Subproblem.compressionL Ĥ 𝒦ₘ x : EuclideanSpace ℝ (Fin n)) = Ĥ x :=
  compression.apply_of_invt _ _ (Krylov.subspace_grade_mem_invtSubmodule _ _) x

/-- The projection of $g$ onto $\mathcal{K}_m$ is $g$. -/
theorem coe_orthogonalProjectionOnto_grade_self :
    ((𝒦ₘ).orthogonalProjectionOnto g : EuclideanSpace ℝ (Fin n)) = g := by
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    ⟨g, self_mem_krylovSpace_grade g H⟩]

/-- The identity of (A.2), used for (3.34) (`GouldSimoncini.eq_3_34`). Let $H$ be symmetric,
$g \neq 0$, $m = \operatorname{grade}(H, g)$, and let $x_m$ be a GLTR iterate (1.4) for $k = m$
with Lagrange multiplier $\mu_m$. Let $B$ be the inverse of $H + \mu_m I$ on $\mathcal{K}_m$
(`GouldSimoncini.krylovInverse`). Then for every $x_k \in \mathcal{K}_m$ and $\mu_k \in \mathbb{R}$,
with $r_k = g + H x_k + \mu_k x_k$,
$$r_k^T B r_k = 2 [q(x_k) - q(x_m)] + \mu_k (\|x_k\|^2 - \|x_m\|^2) - (\mu_m - \mu_k)
  \|x_m - x_k\|^2 + (\mu_m - \mu_k)^2 x_k^T B x_k.$$
This specializes `Subproblem.inner_residual_inverse_eq` to the data compressed to
$\mathcal{K}_m$. -/
theorem inner_residual_krylovInverse_eq (hH : H.IsHermitian) (hg : g ≠ 0) {δ : ℝ}
    {xm : EuclideanSpace ℝ (Fin n)} {μm : ℝ}
    (hm : IsKrylovTrustRegionMultiplier g H δ (grade g H) xm μm) {xk : EuclideanSpace ℝ (Fin n)}
    (hxk : xk ∈ 𝒦ₘ) (μk : ℝ) :
    ⟪lagrangianGradient g H μk xk, krylovInverse g H μm (lagrangianGradient g H μk xk)⟫ =
      2 * (q g H xk - q g H xm) + μk * (‖xk‖ ^ 2 - ‖xm‖ ^ 2) -
        (μm - μk) * ‖xm - xk‖ ^ 2 + (μm - μk) ^ 2 * ⟪xk, krylovInverse g H μm xk⟫ := by
  have hu := isUnit_shiftedCompression hH (eq_2_10 hH hg hm).2
  have hsym := Subproblem.isSymmetric_compressionL (K := 𝒦ₘ) (isSymmetric_toEuclideanCLM hH)
  have hxm : xm ∈ 𝒦ₘ := hm.mem
  have hshift : shiftedCompression g H μm ⟨xm, hxm⟩ = -(𝒦ₘ).orthogonalProjectionOnto g :=
    (Subproblem.compressionL_shifted_iff hxm).2 fun v _ => by
      rw [← lagrangianGradient_def, krylov_grade_isCritical hm, inner_zero_left]
  have key := Subproblem.inner_residual_inverse_eq hsym (Ring.mul_inverse_cancel _ hu)
    (Ring.inverse_mul_cancel _ hu) hshift ⟨xk, hxk⟩ (μk := μk)
  have hrmem := lagrangianGradient_mem_krylovSpace_grade hxk μk
  have hr : (𝒦ₘ).orthogonalProjectionOnto g + Subproblem.compressionL Ĥ 𝒦ₘ ⟨xk, hxk⟩ +
      μk • (⟨xk, hxk⟩ : 𝒦ₘ) = ⟨lagrangianGradient g H μk xk, hrmem⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, coe_compressionL_grade_apply,
      coe_orthogonalProjectionOnto_grade_self]
    rfl
  rw [hr, Subproblem.quadModel_compressionL, Subproblem.quadModel_compressionL] at key
  rw [krylovInverse_of_mem μm hrmem, krylovInverse_of_mem μm hxk]
  exact key

/-- For $H$ symmetric, $g \neq 0$ and $\mu > -\lambda_+^{\min}$, every $r \in \mathcal{K}_m$
satisfies
$$\frac{\|r\|^2}{\lambda_+^{\max} + \mu} \le r^T B r,$$
where $B$ is the inverse of $H + \mu I$ on $\mathcal{K}_m$ (`GouldSimoncini.krylovInverse`). This
specializes `Subproblem.norm_sq_le_mul_inner_inverse`. -/
theorem norm_sq_div_le_inner_krylovInverse (hH : H.IsHermitian) (hg : g ≠ 0) {μ : ℝ}
    (hμ : -lambdaPlusMin hH g < μ) {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ 𝒦ₘ) :
    ‖r‖ ^ 2 / (lambdaPlusMax hH g + μ) ≤ ⟪r, krylovInverse g H μ r⟫ := by
  have hu := isUnit_shiftedCompression hH hμ
  have hsymC := Subproblem.isSymmetric_compressionL (K := 𝒦ₘ) (isSymmetric_toEuclideanCLM hH)
  have hpos : ((shiftedCompression g H μ : 𝒦ₘ →L[ℝ] 𝒦ₘ) : 𝒦ₘ →ₗ[ℝ] 𝒦ₘ).IsPositive := by
    apply Subproblem.isPositive_add_smul_of_le (hH := hsymC)
    rw [(leftmost_rightmost_compressionL_grade (g := g) hH).1]
    exact hμ.le
  have hβ : ∀ v : 𝒦ₘ, ⟪v, shiftedCompression g H μ v⟫ ≤ (lambdaPlusMax hH g + μ) * ‖v‖ ^ 2 :=
    fun v => by
      rw [real_inner_comm, Subproblem.inner_compressionL_add_smul_apply]
      exact (inner_shifted_mem_Icc hH μ v.2).2
  have h := Subproblem.norm_sq_le_mul_inner_inverse hpos hβ (Ring.mul_inverse_cancel _ hu)
    ⟨r, hr⟩
  have hβpos : 0 < lambdaPlusMax hH g + μ := by
    linarith [lambdaPlusMin_le_lambdaPlusMax (hH := hH) hg]
  rw [div_le_iff₀ hβpos, krylovInverse_of_mem μ hr, mul_comm]
  exact h

/-- **Equation (3.34)** of [gould2020error]. Let $H$ be symmetric, $g \neq 0$,
$m = \operatorname{grade}(H, g)$, and let $x_m$ be a GLTR iterate (1.4) for $k = m$ with Lagrange
multiplier $\mu_m$. Then:

* $H + \mu_m I$ is positive definite on $\mathcal{K}_m$: $v^T (H + \mu_m I) v > 0$ for
  $0 \neq v \in \mathcal{K}_m$;
* for every $k$, every $x_k \in \mathcal{K}_k$ and every $\mu_k \in \mathbb{R}$, the residual
  $r_k = g + H x_k + \mu_k x_k$ lies in $\mathcal{K}_m$, and
$$\frac{\|r_k\|^2}{\lambda_+^{\max} + \mu_m} \le 2 [q(x_k) - q(x_m)] + \rho_k,$$
$$\rho_k = \mu_k (\|x_k\|^2 - \|x_m\|^2) - (\mu_m - \mu_k) \|x_m - x_k\|^2
  + (\mu_m - \mu_k)^2 x_k^T (H + \mu_m I)^{-1} x_k.$$

**Reading.** The inverse $(H + \mu_m I)^{-1}$ is taken on $\mathcal{K}_m$, where $H + \mu_m I$ is
positive definite; on $\mathbb{R}^n$ the matrix $H + \mu_m I$ can be singular (in the hard case
$\mu_m = -\lambda_1$). It is `GouldSimoncini.krylovInverse`, and $x_k^T (H + \mu_m I)^{-1} x_k$
depends only on the component of $x_k$ in $\mathcal{K}_m$.

**Generalization.** The source takes $x_k$ from (1.4) with its multiplier $\mu_k$; any
$x_k \in \mathcal{K}_k$ and $\mu_k$ will do.

The proof combines the identity (A.2) (`GouldSimoncini.inner_residual_krylovInverse_eq`) with
`GouldSimoncini.norm_sq_div_le_inner_krylovInverse`, using (2.10) for
$\mu_m > -\lambda_+^{\min}$. -/
theorem eq_3_34 (hH : H.IsHermitian) (hg : g ≠ 0) {δ : ℝ} {xm : EuclideanSpace ℝ (Fin n)}
    {μm : ℝ} (hm : IsKrylovTrustRegionMultiplier g H δ (grade g H) xm μm) {k : ℕ}
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ krylovSpace g H k) (μk : ℝ) :
    (∀ v ∈ 𝒦ₘ, v ≠ 0 → 0 < ⟪v, Ĥ v + μm • v⟫) ∧ lagrangianGradient g H μk xk ∈ 𝒦ₘ ∧
      ‖lagrangianGradient g H μk xk‖ ^ 2 / (lambdaPlusMax hH g + μm) ≤
        2 * (q g H xk - q g H xm) + (μk * (‖xk‖ ^ 2 - ‖xm‖ ^ 2) - (μm - μk) * ‖xm - xk‖ ^ 2 +
          (μm - μk) ^ 2 * ⟪xk, krylovInverse g H μm xk⟫) := by
  have hμ := (eq_2_10 hH hg hm).2
  have hxk' := krylovSpace_le_grade g H k hxk
  have hrmem := lagrangianGradient_mem_krylovSpace_grade hxk' μk
  refine ⟨fun v hv hv0 => ?_, hrmem, ?_⟩
  · have h := (inner_shifted_mem_Icc hH μm hv).1
    have : 0 < (lambdaPlusMin hH g + μm) * ‖v‖ ^ 2 :=
      mul_pos (by linarith) (by positivity)
    linarith
  · have h1 := norm_sq_div_le_inner_krylovInverse hH hg hμ hrmem
    rw [inner_residual_krylovInverse_eq hH hg hm hxk' μk] at h1
    linarith

end Residual

/-! ### The strictly convex case -/

/-- **Section 3.3** of [gould2020error], the condition number in the strictly convex case. Let $H$
be symmetric positive definite and $g \neq 0$. Then for every $\mu \ge 0$ (in particular for the
multiplier $\mu_m \ge 0$ of (1.4) or (1.5))
$$\kappa_m(\mu) = \frac{\lambda_+^{\max} + \mu}{\lambda_+^{\min} + \mu} \le
  \frac{\lambda_+^{\max}}{\lambda_+^{\min}}.$$
The proof uses $\lambda_+^{\min} > 0$ and $(b + \mu) / (a + \mu) \le b / a$ for $0 < a \le b$. -/
theorem kappaM_le_of_posDef (hH : H.PosDef) (hg : g ≠ 0) {μ : ℝ} (hμ : 0 ≤ μ) :
    kappaM hH.1 g μ ≤ lambdaPlusMax hH.1 g / lambdaPlusMin hH.1 g := by
  obtain ⟨j, -, hj⟩ := exists_eigenvalues_eq_lambdaPlusMin (hH := hH.1) hg
  have ha : 0 < lambdaPlusMin hH.1 g := hj ▸ hH.eigenvalues_pos j
  have hab := lambdaPlusMin_le_lambdaPlusMax (hH := hH.1) hg
  rw [kappaM_def, div_le_div_iff₀ (by linarith) ha]
  nlinarith

/-- **Equations (3.5) and (3.19)** of [gould2020error], at the grade. Let $H$ be symmetric and
$m = \operatorname{grade}(H, g)$. For every $\mu \in \mathbb{R}$, the condition number (3.19) of
the Lanczos matrix $T_m$ is that of (3.5): $\kappa_m(\mu) = (\theta_{m,m} + \mu) / (\theta_{1,m} +
\mu) = (\lambda_+^{\max} + \mu) / (\lambda_+^{\min} + \mu)$. The proof uses
`GouldSimoncini.lambdaPlusMin_eq_iInf_ritz` and `GouldSimoncini.lambdaPlusMax_eq_iSup_ritz`. -/
theorem kappa_grade_eq_kappaM (hH : H.IsHermitian) (μ : ℝ) :
    kappa g H (grade g H) μ = kappaM hH g μ := by
  rw [kappa_def, kappaM_def, lambdaPlusMin_eq_iInf_ritz hH, lambdaPlusMax_eq_iSup_ritz hH]

/-- **Section 3.3** of [gould2020error], the comparison of the constants. Let $H$ be symmetric and
$g \neq 0$ with grade $m$, and let $(\mu_k)_{k \ge 1}$ be multipliers. Then
$$\kappa_m(\mu_m) \le \kappa_* = \max_{1 \le k \le m} \kappa_k(\mu_k),$$
so the rate of Corollary 3.2 is at least as good as those of Corollaries 3.6 and 3.8. The proof
combines `GouldSimoncini.kappa_grade_eq_kappaM` with `GouldSimoncini.kappa_le_kappaStar`. -/
theorem kappaM_le_kappaStar (hH : H.IsHermitian) (hg : g ≠ 0) (μ : ℕ → ℝ) :
    kappaM hH g (μ (grade g H)) ≤ kappaStar g H μ := by
  rw [← kappa_grade_eq_kappaM hH]
  exact kappa_le_kappaStar μ (grade_pos hg) le_rfl

/-! ### The Ritz-polynomial residual bound (3.35) -/

section RitzBound

/-- The coefficients of $g$ in the eigenvectors met by $g$ carry its norm:
$\sum_{j \in \mathcal{I}_+} (g^T u_j)^2 = \|g\|^2$. -/
theorem sum_IPlus_inner_sq (hH : H.IsHermitian) (g : EuclideanSpace ℝ (Fin n)) :
    ∑ j ∈ IPlus hH g, ⟪hH.eigenvectorBasis j, g⟫ ^ 2 = ‖g‖ ^ 2 := by
  rw [← hH.eigenvectorBasis.sum_sq_inner_right g, IPlus]
  exact Finset.sum_filter_of_ne fun j _ hj => by
    intro h0; exact hj (by rw [h0]; ring)

/-- Let $f, f' : \{0, \dots, k-1\} \to \mathbb{R}$ have the same range, with $f'$ injective. Then
$\prod_i F(f(i)) = \prod_i F(f'(i))$ for every $F : \mathbb{R} \to \mathbb{R}$. -/
private theorem prod_comp_eq_of_range_eq {k : ℕ} {f f' : Fin k → ℝ} (hf' : Function.Injective f')
    (h : range f = range f') (F : ℝ → ℝ) : ∏ i, F (f i) = ∏ i, F (f' i) := by
  classical
  have hs : Finset.univ.image f = Finset.univ.image f' := by
    ext y
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using Set.ext_iff.1 h y
  have hf : Function.Injective f := by
    have hc : (Finset.univ.image f).card = (Finset.univ : Finset (Fin k)).card := by
      rw [hs, Finset.card_image_of_injective _ hf']
    exact Set.injOn_univ.1 (by simpa using Finset.card_image_iff.1 hc)
  rw [← Finset.prod_image fun i _ j _ hij => hf hij, hs,
    Finset.prod_image fun i _ j _ hij => hf' hij]

/-- The residual polynomial of (B.4) in terms of the Ritz values. Let $H$ be symmetric, $g \ne 0$,
$1 \le k \le m$, and $\mu > -\theta_{1,k}$. Let $\phi_k$ be the characteristic polynomial of
$T_k + \mu I$ and $\psi_k = \phi_k / \phi_k(0)$. Then for every $t \in \mathbb{R}$
$$\psi_k(t) = \prod_{i=1}^k \frac{\theta_{i,k} + \mu - t}{\theta_{i,k} + \mu}.$$ -/
theorem eval_normalized_charpoly_lanczosT_add (hH : H.IsHermitian) (hg : g ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ grade g H) {μ : ℝ} (hμ : -(⨅ i, ritz g H k i) < μ) (t : ℝ) :
    (C ((lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).charpoly.eval 0)⁻¹ *
        (lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).charpoly).eval t =
      ∏ i : Fin k, (ritz g H k i + μ - t) / (ritz g H k i + μ) := by
  have hP := posDef_lanczosT_add hH hg hk hkm hμ
  have hpos : ∀ i, 0 < hP.1.eigenvalues i := hP.eigenvalues_pos
  rw [hP.1.charpoly_eq]
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, RCLike.ofReal_real_eq_id, id_eq,
    zero_sub]
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  have hfun : ∀ i, (-hP.1.eigenvalues i)⁻¹ * (t - hP.1.eigenvalues i) =
      (fun y => (y - t) / y) (hP.1.eigenvalues i) := fun i => by
    have := (hpos i).ne'
    simp only
    field_simp
    ring
  simp_rw [hfun]
  exact prod_comp_eq_of_range_eq (f' := fun i => ritz g H k i + μ)
    (fun i j hij => (ritz_strictMono hkm).injective (add_right_cancel hij))
    (range_eigenvalues_lanczosT_add hP.1) (fun y => (y - t) / y)

/-- The bound (3.35) for a Galerkin vector, used for `GouldSimoncini.eq_3_35` and
`GouldSimoncini.eq_3_35_regularization`. Let $H$ be symmetric with
eigenvalues $\lambda_j$ and orthonormal eigenvectors $u_j$, $g \ne 0$, $1 \le k \le m$, and let
$x_k \in \mathcal{K}_k$ and $\mu_k > -\theta_{1,k}$ be such that the residual
$r_k = g + H x_k + \mu_k x_k$ is orthogonal to $\mathcal{K}_k$. Then
$$\|r_k\| \le \max_{j \in \mathcal{I}_+} |\psi_k(\lambda_j + \mu_k)| \, \|g\|, \qquad
  \psi_k(\lambda_j + \mu_k) = \prod_{i=1}^k \frac{\theta_{i,k} - \lambda_j}{\theta_{i,k} + \mu_k}.$$

The maximum is `⨆` over the subtype of $\mathcal{I}_+$. The proof bounds the sum in (B.5)
(`GouldSimoncini.eq_B_4`) and evaluates $\psi_k$ by
`GouldSimoncini.eval_normalized_charpoly_lanczosT_add`. -/
theorem norm_lagrangianGradient_le_ritz (hH : H.IsHermitian) (hg : g ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ grade g H) {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ} (hx : x ∈ krylovSpace g H k)
    (hgal : ∀ v ∈ krylovSpace g H k, ⟪lagrangianGradient g H μ x, v⟫ = 0)
    (hμ : -(⨅ i, ritz g H k i) < μ) :
    ‖lagrangianGradient g H μ x‖ ≤ (⨆ j : IPlus hH g,
      |∏ i : Fin k, (ritz g H k i - hH.eigenvalues j) / (ritz g H k i + μ)|) * ‖g‖ := by
  have hP := posDef_lanczosT_add hH hg hk hkm hμ
  have hB := (eq_B_4 hH hkm hx hgal hP.isUnit).2.2.2
  set M := ⨆ j : IPlus hH g,
    |∏ i : Fin k, (ritz g H k i - hH.eigenvalues j) / (ritz g H k i + μ)|
  have hψ : ∀ j ∈ IPlus hH g,
      |(C ((lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).charpoly.eval 0)⁻¹ *
        (lanczosT g H k + μ • (1 : Matrix (Fin k) (Fin k) ℝ)).charpoly).eval
          (hH.eigenvalues j + μ)| ≤ M := fun j hj => by
    rw [eval_normalized_charpoly_lanczosT_add hH hg hk hkm hμ]
    have : ∏ i : Fin k, (ritz g H k i + μ - (hH.eigenvalues j + μ)) / (ritz g H k i + μ) =
        ∏ i : Fin k, (ritz g H k i - hH.eigenvalues j) / (ritz g H k i + μ) :=
      Finset.prod_congr rfl fun i _ => by ring_nf
    rw [this]
    exact le_ciSup (f := fun j : IPlus hH g =>
      |∏ i : Fin k, (ritz g H k i - hH.eigenvalues j) / (ritz g H k i + μ)|)
      (Set.finite_range _).bddAbove ⟨j, hj⟩
  obtain ⟨j₀, hj₀⟩ := IPlus_nonempty (hH := hH) hg
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hψ j₀ hj₀)
  have hsq : ‖lagrangianGradient g H μ x‖ ^ 2 ≤ (M * ‖g‖) ^ 2 := by
    rw [hB, mul_pow, ← sum_IPlus_inner_sq hH g, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hψ j hj) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **Equation (3.35)** of [gould2020error], for the GLTR iterates. Let $H$ be symmetric with
eigenvalues $\lambda_j$ and orthonormal eigenvectors $u_j$, $g \ne 0$, $\delta \in \mathbb{R}$,
$1 \le k \le m$, and let $x_k$ be a GLTR iterate (1.4) with Lagrange multiplier $\mu_k$
(`GouldSimoncini.IsKrylovTrustRegionMultiplier`). Then the residual
$r_k = g + H x_k + \mu_k x_k$ satisfies
$$\|r_k\| \le \max_{j \in \mathcal{I}_+} |\psi_k(\lambda_j + \mu_k)| \, \|g\|, \qquad
  \psi_k(\lambda_j + \mu_k) = \prod_{i=1}^k \frac{\theta_{i,k} - \lambda_j}{\theta_{i,k} + \mu_k},
  \tag{3.35}$$
where $\theta_{1,k} \le \dots \le \theta_{k,k}$ are the Ritz values (`GouldSimoncini.ritz`).

The maximum is `⨆` over the subtype of $\mathcal{I}_+$. The proof is
`GouldSimoncini.norm_lagrangianGradient_le_ritz`, with $\mu_k > -\theta_{1,k}$ from (3.13). -/
theorem eq_3_35 (hH : H.IsHermitian) (hg : g ≠ 0) {δ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ grade g H) {xk : EuclideanSpace ℝ (Fin n)} {μk : ℝ}
    (h : IsKrylovTrustRegionMultiplier g H δ k xk μk) :
    ‖lagrangianGradient g H μk xk‖ ≤ (⨆ j : IPlus hH g,
      |∏ i : Fin k, (ritz g H k i - hH.eigenvalues j) / (ritz g H k i + μk)|) * ‖g‖ :=
  norm_lagrangianGradient_le_ritz hH hg hk hkm h.mem h.galerkin
    (h.neg_iInf_ritz_lt hH hg hk hkm)

/-- **Equation (3.35)** of [gould2020error], for the GLRT iterates. Let $H$ be symmetric with
eigenvalues $\lambda_j$ and orthonormal eigenvectors $u_j$, $g \ne 0$, $\sigma > 0$, $p > 2$,
$1 \le k \le m$, let $x_k$ be a GLRT iterate (1.5) and $\mu_k = \sigma \|x_k\|^{p-2}$. Then the
residual $r_k = g + H x_k + \mu_k x_k$ satisfies
$$\|r_k\| \le \max_{j \in \mathcal{I}_+} \Bigl|\prod_{i=1}^k
  \frac{\theta_{i,k} - \lambda_j}{\theta_{i,k} + \mu_k}\Bigr| \, \|g\|.$$ -/
theorem eq_3_35_regularization (hH : H.IsHermitian) (hg : g ≠ 0) {σ p : ℝ} (hσ : 0 < σ)
    (hp : 2 < p) {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ grade g H) {xk : EuclideanSpace ℝ (Fin n)}
    (h : IsKrylovRegularizationIterate g H σ p k xk) :
    ‖lagrangianGradient g H (σ * ‖xk‖ ^ (p - 2)) xk‖ ≤ (⨆ j : IPlus hH g,
      |∏ i : Fin k, (ritz g H k i - hH.eigenvalues j) / (ritz g H k i + σ * ‖xk‖ ^ (p - 2))|) *
        ‖g‖ :=
  norm_lagrangianGradient_le_ritz hH hg hk hkm h.mem (h.galerkin_and_nonneg hH hσ hp).1
    (h.neg_iInf_ritz_lt hH hg hσ hp hk hkm)

end RitzBound

/-! ### Comparison with conjugate gradients -/

section ConjugateGradient

variable {A : Matrix (Fin n) (Fin n) ℝ} {b xs : EuclideanSpace ℝ (Fin n)}

/-- **Equation (3.31)** of [gould2020error] ([liesen2013krylov], §5.6.2). Let
$A \in \mathbb{R}^{n \times n}$ be symmetric positive definite with eigenvalues $\lambda_i(A)$, let
$b \in \mathbb{R}^n$, $x_* = A^{-1} b$, and let $x_k$ be the conjugate gradient iterate from
$x_0 = 0$: $x_k \in \mathcal{K}(A, b, k)$ and $b - A x_k \perp \mathcal{K}(A, b, k)$. Then
$$\|x_k - x_*\|_A \le \|x_0 - x_*\|_A \min_{\psi \in \mathcal{P}_k} \max_i |\psi(\lambda_i(A))|,
  \tag{3.31}$$
where $\mathcal{P}_k$ is the set of real polynomials $\psi$ of degree at most $k$ with
$\psi(0) = 1$.

**Reading.** The source says that the $\lambda_i(A)$ in the maximum are a subset of the
eigenvalues of $A$, without naming the subset; the statement takes all eigenvalues, which is the
weaker reading. Polynomials of degree at most $k$ give the same minimum as those of degree exactly
$k$.

The iterate is `Krylov.IsGalerkinIterate`, the energy norm is `energyNorm`, the minimum is `⨅` over
the subtype of $\mathcal{P}_k$, and the maximum is `⨆` over the indices of
`Matrix.IsHermitian.eigenvalues` ($0$ for $n = 0$). The proof combines
`Krylov.IsGalerkinIterate.energyNorm_error_le_energyNorm_aeval` with
`LinearMap.IsSymmetric.energyNorm_aeval_apply_le`. -/
theorem eq_3_31 (hA : A.PosDef) (hxs : Matrix.toEuclideanLin A xs = b) {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : Krylov.IsGalerkinIterate (Matrix.toEuclideanLin A) b 0 k x) :
    energyNorm (Matrix.toEuclideanLin A) (xs - x) ≤ energyNorm (Matrix.toEuclideanLin A) xs *
      ⨅ ψ : {ψ : ℝ[X] // ψ.degree ≤ k ∧ ψ.eval 0 = 1}, ⨆ i, |ψ.1.eval (hA.1.eigenvalues i)| := by
  have hc := (Matrix.posDef_iff_isSymmetricCoercive A).1 hA
  have : Nonempty {ψ : ℝ[X] // ψ.degree ≤ k ∧ ψ.eval 0 = 1} := ⟨⟨1, by simp, by simp⟩⟩
  rw [Real.mul_iInf_of_nonneg (energyNorm_nonneg _ _)]
  refine le_ciInf fun ψ => ?_
  have h1 := Krylov.IsGalerkinIterate.energyNorm_error_le_energyNorm_aeval hc hx hxs ψ.1 ψ.2.1
    ψ.2.2
  have h2 := hc.isSymmetric.energyNorm_aeval_apply_le hc ψ.1
    (C := ⨆ i, |ψ.1.eval (hA.1.eigenvalues i)|) (fun μ hμ => by
      obtain ⟨i, rfl⟩ := (hA.1.hasEigenvalue_toEuclideanLin_iff μ).1 hμ
      exact le_ciSup (f := fun i => |ψ.1.eval (hA.1.eigenvalues i)|)
        (Set.finite_range _).bddAbove i) (xs - 0)
  rw [sub_zero] at h1 h2
  rw [mul_comm]
  exact h1.trans h2

/-- **Section 3.3** of [gould2020error], the residual bound for conjugate gradients
([liesen2013krylov], §5.6.2). Let $A \in \mathbb{R}^{n \times n}$ be symmetric positive definite
with condition number $\kappa = \kappa(A) = \lambda_{\max}(A) / \lambda_{\min}(A)$, let
$b \in \mathbb{R}^n$, $x_* = A^{-1} b$, and let $x_k$ be the conjugate gradient iterate from
$x_0 = 0$. Then the residual $r_k = A x_k - b$ satisfies
$$\|r_k\| \le 2 \sqrt{\kappa} \Bigl(\frac{\sqrt{\kappa} - 1}{\sqrt{\kappa} + 1}\Bigr)^k \|b\|.$$

The eigenvalues are `GouldSimoncini.lambdaMin` and `GouldSimoncini.lambdaMax` of $A$. The proof
uses $\|r_k\| \le \sqrt{\lambda_{\max}} \|x_k - x_*\|_A$, the Chebyshev bound
`Krylov.IsGalerkinIterate.energyNorm_error_le`, and
$\|x_0 - x_*\|_A \le \|r_0\| / \sqrt{\lambda_{\min}}$ with $r_0 = -b$. -/
theorem eq_3_31_residual (hA : A.PosDef) (hxs : Matrix.toEuclideanLin A xs = b) {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : Krylov.IsGalerkinIterate (Matrix.toEuclideanLin A) b 0 k x) :
    ‖Matrix.toEuclideanLin A x - b‖ ≤
      2 * √(lambdaMax hA.1 / lambdaMin hA.1) *
        ((√(lambdaMax hA.1 / lambdaMin hA.1) - 1) / (√(lambdaMax hA.1 / lambdaMin hA.1) + 1)) ^ k *
          ‖b‖ := by
  set B := Matrix.toEuclideanLin A
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (B x - b) 0, norm_zero]
    rw [Subsingleton.elim b 0, norm_zero, mul_zero]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set lmin := lambdaMin hA.1
  set lmax := lambdaMax hA.1
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := hA.1.eigenvalues)
  have hl : 0 < lmin := by
    change 0 < ⨅ i, hA.1.eigenvalues i
    rw [← hi₀]; exact hA.eigenvalues_pos i₀
  have hle : ∀ i, hA.1.eigenvalues i ≤ lmax := fun i =>
    le_ciSup (f := hA.1.eigenvalues) (Set.finite_range _).bddAbove i
  have hll : lmin ≤ lmax := (lambdaMin_le hA.1 i₀).trans (hle i₀)
  have hB : B.IsSymmetricBoundedBy lmin lmax :=
    hA.1.isSymmetricBoundedBy_toEuclideanLin fun i => ⟨lambdaMin_le hA.1 i, hle i⟩
  have hb : 0 < lmax := hl.trans_le hll
  have hcg := Krylov.IsGalerkinIterate.energyNorm_error_le hl hll hB hx hxs
  rw [sub_zero] at hcg
  -- The residual and the energy norm of the error.
  have hhi := Real.sqrt_le_sqrt (hB.norm_apply_sq_le hl.le (xs - x))
  rw [Real.sqrt_mul hb.le, Real.sqrt_sq (norm_nonneg _)] at hhi
  change ‖B (xs - x)‖ ≤ √lmax * energyNorm B (xs - x) at hhi
  have hlo := Real.sqrt_le_sqrt (hB.le_norm_apply_sq hl.le xs)
  rw [Real.sqrt_mul hl.le, Real.sqrt_sq (norm_nonneg _)] at hlo
  change √lmin * energyNorm B xs ≤ ‖B xs‖ at hlo
  rw [hxs] at hlo
  have hr : ‖B x - b‖ = ‖B (xs - x)‖ := by rw [map_sub, hxs, norm_sub_rev]
  have hκ : 1 ≤ lmax / lmin := (one_le_div hl).2 hll
  have hc0 : 0 ≤ (√(lmax / lmin) - 1) / (√(lmax / lmin) + 1) :=
    div_nonneg (by linarith [Real.one_le_sqrt.2 hκ]) (by positivity)
  have hsl : 0 < √lmin := Real.sqrt_pos.2 hl
  have hE0 : energyNorm B xs ≤ ‖b‖ / √lmin := by rw [le_div_iff₀ hsl]; linarith
  rw [hr, Real.sqrt_div hb.le]
  calc ‖B (xs - x)‖ ≤ √lmax * energyNorm B (xs - x) := hhi
    _ ≤ √lmax * (2 * ((√(lmax / lmin) - 1) / (√(lmax / lmin) + 1)) ^ k * (‖b‖ / √lmin)) := by
        gcongr
        exact hcg.trans (mul_le_mul_of_nonneg_left hE0 (by positivity))
    _ = _ := by rw [Real.sqrt_div hb.le]; field_simp

end ConjugateGradient

end GouldSimoncini
