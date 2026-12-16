/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Numlib.Analysis.Matrix.Function.Basic
import Numlib.Analysis.Normed.Algebra.PrimaryFunctionalCalculus.Analytic
import Numlib.Analysis.Normed.Algebra.SpectralRadius
import Numlib.Analysis.Normed.Ring.Inverse

/-!
# The matrix sign function and Newton's iteration

Let $A \in \mathbb{C}^{n \times n}$ have no eigenvalue on the imaginary axis. The **matrix sign
function** is $\operatorname{sign}(A) = f(A)$ for $f(z) = \operatorname{sign}(\operatorname{Re} z)$,
in the primary functional calculus. The function $f$ is locally constant off the imaginary axis, so
$$\operatorname{sign}(A) = \sum_{\operatorname{Re} \lambda > 0} E_\lambda
  - \sum_{\operatorname{Re} \lambda < 0} E_\lambda,$$
where $E_\lambda$ are the spectral idempotents of $A$. Thus $\operatorname{sign}(A)$ is the spectral
projector of the open right half-plane minus the spectral projector of the open left half-plane.
Newton's iteration $S_0 = A$, $S_{k+1} = (S_k + S_k^{-1})/2$ converges quadratically to
$\operatorname{sign}(A)$. The presentation follows [golub2013matrix], §9.4.1, and N. J. Higham,
*Functions of Matrices*, Chapter 5.

## Main definitions

* `Matrix.matrixSign`: the matrix sign function.
* `Matrix.newtonSignIterate`: Newton's iteration (9.4.1) of [golub2013matrix] for the sign.

## Main results

* `Matrix.matrixSign_eq_sum`: the spectral form of $\operatorname{sign}(A)$.
* `Matrix.matrixSign_sq`: $\operatorname{sign}(A)^2 = I$.
* `Matrix.spectrum_matrixSign_subset`: every eigenvalue of $\operatorname{sign}(A)$ is $-1$ or $1$.
* `Matrix.isUnit_add_matrixSign`: $A + \operatorname{sign}(A)$ is nonsingular.
* `Matrix.matrixSign_conj_fromBlocks`: if $X^{-1} A X = \operatorname{diag}(J_1, J_2)$, with the
  eigenvalues of $J_1$ in the open left half-plane and those of $J_2$ in the open right half-plane,
  then $\operatorname{sign}(A) = X \operatorname{diag}(-I, I) X^{-1}$.
* `Matrix.range_one_add_matrixSign`: $(I + \operatorname{sign}(A))/2$ is the projector onto the
  invariant subspace of the eigenvalues in the open right half-plane.
* `half_smul_add_inverse_sub_eq_of_commute`, `half_smul_add_inverse_add_eq_of_commute`: the
  identities (9.4.2) and (9.4.3) of [golub2013matrix], in any algebra over a field of characteristic
  not $2$.
* `Matrix.isUnit_newtonSignIterate`, `Matrix.matrixSign_newtonSignIterate`: every Newton iterate
  $S_k$ is nonsingular and has the same sign as $A$.
* `Matrix.norm_newtonSignIterate_sub_le`: $\|S_{k+1} - \operatorname{sign}(A)\|_2 \le \frac12
  \|S_k^{-1}\|_2 \|S_k - \operatorname{sign}(A)\|_2^2$.
* `Matrix.tendsto_newtonSignIterate`: $S_k \to \operatorname{sign}(A)$.

## Proof outline

The convergence proof is that of [golub2013matrix]. Let $S = \operatorname{sign}(A)$ and
$G_k = (S_k - S)(S_k + S)^{-1}$. Then $G_{k+1} = G_k^2$, and $G_0 = g(A)$ for $g(z) = (z -
\operatorname{sign}(\operatorname{Re} z))/(z + \operatorname{sign}(\operatorname{Re} z))$. The
spectral radius of $G_0$ is less than $1$, so the powers of $G_0$ tend to $0$
(`tendsto_pow_of_spectralRadius_lt_one`).

## Implementation notes

* The name is `Matrix.matrixSign`, not `sign`, to avoid a clash with the root `SignType.sign` under
  `open Matrix`.
* `Matrix.matrixSign A` has a value for every $A$. It is the sign function only when no eigenvalue
  of $A$ lies on the imaginary axis, and the theorems assume this.
* The quadratic convergence bound uses the spectral norm of `Matrix.Norms.L2Operator`. Its topology
  is the usual topology of matrices.
* The inverse in Newton's iteration is the Mathlib matrix inverse, which is $0$ at a singular
  matrix.
-/

open Polynomial Filter Topology

/-! ### The algebraic identities (9.4.2) and (9.4.3) -/

section Algebra

variable {K R : Type*} [Field K] [NeZero (2 : K)] [Ring R] [Algebra K R]

/-- Let $K$ be a field of characteristic not $2$, and let $R$ be a $K$-algebra. Let $s \in R$ be a
unit, and let $S \in R$ satisfy $S^2 = 1$ and commute with $s$. Then
$$\tfrac12 (s + s^{-1}) - S = \tfrac12 s^{-1} (s - S)^2.$$
This is (9.4.2) of [golub2013matrix].

The inverse is `Ring.inverse`. -/
theorem half_smul_add_inverse_sub_eq_of_commute {s S : R} (hs : IsUnit s) (hS : S * S = 1)
    (hc : Commute s S) :
    (2 : K)⁻¹ • (s + Ring.inverse s) - S = (2 : K)⁻¹ • (Ring.inverse s * (s - S) ^ 2) := by
  have h1 : Ring.inverse s * s = 1 := Ring.inverse_mul_cancel s hs
  have hcS : Commute (Ring.inverse s) S := hc.ringInverse_left
  have key : Ring.inverse s * (s - S) ^ 2 = s + Ring.inverse s - (2 : K) • S := by
    have e1 : Ring.inverse s * (s - S) ^ 2 = Ring.inverse s * s * s - Ring.inverse s * s * S -
        Ring.inverse s * S * s + Ring.inverse s * (S * S) := by
      noncomm_ring
    rw [e1, h1, hcS.eq, mul_assoc S, h1, hS]
    simp only [one_mul, mul_one, two_smul]
    abel
  rw [key, smul_sub, smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : K)), one_smul]

/-- Let $K$ be a field of characteristic not $2$, and let $R$ be a $K$-algebra. Let $s \in R$ be a
unit, and let $S \in R$ satisfy $S^2 = 1$ and commute with $s$. Then
$$\tfrac12 (s + s^{-1}) + S = \tfrac12 s^{-1} (s + S)^2.$$
This is (9.4.3) of [golub2013matrix].

The inverse is `Ring.inverse`. -/
theorem half_smul_add_inverse_add_eq_of_commute {s S : R} (hs : IsUnit s) (hS : S * S = 1)
    (hc : Commute s S) :
    (2 : K)⁻¹ • (s + Ring.inverse s) + S = (2 : K)⁻¹ • (Ring.inverse s * (s + S) ^ 2) := by
  have h := half_smul_add_inverse_sub_eq_of_commute (K := K) hs
    (show (-S) * (-S) = 1 by rw [neg_mul_neg, hS]) hc.neg_right
  rwa [sub_neg_eq_add, sub_neg_eq_add] at h

end Algebra

/-- Let $\mu \in \mathbb{C}$ with $\operatorname{Re} \mu \neq 0$. Then the function $z \mapsto
\operatorname{sign}(\operatorname{Re} z)$ is constant, with the value
$\operatorname{sign}(\operatorname{Re} \mu)$, on a neighborhood of $\mu$. -/
theorem Complex.sign_re_eventuallyEq {μ : ℂ} (hμ : μ.re ≠ 0) :
    (fun z : ℂ => ((SignType.sign z.re : SignType) : ℂ)) =ᶠ[𝓝 μ]
      fun _ => ((SignType.sign μ.re : SignType) : ℂ) := by
  rcases lt_or_gt_of_ne hμ with h | h
  · filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds h)] with z hz
    rw [sign_neg hz, sign_neg h]
  · filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h)] with z hz
    rw [sign_pos hz, sign_pos h]

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **matrix sign function** of $A \in \mathbb{C}^{n \times n}$:
$$\operatorname{sign}(A) = f(A), \qquad f(z) = \operatorname{sign}(\operatorname{Re} z),$$
in the primary functional calculus `pfc`. This is the sign function of [golub2013matrix],
§9.4.1.

The definition gives a value for every $A$, but this value is the sign function only when no
eigenvalue of $A$ lies on the imaginary axis. The scalar sign is `SignType.sign`, so $f(z) = 0$
when $\operatorname{Re} z = 0$. -/
noncomputable def matrixSign (A : Matrix n n ℂ) : Matrix n n ℂ :=
  pfc (fun z : ℂ => ((SignType.sign z.re : SignType) : ℂ)) A

variable {A : Matrix n n ℂ}

/-- **The spectral form of the sign.** Let $A \in \mathbb{C}^{n \times n}$ have no eigenvalue on the
imaginary axis. Then
$$\operatorname{sign}(A) = \sum_{\operatorname{Re} \lambda > 0} E_\lambda -
  \sum_{\operatorname{Re} \lambda < 0} E_\lambda,$$
where $\lambda$ runs over the distinct eigenvalues of $A$ and $E_\lambda$ is the spectral
idempotent of $A$ at $\lambda$. This is in [golub2013matrix], §9.4.1.

The eigenvalues are the distinct roots of the minimal polynomial of $A$, and $E_\lambda$ is
`spectralIdempotent A λ`. -/
theorem matrixSign_eq_sum (hA : ∀ μ ∈ spectrum ℂ A, μ.re ≠ 0) :
    matrixSign A = ∑ μ ∈ (minpoly ℂ A).roots.toFinset with 0 < μ.re, spectralIdempotent A μ -
      ∑ μ ∈ (minpoly ℂ A).roots.toFinset with μ.re < 0, spectralIdempotent A μ := by
  classical
  rw [matrixSign, pfc_eq_sum_smul_spectralIdempotent_of_eventuallyEq
    (Algebra.IsIntegral.isIntegral _) (IsAlgClosed.splits _)
    (fun μ hμ => Complex.sign_re_eventuallyEq (hA μ (spectrum.mem_of_mem_roots_minpoly hμ)))]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun μ : ℂ => 0 < μ.re), sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [sign_pos (Finset.mem_filter.mp hμ).2, SignType.coe_one, one_smul]
  · rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hne := hA μ (spectrum.mem_of_mem_roots_minpoly (Multiset.mem_toFinset.mp hμ))
    rcases lt_or_gt_of_ne hne with h | h
    · rw [ite_eq_left (not_lt.mpr h.le), ite_eq_left h, sign_neg h, SignType.coe_neg_one,
        neg_one_smul]
    · rw [ite_eq_right (not_not.mpr h), ite_eq_right (not_lt.mpr h.le)]

/-- Let $A \in \mathbb{C}^{n \times n}$ have no eigenvalue on the imaginary axis. Then
$\operatorname{sign}(A)^2 = I$. This is in [golub2013matrix], §9.4.1. -/
theorem matrixSign_sq (hA : ∀ μ ∈ spectrum ℂ A, μ.re ≠ 0) : matrixSign A ^ 2 = 1 := by
  have hev := fun μ (hμ : μ ∈ (minpoly ℂ A).roots) =>
    Complex.sign_re_eventuallyEq (hA μ (spectrum.mem_of_mem_roots_minpoly hμ))
  rw [sq, matrixSign]
  refine pfc_mul_pfc_eq_one (Algebra.IsIntegral.isIntegral _) (IsAlgClosed.splits _)
    (fun μ hμ => contDiffAt_const.congr_of_eventuallyEq (hev μ hμ))
    (fun μ hμ => contDiffAt_const.congr_of_eventuallyEq (hev μ hμ)) fun μ hμ => ?_
  filter_upwards [hev μ hμ] with z hz
  simp only [Pi.mul_apply, hz]
  rcases lt_or_gt_of_ne (hA μ (spectrum.mem_of_mem_roots_minpoly hμ)) with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

/-- Every $A \in \mathbb{C}^{n \times n}$ commutes with $\operatorname{sign}(A)$. -/
theorem commute_matrixSign (A : Matrix n n ℂ) : Commute A (matrixSign A) :=
  commute_pfc A _

/-- Let $P \in \mathbb{C}^{n \times n}$ be nonsingular. Then for every
$A \in \mathbb{C}^{n \times n}$, $\operatorname{sign}(P A P^{-1}) = P \operatorname{sign}(A)
P^{-1}$. -/
theorem matrixSign_conj {P : Matrix n n ℂ} (hP : IsUnit P) (A : Matrix n n ℂ) :
    matrixSign (P * A * P⁻¹) = P * matrixSign A * P⁻¹ :=
  pfc_conj hP _ A

/-- Let $A \in \mathbb{C}^{n \times n}$ have no eigenvalue on the imaginary axis. Then every
eigenvalue of $\operatorname{sign}(A)$ is $-1$ or $1$. -/
theorem spectrum_matrixSign_subset (hA : ∀ μ ∈ spectrum ℂ A, μ.re ≠ 0) :
    spectrum ℂ (matrixSign A) ⊆ {-1, 1} := by
  rw [matrixSign, spectrum_pfc (Algebra.IsIntegral.isIntegral _) (IsAlgClosed.splits _)]
  rintro _ ⟨μ, hμ, rfl⟩
  rcases lt_or_gt_of_ne (hA μ hμ) with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

/-- Let $A \in \mathbb{C}^{n \times n}$ have no eigenvalue on the imaginary axis. Then
**$A + \operatorname{sign}(A)$ is nonsingular**. This is in [golub2013matrix], §9.4.1.

The eigenvalues of $A + \operatorname{sign}(A)$ are the numbers $\lambda +
\operatorname{sign}(\operatorname{Re} \lambda) \neq 0$ for the eigenvalues $\lambda$ of $A$. -/
theorem isUnit_add_matrixSign (hA : ∀ μ ∈ spectrum ℂ A, μ.re ≠ 0) : IsUnit (A + matrixSign A) := by
  have hI : IsIntegral ℂ A := Algebra.IsIntegral.isIntegral _
  have hev := fun μ (hμ : μ ∈ (minpoly ℂ A).roots) =>
    Complex.sign_re_eventuallyEq (hA μ (spectrum.mem_of_mem_roots_minpoly hμ))
  have h : A + matrixSign A = pfc (fun z => z + ((SignType.sign z.re : SignType) : ℂ)) A := by
    rw [show (fun z : ℂ => z + ((SignType.sign z.re : SignType) : ℂ)) =
        (fun z => z) + fun z => ((SignType.sign z.re : SignType) : ℂ) from rfl,
      pfc_add (f := fun z : ℂ => z) (fun μ _ => contDiffAt_id)
        (fun μ hμ => contDiffAt_const.congr_of_eventuallyEq (hev μ hμ)),
      pfc_id hI (IsAlgClosed.splits _), matrixSign]
  rw [h, ← spectrum.zero_notMem_iff ℂ, spectrum_pfc hI (IsAlgClosed.splits _)]
  rintro ⟨μ, hμ, h0⟩
  have hre := congrArg Complex.re h0
  rcases lt_or_gt_of_ne (hA μ hμ) with h | h
  · simp [sign_neg h] at hre
    linarith
  · simp [sign_pos h] at hre
    linarith

/-! ### The Jordan-ordered form and the invariant subspaces -/

section Blocks

variable {l m : Type*} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]

/-- If $f$ is constant, with the value $c$, on a neighborhood of every eigenvalue of $B$, then
$f(B) = cI$. -/
private theorem pfc_eq_algebraMap_of_eventuallyEq {k : Type*} [Fintype k] [DecidableEq k]
    {B : Matrix k k ℂ} {f : ℂ → ℂ} {c : ℂ} (h : ∀ μ ∈ spectrum ℂ B, f =ᶠ[𝓝 μ] fun _ => c) :
    pfc f B = algebraMap ℂ _ c :=
  (pfc_congr_of_eventuallyEq h).trans
    (pfc_const (Algebra.IsIntegral.isIntegral _) (IsAlgClosed.splits _) c)

/-- **The Jordan-ordered form of the sign.** Let $A, X \in \mathbb{C}^{n \times n}$ with $X$
nonsingular, and let $J_1 \in \mathbb{C}^{l \times l}$ and $J_2 \in \mathbb{C}^{m \times m}$,
where the index set of $A$ is identified with the disjoint union of the index sets of $J_1$ and
$J_2$. Suppose that
$$X^{-1} A X = \begin{bmatrix} J_1 & 0 \\ 0 & J_2 \end{bmatrix},$$
that every eigenvalue of $J_1$ has negative real part, and that every eigenvalue of $J_2$ has
positive real part. Then
$$\operatorname{sign}(A) = X \begin{bmatrix} -I & 0 \\ 0 & I \end{bmatrix} X^{-1}.$$
This is in [golub2013matrix], §9.4.1, where $J_1$ and $J_2$ come from the Jordan form of $A$.

The proof uses no Jordan structure of $J_1$ and $J_2$. The identification of the index sets is
the equivalence `e : l ⊕ m ≃ n`, applied with `Matrix.reindex`. -/
theorem matrixSign_conj_fromBlocks (e : l ⊕ m ≃ n) {A X : Matrix n n ℂ} (hX : IsUnit X)
    {J₁ : Matrix l l ℂ} {J₂ : Matrix m m ℂ}
    (h : X⁻¹ * A * X = reindex e e (fromBlocks J₁ 0 0 J₂))
    (h₁ : ∀ μ ∈ spectrum ℂ J₁, μ.re < 0) (h₂ : ∀ μ ∈ spectrum ℂ J₂, 0 < μ.re) :
    matrixSign A = X * reindex e e (fromBlocks (-1) 0 0 1) * X⁻¹ := by
  have hdet := (isUnit_iff_isUnit_det X).mp hX
  have hA : A = X * (X⁻¹ * A * X) * X⁻¹ := by
    simp only [← mul_assoc, mul_nonsing_inv _ hdet, one_mul]
    rw [mul_assoc, mul_nonsing_inv _ hdet, mul_one]
  have e1 : ∀ μ ∈ spectrum ℂ J₁, (fun z : ℂ => ((SignType.sign z.re : SignType) : ℂ)) =ᶠ[𝓝 μ]
      fun _ => -1 := fun μ hμ => by
    have := Complex.sign_re_eventuallyEq (h₁ μ hμ).ne
    rwa [sign_neg (h₁ μ hμ), SignType.coe_neg_one] at this
  have e2 : ∀ μ ∈ spectrum ℂ J₂, (fun z : ℂ => ((SignType.sign z.re : SignType) : ℂ)) =ᶠ[𝓝 μ]
      fun _ => 1 := fun μ hμ => by
    have := Complex.sign_re_eventuallyEq (h₂ μ hμ).ne'
    rwa [sign_pos (h₂ μ hμ), SignType.coe_one] at this
  rw [matrixSign, hA, pfc_conj hX, h, pfc_reindex,
    pfc_fromBlocks_zero (IsAlgClosed.splits _) (IsAlgClosed.splits _),
    pfc_eq_algebraMap_of_eventuallyEq e1, pfc_eq_algebraMap_of_eventuallyEq e2, map_neg, map_one,
    map_one]

/-- **$(I + \operatorname{sign}(A))/2$ is the spectral projector onto the right half-plane.** In the
setting of `Matrix.matrixSign_conj_fromBlocks`, let $X_2$ consist of the columns of $X$ that
belong to $J_2$, and let $Y_2$ consist of the corresponding rows of $X^{-1}$. Then
$$\tfrac12 (I + \operatorname{sign}(A)) = X_2 Y_2,$$
this matrix is idempotent, its range is the span of the columns of $X_2$, and the dimension of
this range is the order of $J_2$. This is in [golub2013matrix], §9.4.1, which writes the rows of
$X^{-1}$ as $Y_2^H$ and the identity as $X_2 Y_2^H = (I + \operatorname{sign}(A))/2$.

$X_2$ is `X.submatrix id (e ∘ Sum.inr)`, and $Y_2$ is `X⁻¹.submatrix (e ∘ Sum.inr) id`. The
range is that of the linear map `Matrix.mulVecLin`, and the order of $J_2$ is `Fintype.card m`. -/
theorem range_one_add_matrixSign (e : l ⊕ m ≃ n) {A X : Matrix n n ℂ} (hX : IsUnit X)
    {J₁ : Matrix l l ℂ} {J₂ : Matrix m m ℂ}
    (h : X⁻¹ * A * X = reindex e e (fromBlocks J₁ 0 0 J₂))
    (h₁ : ∀ μ ∈ spectrum ℂ J₁, μ.re < 0) (h₂ : ∀ μ ∈ spectrum ℂ J₂, 0 < μ.re) :
    (2 : ℂ)⁻¹ • (1 + matrixSign A) =
        X.submatrix id (e ∘ Sum.inr) * X⁻¹.submatrix (e ∘ Sum.inr) id ∧
      IsIdempotentElem ((2 : ℂ)⁻¹ • (1 + matrixSign A)) ∧
      LinearMap.range ((2 : ℂ)⁻¹ • (1 + matrixSign A)).mulVecLin =
        Submodule.span ℂ (Set.range (X.submatrix id (e ∘ Sum.inr)).col) ∧
      Module.finrank ℂ (LinearMap.range ((2 : ℂ)⁻¹ • (1 + matrixSign A)).mulVecLin) =
        Fintype.card m := by
  have hdet := (isUnit_iff_isUnit_det X).mp hX
  set X₂ := X.submatrix id (e ∘ Sum.inr)
  set Y₂ := X⁻¹.submatrix (e ∘ Sum.inr) id
  have hinj : Function.Injective (e ∘ Sum.inr : m → n) := e.injective.comp Sum.inr_injective
  have hYX : Y₂ * X₂ = 1 := by
    change X⁻¹.submatrix (e ∘ Sum.inr) id * X.submatrix id (e ∘ Sum.inr) = 1
    rw [← submatrix_mul X⁻¹ X (e ∘ Sum.inr) id (e ∘ Sum.inr) Function.bijective_id,
      nonsing_inv_mul _ hdet, submatrix_one _ hinj]
  have hP : (2 : ℂ)⁻¹ • (1 + matrixSign A) = X₂ * Y₂ := by
    rw [matrixSign_conj_fromBlocks e hX h h₁ h₂]
    ext i j
    have h1 : (1 : Matrix n n ℂ) i j = ∑ x : l ⊕ m, X i (e x) * X⁻¹ (e x) j := by
      rw [← mul_nonsing_inv X hdet, Matrix.mul_apply, ← e.sum_comp]
    simp only [Matrix.smul_apply, Matrix.add_apply, h1, Matrix.mul_apply, reindex_apply,
      submatrix_apply, X₂, Y₂, Function.comp_apply, id]
    simp only [← e.sum_comp, e.symm_apply_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
    simp only [Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply]
    simp only [mul_ite, mul_one, mul_zero, mul_neg, neg_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
      add_zero, zero_add, Finset.sum_neg_distrib, smul_eq_mul]
    ring
  refine ⟨hP, ?_, ?_, ?_⟩
  · rw [IsIdempotentElem, hP, Matrix.mul_assoc, ← Matrix.mul_assoc Y₂, hYX, Matrix.one_mul]
  · have hsurj : LinearMap.range Y₂.mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro v
      exact ⟨X₂ *ᵥ v, by rw [mulVecLin_apply, mulVec_mulVec, hYX, one_mulVec]⟩
    rw [hP, mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hsurj, range_mulVecLin]
  · have hinjX : Function.Injective X₂.mulVecLin := fun v w hvw => by
      have := congrArg Y₂.mulVecLin hvw
      simpa [mulVecLin_apply, mulVec_mulVec, hYX] using this
    rw [hP, mulVecLin_mul, LinearMap.range_comp_of_range_eq_top, LinearMap.finrank_range_of_inj
      hinjX, Module.finrank_fintype_fun_eq_card]
    rw [LinearMap.range_eq_top]
    intro v
    exact ⟨X₂ *ᵥ v, by rw [mulVecLin_apply, mulVec_mulVec, hYX, one_mulVec]⟩

end Blocks

/-! ### Newton's iteration -/

/-- **Newton's iteration for the sign**: for $A \in \mathbb{C}^{n \times n}$,
$$S_0 = A, \qquad S_{k+1} = \tfrac12 (S_k + S_k^{-1}).$$
This is (9.4.1) of [golub2013matrix].

The inverse is the Mathlib matrix inverse, which is $0$ at a singular matrix. If $A$ has no
eigenvalue on the imaginary axis, then every $S_k$ is nonsingular
(`Matrix.isUnit_newtonSignIterate`). -/
noncomputable def newtonSignIterate (A : Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => A
  | k + 1 => (2 : ℂ)⁻¹ • (newtonSignIterate A k + (newtonSignIterate A k)⁻¹)

/-- Newton's sign iteration starts at $S_0 = A$. -/
@[simp]
theorem newtonSignIterate_zero (A : Matrix n n ℂ) : newtonSignIterate A 0 = A := rfl

/-- Newton's sign iteration satisfies $S_{k+1} = (S_k + S_k^{-1})/2$. -/
theorem newtonSignIterate_succ (A : Matrix n n ℂ) (k : ℕ) :
    newtonSignIterate A (k + 1) =
      (2 : ℂ)⁻¹ • (newtonSignIterate A k + (newtonSignIterate A k)⁻¹) := rfl

/-- The scalar Newton iterates $r_0(z) = z$ and $r_{k+1}(z) = (r_k(z) + 1/r_k(z))/2$. -/
private noncomputable def signFun : ℕ → ℂ → ℂ
  | 0 => fun z => z
  | k + 1 => fun z => (2 : ℂ)⁻¹ * (signFun k z + (signFun k z)⁻¹)

/-- For $w \in \mathbb{C}$, $\operatorname{Re}((w + w^{-1})/2) = \frac{\operatorname{Re} w}{2} (1 +
|w|^{-2})$, which has the sign of $\operatorname{Re} w$.
-/
private theorem re_half_add_inv (w : ℂ) :
    ((2 : ℂ)⁻¹ * (w + w⁻¹)).re = w.re / 2 * (1 + (Complex.normSq w)⁻¹) := by
  have h2 : ((2 : ℂ)⁻¹).re = 2⁻¹ := by norm_num
  have h2' : ((2 : ℂ)⁻¹).im = 0 := by norm_num
  rw [Complex.mul_re, h2, h2', Complex.add_re, Complex.inv_re]
  ring

private theorem signFun_spec (k : ℕ) {z : ℂ} (hz : z.re ≠ 0) :
    ContDiffAt ℂ ⊤ (signFun k) z ∧ (0 < (signFun k z).re ↔ 0 < z.re) ∧
      ((signFun k z).re < 0 ↔ z.re < 0) := by
  induction k with
  | zero => exact ⟨contDiffAt_id, Iff.rfl, Iff.rfl⟩
  | succ k ih =>
    obtain ⟨hd, hp, hn⟩ := ih
    have hre : (signFun k z).re ≠ 0 := by
      rcases lt_or_gt_of_ne hz with h | h
      · exact (hn.mpr h).ne
      · exact (hp.mpr h).ne'
    have hne : signFun k z ≠ 0 := fun h => hre (by rw [h, Complex.zero_re])
    have hsq : 0 < 1 + (Complex.normSq (signFun k z))⁻¹ := by
      have := Complex.normSq_nonneg (signFun k z)
      positivity
    refine ⟨contDiffAt_const.mul (hd.add (hd.inv hne)), ?_, ?_⟩
    · change 0 < ((2 : ℂ)⁻¹ * (signFun k z + (signFun k z)⁻¹)).re ↔ _
      rw [re_half_add_inv, ← hp]
      constructor
      · intro h
        by_contra h'
        have : (signFun k z).re / 2 * (1 + (Complex.normSq (signFun k z))⁻¹) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp h']) hsq.le
        linarith
      · intro h
        positivity
    · change ((2 : ℂ)⁻¹ * (signFun k z + (signFun k z)⁻¹)).re < 0 ↔ _
      rw [re_half_add_inv, ← hn]
      constructor
      · intro h
        by_contra h'
        have : 0 ≤ (signFun k z).re / 2 * (1 + (Complex.normSq (signFun k z))⁻¹) :=
          mul_nonneg (by linarith [not_lt.mp h']) hsq.le
        linarith
      · intro h
        exact mul_neg_of_neg_of_pos (by linarith) hsq

private theorem signFun_re_ne_zero (k : ℕ) {z : ℂ} (hz : z.re ≠ 0) : (signFun k z).re ≠ 0 := by
  have := signFun_spec k hz
  rcases lt_or_gt_of_ne hz with h | h
  · exact (this.2.2.mpr h).ne
  · exact (this.2.1.mpr h).ne'

private theorem signFun_ne_zero (k : ℕ) {z : ℂ} (hz : z.re ≠ 0) : signFun k z ≠ 0 :=
  fun h => signFun_re_ne_zero k hz (by rw [h, Complex.zero_re])

/-- If $f$ and $g$ agree off the imaginary axis and $A$ has no eigenvalue on the imaginary axis,
then $f(A) = g(A)$. -/
private theorem pfc_congr_of_re_ne_zero {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, μ.re ≠ 0)
    {f g : ℂ → ℂ} (h : ∀ z : ℂ, z.re ≠ 0 → f z = g z) : pfc f A = pfc g A :=
  pfc_congr_of_eqOn (isOpen_ne_fun Complex.continuous_re continuous_const) hA h

/-- If $A$ has no eigenvalue on the imaginary axis, then $S_k = r_k(A)$ in the primary functional
calculus, so $S_k$ is a rational function of $A$. -/
private theorem newtonSignIterate_eq_pfc {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, μ.re ≠ 0)
    (k : ℕ) : newtonSignIterate A k = pfc (signFun k) A := by
  have hI : IsIntegral ℂ A := Algebra.IsIntegral.isIntegral _
  have hsmooth : ∀ k, ∀ μ ∈ (minpoly ℂ A).roots,
      ContDiffAt ℂ ((minpoly ℂ A).rootMultiplicity μ - 1 : ℕ) (signFun k) μ := fun k μ hμ =>
    (signFun_spec k (hA μ (spectrum.mem_of_mem_roots_minpoly hμ))).1.of_le le_top
  have hne : ∀ k, ∀ μ ∈ (minpoly ℂ A).roots, signFun k μ ≠ 0 := fun k μ hμ =>
    signFun_ne_zero k (hA μ (spectrum.mem_of_mem_roots_minpoly hμ))
  induction k with
  | zero => exact (pfc_id hI (IsAlgClosed.splits _)).symm
  | succ k ih =>
    have hinv := pfc_inv hI (IsAlgClosed.splits _) (hsmooth k) (hne k)
    rw [newtonSignIterate_succ, ih, nonsing_inv_eq_ringInverse, ← hinv.2,
      ← pfc_add (f := signFun k) (g := fun z => (signFun k z)⁻¹) (hsmooth k)
        fun μ hμ => (hsmooth k μ hμ).inv (hne k μ hμ), ← pfc_const_smul]
    rfl

/-- **The Newton iterates are nonsingular.** Let $A \in \mathbb{C}^{n \times n}$ have no eigenvalue
on the imaginary axis. Then for every $k$, the Newton sign iterate $S_k$ is nonsingular and has
no eigenvalue on the imaginary axis. So the iteration is well defined. This is in
[golub2013matrix], §9.4.1.

The proof shows that $S_k = r_k(A)$ in the primary functional calculus, for a rational function
$r_k$. -/
theorem isUnit_newtonSignIterate {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, μ.re ≠ 0) (k : ℕ) :
    IsUnit (newtonSignIterate A k) ∧ ∀ μ ∈ spectrum ℂ (newtonSignIterate A k), μ.re ≠ 0 := by
  have hI : IsIntegral ℂ A := Algebra.IsIntegral.isIntegral _
  rw [newtonSignIterate_eq_pfc hA, ← spectrum.zero_notMem_iff ℂ,
    spectrum_pfc hI (IsAlgClosed.splits _)]
  refine ⟨?_, ?_⟩
  · rintro ⟨μ, hμ, h0⟩
    exact signFun_re_ne_zero k (hA μ hμ) (by rw [h0, Complex.zero_re])
  · rintro _ ⟨μ, hμ, rfl⟩
    exact signFun_re_ne_zero k (hA μ hμ)

/-- **The Newton iterates have the sign of $A$.** Let $A \in \mathbb{C}^{n \times n}$ have no
eigenvalue on the imaginary axis. Then for every $k$, $\operatorname{sign}(S_k) =
\operatorname{sign}(A)$. This is in [golub2013matrix], §9.4.1.

The proof uses that the map $z \mapsto (z + 1/z)/2$ preserves the sign of the real part. -/
theorem matrixSign_newtonSignIterate {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, μ.re ≠ 0)
    (k : ℕ) : matrixSign (newtonSignIterate A k) = matrixSign A := by
  have hI : IsIntegral ℂ A := Algebra.IsIntegral.isIntegral _
  rw [newtonSignIterate_eq_pfc hA, matrixSign, matrixSign,
    ← pfc_comp hI (IsAlgClosed.splits _) (fun μ hμ =>
      (signFun_spec k (hA μ (spectrum.mem_of_mem_roots_minpoly hμ))).1.of_le le_top) fun μ hμ =>
      contDiffAt_const.congr_of_eventuallyEq
        (Complex.sign_re_eventuallyEq
          (signFun_re_ne_zero k (hA μ (spectrum.mem_of_mem_roots_minpoly hμ))))]
  refine pfc_congr_of_re_ne_zero hA fun z hz => ?_
  have := signFun_spec k hz
  rcases lt_or_gt_of_ne hz with h | h
  · simp [Function.comp_apply, sign_neg h, sign_neg (this.2.2.mpr h)]
  · simp [Function.comp_apply, sign_pos h, sign_pos (this.2.1.mpr h)]

open scoped Matrix.Norms.L2Operator in
/-- **Quadratic convergence of Newton's sign iteration.** Let $A \in \mathbb{C}^{n \times n}$ have
no eigenvalue on the imaginary axis. Then for every $k$, in the spectral norm,
$$\|S_{k+1} - \operatorname{sign}(A)\|_2
  \le \tfrac12 \|S_k^{-1}\|_2\, \|S_k - \operatorname{sign}(A)\|_2^2.$$
This is in [golub2013matrix], §9.4.1, and follows from (9.4.2). -/
theorem norm_newtonSignIterate_sub_le {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, μ.re ≠ 0)
    (k : ℕ) :
    ‖newtonSignIterate A (k + 1) - matrixSign A‖ ≤
      2⁻¹ * ‖(newtonSignIterate A k)⁻¹‖ * ‖newtonSignIterate A k - matrixSign A‖ ^ 2 := by
  have hS : matrixSign A * matrixSign A = 1 := by rw [← sq, matrixSign_sq hA]
  have hc : Commute (newtonSignIterate A k) (matrixSign A) := by
    rw [newtonSignIterate_eq_pfc hA, matrixSign]
    exact commute_pfc_pfc A _ _
  have h := half_smul_add_inverse_sub_eq_of_commute (K := ℂ) (isUnit_newtonSignIterate hA k).1 hS hc
  rw [newtonSignIterate_succ, nonsing_inv_eq_ringInverse, h, norm_smul]
  have h2 : ‖(2 : ℂ)⁻¹‖ = 2⁻¹ := by norm_num
  rw [h2, mul_assoc]
  gcongr
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le' _ two_pos) (norm_nonneg _))

/-- Every $A \in \mathbb{C}^{n \times n}$ commutes with its Newton sign iterates $S_k$. -/
theorem commute_newtonSignIterate (A : Matrix n n ℂ) (k : ℕ) :
    Commute A (newtonSignIterate A k) := by
  induction k with
  | zero => exact Commute.refl A
  | succ k ih => exact (ih.add_right (commute_nonsing_inv_right ih)).smul_right _

/-- Let $A \in \mathbb{C}^{n \times n}$ have all its eigenvalues in the open right half-plane. Then
$\operatorname{sign}(A) = I$. -/
theorem matrixSign_eq_one_of_re_pos {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, 0 < μ.re) :
    matrixSign A = 1 := by
  rw [matrixSign, pfc_eq_algebraMap_of_eventuallyEq (c := 1) fun μ hμ => ?_, map_one]
  have := Complex.sign_re_eventuallyEq (hA μ hμ).ne'
  rwa [sign_pos (hA μ hμ), SignType.coe_one] at this

/-! ### Convergence of Newton's iteration -/

/-- The function $g(z) = (z - \operatorname{sign}(\operatorname{Re} z))/(z +
\operatorname{sign}(\operatorname{Re} z))$ of [golub2013matrix], §9.4.1. -/
private noncomputable def contraction (z : ℂ) : ℂ :=
  (z - ((SignType.sign z.re : SignType) : ℂ)) / (z + ((SignType.sign z.re : SignType) : ℂ))

private theorem sign_cases {z : ℂ} (hz : z.re ≠ 0) :
    (0 < z.re ∧ ((SignType.sign z.re : SignType) : ℂ) = 1) ∨
      (z.re < 0 ∧ ((SignType.sign z.re : SignType) : ℂ) = -1) := by
  rcases lt_or_gt_of_ne hz with h | h
  · exact Or.inr ⟨h, by simp [sign_neg h]⟩
  · exact Or.inl ⟨h, by simp [sign_pos h]⟩

private theorem add_sign_ne_zero {z : ℂ} (hz : z.re ≠ 0) :
    z + ((SignType.sign z.re : SignType) : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rcases sign_cases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at this <;> simp at this <;> linarith

private theorem norm_contraction_lt_one {z : ℂ} (hz : z.re ≠ 0) : ‖contraction z‖ < 1 := by
  have hne := add_sign_ne_zero hz
  rw [contraction, norm_div, div_lt_one (norm_pos_iff.mpr hne), ← sq_lt_sq₀ (norm_nonneg _)
    (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply]
  rcases sign_cases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> simp <;> nlinarith

private theorem contDiffAt_contraction {μ : ℂ} (hμ : μ.re ≠ 0) :
    ContDiffAt ℂ ⊤ contraction μ := by
  have hev := Complex.sign_re_eventuallyEq hμ
  have hne := add_sign_ne_zero hμ
  refine ContDiffAt.congr_of_eventuallyEq (f := fun z =>
    (z - ((SignType.sign μ.re : SignType) : ℂ)) / (z + ((SignType.sign μ.re : SignType) : ℂ)))
    ((contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.add contDiffAt_const) hne) ?_
  filter_upwards [hev] with z hz
  simp only [contraction, hz]

/-- Off the imaginary axis, the scalar Newton iterates have the closed form $r_k(z) =
\operatorname{sign}(\operatorname{Re} z)\, (1 + g(z)^{2^k}) (1 - g(z)^{2^k})^{-1}$. -/
private theorem signFun_eq (k : ℕ) {z : ℂ} (hz : z.re ≠ 0) :
    signFun k z = ((SignType.sign z.re : SignType) : ℂ) * (1 + contraction z ^ 2 ^ k) *
      (1 - contraction z ^ 2 ^ k)⁻¹ := by
  have hg := norm_contraction_lt_one hz
  have hq : ∀ N : ℕ, 0 < N → 1 - contraction z ^ N ≠ 0 ∧ 1 + contraction z ^ N ≠ 0 :=
    fun N hN => by
      have h : ‖contraction z ^ N‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hg hN.ne'
      refine ⟨fun h0 => ?_, fun h0 => ?_⟩
      · have h1 : contraction z ^ N = 1 := by linear_combination -h0
        rw [h1, norm_one] at h
        exact lt_irrefl _ h
      · have h1 : contraction z ^ N = -1 := by linear_combination h0
        rw [h1, norm_neg, norm_one] at h
        exact lt_irrefl _ h
  have hne := add_sign_ne_zero hz
  induction k with
  | zero =>
    obtain ⟨h1, h2⟩ := hq 1 one_pos
    rw [pow_zero, pow_one] at *
    change z = _
    rw [contraction] at h1 h2 ⊢
    rcases sign_cases hz with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs] at hne h1 h2 ⊢ <;>
      field_simp <;> ring_nf
  | succ k ih =>
    obtain ⟨h1, h2⟩ := hq (2 ^ k) (by positivity)
    obtain ⟨h3, h4⟩ := hq (2 ^ (k + 1)) (by positivity)
    change (2 : ℂ)⁻¹ * (signFun k z + (signFun k z)⁻¹) = _
    rw [ih, pow_succ, pow_mul]
    rw [pow_succ, pow_mul] at h3 h4
    set q := contraction z ^ 2 ^ k
    rcases sign_cases hz with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs] <;> field_simp <;> ring

/-- **Convergence of Newton's sign iteration.** Let $A \in \mathbb{C}^{n \times n}$ have no
eigenvalue on the imaginary axis. Then $S_k \to \operatorname{sign}(A)$ as $k \to \infty$. This
is in [golub2013matrix], §9.4.1.

Let $G = g(A)$ for $g(z) = (z - \operatorname{sign}(\operatorname{Re} z))/(z +
\operatorname{sign}(\operatorname{Re} z))$. The spectral radius of $G$ is less than $1$, and the
iterates are $S_k = \operatorname{sign}(A) (I + G^{2^k}) (I - G^{2^k})^{-1}$. -/
theorem tendsto_newtonSignIterate {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, μ.re ≠ 0) :
    Tendsto (newtonSignIterate A) atTop (𝓝 (matrixSign A)) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact tendsto_const_nhds.congr fun k => Subsingleton.elim _ _
  have hI : IsIntegral ℂ A := Algebra.IsIntegral.isIntegral _
  have hs := IsAlgClosed.splits (minpoly ℂ A)
  have hsp : ∀ μ ∈ (minpoly ℂ A).roots, μ.re ≠ 0 := fun μ hμ =>
    hA μ (spectrum.mem_of_mem_roots_minpoly hμ)
  set G := pfc contraction A
  set S := matrixSign A
  have hGpow : ∀ N : ℕ, pfc (fun z => contraction z ^ N) A = G ^ N := fun N => by
    have := pfc_comp hI hs (f := contraction) (g := fun w => w ^ N)
      (fun μ hμ => (contDiffAt_contraction (hsp μ hμ)).of_le le_top)
      (fun μ hμ => (contDiff_id.pow N).contDiffAt)
    rw [show (fun w : ℂ => w ^ N) ∘ contraction = fun z => contraction z ^ N from rfl] at this
    rw [this, pfc_pow (Algebra.IsIntegral.isIntegral _) (IsAlgClosed.splits _)]
  have hpowsm : ∀ N : ℕ, ∀ μ ∈ (minpoly ℂ A).roots, ContDiffAt ℂ ⊤ (fun z => contraction z ^ N) μ :=
    fun N μ hμ => (contDiffAt_contraction (hsp μ hμ)).pow N
  have hSk : ∀ k, newtonSignIterate A k = S * (1 + G ^ 2 ^ k) * Ring.inverse (1 - G ^ 2 ^ k) := by
    intro k
    have hg : ∀ μ ∈ (minpoly ℂ A).roots, 1 - contraction μ ^ 2 ^ k ≠ 0 := fun μ hμ h0 => by
      have h := norm_contraction_lt_one (hsp μ hμ)
      rw [sub_eq_zero] at h0
      have : ‖contraction μ ^ 2 ^ k‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h (by positivity)
      rw [← h0, norm_one] at this
      exact lt_irrefl _ this
    have hsm1 : ∀ μ ∈ (minpoly ℂ A).roots, ContDiffAt ℂ ⊤ (fun z => 1 - contraction z ^ 2 ^ k) μ :=
      fun μ hμ => contDiffAt_const.sub (hpowsm _ μ hμ)
    have hsm2 : ∀ μ ∈ (minpoly ℂ A).roots, ContDiffAt ℂ ⊤ (fun z => 1 + contraction z ^ 2 ^ k) μ :=
      fun μ hμ => contDiffAt_const.add (hpowsm _ μ hμ)
    have hsgn : ∀ μ ∈ (minpoly ℂ A).roots,
        ContDiffAt ℂ ⊤ (fun z => ((SignType.sign z.re : SignType) : ℂ)) μ := fun μ hμ =>
      contDiffAt_const.congr_of_eventuallyEq (Complex.sign_re_eventuallyEq (hsp μ hμ))
    have hinv := pfc_inv hI hs (fun μ hμ => (hsm1 μ hμ).of_le le_top) hg
    rw [newtonSignIterate_eq_pfc hA, pfc_congr_of_re_ne_zero hA fun z hz => signFun_eq k hz]
    rw [show (fun z => ((SignType.sign z.re : SignType) : ℂ) * (1 + contraction z ^ 2 ^ k) *
        (1 - contraction z ^ 2 ^ k)⁻¹) = ((fun z => ((SignType.sign z.re : SignType) : ℂ)) *
          fun z => 1 + contraction z ^ 2 ^ k) * fun z => (1 - contraction z ^ 2 ^ k)⁻¹ from rfl,
      pfc_mul (f := (fun z : ℂ => ((SignType.sign z.re : SignType) : ℂ)) *
          fun z => 1 + contraction z ^ 2 ^ k) (g := fun z => (1 - contraction z ^ 2 ^ k)⁻¹) hI hs
        (fun μ hμ => ((hsgn μ hμ).mul (hsm2 μ hμ)).of_le le_top)
        (fun μ hμ => ((hsm1 μ hμ).inv (hg μ hμ)).of_le le_top),
      pfc_mul (f := fun z : ℂ => ((SignType.sign z.re : SignType) : ℂ))
        (g := fun z => 1 + contraction z ^ 2 ^ k) hI hs (fun μ hμ => (hsgn μ hμ).of_le le_top)
        (fun μ hμ => (hsm2 μ hμ).of_le le_top), hinv.2]
    rw [show (fun z => 1 + contraction z ^ 2 ^ k) = (fun _ => (1 : ℂ)) + fun z =>
        contraction z ^ 2 ^ k from rfl, show (fun z => 1 - contraction z ^ 2 ^ k) =
        (fun _ => (1 : ℂ)) - fun z => contraction z ^ 2 ^ k from rfl,
      pfc_add (f := fun _ => (1 : ℂ)) (g := fun z => contraction z ^ 2 ^ k)
        (fun μ _ => contDiffAt_const) (fun μ hμ => (hpowsm _ μ hμ).of_le le_top),
      pfc_sub (f := fun _ => (1 : ℂ)) (g := fun z => contraction z ^ 2 ^ k)
        (fun μ _ => contDiffAt_const) (fun μ hμ => (hpowsm _ μ hμ).of_le le_top),
      pfc_const hI hs, hGpow, map_one]
    rfl
  -- the powers of `G` tend to `0`
  let := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := n)
  let := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := n)
  have hρ : spectralRadius ℂ G < 1 := by
    have hne : (spectrum ℂ G).Nonempty := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ G
    obtain ⟨k, hk, hkr⟩ := exists_eNorm_spectrum_eq_spectralRadius_of_nonempty hne
    rw [← hkr]
    rw [spectrum_pfc hI hs] at hk
    obtain ⟨μ, hμ, rfl⟩ := hk
    rw [← ofReal_norm]
    exact ENNReal.ofReal_lt_one.mpr (norm_contraction_lt_one (hA μ hμ))
  have hG : Tendsto (fun k : ℕ => G ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_of_spectralRadius_lt_one hρ).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hinv : Tendsto (fun k : ℕ => Ring.inverse (1 - G ^ 2 ^ k)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => 1 - G ^ 2 ^ k) atTop
        (𝓝 ((1 : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) := by
      simpa using tendsto_const_nhds.sub hG
    have := (NormedRing.inverse_continuousAt (1 : (Matrix n n ℂ)ˣ)).tendsto.comp h1
    simpa [Function.comp_def] using this
  have hlim : Tendsto (fun k : ℕ => S * ((1 + G ^ 2 ^ k) * Ring.inverse (1 - G ^ 2 ^ k))) atTop
      (𝓝 (S * ((1 + 0) * 1))) := tendsto_const_nhds.mul ((tendsto_const_nhds.add hG).mul hinv)
  rw [add_zero, mul_one, mul_one] at hlim
  refine hlim.congr fun k => ?_
  rw [hSk, mul_assoc]

end Matrix
