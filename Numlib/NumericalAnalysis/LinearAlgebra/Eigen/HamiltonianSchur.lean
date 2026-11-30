/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Numlib.NumericalAnalysis.LinearAlgebra.Eigen.PowerMethod
import Numlib.LinearAlgebra.Matrix.Complexify
import Numlib.LinearAlgebra.Matrix.Spectrum.Hamiltonian
import Numlib.LinearAlgebra.Matrix.OrthogonalTransform.PlaneRotation
import Numlib.LinearAlgebra.Matrix.Decomposition.QR
import Numlib.LinearAlgebra.Matrix.Decomposition.RealSchur
import Numlib.LinearAlgebra.Matrix.Spectrum.Sylvester

/-!
# Hamiltonian eigenvalue problems

This file develops the eigenvalue theory of Hamiltonian and skew-Hamiltonian matrices, following
§7.8.1 of [golub2013matrix] and Paige and Van Loan (1981). Matrices are real and act on
$\mathbb{R}^{2n}$, and $J = \begin{bmatrix} 0 & -I \\ I & 0 \end{bmatrix}$. A matrix $M$ is
**Hamiltonian** if $J M J^T = -M^T$, **skew-Hamiltonian** if $J N J^T = N^T$, and **orthogonal
symplectic** if it is orthogonal and $S^T J S = J$. The file proves the eigenvalue pairings
$\lambda \leftrightarrow -\lambda$ of a Hamiltonian matrix and
$\lambda \leftrightarrow \lambda^{-1}$ of a symplectic matrix, builds orthogonal symplectic
transformations, and proves that the stable invariant subspace of a Hamiltonian matrix is isotropic.

From these facts it obtains the real Hamiltonian–Schur form (7.8.1): a Hamiltonian $M$ without
eigenvalues on the imaginary axis has an orthogonal symplectic $Q$ with
$$Q^T M Q = \begin{bmatrix} T & R \\ 0 & -T^T \end{bmatrix},$$
where $T$ is upper quasi-triangular with eigenvalues of negative real part. It derives the solution
of the algebraic Riccati equation (7.8.2) from this form, and the condensed forms (7.8.3) and
(7.8.4) of Paige and Van Loan (1981) and Van Loan (1984).

## Main results

* `Matrix.IsHamiltonian.charpoly_comp_neg`: the characteristic polynomial of a Hamiltonian matrix is
  even, $\chi_M(-X) = \chi_M(X)$, so the pairing $\lambda \leftrightarrow -\lambda$ holds with
  multiplicities.
* `Matrix.IsHamiltonian.neg_mem_spectrum`: if $\lambda$ is an eigenvalue of a real Hamiltonian
  matrix, so is $-\lambda$.
* `Matrix.inv_mem_spectrum_of_mem_symplecticGroup`: the eigenvalues of a real symplectic matrix are
  nonzero, and if $\lambda$ is one, so is $\lambda^{-1}$.
* `Matrix.fromBlocks_diagonal_mem_orthoSymplecticGroup`: $\operatorname{diag}(P, P)$ is orthogonal
  symplectic for an orthogonal $P$.
* `Matrix.planeRotation_inl_inr_mem_orthoSymplecticGroup`: a plane rotation in the coordinates $i$
  and $n + i$ is orthogonal symplectic.
* `Matrix.exists_orthogonalSymplectic_mulVec_eq`: an orthogonal symplectic $Q$ maps any $x$ to
  $\|x\|_2 e_{i_0}$.
* `Matrix.IsHamiltonian.isotropic_of_mul_eq_mul_of_stable`: if $M X_0 = X_0 T_1$ with $T_1$ stable,
  then $X_0^T J X_0 = 0$.
* `Matrix.riccati_of_hamiltonianSchur`: from a Hamiltonian–Schur decomposition with nonsingular
  $Q_1$, the matrix $X = Q_2 Q_1^{-1}$ is symmetric and solves the algebraic Riccati equation
  (7.8.2).
* `Matrix.exists_orthogonalSymplectic_hamiltonianSchur`: the real Hamiltonian–Schur form (7.8.1).
* `Matrix.exists_orthogonalSymplectic_condensed`: a Hamiltonian or skew-Hamiltonian $M$ has an
  orthogonal symplectic $U$ such that the $(1,1)$ block of $U^T M U$ is upper Hessenberg and the
  $(2,1)$ block is diagonal.
* `Matrix.IsHamiltonian.exists_orthogonalSymplectic_paigeVanLoan`: the Paige–Van Loan form (7.8.3).
* `Matrix.IsSkewHamiltonian.exists_orthogonalSymplectic_hessenberg`: the skew-Hamiltonian Hessenberg
  form (7.8.4).
* `Matrix.IsSkewHamiltonian.exists_orthogonalSymplectic_schur`: the real skew-Hamiltonian Schur
  form.

## Proof outline

The isotropy lemma is the key step of the Hamiltonian–Schur form. It is proved in the
invariant-subspace form of Paige and Van Loan (1981), not by the deflation sketch of
[golub2013matrix]: $W = X_0^T J X_0$ solves the Sylvester equation $T_1^T W + W T_1 = 0$, whose
coefficients have spectra in opposite open half-planes, so $W = 0$.

For the Hamiltonian–Schur form, the complexified stable and unstable spectral subspaces of $M$ are
complementary (`Module.End.isCompl_spectralSubspace`) and closed under complex conjugation
(`Matrix.star_mem_spectralSubspace_complexify`). So their real points span $\mathbb{R}^{2n}$. Each
is isotropic, by the isotropy lemma applied to $M$ and to $-M$, so neither has dimension greater
than $n$. Hence the real stable invariant subspace has dimension $n$. An orthonormal basis
$\begin{bmatrix} Q_1 \\ -Q_2 \end{bmatrix}$ of it completes to the orthogonal symplectic matrix
$\begin{bmatrix} Q_1 & Q_2 \\ -Q_2 & Q_1 \end{bmatrix}$, and the real Schur form $U$ of the stable
block (`Matrix.exists_orthogonal_conj_isQuasiUpperTriangular`), applied as
$\operatorname{diag}(U, U)$, completes the proof.

The condensed form comes from a sweep over the columns. Each column is reduced by the
Householder–Givens–Householder transformation of a vector on the trailing coordinates. The proof is
an induction on the number of trailing coordinates, and the transformations fix the leading pair of
coordinates.

## Implementation notes

* Matrices on $\mathbb{R}^{2n}$ are indexed by `l ⊕ l`, or by `Fin n ⊕ Fin n` where the proof needs
  an order. The coordinate $n + i$ is `Sum.inr i`, and the block $(i, j)$ of a block matrix is
  `Matrix.toBlocks₁₁` and so on.
* $J$ is Mathlib's `Matrix.J l ℝ = fromBlocks 0 (-1) 1 0`, which is **minus** the matrix $J =
  \begin{bmatrix} 0 & I \\ -I & 0 \end{bmatrix}$ of [golub2013matrix]. Every notion used here is
  invariant under $J \mapsto -J$.
* The structures are defined in `Numlib.LinearAlgebra.Matrix.Spectrum.Hamiltonian`:
  `Matrix.IsHamiltonian`, `Matrix.IsSkewHamiltonian`, `Matrix.orthoSymplecticGroup`, and the block
  form of orthogonal symplectic matrices. This file is the eigenvalue theory on top of them. Mathlib
  supplies only `Matrix.J` and `Matrix.symplecticGroup`.
* The spectrum of a real matrix $M$ is the spectrum of its complexification `Matrix.complexify M`.
-/

open Polynomial

namespace Matrix

section Charpoly

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Let $R$ be a commutative ring and $N \in R^{n \times n}$. Then
$$\chi_{-N}(X) = (-1)^n\, \chi_N(-X).$$
-/
theorem charpoly_neg (N : Matrix n n R) :
    (-N).charpoly = (-1) ^ Fintype.card n * N.charpoly.comp (-X) := by
  have h1 : (charmatrix N).map (fun p => p.comp (-X)) = -charmatrix (-N) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [charmatrix_apply_eq, sub_comp]
      ring
    · simp [charmatrix_apply_ne _ _ _ hij]
  have h2 : N.charpoly.comp (-X) = ((charmatrix N).map (fun p => p.comp (-X))).det := by
    rw [charpoly]
    exact RingHom.map_det (compRingHom (-X)) (charmatrix N)
  rw [h2, h1, det_neg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul]
  rfl

end Charpoly

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- The matrix $J$ as a unit of the matrix ring, with inverse $-J$. -/
private def unitJ (R : Type*) [CommRing R] : (Matrix (l ⊕ l) (l ⊕ l) R)ˣ where
  val := J l R
  inv := -J l R
  val_inv := by rw [Matrix.mul_neg, J_squared, neg_neg]
  inv_val := by rw [Matrix.neg_mul, J_squared, neg_neg]

/-- **The eigenvalues of a Hamiltonian matrix pair as $\lambda, -\lambda$, with multiplicities**
(§7.8.1 (3) of [golub2013matrix]). Let $R$ be a commutative ring and let
$M \in R^{2n \times 2n}$ be Hamiltonian. Then
$$\chi_M(-X) = \chi_M(X).$$

The proof uses $M^T = J M J = -(J M J^{-1})$ (`Matrix.IsHamiltonian.transpose_mul_J_eq`), so
$\chi_M = \chi_{M^T} = (-1)^{2n} \chi_M(-X)$. -/
theorem IsHamiltonian.charpoly_comp_neg {R : Type*} [CommRing R]
    {M : Matrix (l ⊕ l) (l ⊕ l) R} (hM : M.IsHamiltonian) : M.charpoly.comp (-X) = M.charpoly := by
  have hT := hM.transpose_mul_J_eq
  have hconj : J l R * M * J l R = -((unitJ R).val * M * (unitJ R).val⁻¹) := by
    change J l R * M * J l R = -(J l R * M * (J l R)⁻¹)
    rw [J_inv, Matrix.mul_neg, neg_neg]
  have h := charpoly_transpose M
  rw [hT, hconj, charpoly_neg, charpoly_units_conj] at h
  have h2 : ((-1 : R[X]) ^ Fintype.card (l ⊕ l)) = 1 := by
    rw [Fintype.card_sum, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [h2, one_mul] at h
  exact h

/-- **§7.8.1 (3)** of [golub2013matrix]. Let $M \in \mathbb{R}^{2n \times 2n}$ be Hamiltonian. If
$\mu \in \mathbb{C}$ is an eigenvalue of $M$, then $-\mu$ is an eigenvalue of $M$. So the
spectrum of $M$ is symmetric about the imaginary axis.

The spectrum is the one of the complexification `Matrix.complexify M`. -/
theorem IsHamiltonian.neg_mem_spectrum {M : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hM : M.IsHamiltonian)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ M.complexify) : -μ ∈ spectrum ℂ M.complexify := by
  rw [mem_spectrum_complexify_iff] at hμ ⊢
  set p := M.charpoly.map (algebraMap ℝ ℂ) with hpdef
  have hp : p.comp (-X) = p := by
    rw [show (-X : ℂ[X]) = (-X : ℝ[X]).map (algebraMap ℝ ℂ) by simp, hpdef,
      ← Polynomial.map_comp, hM.charpoly_comp_neg]
  rw [IsRoot, ← hp, eval_comp]
  simpa using hμ

omit [Fintype l] in
/-- The complexification of the real matrix $J$ is the matrix $J$ over $\mathbb{C}$. -/
private theorem complexify_J : (J l ℝ).complexify = J l ℂ := by
  exact map_J l Complex.ofRealHom

/-- **§7.8.1 (4)** of [golub2013matrix]. Let $S \in \mathbb{R}^{2n \times 2n}$ be symplectic,
$S^T J S = J$. If $\mu \in \mathbb{C}$ is an eigenvalue of $S$, then $\mu \neq 0$ and $\mu^{-1}$
is an eigenvalue of $S$.

The matrix $S^{-1} = J^{-1} S^T J$ is similar to $S^T$, so $S^{-1}$ and $S$ have the same
spectrum, and $S x = \mu x$ gives $S^{-1} x = \mu^{-1} x$. The spectrum is the one of the
complexification `Matrix.complexify S`, and $S$ is a member of `Matrix.symplecticGroup`. -/
theorem inv_mem_spectrum_of_mem_symplecticGroup {S : Matrix (l ⊕ l) (l ⊕ l) ℝ}
    (hS : S ∈ symplecticGroup l ℝ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ S.complexify) :
    μ ≠ 0 ∧ μ⁻¹ ∈ spectrum ℂ S.complexify := by
  set Sc := S.complexify with hSc
  have hinv : S⁻¹ = -J l ℝ * Sᵀ * J l ℝ := SymplecticGroup.inv_eq_symplectic_inv S hS
  have hSu : IsUnit S := (isUnit_iff_isUnit_det S).2 (SymplecticGroup.symplectic_det hS)
  have hScu : IsUnit Sc := by
    rw [isUnit_iff_isUnit_det] at hSu ⊢
    rw [hSc, complexify, show S.map Complex.ofReal = Complex.ofRealHom.mapMatrix S from rfl,
      ← RingHom.map_det]
    exact hSu.map _
  have hinvc : Sc⁻¹ = (unitJ ℂ).val⁻¹ * Scᵀ * (unitJ ℂ).val := by
    change Sc⁻¹ = (J l ℂ)⁻¹ * Scᵀ * J l ℂ
    rw [J_inv, hSc, ← complexify_inv, hinv, complexify_mul, complexify_mul, complexify_neg,
      complexify_transpose, complexify_J]
  have hspec : spectrum ℂ Sc⁻¹ = spectrum ℂ Sc := by
    ext ν
    rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly, hinvc,
      charpoly_units_conj', charpoly_transpose]
  obtain ⟨x, hx0, hx⟩ := (mem_spectrum_iff_exists_mulVec_eq_smul Sc μ).1 hμ
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hx
    have := congrArg (Sc⁻¹ *ᵥ ·) hx
    simp only [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hScu),
      one_mulVec, mulVec_zero] at this
    exact hx0 this
  refine ⟨hμ0, ?_⟩
  rw [← hspec, mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨x, hx0, ?_⟩
  have := congrArg (fun v => μ⁻¹ • (Sc⁻¹ *ᵥ v)) hx
  simp only [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hScu), one_mulVec,
    mulVec_smul, smul_smul, inv_mul_cancel₀ hμ0, one_smul] at this
  rw [← this]

/-- **§7.8.1** of [golub2013matrix]. If $P \in \mathbb{R}^{n \times n}$ is orthogonal, then
$\operatorname{diag}(P, P)$ is orthogonal symplectic. This applies in particular to a
Householder reflector $P$. -/
theorem fromBlocks_diagonal_mem_orthoSymplecticGroup {P : Matrix l l ℝ}
    (hP : P ∈ orthogonalGroup l ℝ) : fromBlocks P 0 0 P ∈ orthoSymplecticGroup l ℝ := by
  have hP' := (mem_orthogonalGroup_iff' l ℝ).1 hP
  have hO : fromBlocks P 0 0 P ∈ orthogonalGroup (l ⊕ l) ℝ := by
    rw [mem_orthogonalGroup_iff', fromBlocks_transpose, fromBlocks_multiply]
    simp [hP', fromBlocks_one]
  refine ⟨hO, (mem_symplecticGroup_iff_commute_J_of_mem_orthogonalGroup hO).2 ?_⟩
  exact (commute_J_iff).2 ⟨P, 0, by simp⟩

/-- **§7.8.1** of [golub2013matrix]. Let $c, s \in \mathbb{R}$ with $c^2 + s^2 = 1$, and let $i$ be
an index. Then the plane rotation with $c$ and $s$ in the coordinates $i$ and $n + i$ is
orthogonal symplectic. This is "a Givens rotation that involves planes $i$ and $i + n$" of the
source.

The rotation has the block form $\begin{bmatrix} Q_1 & Q_2 \\ -Q_2 & Q_1 \end{bmatrix}$, so it
commutes with $J$. The coordinates are `Sum.inl i` and `Sum.inr i`, and the rotation is
`Matrix.planeRotation`. -/
theorem planeRotation_inl_inr_mem_orthoSymplecticGroup (i : l) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) :
    planeRotation (Sum.inl i) (Sum.inr i) c s ∈ orthoSymplecticGroup l ℝ := by
  have hne : (Sum.inl i : l ⊕ l) ≠ Sum.inr i := Sum.inl_ne_inr
  have hO := planeRotation_mem_orthogonalGroup hne hcs
  refine ⟨hO, (mem_symplecticGroup_iff_commute_J_of_mem_orthogonalGroup hO).2 ?_⟩
  refine (commute_J_iff).2 ⟨1 + (c - 1) • single i i 1, (-s) • single i i 1, ?_⟩
  ext (a | a) (b | b) <;> by_cases ha : a = i <;> by_cases hb : b = i <;>
    simp [planeRotation_apply hne, Matrix.one_apply, ha, hb, @eq_comm _ i]

/-- **The stable invariant subspace of a Hamiltonian matrix is isotropic.** Let
$M \in \mathbb{R}^{2n \times 2n}$ be Hamiltonian, let $X_0 \in \mathbb{R}^{2n \times k}$ and
$T_1 \in \mathbb{R}^{k \times k}$ with $M X_0 = X_0 T_1$, and let every eigenvalue of $T_1$ have
negative real part. Then
$$X_0^T J X_0 = 0.$$
This is the key lemma of the real Hamiltonian–Schur form (§7.8.1 of [golub2013matrix]; Paige and
Van Loan, 1981).

The columns of $X_0$ need not be independent. With $n$ independent columns, the column space is
Lagrangian, and `Matrix.exists_orthogonalSymplectic_hamiltonianSchur` uses the lemma in this
way. The matrix $W = X_0^T J X_0$ satisfies $T_1^T W + W T_1 = 0$, since $J M = -M^T J$, and the
Sylvester operator of $T_1^T$ and $-T_1$ is injective because their spectra lie in opposite open
half-planes. -/
theorem IsHamiltonian.isotropic_of_mul_eq_mul_of_stable {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hM : M.IsHamiltonian) {X₀ : Matrix (l ⊕ l) k ℝ}
    {T₁ : Matrix k k ℝ} (hMX : M * X₀ = X₀ * T₁)
    (hT : ∀ μ ∈ spectrum ℂ T₁.complexify, μ.re < 0) : X₀ᵀ * J l ℝ * X₀ = 0 := by
  have hJ := isHamiltonian_iff_J_mul_eq.1 hM
  set W := X₀ᵀ * J l ℝ * X₀ with hWdef
  have h1 : T₁ᵀ * W = X₀ᵀ * Mᵀ * J l ℝ * X₀ := by
    rw [hWdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← hMX, transpose_mul]
  have h2 : W * T₁ = -(X₀ᵀ * Mᵀ * J l ℝ * X₀) := by
    rw [hWdef, Matrix.mul_assoc, ← hMX, Matrix.mul_assoc, ← Matrix.mul_assoc (J l ℝ), hJ]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hsyl : sylvesterMap T₁ᵀ (-T₁) W = 0 := by
    rw [sylvesterMap_apply, Matrix.mul_neg, sub_neg_eq_add, h1, h2, add_neg_cancel]
  have hcop : IsCoprime T₁ᵀ.charpoly (-T₁).charpoly := by
    rw [isCoprime_charpoly_iff_disjoint_spectrum_complexify, complexify_transpose,
      complexify_neg, spectrum_transpose, ← spectrum.neg_eq, Set.disjoint_left]
    intro μ hμ hμ'
    have h3 := hT μ hμ
    have h4 := hT (-μ) (Set.mem_neg.1 hμ')
    rw [Complex.neg_re] at h4
    linarith
  exact sylvesterMap_injective_of_isCoprime hcop (hsyl.trans (map_zero _).symm)

/-- **The algebraic Riccati equation from the Hamiltonian–Schur form** ((7.8.2) of
[golub2013matrix]). Let $A, F, G, T, R, Q_1, Q_2 \in \mathbb{R}^{n \times n}$, let $M =
\begin{bmatrix} A & F \\ G & -A^T \end{bmatrix}$, and let $Q = \begin{bmatrix} Q_1 & Q_2 \\ -Q_2
& Q_1 \end{bmatrix}$ be orthogonal with
$$Q^T M Q = \begin{bmatrix} T & R \\ 0 & -T^T \end{bmatrix}.$$
If $Q_1$ is nonsingular, then $X = Q_2 Q_1^{-1}$ is symmetric,
$$G + X A + A^T X - X F X = 0, \qquad A - F X = Q_1 T Q_1^{-1}.$$

The first block column of $M Q = Q (Q^T M Q)$ reads $M \begin{bmatrix} Q_1 \\ -Q_2
\end{bmatrix} = \begin{bmatrix} Q_1 \\ -Q_2 \end{bmatrix} T$, that is, $M \begin{bmatrix} I \\
-X \end{bmatrix} = \begin{bmatrix} I \\ -X \end{bmatrix} (Q_1 T Q_1^{-1})$. The symmetry of $X$
is the symmetry of $Q_1^T Q_2 = Q_1^T X Q_1$. The source attributes it to
$Q_1^T Q_1 + Q_2^T Q_2 = I$, but it comes from the other orthogonality condition
$(Q_1^T Q_2)^T = Q_1^T Q_2$ (`Matrix.fromBlocks_mem_orthogonalGroup_iff`). The theorem assumes
neither that $F$ and $G$ are symmetric nor that $Q$ is symplectic beyond its block form. -/
theorem riccati_of_hamiltonianSchur {A F G T R Q₁ Q₂ : Matrix l l ℝ}
    (hQ : fromBlocks Q₁ Q₂ (-Q₂) Q₁ ∈ orthogonalGroup (l ⊕ l) ℝ)
    (hS : (fromBlocks Q₁ Q₂ (-Q₂) Q₁)ᵀ * fromBlocks A F G (-Aᵀ) * fromBlocks Q₁ Q₂ (-Q₂) Q₁ =
      fromBlocks T R 0 (-Tᵀ)) (hQ₁ : IsUnit Q₁) :
    (Q₂ * Q₁⁻¹).IsSymm ∧
      G + Q₂ * Q₁⁻¹ * A + Aᵀ * (Q₂ * Q₁⁻¹) - Q₂ * Q₁⁻¹ * F * (Q₂ * Q₁⁻¹) = 0 ∧
      A - F * (Q₂ * Q₁⁻¹) = Q₁ * T * Q₁⁻¹ := by
  have hd : IsUnit Q₁.det := (isUnit_iff_isUnit_det Q₁).1 hQ₁
  have hinv : Q₁ * Q₁⁻¹ = 1 := mul_nonsing_inv Q₁ hd
  set Q := fromBlocks Q₁ Q₂ (-Q₂) Q₁ with hQdef
  have hQQ : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff (l ⊕ l) ℝ).1 hQ
  have hMQ : fromBlocks A F G (-Aᵀ) * Q = Q * fromBlocks T R 0 (-Tᵀ) := by
    rw [← hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]
  rw [hQdef, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hMQ
  obtain ⟨h11, -, h21, -⟩ := hMQ
  have hsym := ((fromBlocks_mem_orthogonalGroup_iff).1 hQ).1
  set X := Q₂ * Q₁⁻¹ with hX
  have hXQ : X * Q₁ = Q₂ := by
    rw [hX, Matrix.mul_assoc, nonsing_inv_mul Q₁ hd, Matrix.mul_one]
  -- the first block row
  have h11' : A * Q₁ - F * Q₂ = Q₁ * T := by
    simpa [Matrix.mul_neg, sub_eq_add_neg] using h11
  have h21' : G * Q₁ + Aᵀ * Q₂ = -(Q₂ * T) := by
    simpa [Matrix.mul_neg, Matrix.neg_mul] using h21
  have hA : A - F * X = Q₁ * T * Q₁⁻¹ := by
    rw [hX, ← h11', Matrix.sub_mul, Matrix.mul_assoc A, hinv, Matrix.mul_one,
      Matrix.mul_assoc F]
  refine ⟨?_, ?_, hA⟩
  · -- symmetry through `Q₁ᵀ X Q₁ = Q₁ᵀ Q₂`
    have hQt : IsUnit Q₁ᵀ.det := by rwa [det_transpose]
    have h1 : Q₁ᵀ * X * Q₁ = Q₁ᵀ * Q₂ := by rw [Matrix.mul_assoc, hXQ]
    have h2 : Q₁ᵀ * Xᵀ * Q₁ = Q₁ᵀ * Q₂ := by
      have := congrArg transpose h1
      rw [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at this
      rw [this, hsym.eq]
    have h3 : Q₁ᵀ * Xᵀ * Q₁ = Q₁ᵀ * X * Q₁ := h2.trans h1.symm
    have h4 := congrArg (fun Y => (Q₁ᵀ)⁻¹ * Y * Q₁⁻¹) h3
    simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hQt, Matrix.one_mul] at h4
    simp only [Matrix.mul_assoc, hinv, Matrix.mul_one] at h4
    exact h4
  · -- the second block row: `G + Aᵀ X = -X (A - F X)`
    have e1 : (G * Q₁ + Aᵀ * Q₂) * Q₁⁻¹ = G + Aᵀ * X := by
      rw [hX, Matrix.add_mul, Matrix.mul_assoc G, hinv, Matrix.mul_one,
        Matrix.mul_assoc Aᵀ Q₂]
    have e2 : -(Q₂ * T) * Q₁⁻¹ = -(X * (Q₁ * T * Q₁⁻¹)) := by
      rw [← hXQ]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
    have h' : G + Aᵀ * X = -(X * (Q₁ * T * Q₁⁻¹)) := by rw [← e1, h21', e2]
    rw [← hA, Matrix.mul_sub] at h'
    have : G + X * A + Aᵀ * X - X * F * X = (G + Aᵀ * X) + (X * A - X * F * X) := by abel
    rw [this, h']
    simp only [Matrix.mul_assoc]
    abel

/-- **An orthogonal symplectic matrix maps any vector to a multiple of a coordinate vector** (§7.8.1
of [golub2013matrix], the Householder–Givens–Householder reduction). For every
$x \in \mathbb{R}^{2n}$ and every index $i_0$, there is an orthogonal symplectic $Q$ with
$$Q^T x = \|x\|_2\, e_{i_0},$$
where $e_{i_0}$ is the coordinate vector of `Sum.inl i₀`.

First $\operatorname{diag}(P_1, P_1)$ reduces the bottom half to a multiple of $e_{i_0}$. A
plane rotation in the coordinates $i_0$ and $n + i_0$
(`Matrix.planeRotation_inl_inr_mem_orthoSymplecticGroup`) moves it to the top. Then
$\operatorname{diag}(P_2, P_2)$ reduces the top half, and $\operatorname{diag}(\pm 1, \pm 1)$
fixes the sign. The norm does not change. -/
theorem exists_orthogonalSymplectic_mulVec_eq (x : l ⊕ l → ℝ) (i₀ : l) :
    ∃ Q ∈ orthoSymplecticGroup l ℝ, Qᵀ *ᵥ x = ‖WithLp.toLp 2 x‖ • Pi.single (Sum.inl i₀) 1 := by
  -- step 1: the bottom half
  obtain ⟨P₁, hP₁, -, β, hβ⟩ := exists_mem_unitaryGroup_mulVec_eq_smul_single (x ∘ Sum.inr) i₀
  set D₁ := fromBlocks P₁ 0 0 P₁
  have hD₁ := fromBlocks_diagonal_mem_orthoSymplecticGroup hP₁
  set y := D₁ *ᵥ x with hy
  have hy1 : y ∘ Sum.inr = β • Pi.single i₀ 1 := by
    rw [hy, fromBlocks_mulVec]; simp [hβ]
  -- step 2: the rotation
  have hne : (Sum.inl i₀ : l ⊕ l) ≠ Sum.inr i₀ := Sum.inl_ne_inr
  obtain ⟨hGk, -, hGq⟩ := transpose_planeRotation_givensPair_mulVec hne y
  have hG := planeRotation_inl_inr_mem_orthoSymplecticGroup i₀
    (givensPair_sq_add_sq (y (Sum.inl i₀)) (y (Sum.inr i₀)))
  set G := planeRotation (Sum.inl i₀) (Sum.inr i₀) (givensPair (y (Sum.inl i₀)) (y (Sum.inr i₀))).1
    (givensPair (y (Sum.inl i₀)) (y (Sum.inr i₀))).2
  set z := Gᵀ *ᵥ y with hz
  have hz2 : z ∘ Sum.inr = 0 := by
    ext j
    by_cases hj : j = i₀
    · subst hj; exact hGk
    · simp only [Function.comp_apply, Pi.zero_apply]
      rw [hGq (Sum.inr j) (by simp) (by simpa using hj)]
      have := congrFun hy1 j
      simp only [Function.comp_apply, Pi.smul_apply, Pi.single_apply, hj, ite_false,
        smul_zero] at this
      exact this
  -- step 3: the top half
  obtain ⟨P₂, hP₂, -, γ, hγ⟩ := exists_mem_unitaryGroup_mulVec_eq_smul_single (z ∘ Sum.inl) i₀
  set D₂ := fromBlocks P₂ 0 0 P₂
  have hD₂ := fromBlocks_diagonal_mem_orthoSymplecticGroup hP₂
  have hw : D₂ *ᵥ z = γ • Pi.single (Sum.inl i₀) 1 := by
    rw [fromBlocks_mulVec, hz2, hγ]
    ext (j | j) <;> simp [Pi.single_apply]
  -- the composite and its norm
  set Q₀ := D₂ * Gᵀ * D₁
  have hQ₀ : Q₀ ∈ orthoSymplecticGroup l ℝ :=
    mul_mem (mul_mem hD₂ (OrthoSymplecticGroup.transpose_mem hG)) hD₁
  have hQx : Q₀ *ᵥ x = γ • Pi.single (Sum.inl i₀) 1 := by
    rw [← hw, hz, hy, mulVec_mulVec, mulVec_mulVec]
  have hnorm : ‖WithLp.toLp 2 x‖ = |γ| := by
    have hO : Q₀ ∈ orthogonalGroup (l ⊕ l) ℝ := OrthoSymplecticGroup.mem_orthogonalGroup hQ₀
    have h1 := norm_toEuclideanLin_apply_of_mem_unitaryGroup hO (WithLp.toLp 2 x)
    rw [toEuclideanLin_apply, WithLp.ofLp_toLp, hQx] at h1
    rw [← h1, EuclideanSpace.norm_eq]
    simp [Pi.single_apply, Real.sqrt_sq_eq_abs]
  -- the sign
  set σ : ℝ := if 0 ≤ γ then 1 else -1
  have hσ : σ ^ 2 = 1 := by simp only [σ]; split_ifs <;> norm_num
  have hσγ : σ * γ = |γ| := by
    simp only [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hP₃ : σ • (1 : Matrix l l ℝ) ∈ orthogonalGroup l ℝ := by
    rw [mem_orthogonalGroup_iff', transpose_smul, transpose_one, smul_mul_smul_comm,
      Matrix.one_mul, ← sq, hσ, one_smul]
  have hD₃ := fromBlocks_diagonal_mem_orthoSymplecticGroup hP₃
  refine ⟨(fromBlocks (σ • 1) 0 0 (σ • 1) * Q₀)ᵀ,
    OrthoSymplecticGroup.transpose_mem (mul_mem hD₃ hQ₀), ?_⟩
  have hD3e : fromBlocks (σ • (1 : Matrix l l ℝ)) 0 0 (σ • 1) *ᵥ
      (Pi.single (Sum.inl i₀) (1 : ℝ) : l ⊕ l → ℝ) =
      σ • (Pi.single (Sum.inl i₀) 1 : l ⊕ l → ℝ) := by
    rw [fromBlocks_mulVec]
    ext (j | j) <;> simp [Pi.single_apply, smul_mulVec]
  rw [transpose_transpose, ← mulVec_mulVec, hQx, mulVec_smul, hD3e, smul_smul, hnorm, ← hσγ,
    mul_comm γ σ]

/-! ### The real Hamiltonian–Schur form -/

section StableSubspace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complexification of a real vector. -/
private def cplx (x : ι → ℝ) : ι → ℂ := fun i => (x i : ℂ)

/-- The spectral subspace in $\mathbb{C}^\iota$ of a real matrix for the eigenvalues that satisfy a
predicate $P$. -/
private noncomputable abbrev specSub (M : Matrix ι ι ℝ) (P : ℂ → Prop) : Submodule ℂ (ι → ℂ) :=
  Module.End.spectralSubspace (toLin' M.complexify) P

/-- **Complex conjugation of the generalized eigenspaces of a real matrix.** Let
$M \in \mathbb{R}^{\iota \times \iota}$ and $\mu \in \mathbb{C}$. If $v \in \mathbb{C}^\iota$ is
a generalized eigenvector of $M$ for $\mu$, then $\bar{v}$ is a generalized eigenvector of $M$
for $\bar{\mu}$.

The generalized eigenspace is `Module.End.maxGenEigenspace` of `Matrix.toLin'` of the
complexification of $M$. -/
theorem star_mem_maxGenEigenspace_complexify {M : Matrix ι ι ℝ} {μ : ℂ} {v : ι → ℂ}
    (hv : v ∈ Module.End.maxGenEigenspace (toLin' M.complexify) μ) :
    star v ∈ Module.End.maxGenEigenspace (toLin' M.complexify) (star μ) := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
  refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩
  have hstep : ∀ w : ι → ℂ, (toLin' M.complexify - star μ • (1 : Module.End ℂ (ι → ℂ))) (star w)
      = star ((toLin' M.complexify - μ • (1 : Module.End ℂ (ι → ℂ))) w) := by
    intro w
    ext i
    simp [complexify, mulVec, dotProduct, mul_comm]
  have hpow : ∀ j (w : ι → ℂ), ((toLin' M.complexify - star μ • (1 : Module.End ℂ (ι → ℂ))) ^ j)
      (star w) = star (((toLin' M.complexify - μ • (1 : Module.End ℂ (ι → ℂ))) ^ j) w) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
      intro w
      rw [pow_succ', Module.End.mul_apply, ih, hstep, pow_succ', Module.End.mul_apply]
  rw [hpow, hk, star_zero]

/-- **The spectral subspace of a real matrix for a conjugation-closed set of eigenvalues is
conjugation-closed.** Let $M \in \mathbb{R}^{\iota \times \iota}$, and let $P$ be a predicate on
$\mathbb{C}$ with $P(\mu) \Rightarrow P(\bar{\mu})$. If $v \in \mathbb{C}^\iota$ lies in the
spectral subspace of $M$ for $P$, the sum of the generalized eigenspaces for the eigenvalues
that satisfy $P$, then $\bar{v}$ lies in it too. -/
theorem star_mem_spectralSubspace_complexify {M : Matrix ι ι ℝ} {P : ℂ → Prop}
    (hP : ∀ μ, P μ → P (star μ)) {v : ι → ℂ}
    (hv : v ∈ Module.End.spectralSubspace (toLin' M.complexify) P) :
    star v ∈ Module.End.spectralSubspace (toLin' M.complexify) P := by
  set S : Submodule ℂ (ι → ℂ) :=
    { carrier := {w | star w ∈ specSub M P}
      add_mem' := fun ha hb => by simpa [star_add] using add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c w hw => by
        simpa [star_smul] using Submodule.smul_mem _ (star c) hw }
  have hle : specSub M P ≤ S := by
    refine iSup₂_le fun μ hμ w hw => ?_
    exact Module.End.maxGenEigenspace_le_spectralSubspace (hP μ hμ)
      (star_mem_maxGenEigenspace_complexify hw)
  exact hle hv

/-- The spectral subspaces of a real matrix $M$ are invariant under $M$. -/
private theorem mulVec_mem_specSub {M : Matrix ι ι ℝ} {P : ℂ → Prop} {v : ι → ℂ}
    (hv : v ∈ specSub M P) : M.complexify *ᵥ v ∈ specSub M P := by
  simpa using Module.End.apply_mem_spectralSubspace hv

/-- If $P$ is closed under complex conjugation, every real vector is a sum of two real vectors whose
complexifications lie in the spectral subspaces for $P$ and for not $P$. -/
private theorem exists_real_split (M : Matrix ι ι ℝ) {P : ℂ → Prop}
    (hP : ∀ μ, P μ ↔ P (star μ)) (x : ι → ℝ) :
    ∃ u w : ι → ℝ, x = u + w ∧ cplx u ∈ specSub M P ∧ cplx w ∈ specSub M fun μ => ¬ P μ := by
  have hc := Module.End.isCompl_spectralSubspace (toLin' M.complexify) P
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
    (hc.codisjoint.eq_top ▸ Submodule.mem_top : cplx x ∈ specSub M P ⊔ _)
  have hsa := star_mem_spectralSubspace_complexify (fun μ h => (hP μ).1 h) ha
  have hsb := star_mem_spectralSubspace_complexify (fun μ h => (hP μ).not.1 h) hb
  have hsx : star (cplx x) = cplx x := by ext i; simp [cplx]
  have hab' : star a + star b = cplx x := by rw [← star_add, hab, hsx]
  -- uniqueness of the decomposition
  have hdiff : a - star a ∈ specSub M P ⊓ specSub M fun μ => ¬ P μ := by
    refine ⟨sub_mem ha hsa, ?_⟩
    have : a - star a = star b - b := by
      have := hab.trans hab'.symm
      linear_combination this
    rw [this]; exact sub_mem hsb hb
  rw [hc.disjoint.eq_bot, Submodule.mem_bot, sub_eq_zero] at hdiff
  have hreal : ∀ i, a i = ((a i).re : ℂ) := fun i => by
    have := congrFun hdiff i
    exact (Complex.conj_eq_iff_re.1 (by simpa using this.symm)).symm
  have hb' : b = cplx x - a := by rw [← hab]; abel
  refine ⟨fun i => (a i).re, fun i => x i - (a i).re, by ext i; simp, ?_, ?_⟩
  · have : cplx (fun i => (a i).re) = a := by ext i; exact (hreal i).symm
    rw [this]; exact ha
  · have : cplx (fun i => x i - (a i).re) = b := by
      ext i; rw [hb']; simp [cplx, ← hreal i]
    rw [this]; exact hb

/-- Complexification commutes with products of rectangular real matrices. -/
private theorem map_ofReal_mul {a b c : Type*} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- The complexification of real vectors, as a real-linear map. -/
private def cplxLin : (ι → ℝ) →ₗ[ℝ] (ι → ℂ) where
  toFun := cplx
  map_add' x y := by ext i; simp [cplx]
  map_smul' c x := by ext i; simp [cplx, Complex.real_smul]

omit [DecidableEq ι] in
private theorem cplx_mulVec (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    cplx (M *ᵥ x) = M.complexify *ᵥ cplx x :=
  (complexify_mulVec_ofReal M x).symm

/-- If $X_0$ has orthonormal columns, $M X_0 = X_0 T$, and the complexified columns of $X_0$ lie in
the stable spectral subspace of $M$, then every eigenvalue of $T$ has negative real part. -/
private theorem re_neg_of_cols {M : Matrix ι ι ℝ} {d : ℕ} {X₀ : Matrix ι (Fin d) ℝ}
    {T : Matrix (Fin d) (Fin d) ℝ} (h1 : X₀ᵀ * X₀ = 1) (hMX : M * X₀ = X₀ * T)
    (hcol : ∀ j, cplx (fun r => X₀ r j) ∈ specSub M fun μ => μ.re < 0) :
    ∀ μ ∈ spectrum ℂ T.complexify, μ.re < 0 := by
  intro μ hμ
  obtain ⟨w, hw0, hw⟩ := (mem_spectrum_iff_exists_mulVec_eq_smul _ μ).1 hμ
  set Xc : Matrix ι (Fin d) ℂ := X₀.map Complex.ofReal
  have hXc1 : Xcᵀ * Xc = 1 := by
    rw [← transpose_map, ← map_ofReal_mul, h1, Matrix.map_one _ Complex.ofReal_zero
      Complex.ofReal_one]
  have hMXc : M.complexify * Xc = Xc * T.complexify := by
    rw [complexify, complexify, ← map_ofReal_mul, ← map_ofReal_mul, hMX]
  set y := Xc *ᵥ w
  have hy0 : y ≠ 0 := by
    intro h
    have := congrArg (Xcᵀ *ᵥ ·) h
    simp only [y, mulVec_mulVec, hXc1, one_mulVec, mulVec_zero] at this
    exact hw0 this
  have hy : M.complexify *ᵥ y = μ • y := by
    rw [mulVec_mulVec, hMXc, ← mulVec_mulVec, hw, mulVec_smul]
  have hymem : y ∈ specSub M fun μ => μ.re < 0 := by
    have : y = ∑ j, w j • cplx (fun r => X₀ r j) := by
      ext r
      simp [y, Xc, mulVec, dotProduct, cplx, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hcol j)
  by_contra hre
  have hyu : y ∈ specSub M fun μ => ¬ μ.re < 0 := by
    refine Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hre ?_)
    refine Module.End.eigenspace_le_maxGenEigenspace ?_
    rw [Module.End.mem_eigenspace_iff, toLin'_apply]
    exact hy
  have := (Module.End.isCompl_spectralSubspace (toLin' M.complexify)
    fun μ => μ.re < 0).disjoint.le_bot ⟨hymem, hyu⟩
  exact hy0 ((Submodule.mem_bot ℂ).1 this)

end StableSubspace

section HamiltonianSchur

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If $M$ has no eigenvalue on the imaginary axis, the spectral subspace of $M$ for the eigenvalues
with nonnegative real part lies in the stable spectral subspace of $-M$. -/
private theorem specSub_unstable_le (M : Matrix ι ι ℝ)
    (hre : ∀ μ ∈ spectrum ℂ M.complexify, μ.re ≠ 0) :
    specSub M (fun μ => ¬ μ.re < 0) ≤ specSub (-M) fun μ => μ.re < 0 := by
  refine iSup₂_le fun μ hμ v hv => ?_
  rcases eq_or_ne v 0 with rfl | hv0
  · exact zero_mem _
  have hpos : 0 < μ.re := by
    refine lt_of_le_of_ne (not_lt.1 hμ) (Ne.symm fun h0 => hre μ ?_ h0)
    have hne : Module.End.maxGenEigenspace (toLin' M.complexify) μ ≠ ⊥ := fun h => by
      rw [h, Submodule.mem_bot] at hv; exact hv0 hv
    have h1 : Module.End.HasUnifEigenvalue (toLin' M.complexify) μ ⊤ := hne
    rw [Module.End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (by simp)] at h1
    obtain ⟨x, hx⟩ := Module.End.HasEigenvalue.exists_hasEigenvector h1
    refine (mem_spectrum_iff_exists_mulVec_eq_smul _ μ).2 ⟨x, hx.2, ?_⟩
    have := hx.apply_eq_smul
    rwa [toLin'_apply] at this
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
  have hneg : (-μ).re < 0 := by rw [Complex.neg_re]; linarith
  refine Module.End.maxGenEigenspace_le_spectralSubspace (A := toLin' (-M).complexify)
    (p := fun μ => μ.re < 0) hneg ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩)
  have hneg : toLin' (-M).complexify - (-μ) • (1 : Module.End ℂ (ι → ℂ)) =
      -(toLin' M.complexify - μ • 1) := by
    rw [complexify_neg, map_neg, neg_smul]
    abel
  rw [hneg, neg_pow, Module.End.mul_apply, hk, map_zero]

/-- The real points of a spectral subspace of a real matrix. -/
private noncomputable def realSub (M : Matrix ι ι ℝ) (P : ℂ → Prop) : Submodule ℝ (ι → ℝ) :=
  ((specSub M P).restrictScalars ℝ).comap cplxLin

private theorem mem_realSub {M : Matrix ι ι ℝ} {P : ℂ → Prop} {x : ι → ℝ} :
    x ∈ realSub M P ↔ cplx x ∈ specSub M P := Iff.rfl

private theorem mulVec_mem_realSub {M : Matrix ι ι ℝ} {P : ℂ → Prop} {x : ι → ℝ}
    (hx : x ∈ realSub M P) : M *ᵥ x ∈ realSub M P := by
  rw [mem_realSub, cplx_mulVec]; exact mulVec_mem_specSub hx

end HamiltonianSchur

variable {n : ℕ}

/-- A Hamiltonian $M \in \mathbb{R}^{2n \times 2n}$ without eigenvalues on the imaginary axis has a
matrix $X_0 \in \mathbb{R}^{2n \times n}$ with orthonormal, isotropic columns, $M X_0 = X_0 T_1$
and $T_1 = X_0^T M X_0$ stable. -/
private theorem exists_stable_lagrangian {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.IsHamiltonian) (hre : ∀ μ ∈ spectrum ℂ M.complexify, μ.re ≠ 0) :
    ∃ X₀ : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ, X₀ᵀ * X₀ = 1 ∧ X₀ᵀ * J (Fin n) ℝ * X₀ = 0 ∧
      M * X₀ = X₀ * (X₀ᵀ * M * X₀) ∧
      ∀ μ ∈ spectrum ℂ (X₀ᵀ * M * X₀).complexify, μ.re < 0 := by
  set Xs := realSub M fun μ => μ.re < 0
  set Xu := realSub M fun μ => ¬ μ.re < 0
  -- the dimension of a stable real subspace is at most `n`
  have hbound : ∀ (N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ), N.IsHamiltonian →
      ∀ X : Submodule ℝ (Fin n ⊕ Fin n → ℝ), (∀ x ∈ X, N *ᵥ x ∈ X) →
        (∀ x ∈ X, cplx x ∈ specSub N fun μ => μ.re < 0) → Module.finrank ℝ X ≤ n := by
    intro N hN X hinv hsub
    obtain ⟨X₀, h1, hMX, hcol⟩ := exists_orthonormal_cols_of_invariant N X hinv rfl
    have hst := re_neg_of_cols h1 hMX fun j => hsub _ (hcol j)
    have hlag := hN.isotropic_of_mul_eq_mul_of_stable hMX hst
    have := card_le_of_transpose_mul_J_mul_eq_zero h1 hlag
    simpa using this
  have hs : Module.finrank ℝ Xs ≤ n :=
    hbound M hM Xs (fun x hx => mulVec_mem_realSub hx) fun x hx => hx
  have hu : Module.finrank ℝ Xu ≤ n := by
    refine hbound (-M) hM.neg Xu (fun x hx => ?_) fun x hx => specSub_unstable_le M hre hx
    rw [neg_mulVec]; exact neg_mem (mulVec_mem_realSub hx)
  have htop : Xs ⊔ Xu = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨u, w, rfl, hu', hw'⟩ := exists_real_split M (P := fun μ => μ.re < 0)
      (fun μ => by simp) x
    exact Submodule.add_mem_sup hu' hw'
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq Xs Xu
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_fin] at hsum
  have hd : Module.finrank ℝ Xs = n := by omega
  obtain ⟨X₀, h1, hMX, hcol⟩ := exists_orthonormal_cols_of_invariant M Xs
    (fun x hx => mulVec_mem_realSub hx) hd
  have hst := re_neg_of_cols h1 hMX fun j => hcol j
  exact ⟨X₀, h1, hM.isotropic_of_mul_eq_mul_of_stable hMX hst, hMX, hst⟩

/-- **The real Hamiltonian–Schur decomposition** ((7.8.1) of [golub2013matrix]; Paige and Van Loan,
1981). Let $M \in \mathbb{R}^{2n \times 2n}$ be Hamiltonian, and let no eigenvalue of $M$ have
real part $0$. Then there are an orthogonal symplectic $Q$ and matrices
$T, R \in \mathbb{R}^{n \times n}$ with
$$Q^T M Q = \begin{bmatrix} T & R \\ 0 & -T^T \end{bmatrix},$$
where $T$ is upper quasi-triangular and every eigenvalue of $T$ has negative real part.

The real stable invariant subspace has dimension $n$: its complexification and that of the
unstable one are complementary, and both are isotropic by
`Matrix.IsHamiltonian.isotropic_of_mul_eq_mul_of_stable`, so neither has dimension greater than
$n$. An orthonormal basis $\begin{bmatrix} Q_1 \\ -Q_2 \end{bmatrix}$ of it completes to the
orthogonal symplectic matrix $\begin{bmatrix} Q_1 & Q_2 \\ -Q_2 & Q_1 \end{bmatrix}$, which
makes $M$ block upper triangular with Hamiltonian structure. The real Schur form $U$ of the
leading block (`Matrix.exists_orthogonal_conj_isQuasiUpperTriangular`), applied as
$\operatorname{diag}(U, U)$, completes the proof. Upper quasi-triangular is
`Matrix.IsQuasiUpperTriangular`. -/
theorem exists_orthogonalSymplectic_hamiltonianSchur
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.IsHamiltonian)
    (hre : ∀ μ ∈ spectrum ℂ M.complexify, μ.re ≠ 0) :
    ∃ Q ∈ orthoSymplecticGroup (Fin n) ℝ, ∃ T R : Matrix (Fin n) (Fin n) ℝ,
      Qᵀ * M * Q = fromBlocks T R 0 (-Tᵀ) ∧ T.IsQuasiUpperTriangular ∧
        ∀ μ ∈ spectrum ℂ T.complexify, μ.re < 0 := by
  obtain ⟨X₀, h1, hlag, hMX, hst⟩ := exists_stable_lagrangian hM hre
  set T₁ := X₀ᵀ * M * X₀
  set Q₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.toRows₁ X₀
  set Q₂ : Matrix (Fin n) (Fin n) ℝ := -Matrix.toRows₂ X₀
  have hX : X₀ = fromRows Q₁ (-Q₂) := by simp [Q₁, Q₂, fromRows_toRows]
  -- the orthogonal symplectic completion
  have hsum : Q₁ᵀ * Q₁ + Q₂ᵀ * Q₂ = 1 := by
    rw [← h1, hX, transpose_fromRows, fromCols_mul_fromRows, transpose_neg, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
    simp [Q₂]
  have hsymm : (Q₁ᵀ * Q₂).IsSymm := by
    have hJ : J (Fin n) ℝ * fromRows Q₁ (-Q₂) = fromRows Q₂ Q₁ := by
      simp [J, fromBlocks_mul_fromRows]
    have h := hlag
    rw [hX, Matrix.mul_assoc, hJ, transpose_fromRows, fromCols_mul_fromRows, transpose_neg,
      Matrix.neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h
    rw [IsSymm, transpose_mul, transpose_transpose]
    exact h.symm
  set Q := fromBlocks Q₁ Q₂ (-Q₂) Q₁
  have hQ : Q ∈ orthoSymplecticGroup (Fin n) ℝ :=
    mem_orthoSymplecticGroup_iff_fromBlocks.2 ⟨Q₁, Q₂, rfl, hsymm, hsum⟩
  have hQQ : Qᵀ * Q = 1 := OrthoSymplecticGroup.transpose_mul_self hQ
  have hQe : Q * fromRows (1 : Matrix (Fin n) (Fin n) ℝ) 0 = X₀ := by
    rw [hX, fromBlocks_mul_fromRows]; simp
  -- the block structure of `Qᵀ M Q`
  set S := Qᵀ * M * Q
  have hS1 : S * fromRows (1 : Matrix (Fin n) (Fin n) ℝ) 0 = fromRows T₁ 0 := by
    rw [Matrix.mul_assoc, hQe, Matrix.mul_assoc, hMX, ← hQe, ← Matrix.mul_assoc Qᵀ,
      ← Matrix.mul_assoc Qᵀ, hQQ, Matrix.one_mul, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have hSb : S = fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ :=
    (fromBlocks_toBlocks S).symm
  have h11 : S.toBlocks₁₁ = T₁ ∧ S.toBlocks₂₁ = 0 := by
    have h := hS1
    rw [hSb, fromBlocks_mul_fromRows] at h
    simpa using fromRows_inj h
  have hSH : S.IsHamiltonian := hM.transpose_mul_mul_of_mem_orthoSymplecticGroup hQ
  obtain ⟨R, hR⟩ : ∃ R, R = S.toBlocks₁₂ := ⟨_, rfl⟩
  have hS : S = fromBlocks T₁ R 0 (-T₁ᵀ) := by
    rw [hR]
    have hH : (fromBlocks T₁ S.toBlocks₁₂ 0 S.toBlocks₂₂).IsHamiltonian := by
      rw [← h11.1, ← h11.2, fromBlocks_toBlocks]; exact hSH
    rw [← (isHamiltonian_fromBlocks_iff.1 hH).1, ← h11.1, ← h11.2, fromBlocks_toBlocks]
  -- the real Schur form of the stable block
  obtain ⟨U, hU, hUT⟩ := exists_orthogonal_conj_isQuasiUpperTriangular T₁
  have hUU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' _ ℝ).1 hU
  have hUU' : U * Uᵀ = 1 := (mem_orthogonalGroup_iff _ ℝ).1 hU
  have hD := fromBlocks_diagonal_mem_orthoSymplecticGroup hU
  set D := fromBlocks U 0 0 U
  refine ⟨Q * D, mul_mem hQ hD, Uᵀ * T₁ * U, Uᵀ * R * U, ?_, hUT, ?_⟩
  · have key : (Q * D)ᵀ * M * (Q * D) = Dᵀ * S * D := by
      rw [transpose_mul]; simp only [S, Matrix.mul_assoc]
    rw [key, hS, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      transpose_mul, transpose_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_zero,
      Matrix.mul_assoc]
  · intro μ hμ
    refine hst μ ?_
    rw [mem_spectrum_complexify_iff] at hμ ⊢
    set u : (Matrix (Fin n) (Fin n) ℝ)ˣ := ⟨U, Uᵀ, hUU', hUU⟩
    have hinv : U⁻¹ = Uᵀ := inv_eq_left_inv hUU
    have hc : (Uᵀ * T₁ * U).charpoly = T₁.charpoly := by
      have := charpoly_units_conj' u T₁
      rwa [show ((u : Matrix (Fin n) (Fin n) ℝ)) = U from rfl, hinv] at this
    rwa [hc] at hμ

/-! ### The condensed forms (7.8.3)–(7.8.4) -/

section Condensed

variable {m : ℕ}

/-- The splitting of the coordinates of $\mathbb{R}^{2(m+1)}$ into the leading pair `Sum.inl 0`,
`Sum.inr 0` and the trailing pairs `Sum.inl (j + 1)`, `Sum.inr (j + 1)`. -/
private def headTail (m : ℕ) : Fin (m + 1) ⊕ Fin (m + 1) ≃ (Fin 1 ⊕ Fin 1) ⊕ (Fin m ⊕ Fin m) where
  toFun a := match a with
    | .inl i => Fin.cases (.inl (.inl 0)) (fun j => .inr (.inl j)) i
    | .inr i => Fin.cases (.inl (.inr 0)) (fun j => .inr (.inr j)) i
  invFun b := match b with
    | .inl (.inl _) => .inl 0
    | .inl (.inr _) => .inr 0
    | .inr (.inl j) => .inl j.succ
    | .inr (.inr j) => .inr j.succ
  left_inv a := by rcases a with i | i <;> cases i using Fin.cases <;> rfl
  right_inv b := by
    rcases b with (a | a) | (j | j)
    · rw [Subsingleton.elim a 0]; rfl
    · rw [Subsingleton.elim a 0]; rfl
    · rfl
    · rfl

/-- The embedding of the trailing coordinates of $\mathbb{R}^{2(m+1)}$. -/
private def trail (m : ℕ) : Fin m ⊕ Fin m → Fin (m + 1) ⊕ Fin (m + 1) :=
  Sum.map Fin.succ Fin.succ

private theorem headTail_symm_comp_inr : (headTail m).symm ∘ Sum.inr = trail m := by
  funext b
  rcases b with j | j <;> rfl

private theorem headTail_trail (a : Fin m ⊕ Fin m) : headTail m (trail m a) = Sum.inr a := by
  rcases a with j | j <;> rfl

private theorem toBlocks₂₂_submatrix_headTail
    (K : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℝ) :
    (K.submatrix (headTail m).symm (headTail m).symm).toBlocks₂₂
      = K.submatrix (trail m) (trail m) := by
  ext (i | i) (j | j) <;> rfl

private theorem toBlocks₂₁_submatrix_headTail
    (K : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℝ) (b : Fin m ⊕ Fin m) :
    (K.submatrix (headTail m).symm (headTail m).symm).toBlocks₂₁ b (Sum.inl 0)
      = K (trail m b) (Sum.inl 0) := by
  rcases b with j | j <;> rfl

/-- An orthogonal symplectic transformation of the trailing coordinates, extended by the identity on
the leading pair. -/
private def liftOS (V : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) :
    Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℝ :=
  (fromBlocks 1 0 0 V).submatrix (headTail m) (headTail m)

private theorem liftOS_mul (V W : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) :
    liftOS (V * W) = liftOS V * liftOS W := by
  rw [liftOS, liftOS, liftOS, submatrix_mul_equiv, fromBlocks_multiply]
  simp

private theorem liftOS_transpose (V : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) :
    (liftOS V)ᵀ = liftOS Vᵀ := by
  rw [liftOS, liftOS, transpose_submatrix, fromBlocks_transpose]
  simp

private theorem liftOS_one : liftOS (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) = 1 := by
  rw [liftOS, fromBlocks_one, submatrix_one_equiv]

/-- The matrix $J$ in the splitting into the leading pair and the trailing coordinates. -/
private theorem J_eq_submatrix_headTail :
    J (Fin (m + 1)) ℝ
      = (fromBlocks (J (Fin 1) ℝ) 0 0 (J (Fin m) ℝ)).submatrix (headTail m) (headTail m) := by
  ext (i | i) (j | j) <;> cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [J, headTail, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

private theorem liftOS_mem {V : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ}
    (hV : V ∈ orthoSymplecticGroup (Fin m) ℝ) :
    liftOS V ∈ orthoSymplecticGroup (Fin (m + 1)) ℝ := by
  refine ⟨(mem_orthogonalGroup_iff' _ ℝ).2 ?_, SymplecticGroup.mem_iff.2 ?_⟩
  · rw [liftOS_transpose, ← liftOS_mul, OrthoSymplecticGroup.transpose_mul_self hV, liftOS_one]
  · have hVJ := SymplecticGroup.mem_iff.1 (OrthoSymplecticGroup.mem_symplecticGroup hV)
    rw [liftOS_transpose, J_eq_submatrix_headTail, liftOS, liftOS, submatrix_mul_equiv,
      submatrix_mul_equiv, fromBlocks_multiply, fromBlocks_multiply]
    simp [hVJ]

/-- Conjugation by the extension of $V$, written in the splitting into the leading pair and the
trailing coordinates. -/
private theorem liftOS_conj (V : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (K : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℝ) :
    (liftOS V)ᵀ * K * liftOS V = (fromBlocks 1 0 0 Vᵀ * fromBlocks
      (K.submatrix (headTail m).symm (headTail m).symm).toBlocks₁₁
      (K.submatrix (headTail m).symm (headTail m).symm).toBlocks₁₂
      (K.submatrix (headTail m).symm (headTail m).symm).toBlocks₂₁
      (K.submatrix (headTail m).symm (headTail m).symm).toBlocks₂₂ *
        fromBlocks 1 0 0 V).submatrix (headTail m) (headTail m) := by
  have hK : K = (K.submatrix (headTail m).symm (headTail m).symm).submatrix (headTail m)
      (headTail m) := by
    rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  rw [fromBlocks_toBlocks, liftOS_transpose, liftOS, liftOS]
  conv_lhs => rw [hK]
  rw [submatrix_mul_equiv, submatrix_mul_equiv]

/-- The trailing block of the conjugate of $K$ by the extension of $V$ is $V^T K' V$, where $K'$ is
the trailing block of $K$. -/
private theorem submatrix_trail_liftOS_conj (V : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (K : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℝ) :
    ((liftOS V)ᵀ * K * liftOS V).submatrix (trail m) (trail m)
      = Vᵀ * K.submatrix (trail m) (trail m) * V := by
  ext a b
  rw [submatrix_apply, liftOS_conj, submatrix_apply, headTail_trail, headTail_trail,
    fromBlocks_multiply, fromBlocks_multiply, fromBlocks_apply₂₂, toBlocks₂₂_submatrix_headTail]
  simp

/-- The trailing part of the first column of the conjugate of $K$ by the extension of $V$ is $V^T$
times the trailing part of the first column of $K$. -/
private theorem liftOS_conj_trail_inl_zero (V : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (K : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
    (a : Fin m ⊕ Fin m) :
    ((liftOS V)ᵀ * K * liftOS V) (trail m a) (Sum.inl 0)
      = (Vᵀ *ᵥ fun b => K (trail m b) (Sum.inl 0)) a := by
  have h0 : headTail m (Sum.inl 0) = Sum.inl (Sum.inl 0) := rfl
  rw [liftOS_conj, submatrix_apply, headTail_trail, h0, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_apply₂₁]
  simp only [Matrix.zero_mul, zero_add, Matrix.mul_one, Matrix.mul_zero, add_zero]
  simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply, toBlocks₂₁_submatrix_headTail]

/-- The extension of $V$ fixes every multiple of the first coordinate vector. -/
private theorem liftOS_mulVec_single (V : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (c : ℝ) :
    liftOS V *ᵥ Pi.single (Sum.inl 0) c = Pi.single (Sum.inl 0) c := by
  funext a
  rw [mulVec_single]
  obtain ⟨b, rfl⟩ := (headTail m).symm.surjective a
  rcases b with (b | b) | (b | b) <;>
    simp [liftOS, headTail, Fin.succ_ne_zero]

/-- The trailing block of a Hamiltonian or skew-Hamiltonian matrix is again Hamiltonian or
skew-Hamiltonian. -/
private theorem isHam_submatrix_trail
    {K : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℝ}
    (hK : K.IsHamiltonian ∨ K.IsSkewHamiltonian) :
    (K.submatrix (trail m) (trail m)).IsHamiltonian ∨
      (K.submatrix (trail m) (trail m)).IsSkewHamiltonian := by
  have hsub : K.submatrix (trail m) (trail m) = fromBlocks
      (K.toBlocks₁₁.submatrix Fin.succ Fin.succ) (K.toBlocks₁₂.submatrix Fin.succ Fin.succ)
      (K.toBlocks₂₁.submatrix Fin.succ Fin.succ) (K.toBlocks₂₂.submatrix Fin.succ Fin.succ) := by
    ext (i | i) (j | j) <;> rfl
  rw [← fromBlocks_toBlocks K, isHamiltonian_fromBlocks_iff,
    isSkewHamiltonian_fromBlocks_iff] at hK
  rw [hsub, isHamiltonian_fromBlocks_iff, isSkewHamiltonian_fromBlocks_iff]
  rcases hK with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    refine ⟨?_, by rw [transpose_submatrix, h2], by rw [transpose_submatrix, h3]⟩
    rw [h1]
    rfl
  · right
    refine ⟨?_, by rw [transpose_submatrix, h2]; rfl, by rw [transpose_submatrix, h3]; rfl⟩
    rw [h1]
    rfl

/-- Orthogonal symplectic similarity preserves the Hamiltonian and the skew-Hamiltonian structure.
-/
private theorem isHam_conj {P K : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hP : P ∈ orthoSymplecticGroup l ℝ)
    (hK : K.IsHamiltonian ∨ K.IsSkewHamiltonian) :
    (Pᵀ * K * P).IsHamiltonian ∨ (Pᵀ * K * P).IsSkewHamiltonian :=
  hK.imp (·.transpose_mul_mul_of_mem_orthoSymplecticGroup hP)
    (·.transpose_mul_mul_of_mem_orthoSymplecticGroup hP)

/-- In a Hamiltonian or skew-Hamiltonian matrix, the $(2,1)$ block is symmetric or skew-symmetric,
so its zero pattern is symmetric. -/
private theorem apply_inr_inl_eq_zero {K : Matrix (l ⊕ l) (l ⊕ l) ℝ}
    (hK : K.IsHamiltonian ∨ K.IsSkewHamiltonian) {i j : l} (h : K (Sum.inr j) (Sum.inl i) = 0) :
    K (Sum.inr i) (Sum.inl j) = 0 := by
  rw [← fromBlocks_toBlocks K, isHamiltonian_fromBlocks_iff,
    isSkewHamiltonian_fromBlocks_iff] at hK
  rcases hK with ⟨-, hF, -⟩ | ⟨-, hF, -⟩
  · have := congrFun (congrFun hF j) i
    simp only [transpose_apply, toBlocks₂₁, of_apply] at this
    rw [this, h]
  · have := congrFun (congrFun hF j) i
    simp only [transpose_apply, toBlocks₂₁, of_apply, Matrix.neg_apply] at this
    rw [this, h, neg_zero]

/-- The condensed shape: the $(1,1)$ block is upper Hessenberg and the $(2,1)$ block is diagonal. -/
private def IsCondensed {k : ℕ} (N : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) : Prop :=
  (∀ i j : Fin k, (j : ℕ) + 1 < i → N (Sum.inl i) (Sum.inl j) = 0) ∧
    ∀ i j : Fin k, i ≠ j → N (Sum.inr i) (Sum.inl j) = 0

/-- The column sweep: a Hamiltonian or skew-Hamiltonian matrix becomes condensed under the extension
of an orthogonal symplectic transformation of the trailing coordinates. -/
private theorem exists_liftOS_isCondensed : ∀ (m : ℕ)
    (M : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℝ),
    M.IsHamiltonian ∨ M.IsSkewHamiltonian →
      ∃ V : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ,
        V ∈ orthoSymplecticGroup (Fin m) ℝ ∧ IsCondensed ((liftOS V)ᵀ * M * liftOS V)
  | 0, M, _ => by
    refine ⟨1, one_mem _, fun i j h => ?_, fun i j h => ?_⟩
    · have := i.isLt; omega
    · have := i.isLt
      have := j.isLt
      exact absurd (Fin.ext (by omega)) h
  | m + 1, M, hM => by
    -- reduce the trailing part of the first column
    set x : Fin (m + 1) ⊕ Fin (m + 1) → ℝ := fun b => M (trail (m + 1) b) (Sum.inl 0)
    obtain ⟨Q, hQ, hQx⟩ := exists_orthogonalSymplectic_mulVec_eq x 0
    set M₁ := (liftOS Q)ᵀ * M * liftOS Q
    have hM₁ := isHam_conj (liftOS_mem hQ) hM
    have hcol₁ : (fun b => M₁ (trail (m + 1) b) (Sum.inl 0))
        = ‖WithLp.toLp 2 x‖ • Pi.single (Sum.inl 0) 1 := by
      funext b
      exact (liftOS_conj_trail_inl_zero Q M b).trans (congrFun hQx b)
    -- recurse on the trailing block
    obtain ⟨W, hW, hcond⟩ :=
      exists_liftOS_isCondensed m (M₁.submatrix (trail (m + 1)) (trail (m + 1)))
        (isHam_submatrix_trail hM₁)
    refine ⟨Q * liftOS W, mul_mem hQ (liftOS_mem hW), ?_⟩
    have hN : (liftOS (Q * liftOS W))ᵀ * M * liftOS (Q * liftOS W)
        = (liftOS (liftOS W))ᵀ * M₁ * liftOS (liftOS W) := by
      rw [liftOS_mul, transpose_mul]
      simp only [M₁, Matrix.mul_assoc]
    rw [hN]
    set N := (liftOS (liftOS W))ᵀ * M₁ * liftOS (liftOS W)
    have hNham := isHam_conj (liftOS_mem (liftOS_mem hW)) hM₁
    have hNsub : ∀ a b, N (trail (m + 1) a) (trail (m + 1) b)
        = ((liftOS W)ᵀ * M₁.submatrix (trail (m + 1)) (trail (m + 1)) * liftOS W) a b :=
      fun a b => congrFun (congrFun (submatrix_trail_liftOS_conj (liftOS W) M₁) a) b
    have hNcol : ∀ a, N (trail (m + 1) a) (Sum.inl 0)
        = (‖WithLp.toLp 2 x‖ • Pi.single (Sum.inl 0) 1 : Fin (m + 1) ⊕ Fin (m + 1) → ℝ) a := by
      intro a
      refine (liftOS_conj_trail_inl_zero (liftOS W) M₁ a).trans ?_
      rw [hcol₁, liftOS_transpose, mulVec_smul, liftOS_mulVec_single]
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · cases i using Fin.cases with
      | zero => simp at hij
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          have h := hNcol (Sum.inl i)
          have hi : i ≠ 0 := by
            rintro rfl
            simp at hij
          simpa [trail, Pi.single_apply, hi] using h
        | succ j =>
          have h := hNsub (Sum.inl i) (Sum.inl j)
          simp only [trail, Sum.map_inl] at h
          rw [h]
          exact hcond.1 i j (by simp only [Fin.val_succ] at hij; omega)
    · cases j using Fin.cases with
      | zero =>
        cases i using Fin.cases with
        | zero => exact absurd rfl hij
        | succ i =>
          have h := hNcol (Sum.inr i)
          simpa [trail, Pi.single_apply] using h
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          refine apply_inr_inl_eq_zero hNham ?_
          have h := hNcol (Sum.inr j)
          simpa [trail, Pi.single_apply] using h
        | succ i =>
          have h := hNsub (Sum.inr i) (Sum.inl j)
          simp only [trail, Sum.map_inl, Sum.map_inr] at h
          rw [h]
          exact hcond.2 i j fun h' => hij (by rw [h'])

/-- **The condensed form behind (7.8.3) and (7.8.4)** (§7.8.1 of [golub2013matrix]; Paige and Van
Loan, 1981; Van Loan, 1984). Let $M \in \mathbb{R}^{2n \times 2n}$ be Hamiltonian or
skew-Hamiltonian. Then there is an orthogonal symplectic $U$ such that the $(1,1)$ block of
$U^T M U$ is upper Hessenberg and the $(2,1)$ block of $U^T M U$ is diagonal.

Column $k$ is reduced by the Householder–Givens–Householder transformation
(`Matrix.exists_orthogonalSymplectic_mulVec_eq`) of the trailing coordinates $j$ and $n + j$
with $j > k$, which fixes the earlier columns. The zeros of the $(2,1)$ block above its diagonal
come from its symmetry or skew-symmetry. Upper Hessenberg is `Matrix.IsUpperHessenberg`. -/
theorem exists_orthogonalSymplectic_condensed {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.IsHamiltonian ∨ M.IsSkewHamiltonian) :
    ∃ U ∈ orthoSymplecticGroup (Fin n) ℝ, (Uᵀ * M * U).toBlocks₁₁.IsUpperHessenberg ∧
      (Uᵀ * M * U).toBlocks₂₁.IsDiag := by
  cases n with
  | zero =>
    exact ⟨1, one_mem _, fun i => i.elim0, fun i => i.elim0⟩
  | succ m =>
    obtain ⟨V, hV, h1, h2⟩ := exists_liftOS_isCondensed m M hM
    refine ⟨liftOS V, liftOS_mem hV, fun i j ⟨k, hjk, hki⟩ => ?_, fun i j hij => h2 i j hij⟩
    exact h1 i j (by rw [Fin.lt_def] at hjk hki; omega)

/-- **The Paige–Van Loan form** ((7.8.3) of [golub2013matrix]). Let
$M \in \mathbb{R}^{2n \times 2n}$ be Hamiltonian. Then there are an orthogonal symplectic $U_0$
and matrices $H, R, D \in \mathbb{R}^{n \times n}$ with
$$U_0^T M U_0 = \begin{bmatrix} H & R \\ D & -H^T \end{bmatrix},$$
where $H$ is upper Hessenberg and $D$ is diagonal. -/
theorem IsHamiltonian.exists_orthogonalSymplectic_paigeVanLoan
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.IsHamiltonian) :
    ∃ U₀ ∈ orthoSymplecticGroup (Fin n) ℝ, ∃ H R D : Matrix (Fin n) (Fin n) ℝ,
      U₀ᵀ * M * U₀ = fromBlocks H R D (-Hᵀ) ∧ H.IsUpperHessenberg ∧ D.IsDiag := by
  obtain ⟨U, hU, hH, hD⟩ := exists_orthogonalSymplectic_condensed (Or.inl hM)
  have hN := hM.transpose_mul_mul_of_mem_orthoSymplecticGroup hU
  rw [← fromBlocks_toBlocks (Uᵀ * M * U), isHamiltonian_fromBlocks_iff] at hN
  refine ⟨U, hU, (Uᵀ * M * U).toBlocks₁₁, (Uᵀ * M * U).toBlocks₁₂,
    (Uᵀ * M * U).toBlocks₂₁, ?_, hH, hD⟩
  conv_lhs => rw [← fromBlocks_toBlocks (Uᵀ * M * U), hN.1]

/-- **The skew-Hamiltonian Hessenberg form** ((7.8.4) of [golub2013matrix]; Van Loan, 1984). Let
$N \in \mathbb{R}^{2n \times 2n}$ be skew-Hamiltonian, for instance the square of a Hamiltonian
matrix. Then there are an orthogonal symplectic $V_0$ and matrices
$H, R \in \mathbb{R}^{n \times n}$ with
$$V_0^T N V_0 = \begin{bmatrix} H & R \\ 0 & H^T \end{bmatrix},$$
where $H$ is upper Hessenberg.

The $(2,1)$ block of the condensed form is diagonal and skew-symmetric, hence zero. -/
theorem IsSkewHamiltonian.exists_orthogonalSymplectic_hessenberg
    {N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hN : N.IsSkewHamiltonian) :
    ∃ V₀ ∈ orthoSymplecticGroup (Fin n) ℝ, ∃ H R : Matrix (Fin n) (Fin n) ℝ,
      V₀ᵀ * N * V₀ = fromBlocks H R 0 Hᵀ ∧ H.IsUpperHessenberg := by
  obtain ⟨V, hV, hH, hD⟩ := exists_orthogonalSymplectic_condensed (Or.inr hN)
  have hS := hN.transpose_mul_mul_of_mem_orthoSymplecticGroup hV
  rw [← fromBlocks_toBlocks (Vᵀ * N * V), isSkewHamiltonian_fromBlocks_iff] at hS
  have h0 : (Vᵀ * N * V).toBlocks₂₁ = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have := congrFun (congrFun hS.2.1 i) i
      rw [transpose_apply, Matrix.neg_apply] at this
      simp only [Matrix.zero_apply]
      linarith
    · exact hD hij
  refine ⟨V, hV, (Vᵀ * N * V).toBlocks₁₁, (Vᵀ * N * V).toBlocks₁₂, ?_, hH⟩
  conv_lhs => rw [← fromBlocks_toBlocks (Vᵀ * N * V), hS.1, h0]

/-- **The real skew-Hamiltonian Schur form** (§7.8.1 of [golub2013matrix], after (7.8.4)). Let
$N \in \mathbb{R}^{2n \times 2n}$ be skew-Hamiltonian. Then there are an orthogonal symplectic
$Q$ and matrices $T, R \in \mathbb{R}^{n \times n}$ with
$$Q^T N Q = \begin{bmatrix} T & R \\ 0 & T^T \end{bmatrix},$$
where $T$ is upper quasi-triangular.

The matrix is $Q = V_0 \operatorname{diag}(U, U)$, with $V_0$ from
`Matrix.IsSkewHamiltonian.exists_orthogonalSymplectic_hessenberg` and $U$ the real Schur factor
of $H$. -/
theorem IsSkewHamiltonian.exists_orthogonalSymplectic_schur
    {N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hN : N.IsSkewHamiltonian) :
    ∃ Q ∈ orthoSymplecticGroup (Fin n) ℝ, ∃ T R : Matrix (Fin n) (Fin n) ℝ,
      Qᵀ * N * Q = fromBlocks T R 0 Tᵀ ∧ T.IsQuasiUpperTriangular := by
  obtain ⟨V₀, hV, H, R, hHR, -⟩ := hN.exists_orthogonalSymplectic_hessenberg
  obtain ⟨U, hU, hUT⟩ := exists_orthogonal_conj_isQuasiUpperTriangular H
  refine ⟨V₀ * fromBlocks U 0 0 U, mul_mem hV (fromBlocks_diagonal_mem_orthoSymplecticGroup hU),
    Uᵀ * H * U, Uᵀ * R * U, ?_, hUT⟩
  have key : (V₀ * fromBlocks U 0 0 U)ᵀ * N * (V₀ * fromBlocks U 0 0 U)
      = (fromBlocks U 0 0 U)ᵀ * (V₀ᵀ * N * V₀) * fromBlocks U 0 0 U := by
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [key, hHR, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    transpose_mul, transpose_transpose, Matrix.mul_assoc]

end Condensed

end Matrix
