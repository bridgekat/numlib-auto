/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Numlib.NumericalAnalysis.LinearAlgebra.Preconditioner.BlockSaddle
import Numlib.NumericalAnalysis.PDE.DomainDecomposition.Schur
import Numlib.LinearAlgebra.Eigenspace.Pencil
import Numlib.LinearAlgebra.Matrix.SaddlePoint.ScalarDiagonal

/-!
# Elman, Silvester and Wathen, Section 9.1: General strategies for preconditioning

Section 9.1 of [elman2014finite] studies block preconditioners for the linear systems obtained from
steady Navier–Stokes discretizations. The velocity block $F$ may be nonsymmetric. The pressure Schur
operator is $BF^{-1}B^T+C$. The block identities specialize results from
`Numlib.NumericalAnalysis.LinearAlgebra.Preconditioner.BlockSaddle` and
`Numlib.LinearAlgebra.Matrix.Block.SchurComplement`.

## Main definitions

* Equations (9.1), (9.2) and (9.10), `ElmanSilvesterWathen.Chapter09.navierStokesSystemMatrix` is
  the stabilized saddle matrix.
* Equation (9.3), `ElmanSilvesterWathen.Chapter09.navierStokesBlockDiagonal` is the block diagonal
  preconditioner.
* Equations (9.6) and (9.11), `ElmanSilvesterWathen.Chapter09.navierStokesSchurComplement` is the
  positive-sign pressure Schur operator.
* Equation (9.7), `ElmanSilvesterWathen.Chapter09.navierStokesBlockTriangular` is the upper block
  triangular preconditioner.

## Main results

* Equations (9.4)–(9.5), `ElmanSilvesterWathen.Chapter09.equation_9_5` relates the diagonal pencil
  to the pressure pencil by $z \mapsto z(z-1)$, away from $1$.
* Problem 9.1, `ElmanSilvesterWathen.Chapter09.equation_9_5_one_multiplicities` gives the geometric
  and algebraic multiplicities at $1$.
* Problem 9.1, `ElmanSilvesterWathen.Chapter09.equation_9_5_diagonalizable` constructs the full
  eigenbasis from the pressure eigenbasis and velocity kernel.
* Section 9.1 after (9.6), `ElmanSilvesterWathen.Chapter09.navierStokes_ideal_blockDiagonal_gmres`
  gives the three-step bound for exact diagonal right preconditioning.
* Theorem 9.1, `ElmanSilvesterWathen.Chapter09.theorem_9_1` encloses the diagonal pencil eigenvalues
  other than $1$ in two rectangles.
* Equation (9.8), `ElmanSilvesterWathen.Chapter09.equation_9_8_eigenvector_velocity` gives the
  velocity component of a triangular pencil eigenvector away from $1$.
* Equation (9.8) and Problem 9.3, `ElmanSilvesterWathen.Chapter09.equation_9_8_spectrum` gives the
  characteristic polynomial of the right-preconditioned matrix.
* Theorem 9.2, `ElmanSilvesterWathen.Chapter09.theorem_9_2` identifies the physical iterates of
  exact diagonal and triangular right-preconditioned GMRES.
* Equation (9.9), `ElmanSilvesterWathen.Chapter09.equation_9_9` characterizes the two solves for the
  triangular preconditioner.
* Section 9.1 after (9.10), `ElmanSilvesterWathen.Chapter09.navierStokes_blockLU` gives the exact
  block factorization.
* Problem 9.2, `ElmanSilvesterWathen.Chapter09.navierStokes_ideal_blockTriangular_gmres` gives the
  two-step bound, and
  `ElmanSilvesterWathen.Chapter09.navierStokes_ideal_blockTriangular_gmres_one_iff` characterizes
  when a single step suffices.

## Proof outline

For Theorem 9.2, the initial residual is supported on the pressure coordinates. The triangular
method reduces to a pressure Krylov iteration. For the diagonal method, the even and odd Krylov
spaces split into a pressure subspace and its image in the velocity coordinates. The two consecutive
spaces give the same optimal pressure residual and admit a zero velocity residual.

## Conventions

* GMRES acts on Euclidean coordinates in exact arithmetic without restarts. A physical iterate $x$
  corresponds to the preconditioned variable $Mx$.

The comparison of GMRES iterates uses a nonsingular physical coefficient matrix. For enclosed flow
the constant-pressure mode needs to be removed before using this result.

## Deviations from the source

* **Section 9.1 after (9.6)** (correction). The three listed eigenvalues are possible values and
  three steps is an upper bound for exact diagonal GMRES.
* **Theorem 9.1** (generalization). The enclosing pressure rectangle can have zero imaginary
  half-width.
* **Equation (9.8)** (generalization). The velocity identity also holds with stabilization.
* **Problem 9.2** (correction). The exact triangular GMRES step count depends on the initial
  residual.

* **Problem 9.1** (reading). The root pair for each pressure mode is distinct. Different pressure
  modes may share eigenvalues.
-/

open Matrix
open scoped Matrix

namespace ElmanSilvesterWathen.Chapter09

section BlockAlgebra

variable {n m R : Type*} [Fintype n] [Fintype m] [CommRing R]

/-- **Equations (9.1), (9.2) and (9.10)** of [elman2014finite]. For velocity block $F$,
discrete divergence block $B$, and stabilization block $C$, the **system matrix** is
$K=\begin{bmatrix}F&B^T\\ B&-C\end{bmatrix}$. The unstabilized system sets $C=0$. -/
abbrev navierStokesSystemMatrix (F : Matrix n n R) (B : Matrix m n R) (C : Matrix m m R) :
    Matrix (n ⊕ m) (n ⊕ m) R :=
  fromBlocks F Bᵀ B (-C)

/-- **Equation (9.3)** of [elman2014finite]. The **block diagonal preconditioner** with
velocity and pressure blocks $M_F$ and $M_S$ is $\operatorname{diag}(M_F,M_S)$. -/
abbrev navierStokesBlockDiagonal (MF : Matrix n n R) (MS : Matrix m m R) :
    Matrix (n ⊕ m) (n ⊕ m) R :=
  fromBlocks MF 0 0 MS

/-- **Equation (9.7)** of [elman2014finite]. The **block triangular preconditioner** is
$\begin{bmatrix}M_F&B^T\\0&-M_S\end{bmatrix}$. -/
abbrev navierStokesBlockTriangular (MF : Matrix n n R) (B : Matrix m n R) (MS : Matrix m m R) :
    Matrix (n ⊕ m) (n ⊕ m) R :=
  fromBlocks MF Bᵀ 0 (-MS)

variable [DecidableEq n] [DecidableEq m]
variable {F MF : Matrix n n R} {B : Matrix m n R} {C MS : Matrix m m R}

/-- **Equations (9.6) and (9.11)** of [elman2014finite]. The **pressure Schur operator**
is $S=BF^{-1}B^T+C$. The matrix inverse in this formula is zero by convention if $F$ is
singular. -/
noncomputable def navierStokesSchurComplement (F : Matrix n n R) (B : Matrix m n R)
    (C : Matrix m m R) : Matrix m m R :=
  B * F⁻¹ * Bᵀ + C

omit [Fintype m] [DecidableEq m] in
/-- The conventional signed matrix Schur complement of the velocity block is $-S$. -/
theorem navierStokesSystemMatrix_schurComplement :
    (navierStokesSystemMatrix F B C).schurComplement = -navierStokesSchurComplement F B C := by
  rw [schurComplement_fromBlocks, navierStokesSchurComplement, neg_add, sub_eq_add_neg, add_comm]

/-- The right-preconditioned velocity and pressure blocks for diagonal preconditioning
with exact velocity block $F$ and invertible pressure block $M_S$. -/
theorem navierStokes_rightPreconditioned_blockDiagonal (hF : IsUnit F) (hMS : IsUnit MS) :
    navierStokesSystemMatrix F B C * (navierStokesBlockDiagonal F MS)⁻¹ =
      fromBlocks 1 (Bᵀ * MS⁻¹) (B * F⁻¹) (-(C * MS⁻¹)) := by
  rw [inv_fromBlocks_diag_of_isUnit hF hMS, fromBlocks_multiply]
  simp [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hF)]

/-- Right preconditioning by the upper block triangular matrix with exact velocity block $F$
gives a lower block triangular matrix with diagonal blocks $I$ and $SM_S^{-1}$. -/
theorem navierStokes_rightPreconditioned_blockTriangular (hF : IsUnit F) (hMS : IsUnit MS) :
    navierStokesSystemMatrix F B C * (navierStokesBlockTriangular F B MS)⁻¹ =
      fromBlocks 1 0 (B * F⁻¹) (navierStokesSchurComplement F B C * MS⁻¹) := by
  rw [inv_fromBlocks_upper Bᵀ hF hMS.neg, nonsing_inv_neg_eq_neg, fromBlocks_multiply]
  have hFF := mul_nonsing_inv F ((isUnit_iff_isUnit_det F).mp hF)
  simp [navierStokesSchurComplement, Matrix.add_mul, ← Matrix.mul_assoc, hFF]

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
private theorem smul_sumElim (a : R) (u : n → R) (p : m → R) :
    a • Sum.elim u p = Sum.elim (a • u) (a • p) := by
  funext i
  cases i <;> rfl

/-- When the velocity block is invertible, the pressure Schur operator is invertible
exactly when the full saddle matrix is invertible. -/
theorem navierStokesSchurComplement_isUnit_iff (hF : IsUnit F) :
    IsUnit (navierStokesSchurComplement F B C) ↔ IsUnit (navierStokesSystemMatrix F B C) := by
  have h := isUnit_schurComplement_iff (A := navierStokesSystemMatrix F B C)
    (show IsUnit (navierStokesSystemMatrix F B C).toBlocks₁₁ from hF)
  rw [navierStokesSystemMatrix_schurComplement] at h
  exact ⟨fun hS => h.mp hS.neg, fun hK => by simpa using (h.mpr hK).neg⟩

/-- **Equation (9.8)** and **Problem 9.3** of [elman2014finite]. With invertible velocity
and pressure blocks $F$ and $M_S$, the right-preconditioned matrix for the triangular
preconditioner has characteristic polynomial
$$(X-1)^{n_u}\operatorname{charpoly}(SM_S^{-1}).$$
The factor $(X-1)^{n_u}$ accounts for the velocity contribution to the multiplicity of $1$. -/
theorem equation_9_8_spectrum (hF : IsUnit F) (hMS : IsUnit MS) :
    (navierStokesSystemMatrix F B C * (navierStokesBlockTriangular F B MS)⁻¹).charpoly =
      (Polynomial.X - 1) ^ Fintype.card n *
        (navierStokesSchurComplement F B C * MS⁻¹).charpoly := by
  rw [navierStokes_rightPreconditioned_blockTriangular hF hMS,
    charpoly_fromBlocks_zero₁₂, charpoly_one]

omit [DecidableEq n] [DecidableEq m] in
/-- **Equation (9.9)** of [elman2014finite]. Applying the upper block triangular
preconditioner to $(w,s)$ gives $(v,q)$ if and only if
$$M_Ss=-q\qquad\text{and}\qquad M_Fw=v-B^Ts.$$ -/
theorem equation_9_9 (w v : n → R) (s q : m → R) :
    navierStokesBlockTriangular MF B MS *ᵥ Sum.elim w s = Sum.elim v q ↔
      MS *ᵥ s = -q ∧ MF *ᵥ w = v - Bᵀ *ᵥ s := by
  simp only [navierStokesBlockTriangular, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, zero_add, neg_mulVec, Sum.elim_eq_iff, neg_eq_iff_eq_neg, ← eq_sub_iff_add_eq]
  exact and_comm

/-- **Section 9.1** of [elman2014finite], block factorization. For invertible velocity block $F$,
the matrix $K$ factors as
$$K=\begin{bmatrix}I&0\\ BF^{-1}&I\end{bmatrix}
       \begin{bmatrix}F&B^T\\0&-S\end{bmatrix}.$$ -/
theorem navierStokes_blockLU (hF : IsUnit F) :
    navierStokesSystemMatrix F B C =
      fromBlocks 1 0 (B * F⁻¹) 1 *
        navierStokesBlockTriangular F B (navierStokesSchurComplement F B C) := by
  simpa only [navierStokesSystemMatrix_schurComplement] using
    (fromBlocks_eq_mul_fromBlocks_schurComplement (E := Bᵀ) (F := B) (C := -C) hF)

/-- For invertible $F$ and $S$, right preconditioning by the exact upper factor produces
the unit lower triangular factor with subdiagonal block $BF^{-1}$. -/
theorem navierStokes_ideal_rightPreconditioned (hF : IsUnit F)
    (hS : IsUnit (navierStokesSchurComplement F B C)) :
    navierStokesSystemMatrix F B C *
        (navierStokesBlockTriangular F B (navierStokesSchurComplement F B C))⁻¹ =
      fromBlocks 1 0 (B * F⁻¹) 1 := by
  rw [navierStokes_rightPreconditioned_blockTriangular hF hS,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS)]

end BlockAlgebra

section BlockPencils

variable {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
variable [Field 𝕜]
variable {F : Matrix n n 𝕜} {B : Matrix m n 𝕜} {C MS : Matrix m m 𝕜}

omit [DecidableEq n] [DecidableEq m] in
private theorem blockDiagonal_pencil_equations (z : 𝕜) (u : n → 𝕜) (p : m → 𝕜) :
    navierStokesSystemMatrix F B 0 *ᵥ Sum.elim u p =
      z • (navierStokesBlockDiagonal F MS *ᵥ Sum.elim u p) ↔
    Bᵀ *ᵥ p = (z - 1) • (F *ᵥ u) ∧ B *ᵥ u = z • (MS *ᵥ p) := by
  simp only [navierStokesSystemMatrix, navierStokesBlockDiagonal, fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, smul_sumElim, Sum.elim_eq_iff, neg_zero,
    zero_mulVec, zero_add, add_zero, sub_smul, one_smul]
  rw [eq_sub_iff_add_eq, add_comm (Bᵀ *ᵥ p)]

omit [DecidableEq m] in
/-- **Equations (9.4)–(9.5)** of [elman2014finite]. At $z\ne 1$, a nonzero pressure
eigenvector for the pencil $(S,M_S)$ with eigenvalue $z(z-1)$ lifts to the block pencil
by taking $u=(z-1)^{-1} F^{-1}B^Tp$. Every block eigenvector at $z$ has this form. -/
theorem equation_9_5_eigenvector_iff (hF : IsUnit F) {z : 𝕜} (hz : z ≠ 1)
    (u : n → 𝕜) (p : m → 𝕜) :
    HasPencilEigenvector (navierStokesSystemMatrix F B 0)
        (navierStokesBlockDiagonal F MS) z (Sum.elim u p) ↔
      u = (z - 1)⁻¹ • (F⁻¹ *ᵥ (Bᵀ *ᵥ p)) ∧
        HasPencilEigenvector (navierStokesSchurComplement F B 0) MS (z * (z - 1)) p := by
  have hzd : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hdet := (isUnit_iff_isUnit_det _).mp hF
  have hS : navierStokesSchurComplement F B 0 *ᵥ p = B *ᵥ (F⁻¹ *ᵥ (Bᵀ *ᵥ p)) := by
    simp [navierStokesSchurComplement, mulVec_mulVec, Matrix.mul_assoc]
  have huiff : Bᵀ *ᵥ p = (z - 1) • (F *ᵥ u) ↔
      u = (z - 1)⁻¹ • (F⁻¹ *ᵥ (Bᵀ *ᵥ p)) := by
    constructor
    · intro h
      rw [h, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec,
        inv_smul_smul₀ hzd]
    · intro h
      rw [h, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec,
        smul_inv_smul₀ hzd]
  rw [HasPencilEigenvector, blockDiagonal_pencil_equations, huiff]
  constructor
  · rintro ⟨hne, hu, hp⟩
    refine ⟨hu, fun h0 => hne ?_, ?_⟩
    · simp [hu, h0]
    · have h := congrArg ((z - 1) • ·) hp
      rw [hu, mulVec_smul, smul_inv_smul₀ hzd, smul_smul, mul_comm (z - 1) z] at h
      exact hS.trans h
  · rintro ⟨hu, hne, hp⟩
    refine ⟨fun h => hne (funext fun i => congrFun h (Sum.inr i)), hu, ?_⟩
    rw [hu, mulVec_smul, ← hS, hp, mul_comm z, mul_smul, inv_smul_smul₀ hzd]

/-- **Equation (9.5)** of [elman2014finite]. For $z\ne 1$, $z$ belongs to the spectrum of
the unstabilized block diagonal pencil exactly when $z(z-1)$ belongs to the pressure pencil. -/
theorem equation_9_5 (hF : IsUnit F) {z : 𝕜} (hz : z ≠ 1) :
    z ∈ pencilSpectrum (navierStokesSystemMatrix F B 0) (navierStokesBlockDiagonal F MS) ↔
      z * (z - 1) ∈ pencilSpectrum (navierStokesSchurComplement F B 0) MS := by
  rw [mem_pencilSpectrum_iff_exists, mem_pencilSpectrum_iff_exists]
  constructor
  · rintro ⟨x, hx⟩
    have he : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      funext i
      cases i <;> rfl
    rw [← he] at hx
    exact ⟨_, ((equation_9_5_eigenvector_iff hF hz _ _).mp hx).2⟩
  · rintro ⟨p, hp⟩
    exact ⟨_, (equation_9_5_eigenvector_iff hF hz _ p).mpr ⟨rfl, hp⟩⟩

/-- **Equation (9.4)** and **Problem 9.1** of [elman2014finite]. For an invertible
unstabilized saddle system and invertible $F$, the eigenvectors for $1$ are exactly
the pairs $(u,0)$ with nonzero $u$ and $Bu=0$. -/
theorem equation_9_5_one_eigenvector_iff (hF : IsUnit F)
    (hK : IsUnit (navierStokesSystemMatrix F B 0)) (u : n → 𝕜) (p : m → 𝕜) :
    HasPencilEigenvector (navierStokesSystemMatrix F B 0)
        (navierStokesBlockDiagonal F MS) 1 (Sum.elim u p) ↔
      u ≠ 0 ∧ B *ᵥ u = 0 ∧ p = 0 := by
  have hS := (navierStokesSchurComplement_isUnit_iff hF).mpr hK
  rw [HasPencilEigenvector, blockDiagonal_pencil_equations]
  simp only [sub_self, zero_smul, one_smul]
  constructor
  · rintro ⟨hne, hp, hu⟩
    have hp0 := mulVec_injective_of_isUnit hS (show
        navierStokesSchurComplement F B 0 *ᵥ p =
          navierStokesSchurComplement F B 0 *ᵥ 0 by
      simp [navierStokesSchurComplement, ← mulVec_mulVec, hp])
    exact ⟨fun h0 => hne (by simp [h0, hp0]), by simpa [hp0] using hu, hp0⟩
  · rintro ⟨hne, hu, rfl⟩
    exact ⟨fun h => hne (funext fun i => congrFun h (Sum.inl i)), by simp, by simpa using hu⟩

omit [DecidableEq m] in
/-- **Equation (9.8)** of [elman2014finite]. For an eigenvalue $\lambda\ne 1$ of the
triangular pencil, the velocity component is $u=-F^{-1}B^Tp$.

**Generalization.** The conclusion also holds with pressure stabilization, since the
first block equation is independent of the stabilization block. -/
theorem equation_9_8_eigenvector_velocity (hF : IsUnit F) {z : 𝕜} (hz : z ≠ 1)
    {u : n → 𝕜} {p : m → 𝕜}
    (hx : HasPencilEigenvector (navierStokesSystemMatrix F B C)
      (navierStokesBlockTriangular F B MS) z (Sum.elim u p)) :
    u = -(F⁻¹ *ᵥ (Bᵀ *ᵥ p)) := by
  have hu := hx.2
  simp only [navierStokesSystemMatrix, navierStokesBlockTriangular, fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, smul_sumElim, Sum.elim_eq_iff] at hu
  have hz : F *ᵥ u + Bᵀ *ᵥ p = 0 := by
    apply (smul_eq_zero.mp (show (1 - z) • (F *ᵥ u + Bᵀ *ᵥ p) = 0 by
      rw [sub_smul, one_smul, ← hu.1, sub_self])).resolve_left (sub_ne_zero.mpr hz.symm)
  apply mulVec_injective_of_isUnit hF
  rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hF), one_mulVec]
  exact eq_neg_of_add_eq_zero_left hz

/-- **Problem 9.1** of [elman2014finite]. For the invertible unstabilized system and
invertible diagonal blocks, the geometric and algebraic multiplicities of $1$ for right
block-diagonal preconditioning both equal $n_u-n_p$. A zero multiplicity means $1$ is absent. -/
theorem equation_9_5_one_multiplicities (hF : IsUnit F) (hMS : IsUnit MS)
    (hK : IsUnit (navierStokesSystemMatrix F B 0)) :
    let D := navierStokesSystemMatrix F B 0 * (navierStokesBlockDiagonal F MS)⁻¹
    let d := Fintype.card n - Fintype.card m
    Module.finrank 𝕜 (Module.End.eigenspace D.toLin' 1) = d ∧
      D.charpoly.rootMultiplicity 1 = d := by
  dsimp only
  have hS := (navierStokesSchurComplement_isUnit_iff hF).mpr hK
  rw [navierStokes_rightPreconditioned_blockDiagonal hF hMS, zero_mul, neg_zero]
  apply one_multiplicities_fromBlocks_one_zero
  rw [← Matrix.mul_assoc, ← show navierStokesSchurComplement F B 0 = B * F⁻¹ * Bᵀ by
    simp [navierStokesSchurComplement]]
  exact hS.mul (isUnit_nonsing_inv_iff.mpr hMS)

/-- **Section 9.1, after (9.6)** of [elman2014finite]. The exact diagonal pencil has
no eigenvalues outside $\{1,(1+\sqrt{5})/2,(1-\sqrt{5})/2\}$.

**Correction.** The displayed set bounds the spectrum. In particular, $1$ is absent
when the velocity and pressure dimensions are equal and the saddle matrix is invertible. -/
theorem navierStokes_ideal_blockDiagonal_eigenvalue {F : Matrix n n ℂ} {B : Matrix m n ℂ}
    (hF : IsUnit F) (hK : IsUnit (navierStokesSystemMatrix F B 0))
    {z : ℂ} (hz : z ∈ pencilSpectrum (navierStokesSystemMatrix F B 0)
      (navierStokesBlockDiagonal F (navierStokesSchurComplement F B 0))) :
    z = 1 ∨ z = (1 + (Real.sqrt 5 : ℂ)) / 2 ∨ z = (1 - (Real.sqrt 5 : ℂ)) / 2 := by
  by_cases h1 : z = 1
  · exact Or.inl h1
  right
  let S := navierStokesSchurComplement F B 0
  have hS : IsUnit S := (navierStokesSchurComplement_isUnit_iff hF).mpr hK
  obtain ⟨p, hp, hμ⟩ := (mem_pencilSpectrum_iff_exists S S _).mp
    ((equation_9_5 hF h1).mp hz)
  have hSp : S *ᵥ p ≠ 0 := fun h => hp (mulVec_injective_of_isUnit hS (by simpa using h))
  have hprod : (z * (z - 1) - 1) • (S *ᵥ p) = 0 := by
    rw [sub_smul, one_smul, ← hμ, sub_self]
  have hq := sub_eq_zero.mp ((smul_eq_zero.mp hprod).resolve_right hSp)
  have hsqrt : (↑(Real.sqrt 5) : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hfactor : (z - (1 + (Real.sqrt 5 : ℂ)) / 2) *
      (z - (1 - (Real.sqrt 5 : ℂ)) / 2) = 0 := by
    calc
      _ = z * (z - 1) - 1 - ((Real.sqrt 5 : ℂ) ^ 2 - 5) / 4 := by ring
      _ = 0 := by rw [hq, hsqrt]; norm_num
  exact (mul_eq_zero.mp hfactor).imp sub_eq_zero.mp sub_eq_zero.mp

private theorem quadratic_pencil_rectangle {z : ℂ} {a b c : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c)
    (hre : (z * (z - 1)).re ∈ Set.Icc a b) (him : |(z * (z - 1)).im| ≤ c) :
    let A := Real.sqrt (1 + 4 * a)
    let B := Real.sqrt ((1 + 4 * b + Real.sqrt (1 + 8 * b + 16 * (b ^ 2 + c ^ 2))) / 2)
    (z.re ∈ Set.Icc ((1 + A) / 2) ((1 + B) / 2) ∨
      z.re ∈ Set.Icc ((1 - B) / 2) ((1 - A) / 2)) ∧ |z.im| ≤ c / A := by
  let q := z * (z - 1)
  let σ := 2 * z.re - 1
  have hRe : σ ^ 2 - 4 * z.im ^ 2 = 1 + 4 * q.re := by
    dsimp [σ, q]
    simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, sub_zero]
    ring
  have hIm : σ * z.im = q.im := by
    dsimp [σ, q]
    simp only [Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, sub_zero]
    ring
  have hσlo : Real.sqrt (1 + 4 * a) ≤ |σ| := by
    apply (Real.sqrt_le_left (abs_nonneg σ)).2
    rw [sq_abs]
    nlinarith [hre.1, sq_nonneg z.im]
  have hnormSq : (σ ^ 2 + 4 * z.im ^ 2) ^ 2 = (1 + 4 * q.re) ^ 2 + 16 * q.im ^ 2 := by
    rw [← hRe, ← hIm]
    ring
  have hqr : (1 + 4 * q.re) ^ 2 ≤ (1 + 4 * b) ^ 2 :=
    sq_le_sq' (by linarith [hre.1, hre.2]) (by linarith [hre.2])
  have hqi : q.im ^ 2 ≤ c ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hc]
    exact him
  have hsize : σ ^ 2 + 4 * z.im ^ 2 ≤ Real.sqrt (1 + 8 * b + 16 * (b ^ 2 + c ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    rw [hnormSq]
    nlinarith only [hqr, hqi]
  have hσhi : |σ| ≤
      Real.sqrt ((1 + 4 * b + Real.sqrt (1 + 8 * b + 16 * (b ^ 2 + c ^ 2))) / 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith [hre.2]
  dsimp only
  constructor
  · by_cases hs : 0 ≤ σ
    · rw [abs_of_nonneg hs] at hσlo hσhi
      exact Or.inl ⟨by dsimp [σ] at hσlo; linarith, by dsimp [σ] at hσhi; linarith⟩
    · rw [abs_of_neg (lt_of_not_ge hs)] at hσlo hσhi
      exact Or.inr ⟨by dsimp [σ] at hσhi; linarith, by dsimp [σ] at hσlo; linarith⟩
  · apply (le_div_iff₀ (Real.sqrt_pos.2 (by linarith))).2
    calc
      |z.im| * Real.sqrt (1 + 4 * a) ≤ |z.im| * |σ| :=
        mul_le_mul_of_nonneg_left hσlo (abs_nonneg _)
      _ = |q.im| := by rw [mul_comm, ← abs_mul, hIm]
      _ ≤ c := him

/-- **Theorem 9.1** of [elman2014finite]. If the pressure eigenvalues lie in
$[a,b]\times[-c,c]$ with $a>0$, each eigenvalue of the unstabilized block diagonal
pencil is $1$ or lies in one of the two stated rectangles. Their real intervals are
$[(1+\widehat a)/2,(1+\widehat b)/2]$ and $[(1-\widehat b)/2,(1-\widehat a)/2]$,
and both have imaginary half-width $c/\widehat a$, with $\widehat a=\sqrt{1+4a}$ and
$\widehat b=\sqrt{(1+4b+\sqrt{1+8b+16(b^2+c^2)})/2}$.

**Generalization.** The imaginary half-width may be zero, and the finite eigenvalue
implication only requires invertibility of the velocity block. -/
theorem theorem_9_1 {F : Matrix n n ℂ} {B : Matrix m n ℂ} {MS : Matrix m m ℂ}
    (hF : IsUnit F) {a b c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hpressure : ∀ q ∈ pencilSpectrum (navierStokesSchurComplement F B 0) MS,
      q.re ∈ Set.Icc a b ∧ |q.im| ≤ c)
    {z : ℂ} (hz : z ∈ pencilSpectrum (navierStokesSystemMatrix F B 0)
      (navierStokesBlockDiagonal F MS)) :
    let A := Real.sqrt (1 + 4 * a)
    let B := Real.sqrt ((1 + 4 * b + Real.sqrt (1 + 8 * b + 16 * (b ^ 2 + c ^ 2))) / 2)
    z = 1 ∨
      (z.re ∈ Set.Icc ((1 + A) / 2) ((1 + B) / 2) ∨
        z.re ∈ Set.Icc ((1 - B) / 2) ((1 - A) / 2)) ∧ |z.im| ≤ c / A := by
  by_cases h1 : z = 1
  · exact Or.inl h1
  · obtain ⟨hre, him⟩ := hpressure _ ((equation_9_5 hF h1).mp hz)
    exact Or.inr (quadratic_pencil_rectangle ha hc hre him)

private theorem blockPencil_roots {q : ℂ} (hq : q ≠ 0) (hquarter : q ≠ -1 / 4) :
    ∃ zPlus zMinus : ℂ, zPlus * (zPlus - 1) = q ∧ zMinus * (zMinus - 1) = q ∧
      zPlus ≠ zMinus ∧ zPlus ≠ 1 ∧ zMinus ≠ 1 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 + 4 * q) (n := 2) (by decide)
  have hs₀ : s ≠ 0 := by
    intro h
    subst s
    simp only [zero_pow (by decide : 2 ≠ 0)] at hs
    apply hquarter
    linear_combination -hs / 4
  let zPlus := (1 + s) / 2
  let zMinus := (1 - s) / 2
  have hPlus : zPlus * (zPlus - 1) = q := by
    dsimp [zPlus]
    linear_combination hs / 4
  have hMinus : zMinus * (zMinus - 1) = q := by
    dsimp [zMinus]
    linear_combination hs / 4
  have hne : zPlus ≠ zMinus := by
    intro h
    apply hs₀
    dsimp [zPlus, zMinus] at h
    linear_combination h
  have h1 {z : ℂ} (hz : z * (z - 1) = q) : z ≠ 1 :=
    fun he => hq (by simpa [he] using hz.symm)
  exact ⟨zPlus, zMinus, hPlus, hMinus, hne, h1 hPlus, h1 hMinus⟩

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
private theorem blockPencil_separate_lifts {T : Submodule ℂ (n ⊕ m → ℂ)}
    {u : n → ℂ} {p : m → ℂ} {a b : ℂ} (hab : a ≠ b)
    (ha : Sum.elim (a • u) p ∈ T) (hb : Sum.elim (b • u) p ∈ T) :
    Sum.elim u (0 : m → ℂ) ∈ T ∧ Sum.elim (0 : n → ℂ) p ∈ T := by
  have hdiff : Sum.elim (a • u) p - Sum.elim (b • u) p =
      (a - b) • Sum.elim u (0 : m → ℂ) := by
    funext i
    cases i <;> simp [Pi.sub_apply, Pi.smul_apply, sub_mul]
  have hu : Sum.elim u (0 : m → ℂ) ∈ T := by
    have h := T.sub_mem ha hb
    rw [hdiff] at h
    simpa only [inv_smul_smul₀ (sub_ne_zero.mpr hab)] using T.smul_mem (a - b)⁻¹ h
  refine ⟨hu, ?_⟩
  have hp : Sum.elim (a • u) p - a • Sum.elim u (0 : m → ℂ) =
      Sum.elim (0 : n → ℂ) p := by
    funext i
    cases i <;> simp [Pi.sub_apply, Pi.smul_apply]
  rw [← hp]
  exact T.sub_mem ha (T.smul_mem _ hu)

private theorem blockPencil_mem_of_basis {ι V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (b : Module.Basis ι ℂ V) (f : V →ₗ[ℂ] W)
    (T : Submodule ℂ W) (hb : ∀ i, f (b i) ∈ T) (v : V) : f v ∈ T := by
  have h : (⊤ : Submodule ℂ V) ≤ T.comap f := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hb i
  exact h (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ V))

omit [Fintype m] [DecidableEq n] [DecidableEq m] in
private theorem blockPencil_span_of_blocks {B : Matrix m n ℂ}
    (W : (m → ℂ) →ₗ[ℂ] (n → ℂ)) (hBW : Function.Surjective (B.mulVecLin.comp W))
    {ι κ : Type*} (pressureBasis : Module.Basis ι ℂ (m → ℂ))
    (kernelBasis : Module.Basis κ ℂ (LinearMap.ker B.mulVecLin))
    (T : Submodule ℂ (n ⊕ m → ℂ))
    (hkernel : ∀ j, Sum.elim (kernelBasis j).val (0 : m → ℂ) ∈ T)
    (hpressure : ∀ i, Sum.elim (W (pressureBasis i)) (0 : m → ℂ) ∈ T ∧
      Sum.elim (0 : n → ℂ) (pressureBasis i) ∈ T) :
    ⊤ ≤ T := by
  let pack := (LinearEquiv.sumArrowLequivProdArrow n m ℂ ℂ).symm.toLinearMap
  let J := pack.comp (LinearMap.inl ℂ (n → ℂ) (m → ℂ))
  let P := pack.comp (LinearMap.inr ℂ (n → ℂ) (m → ℂ))
  have hJ (u : n → ℂ) : J u = Sum.elim u 0 := by
    funext j
    cases j <;> rfl
  have hP (p : m → ℂ) : P p = Sum.elim (0 : n → ℂ) p := by
    funext j
    cases j <;> rfl
  intro x _
  let u := x ∘ Sum.inl
  let p := x ∘ Sum.inr
  obtain ⟨t, ht⟩ := hBW (B *ᵥ u)
  have hWt : B *ᵥ W t = B *ᵥ u := ht
  let k : LinearMap.ker B.mulVecLin := ⟨u - W t, by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, hWt, sub_self]⟩
  have hker : J k.val ∈ T := blockPencil_mem_of_basis kernelBasis
    (J.comp (LinearMap.ker B.mulVecLin).subtype) T (fun j => by
      change J (kernelBasis j).val ∈ T
      rw [hJ]
      exact hkernel j) k
  have hlift : J (W t) ∈ T := blockPencil_mem_of_basis pressureBasis (J.comp W) T
    (fun i => by change J (W (pressureBasis i)) ∈ T; rw [hJ]; exact (hpressure i).1) t
  have hpres : P p ∈ T := blockPencil_mem_of_basis pressureBasis P T
    (fun i => by rw [hP]; exact (hpressure i).2) p
  have hx : J k.val + J (W t) + P p = x := by
    change J (u - W t) + J (W t) + P p = x
    rw [← map_add, sub_add_cancel, hJ, hP]
    funext j
    cases j <;> simp [u, p]
  rw [← hx]
  exact T.add_mem (T.add_mem hker hlift) hpres

/-- **Problem 9.1** of [elman2014finite]. Let the unstabilized saddle matrix and its
velocity block be invertible, and let the pressure pencil have a complex eigenbasis with
eigenvalues $q_i\ne-1/4$. For each pressure basis vector $p_i$, lift at the two distinct
roots $z_+,z_-$ of $z(z-1)=q_i$ by taking $((z-1)^{-1}F^{-1}B^Tp_i,p_i)$.
Together with the vectors $(u,0)$ from any basis of $\ker B$, the lifts form an
eigenbasis of the block diagonal pencil. The two lifts per pressure basis vector
count eigenvalues with multiplicity.

**Reading.** Distinctness holds between the two roots for each pressure mode. Different
pressure modes may share eigenvalues. -/
theorem equation_9_5_diagonalizable {F : Matrix n n ℂ} {B : Matrix m n ℂ}
    {MS : Matrix m m ℂ} (hF : IsUnit F) (hK : IsUnit (navierStokesSystemMatrix F B 0))
    {ι κ : Type*} [Finite ι] [Finite κ]
    (pressureBasis : Module.Basis ι ℂ (m → ℂ))
    (kernelBasis : Module.Basis κ ℂ (LinearMap.ker B.mulVecLin)) (q : ι → ℂ)
    (hpressure : ∀ i, HasPencilEigenvector (navierStokesSchurComplement F B 0) MS
      (q i) (pressureBasis i))
    (hquarter : ∀ i, q i ≠ -1 / 4) :
    let lift (z : ℂ) (p : m → ℂ) := Sum.elim ((z - 1)⁻¹ • (F⁻¹ *ᵥ (Bᵀ *ᵥ p))) p
    ∃ zPlus zMinus : ι → ℂ,
      (∀ i, zPlus i * (zPlus i - 1) = q i ∧ zMinus i * (zMinus i - 1) = q i ∧
        zPlus i ≠ zMinus i ∧ zPlus i ≠ 1 ∧ zMinus i ≠ 1) ∧
      ∃ b : Module.Basis (κ ⊕ (ι ⊕ ι)) ℂ (n ⊕ m → ℂ),
        ⇑b = Sum.elim (fun j => Sum.elim (kernelBasis j).val 0)
          (Sum.elim (fun i => lift (zPlus i) (pressureBasis i))
            (fun i => lift (zMinus i) (pressureBasis i))) ∧
        ∀ j, HasPencilEigenvector (navierStokesSystemMatrix F B 0)
          (navierStokesBlockDiagonal F MS)
          (Sum.elim (fun _ => 1) (Sum.elim zPlus zMinus) j) (b j) := by
  intro lift
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let S := navierStokesSchurComplement F B 0
  have hS : IsUnit S := (navierStokesSchurComplement_isUnit_iff hF).mpr hK
  have hq (i : ι) : q i ≠ 0 := by
    intro h
    have he := (hpressure i).2
    rw [h, zero_smul] at he
    apply (hpressure i).1
    exact mulVec_injective_of_isUnit hS (by simpa using he)
  choose zPlus zMinus hPlus hMinus hne hPlus1 hMinus1 using
    fun i => blockPencil_roots (hq i) (hquarter i)
  let vectors : κ ⊕ (ι ⊕ ι) → (n ⊕ m → ℂ) :=
    Sum.elim (fun j => Sum.elim (kernelBasis j).val 0)
      (Sum.elim (fun i => lift (zPlus i) (pressureBasis i))
        (fun i => lift (zMinus i) (pressureBasis i)))
  let T := Submodule.span ℂ (Set.range vectors)
  have hvectors (j) : vectors j ∈ T := Submodule.subset_span ⟨j, rfl⟩
  let W := (F⁻¹ * Bᵀ).mulVecLin
  have hW (p : m → ℂ) : W p = F⁻¹ *ᵥ (Bᵀ *ᵥ p) := mulVec_mulVec _ _ _ |>.symm
  have hSapply (p : m → ℂ) : B *ᵥ W p = S *ᵥ p := by
    rw [hW, mulVec_mulVec, mulVec_mulVec]
    simp [S, navierStokesSchurComplement, Matrix.mul_assoc]
  have hBW : Function.Surjective (B.mulVecLin.comp W) := by
    intro y
    refine ⟨S⁻¹ *ᵥ y, ?_⟩
    change B *ᵥ W (S⁻¹ *ᵥ y) = y
    rw [hSapply, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS), one_mulVec]
  have hspan : ⊤ ≤ T := by
    apply blockPencil_span_of_blocks W hBW pressureBasis kernelBasis T
      (fun j => hvectors (Sum.inl j))
    intro i
    rw [hW]
    apply blockPencil_separate_lifts (a := (zPlus i - 1)⁻¹) (b := (zMinus i - 1)⁻¹)
    · exact fun h => hne i (sub_left_inj.mp (inv_injective h))
    · exact hvectors (Sum.inr (Sum.inl i))
    · exact hvectors (Sum.inr (Sum.inr i))
  have hcard : Fintype.card (κ ⊕ (ι ⊕ ι)) = Module.finrank ℂ (n ⊕ m → ℂ) := by
    have hB : Function.Surjective B.mulVecLin :=
      Function.Surjective.of_comp (show Function.Surjective (B.mulVecLin ∘ W) from hBW)
    have hdim := B.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hB, finrank_top, Module.finrank_pi, Module.finrank_pi,
      Module.finrank_eq_card_basis kernelBasis] at hdim
    have hPressureCard : Fintype.card ι = Fintype.card m := by
      rw [← Module.finrank_eq_card_basis pressureBasis, Module.finrank_pi]
    simp only [Fintype.card_sum, Module.finrank_pi, hPressureCard]
    omega
  let basis := basisOfTopLeSpanOfCardEqFinrank vectors hspan hcard
  have hb : ⇑basis = vectors := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  have hLift (i : ι) (z : ℂ) (hz : z ≠ 1) (h : z * (z - 1) = q i) :
      HasPencilEigenvector (navierStokesSystemMatrix F B 0) (navierStokesBlockDiagonal F MS)
        z (lift z (pressureBasis i)) := by
    apply (equation_9_5_eigenvector_iff hF hz _ _).mpr
    exact ⟨rfl, h ▸ hpressure i⟩
  refine ⟨zPlus, zMinus,
    (fun i => ⟨hPlus i, hMinus i, hne i, hPlus1 i, hMinus1 i⟩), basis, hb, ?_⟩
  intro j
  rw [hb]
  rcases j with j | (i | i)
  · exact (equation_9_5_one_eigenvector_iff hF hK _ _).mpr
      ⟨fun hz => kernelBasis.ne_zero j (Subtype.ext hz), (kernelBasis j).property, rfl⟩
  · exact hLift i (zPlus i) (hPlus1 i) (hPlus i)
  · exact hLift i (zMinus i) (hMinus1 i) (hMinus i)

end BlockPencils


section GMRES

open Krylov
open scoped InnerProductSpace

private theorem subspace_succ_seed {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Module.End ℝ E) (r : E) (k : ℕ) :
    subspace A r (k + 1) = (ℝ ∙ r) ⊔ (subspace A r k).map A := by
  apply le_antisymm
  · rw [subspace_eq_span_image_Iio, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    cases i with
    | zero => exact Submodule.mem_sup_left (by simp)
    | succ i =>
      change (A ^ (i + 1)) r ∈ _
      rw [pow_succ', Module.End.mul_apply]
      exact Submodule.mem_sup_right (Submodule.mem_map_of_mem
        (pow_apply_mem_subspace A r (Nat.lt_of_succ_lt_succ hi)))
  · rw [← subspace_one A r]
    exact sup_le (subspace_mono A r (by omega)) (map_subspace_le A r k)

private theorem sup_map_add {P E : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup E] [Module ℝ E] (S : Submodule ℝ P) (L H : P →ₗ[ℝ] E) :
    S.map L ⊔ S.map (L + H) = S.map L ⊔ S.map H := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem hx))
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem hx))
  · refine sup_le le_sup_left ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : (L + H) x - L x = H x := by simp
    rw [← hx']
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_map_of_mem hx))
      (Submodule.mem_sup_left (Submodule.mem_map_of_mem hx))

private theorem blockSubspace {P E : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup E] [Module ℝ E] (D : Module.End ℝ E) (S : Module.End ℝ P)
    (J : P →ₗ[ℝ] E) (r : P)
    (hD : D ∘ₗ (D ∘ₗ J) = (D ∘ₗ J) + J ∘ₗ S) (k : ℕ) :
    let L := D ∘ₗ J
    let K := subspace S r
    subspace D (J r) (2 * k) = (K k).map J ⊔ (K k).map L ∧
      subspace D (J r) (2 * k + 1) = (K (k + 1)).map J ⊔ (K k).map L := by
  let L := D ∘ₗ J
  let K := subspace S r
  have hDL : D ∘ₗ L = L + J ∘ₗ S := hD
  have hmap (j : ℕ) :
      (K (j + 1)).map J = (ℝ ∙ J r) ⊔ (K j).map (J ∘ₗ S) := by
    dsimp [K]
    rw [subspace_succ_seed, Submodule.map_sup, Submodule.map_span, Set.image_singleton,
      Submodule.map_comp]
  have hodd (j : ℕ)
      (he : subspace D (J r) (2 * j) = (K j).map J ⊔ (K j).map L) :
      subspace D (J r) (2 * j + 1) = (K (j + 1)).map J ⊔ (K j).map L := by
    rw [subspace_succ_seed, he, Submodule.map_sup, hmap j]
    simp only [← Submodule.map_comp, hDL]
    change (ℝ ∙ J r) ⊔ ((K j).map L ⊔ (K j).map (L + J ∘ₗ S)) = _
    rw [sup_map_add]
    ac_rfl
  change subspace D (J r) (2 * k) = (K k).map J ⊔ (K k).map L ∧
    subspace D (J r) (2 * k + 1) = (K (k + 1)).map J ⊔ (K k).map L
  induction k with
  | zero =>
    have he : subspace D (J r) (2 * 0) = (K 0).map J ⊔ (K 0).map L := by
      simp [K, subspace_zero]
    exact ⟨he, hodd 0 he⟩
  | succ j ih =>
    have hmono : (K j).map L ≤ (K (j + 1)).map L :=
      Submodule.map_mono (subspace_mono S r (Nat.le_succ j))
    have he : subspace D (J r) (2 * (j + 1)) =
        (K (j + 1)).map J ⊔ (K (j + 1)).map L := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, subspace_succ_seed, ih.2,
        Submodule.map_sup]
      conv_rhs => rw [hmap j]
      simp only [← Submodule.map_comp, hDL]
      change (ℝ ∙ J r) ⊔ ((K (j + 1)).map L ⊔ (K j).map (L + J ∘ₗ S)) = _
      have hadd : (K (j + 1)).map L ⊔ (K j).map (L + J ∘ₗ S) =
          (K (j + 1)).map L ⊔ (K j).map (J ∘ₗ S) := by
        calc
          _ = (K (j + 1)).map L ⊔ ((K j).map L ⊔ (K j).map (L + J ∘ₗ S)) := by
            rw [← sup_assoc, sup_eq_left.mpr hmono]
          _ = _ := by rw [sup_map_add, ← sup_assoc, sup_eq_left.mpr hmono]
      rw [hadd]
      ac_rfl
    exact ⟨he, hodd (j + 1) he⟩

private theorem blockMinResidual {P E : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : Module.End ℝ E) (S : Module.End ℝ P) (J : P →ₗ[ℝ] E)
    (hJ : ∀ a b, ⟪J a, J b⟫_ℝ = ⟪a, b⟫_ℝ)
    (horth : ∀ a b, ⟪J b, D (J a)⟫_ℝ = 0)
    (hD : D ∘ₗ (D ∘ₗ J) = (D ∘ₗ J) + J ∘ₗ S)
    {b x₀ : E} {r q : P} (hr : b - D x₀ = J r) {k : ℕ}
    (hq : IsMinResidualIterate S r 0 k q) (j : ℕ) (hj : j = 2 * k ∨ j = 2 * k + 1) :
    IsMinResidualIterate D b x₀ j (x₀ + (D (J q) - J q)) := by
  let L := D ∘ₗ J
  have hstep (a : P) : D (L a) = L a + J (S a) := LinearMap.congr_fun hD a
  have hK : ∃ i, k ≤ i ∧ subspace D (J r) j =
      (subspace S r i).map J ⊔ (subspace S r k).map L := by
    rcases hj with rfl | rfl
    · exact ⟨k, le_rfl, (blockSubspace D S J r hD k).1⟩
    · exact ⟨k + 1, Nat.le_succ k, (blockSubspace D S J r hD k).2⟩
  obtain ⟨i, hi, hK⟩ := hK
  have hqK : q ∈ subspace S r k := by simpa using hq.mem
  apply IsMinResidual.iff_isPetrovGalerkin.mpr
  constructor
  · rw [hr, hK, add_sub_cancel_left]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem hqK))
      (Submodule.mem_sup_left (Submodule.mem_map_of_mem (subspace_mono S r hi hqK)))
  · rw [hr, hK, Submodule.mem_orthogonal']
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨c, hc, rfl⟩ := hc
    have hres : b - D (x₀ + (D (J q) - J q)) = J (r - S q) := by
      rw [residual_eq_sub_apply_sub, add_sub_cancel_left, hr, map_sub,
        show D (D (J q)) = D (J q) + J (S q) from hstep q, map_sub]
      abel
    rw [hres, map_add, hstep, inner_add_right, inner_add_right, hJ, horth,
      show ⟪J (r - S q), L c⟫_ℝ = 0 from horth c (r - S q), zero_add]
    have ho := (Submodule.mem_orthogonal' _ _).1 hq.residual_mem_orthogonal (S c)
      (Submodule.mem_map_of_mem (by simpa using hc))
    simpa using ho

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- A physical iterate $x$ of exact unrestarted right-preconditioned GMRES for $Kx=b$
with invertible preconditioner $M$. The Krylov iteration for $KM^{-1}$ starts at $Mx_0$
and takes the value $Mx$ at step $k$. -/
def IsRightPreconditionedGMRESIterate (K M : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (b x₀ : EuclideanSpace ℝ (n ⊕ m)) (k : ℕ) (x : EuclideanSpace ℝ (n ⊕ m)) : Prop :=
  IsUnit M ∧ IsMinResidualIterate (toEuclideanLin (K * M⁻¹)) b
    (toEuclideanLin M x₀) k (toEuclideanLin M x)

private theorem block_apply (A : Matrix n n ℝ) (U : Matrix n m ℝ) (V : Matrix m n ℝ)
    (S : Matrix m m ℝ) (u : n → ℝ) (p : m → ℝ) :
    toEuclideanLin (fromBlocks A U V S) (WithLp.toLp 2 (Sum.elim u p)) =
      WithLp.toLp 2 (Sum.elim (A *ᵥ u + U *ᵥ p) (V *ᵥ u + S *ᵥ p)) := by
  rw [toEuclideanLin_toLp, fromBlocks_mulVec]
  simp

private theorem rightPreconditioned_apply_preconditioner
    {K M : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hM : IsUnit M)
    (x : EuclideanSpace ℝ (n ⊕ m)) :
    toEuclideanLin (K * M⁻¹) (toEuclideanLin M x) = toEuclideanLin K x := by
  rw [toEuclideanLin_mul_apply, toEuclideanLin_nonsing_inv_mul_apply hM]

private theorem toEuclideanLin_injective_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : Function.Injective (toEuclideanLin A) :=
  (show Function.LeftInverse (toEuclideanLin A⁻¹) (toEuclideanLin A) from
    toEuclideanLin_nonsing_inv_mul_apply hA).injective

/-- For a nonsingular system and invertible preconditioner, exact right-preconditioned
GMRES has a unique physical iterate at every step. -/
theorem existsUnique_rightPreconditionedGMRESIterate {K M : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hK : IsUnit K) (hM : IsUnit M) (b x₀ : EuclideanSpace ℝ (n ⊕ m)) (k : ℕ) :
    ∃! x, IsRightPreconditionedGMRESIterate K M b x₀ k x := by
  obtain ⟨y, hy, hunique⟩ := existsUnique_isMinResidualIterate_of_injective
    (toEuclideanLin_injective_of_isUnit (hK.mul (isUnit_nonsing_inv_iff.mpr hM)))
    b (toEuclideanLin M x₀) k
  let x := toEuclideanLin M⁻¹ y
  have hx : toEuclideanLin M x = y := toEuclideanLin_mul_nonsing_inv_apply hM y
  refine ⟨x, ⟨hM, hx ▸ hy⟩, ?_⟩
  intro x' hx'
  exact toEuclideanLin_injective_of_isUnit hM ((hunique _ hx'.2).trans hx.symm)

private theorem rightPreconditioned_gmres_eq_of_annihilator
    {K M : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hK : IsUnit K)
    {b x₀ x : EuclideanSpace ℝ (n ⊕ m)} {k : ℕ}
    (hx : IsRightPreconditionedGMRESIterate K M b x₀ k x)
    {p : Polynomial ℝ} (hp : p ≠ 0) (hdeg : p.natDegree ≤ k)
    (hM : Polynomial.aeval (K * M⁻¹) p = 0) :
    toEuclideanLin K x = b := by
  have hzero : Polynomial.aeval (toEuclideanLin (K * M⁻¹)) p = 0 := by
    rw [← toEuclideanLin_aeval, hM, map_zero]
  have hg := Krylov.grade_le_of_aeval_eq_zero (A := toEuclideanLin (K * M⁻¹))
    (v := b - toEuclideanLin (K * M⁻¹) (toEuclideanLin M x₀)) hp hdeg
    (by rw [hzero, LinearMap.zero_apply])
  have h := hx.2.apply_eq_of_grade_le hg
    (toEuclideanLin_injective_of_isUnit (hK.mul (isUnit_nonsing_inv_iff.mpr hx.1))).injOn
  rwa [rightPreconditioned_apply_preconditioner hx.1] at h

open Polynomial in
/-- **Section 9.1, after (9.6)** of [elman2014finite]. For an invertible unstabilized
saddle system, exact right block-diagonal preconditioning by $\operatorname{diag}(F,S)$
gives an exact GMRES solution by step three from any initial vector.

**Correction.** The cubic annihilates the preconditioned matrix. The number of steps
needed depends on the initial residual and may be smaller than three. -/
theorem navierStokes_ideal_blockDiagonal_gmres {F : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hF : IsUnit F) (hK : IsUnit (navierStokesSystemMatrix F B 0))
    {b x₀ x : EuclideanSpace ℝ (n ⊕ m)} {k : ℕ} (hk : 3 ≤ k)
    (hx : IsRightPreconditionedGMRESIterate (navierStokesSystemMatrix F B 0)
      (navierStokesBlockDiagonal F (navierStokesSchurComplement F B 0)) b x₀ k x) :
    toEuclideanLin (navierStokesSystemMatrix F B 0) x = b := by
  let p : ℝ[X] := (X - 1) * (X ^ 2 - X - 1)
  have hp₀ : p.eval 0 = 1 := by norm_num [p]
  have hp : p ≠ 0 := fun h => by simp [h] at hp₀
  have hdeg : p.natDegree ≤ 3 := by dsimp [p]; compute_degree
  refine rightPreconditioned_gmres_eq_of_annihilator hK hx hp (hdeg.trans hk) ?_
  have hS := (navierStokesSchurComplement_isUnit_iff hF).mpr hK
  rw [navierStokes_rightPreconditioned_blockDiagonal hF hS]
  have hVU : (B * F⁻¹) * (Bᵀ * (navierStokesSchurComplement F B 0)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, ← show navierStokesSchurComplement F B 0 = B * F⁻¹ * Bᵀ by
      simp [navierStokesSchurComplement], mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS)]
  simpa [p] using fromBlocks_one_zero_cubic hVU

private theorem gmres_one_eq_iff_of_square_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A N : E →ₗ[ℝ] E}
    (hA : A = 1 + N) (hNN : ∀ v, N (N v) = 0) {b x₀ x : E}
    (hx : IsMinResidualIterate A b x₀ 1 x) :
    A x = b ↔ N (b - A x₀) = 0 := by
  let r := b - A x₀
  have hstep (v : E) : A v = v + N v := by rw [hA]; rfl
  change A x = b ↔ N r = 0
  constructor
  · intro hsol
    have hmem := hx.mem
    rw [subspace_one] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have htr : t • A r = r := by rw [← map_smul, ht, map_sub, hsol]
    have htNr : t • N r = N r := by
      have h := congrArg N htr
      rwa [map_smul, hstep r, map_add, hNN, add_zero] at h
    by_contra hNr
    have ht1 : t = 1 := by
      have hz : (t - 1) • N r = 0 := by rw [sub_smul, one_smul, htNr, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hNr)
    rw [ht1, one_smul, hstep r, add_eq_left] at htr
    exact hNr htr
  · intro hr
    refine hx.apply_eq_of_exists (y := x₀ + r) ?_ ?_
    · rw [add_sub_cancel_left, subspace_one]
      exact Submodule.mem_span_singleton_self _
    · rw [map_add, hstep r, hr, add_zero]
      exact add_sub_cancel _ _

private theorem gmres_two_eq_of_square_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A N : E →ₗ[ℝ] E}
    (hA : A = 1 + N) (hNN : ∀ v, N (N v) = 0) {b x₀ x : E} {k : ℕ}
    (hk : 2 ≤ k) (hx : IsMinResidualIterate A b x₀ k x) : A x = b := by
  let r := b - A x₀
  have hstep (v : E) : A v = v + N v := by rw [hA]; rfl
  have hr := self_mem_subspace A r (show 0 < k by omega)
  have hAr : A r ∈ subspace A r k := by
    simpa only [pow_one] using pow_apply_mem_subspace A r (i := 1) (show 1 < k by omega)
  have hNr : N r ∈ subspace A r k := by
    have h := Submodule.sub_mem _ hAr hr
    rw [hstep r, add_sub_cancel_left] at h
    exact h
  refine hx.apply_eq_of_exists (y := x₀ + (r - N r)) ?_ ?_
  · rw [add_sub_cancel_left]
    exact Submodule.sub_mem _ hr hNr
  · have hNr_step : N (r - N r) = N r := by rw [map_sub N r (N r), hNN, sub_zero]
    rw [map_add, hstep (r - N r), hNr_step, sub_add_cancel]
    exact add_sub_cancel _ _

/-- **Problem 9.2** of [elman2014finite]. For the unit lower block matrix with
off-diagonal block $X$, two steps suffice for every initial residual. One step
suffices exactly when $X$ annihilates the upper block of that residual. -/
theorem problem_9_2 (X : Matrix m n ℝ) (b x₀ : EuclideanSpace ℝ (n ⊕ m)) :
    let A := toEuclideanLin (fromBlocks 1 0 X 1)
    (∀ {k : ℕ} {x}, 2 ≤ k → IsMinResidualIterate A b x₀ k x → A x = b) ∧
      (∀ {x}, IsMinResidualIterate A b x₀ 1 x →
        (A x = b ↔ X *ᵥ (fun i => (b - A x₀) (Sum.inl i)) = 0)) := by
  intro A
  let Q : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks 0 0 X 0
  let N := toEuclideanLin Q
  have hA : A = 1 + N := by
    change toEuclideanLin (fromBlocks 1 0 X 1) = 1 + toEuclideanLin Q
    have he : fromBlocks 1 0 X 1 = 1 + Q := by
      simpa only [add_zero, zero_add, fromBlocks_one] using
        (fromBlocks_add (1 : Matrix n n ℝ) 0 0 (1 : Matrix m m ℝ) 0 0 X 0).symm
    rw [he, map_add, toEuclideanLin_one]
    rfl
  have hNN (v : EuclideanSpace ℝ (n ⊕ m)) : N (N v) = 0 := by
    change toEuclideanLin Q (toEuclideanLin Q v) = 0
    rw [← toEuclideanLin_mul_apply, show Q * Q = 0 by
      simp [Q, fromBlocks_multiply, fromBlocks_zero], map_zero, LinearMap.zero_apply]
  refine ⟨fun hk hx => gmres_two_eq_of_square_zero hA hNN hk hx, fun hx => ?_⟩
  rw [gmres_one_eq_iff_of_square_zero hA hNN hx]
  let r := b - A x₀
  let u : n → ℝ := fun i => r (Sum.inl i)
  let p : m → ℝ := fun i => r (Sum.inr i)
  have hr : r = WithLp.toLp 2 (Sum.elim u p) := by
    apply WithLp.ofLp_injective 2
    funext i
    cases i <;> rfl
  change N r = 0 ↔ X *ᵥ u = 0
  rw [hr]
  change toEuclideanLin (fromBlocks 0 0 X 0) (WithLp.toLp 2 (Sum.elim u p)) = 0 ↔ _
  rw [block_apply]
  simp only [zero_mulVec, add_zero]
  constructor
  · intro he
    exact funext fun i => congrArg (fun v : EuclideanSpace ℝ (n ⊕ m) => v (Sum.inr i)) he
  · intro he
    simp [he]

/-- **Section 9.1, after (9.10)** and **Problem 9.2** of [elman2014finite]. Using the
exact upper factor as a right preconditioner gives an exact GMRES solution by step two
from any initial vector. -/
theorem navierStokes_ideal_blockTriangular_gmres {F : Matrix n n ℝ}
    {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hF : IsUnit F) (hK : IsUnit (navierStokesSystemMatrix F B C))
    {b x₀ x : EuclideanSpace ℝ (n ⊕ m)} {k : ℕ} (hk : 2 ≤ k)
    (hx : IsRightPreconditionedGMRESIterate (navierStokesSystemMatrix F B C)
      (navierStokesBlockTriangular F B (navierStokesSchurComplement F B C)) b x₀ k x) :
    toEuclideanLin (navierStokesSystemMatrix F B C) x = b := by
  let K := navierStokesSystemMatrix F B C
  let M := navierStokesBlockTriangular F B (navierStokesSchurComplement F B C)
  have hA : K * M⁻¹ = fromBlocks 1 0 (B * F⁻¹) 1 :=
    navierStokes_ideal_rightPreconditioned hF
      ((navierStokesSchurComplement_isUnit_iff hF).mpr hK)
  have hmin := hx.2
  change IsMinResidualIterate (toEuclideanLin (K * M⁻¹))
    b (toEuclideanLin M x₀) k (toEuclideanLin M x) at hmin
  rw [hA] at hmin
  have h := (problem_9_2 (B * F⁻¹) b (toEuclideanLin M x₀)).1 hk hmin
  rwa [← hA, rightPreconditioned_apply_preconditioner hx.1] at h

/-- For the exact triangular Navier–Stokes preconditioner, the one-step criterion of
Problem 9.2 tests the velocity block of the starting physical residual. -/
theorem navierStokes_ideal_blockTriangular_gmres_one_iff {F : Matrix n n ℝ}
    {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hF : IsUnit F) (hK : IsUnit (navierStokesSystemMatrix F B C))
    {b x₀ x : EuclideanSpace ℝ (n ⊕ m)}
    (hx : IsRightPreconditionedGMRESIterate (navierStokesSystemMatrix F B C)
      (navierStokesBlockTriangular F B (navierStokesSchurComplement F B C)) b x₀ 1 x) :
    toEuclideanLin (navierStokesSystemMatrix F B C) x = b ↔
      (B * F⁻¹) *ᵥ (fun i => (b - toEuclideanLin (navierStokesSystemMatrix F B C) x₀)
        (Sum.inl i)) = 0 := by
  let K := navierStokesSystemMatrix F B C
  let M := navierStokesBlockTriangular F B (navierStokesSchurComplement F B C)
  have hA : K * M⁻¹ = fromBlocks 1 0 (B * F⁻¹) 1 :=
    navierStokes_ideal_rightPreconditioned hF
      ((navierStokesSchurComplement_isUnit_iff hF).mpr hK)
  have hmin := hx.2
  change IsMinResidualIterate (toEuclideanLin (K * M⁻¹))
    b (toEuclideanLin M x₀) 1 (toEuclideanLin M x) at hmin
  rw [hA] at hmin
  have h := (problem_9_2 (B * F⁻¹) b (toEuclideanLin M x₀)).2 hmin
  dsimp only at h
  rwa [← hA, rightPreconditioned_apply_preconditioner hx.1,
    rightPreconditioned_apply_preconditioner hx.1] at h

/-- The zero-step physical right-preconditioned GMRES iterate is the initial vector. -/
theorem IsRightPreconditionedGMRESIterate.eq_initial
    {K M : Matrix (n ⊕ m) (n ⊕ m) ℝ} {b x₀ x : EuclideanSpace ℝ (n ⊕ m)}
    (hx : IsRightPreconditionedGMRESIterate K M b x₀ 0 x) : x = x₀ := by
  apply toEuclideanLin_injective_of_isUnit hx.1
  have h := hx.2.mem
  simpa [subspace_zero, sub_eq_zero] using h

/-- **Theorem 9.2** of [elman2014finite]. Let $C=0$, let $K$ be the nonsingular
velocity–pressure matrix, and suppose $F$ and $M_S$ are invertible. Start both exact
unrestarted right-preconditioned GMRES methods at the same physical vector $x_0$ with
zero initial velocity residual, equivalently $u_0=F^{-1}(f-B^Tp_0)$. At steps $2k$ and
$2k+1$, the block diagonal method gives the same physical iterate as the block triangular
method at step $k$. Both preconditioners use $F$ as their velocity block. -/
theorem theorem_9_2 {F : Matrix n n ℝ} {B : Matrix m n ℝ} {MS : Matrix m m ℝ}
    (hF : IsUnit F) (hMS : IsUnit MS) (hK : IsUnit (navierStokesSystemMatrix F B 0))
    {b x₀ : EuclideanSpace ℝ (n ⊕ m)}
    (h₀ : ∀ i : n, (b - toEuclideanLin (navierStokesSystemMatrix F B 0) x₀) (Sum.inl i) = 0)
    {xD xT : ℕ → EuclideanSpace ℝ (n ⊕ m)}
    (hxD : ∀ j, IsRightPreconditionedGMRESIterate (navierStokesSystemMatrix F B 0)
      (navierStokesBlockDiagonal F MS) b x₀ j (xD j))
    (hxT : ∀ j, IsRightPreconditionedGMRESIterate (navierStokesSystemMatrix F B 0)
      (navierStokesBlockTriangular F B MS) b x₀ j (xT j))
    (k : ℕ) : xD (2 * k) = xT k ∧ xD (2 * k + 1) = xT k := by
  let K := navierStokesSystemMatrix F B 0
  let MD := navierStokesBlockDiagonal F MS
  let MT := navierStokesBlockTriangular F B MS
  let D := toEuclideanLin (K * MD⁻¹)
  let T := toEuclideanLin (K * MT⁻¹)
  let J := DomainDecomposition.prolong ℝ n m
  let U := Bᵀ * MS⁻¹
  let V := B * F⁻¹
  let S := toEuclideanLin (V * U)
  have hMD : IsUnit MD := isUnit_fromBlocks_zero₂₁.mpr ⟨hF, hMS⟩
  have hMT : IsUnit MT := isUnit_fromBlocks_zero₂₁.mpr ⟨hF, hMS.neg⟩
  have hDmat : K * MD⁻¹ = fromBlocks 1 U V 0 := by
    simpa [K, MD, U, V] using
      (navierStokes_rightPreconditioned_blockDiagonal (C := 0) (B := B) hF hMS)
  have hTmat : K * MT⁻¹ = fromBlocks 1 0 V (V * U) := by
    simpa [K, MT, U, V, navierStokesSchurComplement, Matrix.mul_assoc] using
      (navierStokes_rightPreconditioned_blockTriangular (C := 0) (B := B) hF hMS)
  have hDapply (p : EuclideanSpace ℝ m) :
      D (J p) = WithLp.toLp 2 (Sum.elim (U *ᵥ WithLp.ofLp p) 0) := by
    change toEuclideanLin (K * MD⁻¹) (J p) = _
    rw [hDmat, DomainDecomposition.prolong_apply, block_apply]
    simp
  have hDcomp : D ∘ₗ (D ∘ₗ J) = (D ∘ₗ J) + J ∘ₗ S := by
    apply LinearMap.ext
    intro p
    change D (D (J p)) = D (J p) + J (S p)
    rw [hDapply]
    change toEuclideanLin (K * MD⁻¹) _ =_
    rw [hDmat, block_apply, DomainDecomposition.prolong_apply, toEuclideanLin_apply]
    apply WithLp.ofLp_injective 2
    funext i
    cases i <;> simp [mulVec_mulVec]
  have hTcomp : T ∘ₗ J = J ∘ₗ S := by
    apply LinearMap.ext
    intro p
    change toEuclideanLin (K * MT⁻¹) (J p) = J (S p)
    rw [hTmat, DomainDecomposition.prolong_apply, block_apply,
      DomainDecomposition.prolong_apply]
    simp [S, toEuclideanLin_apply]
  have horth (a c : EuclideanSpace ℝ m) : ⟪J c, D (J a)⟫_ℝ = 0 := by
    rw [hDapply, DomainDecomposition.prolong_apply, EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct, Fintype.sum_sum_type]
  obtain ⟨r, hr⟩ := (DomainDecomposition.mem_range_prolong_iff
    (b - toEuclideanLin K x₀)).mpr h₀
  have hrD : b - D (toEuclideanLin MD x₀) = J r :=
    (congrArg (b - ·) (rightPreconditioned_apply_preconditioner hMD x₀)).trans hr.symm
  have hrT : b - T (toEuclideanLin MT x₀) = J (r - S 0) := by
    change b - toEuclideanLin (K * MT⁻¹) (toEuclideanLin MT x₀) = J (r - S 0)
    rw [rightPreconditioned_apply_preconditioner hMT, map_zero, sub_zero]
    exact hr.symm
  have hJ := DomainDecomposition.inner_prolong_prolong ℝ n m
  obtain ⟨q, hq, hqT⟩ :=
    DomainDecomposition.exists_isMinResidualIterate_of_isMinResidualIterate_map
      hJ hTcomp hrT k (hxT k).2
  have hboth (j : ℕ) (hj : j = 2 * k ∨ j = 2 * k + 1) : xD j = xT k := by
    have hqD := blockMinResidual D S J hJ horth hDcomp hrD hq j hj
    have hstep : D (D (J q)) = D (J q) + J (S q) := LinearMap.congr_fun hDcomp q
    have hTstep : T (J q) = J (S q) := LinearMap.congr_fun hTcomp q
    have hDT : D (toEuclideanLin MD x₀ + (D (J q) - J q)) =
        T (toEuclideanLin MT (xT k)) := by
      rw [hqT, sub_zero, map_add, map_add, map_sub, hstep, hTstep]
      change toEuclideanLin (K * MD⁻¹) (toEuclideanLin MD x₀) + _ =
        toEuclideanLin (K * MT⁻¹) (toEuclideanLin MT x₀) + _
      rw [rightPreconditioned_apply_preconditioner hMD,
        rightPreconditioned_apply_preconditioner hMT]
      abel
    have he : D (toEuclideanLin MD (xD j)) = T (toEuclideanLin MT (xT k)) :=
      (sub_right_injective (IsMinResidual.residual_unique (hxD j).2 hqD)).trans hDT
    apply toEuclideanLin_injective_of_isUnit hK
    change toEuclideanLin (K * MD⁻¹) (toEuclideanLin MD (xD j)) =
      toEuclideanLin (K * MT⁻¹) (toEuclideanLin MT (xT k)) at he
    rw [rightPreconditioned_apply_preconditioner hMD,
      rightPreconditioned_apply_preconditioner hMT] at he
    exact he
  exact ⟨hboth _ (Or.inl rfl), hboth _ (Or.inr rfl)⟩

end GMRES

end ElmanSilvesterWathen.Chapter09
