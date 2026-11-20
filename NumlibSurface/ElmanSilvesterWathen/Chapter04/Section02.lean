/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Eigen.Pencil
import Numlib.LinearAlgebra.Matrix.SaddlePoint.DirectFactorization
import Numlib.LinearAlgebra.Matrix.SaddlePoint.ScalarDiagonal
import Numlib.Preconditioner.BlockSaddle
import Numlib.Krylov.Preconditioned
import Numlib.LinearAlgebra.Matrix.WeightedAdjoint

/-!
# Elman, Silvester and Wathen, Section 4.2: Preconditioning

For the discrete Stokes matrix $K=[A,B^T;B,-C]$, the pressure Schur operator is
$S=BA^{-1}B^T+C$. The natural error metric is $E=\operatorname{diag}(A,Q)$.
The exact error preconditioner is $KE^{-1}K$, while practical preconditioners use
separate velocity and pressure solves.

## Main definitions

* Equations (4.9)–(4.10), `ElmanSilvesterWathen.Chapter04.stokesPressureSchur` and
  `ElmanSilvesterWathen.Chapter04.stokesVelocitySchur` are the two Schur forms.
* Equation (4.14), `ElmanSilvesterWathen.Chapter04.stokesErrorNormMatrix` is the natural
  velocity-stiffness and pressure-mass metric.
* Equation (4.16), `ElmanSilvesterWathen.Chapter04.stokesExactErrorPreconditioner` gives
  the preconditioner whose inverse measures the natural error through the residual.
* Equations (4.18)–(4.19), `ElmanSilvesterWathen.Chapter04.stokesBlockDiagonalPreconditioner`
  uses separate velocity and pressure solves.

## Main results

* Remark 4.1, `ElmanSilvesterWathen.Chapter04.remark_4_1` gives the sign-flipped system and
  its positive semidefinite symmetric part.
* Equation (4.15), `ElmanSilvesterWathen.Chapter04.stokesExactErrorPreconditioner_energy`
  identifies the inverse-preconditioner residual norm with the natural error norm.
* Equations (4.16)–(4.17), `ElmanSilvesterWathen.Chapter04.stokesExactErrorPreconditioner_blocks`
  gives the stabilized block formula and its unstabilized specialization.
* Section 4.2.1, `ElmanSilvesterWathen.Chapter04.stokesIdealSchurPreconditioner_spectrum`
  gives the full ideal characteristic polynomial, and
  `ElmanSilvesterWathen.Chapter04.stokesIdealSchurPreconditioner_minres` gives the three-step bound.
* Section 4.2.1, `ElmanSilvesterWathen.Chapter04.stokesPressureMassPreconditioner_spectrum`
  gives the lifted mass-preconditioned spectrum with multiplicity, and
  `ElmanSilvesterWathen.Chapter04.stokesPressureMassPreconditioner_intervals`
  gives the spectral intervals.

## Deviations from the source

* Equation (4.9) (correction). The lower bound is on a pressure gauge in enclosed flow.
* Equation (4.17) (reading). The displayed condition $C=0$ specifies unstabilized approximation.
* Section 4.2.1, ideal Schur preconditioning (reading). Three iterations are an upper bound.

## Not formalized

* The velocity-side quadratic comparison and the links to assembled discrete inf–sup
  constants and the finite element reconstruction of the natural error norm.
* The enclosed-flow spectral gap in the mass-preconditioned block theorem
  and the mass-preconditioned uniform MINRES iteration budget.
* The multigrid and element mass comparisons and the general stabilized spectral bounds,
  residual/error estimates, and MINRES convergence analysis of §§4.2.2–4.2.4.

-/

open Matrix Polynomial
open scoped Matrix

namespace ElmanSilvesterWathen.Chapter04

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

local notation "K[" A "," B "," C "]" => fromBlocks A (Matrix.transpose B) B (-C)
local notation "L" => Matrix.toEuclideanLin

/-- **Equations (4.8)–(4.9)** of [elman2014finite]. The positive-sign pressure Schur
operator of the Stokes system is $BA^{-1}B^T+C$. -/
noncomputable def stokesPressureSchur (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix m m ℝ) : Matrix m m ℝ :=
  B * A⁻¹ * Bᵀ + C

/-- **Equation (4.10)** of [elman2014finite]. The velocity Schur form uses
$B^TQ^{-1}B$ for pressure mass matrix $Q$. -/
noncomputable def stokesVelocitySchur (B : Matrix m n ℝ) (Q : Matrix m m ℝ) : Matrix n n ℝ :=
  Bᵀ * Q⁻¹ * B

/-- The pressure gauge consists of pressures $Q$-orthogonal to the selected hydrostatic
mode. In enclosed flow this mode is the constant pressure vector. -/
noncomputable def stokesPressureGauge (Q : Matrix m m ℝ) (q₀ : m → ℝ) :
    Submodule ℝ (m → ℝ) :=
  LinearMap.ker ((dotProductBilin ℝ ℝ q₀).comp Q.mulVecLin)

/-- **Equation (4.9)** of [elman2014finite]. The Schur lower bound is imposed on the
chosen pressure subspace. Nonenclosed flow uses the whole pressure space.

**Correction.** For a hydrostatic null mode, excluding a single vector does not yield
a positive bound. The pressure space can instead be restricted to the orthogonal gauge. -/
def stokesSchurLowerBound (S Q : Matrix m m ℝ) (V : Submodule ℝ (m → ℝ))
    (γ : ℝ) : Prop :=
  ∀ q ∈ V, γ ^ 2 * (q ⬝ᵥ (Q *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q)

omit [DecidableEq m] in
/-- Membership in the pressure gauge is the vanishing of the mass pairing. -/
theorem mem_stokesPressureGauge (Q : Matrix m m ℝ) (q₀ q : m → ℝ) :
    q ∈ stokesPressureGauge Q q₀ ↔ q₀ ⬝ᵥ (Q *ᵥ q) = 0 := Iff.rfl

omit [Fintype m] [DecidableEq m] in
/-- The signed matrix Schur complement of the velocity block is $-S$. -/
theorem stokesPressureSchur_eq_neg_schurComplement (A : Matrix n n ℝ)
    (B : Matrix m n ℝ) (C : Matrix m m ℝ) :
    K[A,B,C].schurComplement = -stokesPressureSchur A B C := by
  rw [schurComplement_fromBlocks, stokesPressureSchur, neg_add, sub_eq_add_neg, add_comm]

omit [DecidableEq m] in
/-- If $A$ is SPD and $B^T$ is injective, the pressure Schur operator is SPD
for every positive semidefinite stabilization. -/
theorem stokesPressureSchur_posDef {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    {C : Matrix m m ℝ} (hA : A.PosDef) (hB : Function.Injective Bᵀ.mulVec)
    (hC : C.PosSemidef) : (stokesPressureSchur A B C).PosDef := by
  have h := hA.conjTranspose_mul_inv_mul (B := Bᵀ) hB
  simpa [stokesPressureSchur] using h.add_posSemidef hC

/-- **Equations (4.14) and (4.18)** of [elman2014finite]. The block diagonal matrix
has independent velocity and pressure blocks. -/
abbrev stokesBlockDiagonalPreconditioner (P : Matrix n n ℝ) (T : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks P 0 0 T

/-- The natural Stokes error matrix uses the velocity stiffness and pressure mass blocks. -/
abbrev stokesErrorNormMatrix (A : Matrix n n ℝ) (Q : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  stokesBlockDiagonalPreconditioner A Q

omit [DecidableEq n] [DecidableEq m] in
/-- The two solves of the block diagonal preconditioner act on the separate components. -/
theorem stokesBlockDiagonalPreconditioner_solve_iff (P : Matrix n n ℝ) (T : Matrix m m ℝ)
    (u f : n → ℝ) (p g : m → ℝ) :
    stokesBlockDiagonalPreconditioner P T *ᵥ Sum.elim u p = Sum.elim f g ↔
      P *ᵥ u = f ∧ T *ᵥ p = g := by
  simp [stokesBlockDiagonalPreconditioner, fromBlocks_mulVec, Sum.elim_eq_iff]

omit [DecidableEq n] [DecidableEq m] in
private theorem blockDiagonal_quadratic (P : Matrix n n ℝ) (T : Matrix m m ℝ)
    (x : n ⊕ m → ℝ) :
    x ⬝ᵥ (stokesBlockDiagonalPreconditioner P T *ᵥ x) =
      (x ∘ Sum.inl) ⬝ᵥ (P *ᵥ (x ∘ Sum.inl)) +
        (x ∘ Sum.inr) ⬝ᵥ (T *ᵥ (x ∘ Sum.inr)) := by
  rw [stokesBlockDiagonalPreconditioner, fromBlocks_mulVec, dotProduct_block]
  simp

omit [DecidableEq n] [DecidableEq m] in
/-- The natural squared error norm is the sum of the velocity and pressure quadratic forms. -/
theorem stokesErrorNormMatrix_quadratic (A : Matrix n n ℝ) (Q : Matrix m m ℝ)
    (u : n → ℝ) (p : m → ℝ) :
    Sum.elim u p ⬝ᵥ (stokesErrorNormMatrix A Q *ᵥ Sum.elim u p) =
      u ⬝ᵥ (A *ᵥ u) + p ⬝ᵥ (Q *ᵥ p) := by
  simpa using blockDiagonal_quadratic A Q (Sum.elim u p)

omit [DecidableEq n] [DecidableEq m] in
/-- The block diagonal preconditioner is positive definite when both blocks are. -/
theorem stokesBlockDiagonalPreconditioner_posDef {P : Matrix n n ℝ} {T : Matrix m m ℝ}
    (hP : P.PosDef) (hT : T.PosDef) : (stokesBlockDiagonalPreconditioner P T).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hP.1.fromBlocks (by simp) hT.1) fun x hx => ?_
  rw [star_trivial, blockDiagonal_quadratic]
  by_cases h : x ∘ Sum.inl = 0
  · have hn : x ∘ Sum.inr ≠ 0 := by
      intro hr
      apply hx
      funext i
      cases i with
      | inl i => exact congrFun h i
      | inr i => exact congrFun hr i
    simpa [h] using hT.dotProduct_mulVec_pos hn
  · exact add_pos_of_pos_of_nonneg (by simpa using hP.dotProduct_mulVec_pos h)
      (by simpa using hT.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

omit [DecidableEq n] [DecidableEq m] in
/-- **Remark 4.1**, equation (4.13) of [elman2014finite]. Negating the pressure
equation gives an equivalent system whose symmetric part is positive semidefinite
for SPD $A$ and positive semidefinite $C$. -/
theorem remark_4_1 {A : Matrix n n ℝ} (B : Matrix m n ℝ) {C : Matrix m m ℝ}
    (hA : A.PosDef) (hC : C.PosSemidef) (u f : n → ℝ) (p g : m → ℝ) :
    (K[A,B,C] *ᵥ Sum.elim u p = Sum.elim f g ↔
      fromBlocks A Bᵀ (-B) C *ᵥ Sum.elim u p = Sum.elim f (-g)) ∧
    (hermitianPart (fromBlocks A Bᵀ (-B) C)).PosSemidef ∧
    (Sum.elim u p ⬝ᵥ (fromBlocks A Bᵀ (-B) C *ᵥ Sum.elim u p) =
      u ⬝ᵥ (A *ᵥ u) + p ⬝ᵥ (C *ᵥ p)) := by
  have hsym : hermitianPart (fromBlocks A Bᵀ (-B) C) =
      stokesBlockDiagonalPreconditioner A C := by
    simpa [conjTranspose_eq_transpose_of_trivial, hA.1.hermitianPart_eq] using
      hermitianPart_fromBlocks_neg_conjTranspose A Bᵀ hC.isHermitian
  refine ⟨?_, ?_, ?_⟩
  · simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec,
      Sum.elim_eq_iff]
    rw [show -(B *ᵥ u) + C *ᵥ p = -(B *ᵥ u + -(C *ᵥ p)) by abel, neg_inj]
  · rw [hsym]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (hA.1.fromBlocks (by simp) hC.1) ?_
    intro x
    rw [star_trivial, blockDiagonal_quadratic]
    exact add_nonneg (by simpa using hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (by simpa using hC.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
  · rw [← dotProduct_mulVec_hermitianPart, hsym]
    exact stokesErrorNormMatrix_quadratic A C u p

/-- **Equation (4.16)** of [elman2014finite]. The exact error preconditioner is
$KE^{-1}K$, where $E$ is the natural error matrix. -/
noncomputable def stokesExactErrorPreconditioner (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C Q : Matrix m m ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  K[A,B,C] * (stokesErrorNormMatrix A Q)⁻¹ * K[A,B,C]

/-- **Equations (4.16)–(4.17)** of [elman2014finite]. The exact error preconditioner
has the stated pressure and velocity Schur blocks. Setting $C=0$ gives the
unstabilized formula. -/
theorem stokesExactErrorPreconditioner_blocks {A : Matrix n n ℝ} {Q : Matrix m m ℝ}
    (hA : IsUnit A) (hQ : IsUnit Q) (B : Matrix m n ℝ) (C : Matrix m m ℝ) :
    stokesExactErrorPreconditioner A B C Q =
      fromBlocks (A + stokesVelocitySchur B Q) (Bᵀ - Bᵀ * Q⁻¹ * C)
        (B - C * Q⁻¹ * B) (B * A⁻¹ * Bᵀ + C * Q⁻¹ * C) := by
  unfold stokesExactErrorPreconditioner
  rw [inv_fromBlocks_diag_of_isUnit hA hQ, fromBlocks_multiply, fromBlocks_multiply]
  have h := (isUnit_iff_isUnit_det _).mp hA
  have hBA : B * A⁻¹ * A = B := by rw [Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.mul_one]
  simp [stokesVelocitySchur, mul_nonsing_inv _ h, sub_eq_add_neg, hBA]

/-- **Equation (4.17)** of [elman2014finite]. For zero stabilization, the two
off-diagonal blocks are the original divergence couplings.

**Reading.** The displayed case is the unstabilized one, as specified by $C=0$. -/
theorem stokesExactErrorPreconditioner_zero {A : Matrix n n ℝ} {Q : Matrix m m ℝ}
    (hA : IsUnit A) (hQ : IsUnit Q) (B : Matrix m n ℝ) :
    stokesExactErrorPreconditioner A B 0 Q =
      fromBlocks (A + stokesVelocitySchur B Q) Bᵀ B (stokesPressureSchur A B 0) := by
  simpa [stokesPressureSchur] using stokesExactErrorPreconditioner_blocks hA hQ B 0

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
private theorem stokesMatrix_isHermitian {A : Matrix n n ℝ} (B : Matrix m n ℝ)
    {C : Matrix m m ℝ} (hA : A.IsHermitian) (hC : C.IsHermitian) : K[A,B,C].IsHermitian := by
  apply hA.fromBlocks _ hC.neg
  simp [conjTranspose_eq_transpose_of_trivial]

/-- The exact error preconditioner is SPD on a nonsingular symmetric Stokes system. -/
theorem stokesExactErrorPreconditioner_posDef {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    {C Q : Matrix m m ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hC : C.IsHermitian)
    (hK : IsUnit K[A,B,C]) : (stokesExactErrorPreconditioner A B C Q).PosDef := by
  have hE := stokesBlockDiagonalPreconditioner_posDef hA hQ
  have hH := stokesMatrix_isHermitian B hA.1 hC
  have h := hE.inv.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hK)
  rw [hH.eq] at h
  exact h

/-- **Equation (4.15)** of [elman2014finite]. The inverse exact error preconditioner
is $K^{-1}EK^{-1}$. -/
theorem stokesExactErrorPreconditioner_inv {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    {C Q : Matrix m m ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hK : IsUnit K[A,B,C]) :
    (stokesExactErrorPreconditioner A B C Q)⁻¹ =
      K[A,B,C]⁻¹ * stokesErrorNormMatrix A Q * K[A,B,C]⁻¹ := by
  let K₀ := K[A,B,C]
  let E := stokesErrorNormMatrix A Q
  have hKi := nonsing_inv_mul K₀ ((isUnit_iff_isUnit_det _).mp hK)
  have hEi := mul_nonsing_inv E ((isUnit_iff_isUnit_det _).mp
    (stokesBlockDiagonalPreconditioner_posDef hA hQ).isUnit)
  apply inv_eq_left_inv
  change K₀⁻¹ * E * K₀⁻¹ * (K₀ * E⁻¹ * K₀) = 1
  calc
    _ = K₀⁻¹ * (E * ((K₀⁻¹ * K₀) * E⁻¹)) * K₀ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hKi, one_mul, hEi, mul_one, hKi]

/-- **Equation (4.15)** of [elman2014finite]. For $r=Ke$, the inverse-preconditioner
norm of the residual is exactly the natural error norm. -/
theorem stokesExactErrorPreconditioner_energy {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    {C Q : Matrix m m ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hC : C.IsHermitian)
    (hK : IsUnit K[A,B,C]) (e : EuclideanSpace ℝ (n ⊕ m)) :
    energyNorm (L (stokesExactErrorPreconditioner A B C Q)⁻¹) (L K[A,B,C] e) =
      energyNorm (L (stokesErrorNormMatrix A Q)) e := by
  have ht : (K[A,B,C]⁻¹)ᵀ = K[A,B,C]⁻¹ := by
    have hH := stokesMatrix_isHermitian B hA.1 hC
    simpa only [conjTranspose_eq_transpose_of_trivial] using hH.inv.eq
  rw [stokesExactErrorPreconditioner_inv hA hQ hK]
  simp only [energyNorm, toEuclideanLin_mul_apply]
  rw [toEuclideanLin_nonsing_inv_mul_apply hK, ← toEuclideanLin_transpose_inner_right,
    ht, toEuclideanLin_nonsing_inv_mul_apply hK]

/-- **Equations (4.9)–(4.12)** of [elman2014finite]. The scaled velocity and
pressure Schur matrices for the unstabilized system have the same nonzero
characteristic roots with multiplicity. Only their factors at zero can differ. -/
theorem stokesSchur_velocityPressure_charpoly (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (Q : Matrix m m ℝ) :
    X ^ Fintype.card m * (A⁻¹ * stokesVelocitySchur B Q).charpoly =
      X ^ Fintype.card n * (Q⁻¹ * stokesPressureSchur A B 0).charpoly := by
  simpa [stokesPressureSchur, stokesVelocitySchur, Matrix.mul_assoc] using
    (charpoly_mul_comm' (A⁻¹ * Bᵀ) (Q⁻¹ * B))

omit [DecidableEq m] in
/-- The unstabilized pressure Schur matrix is positive semidefinite, including when
the pressure space contains a hydrostatic mode. -/
theorem stokesPressureSchur_posSemidef {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) :
    (stokesPressureSchur A B 0).PosSemidef := by
  simpa [stokesPressureSchur] using hA.inv.posSemidef.conjTranspose_mul_mul_same Bᵀ

/-- **Equations (4.9) and (4.11)** of [elman2014finite], enclosed flow. A nonzero
pressure eigenvalue has its eigenvector in the mass-orthogonal gauge of a hydrostatic
null mode, so the lower bound need only hold on that gauge. -/
theorem stokesPressureSchur_pencil_gauge_bounds {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    {Q : Matrix m m ℝ} (hA : A.PosDef) (hQ : Q.PosDef)
    {q₀ : m → ℝ} (hnull : stokesPressureSchur A B 0 *ᵥ q₀ = 0) {γ Γ : ℝ}
    (hlo : stokesSchurLowerBound (stokesPressureSchur A B 0) Q (stokesPressureGauge Q q₀) γ)
    (hhi : ∀ p, p ⬝ᵥ (stokesPressureSchur A B 0 *ᵥ p) ≤ Γ ^ 2 * (p ⬝ᵥ (Q *ᵥ p)))
    {μ : ℝ} (hμ : μ ∈ pencilSpectrum (stokesPressureSchur A B 0) Q) :
    μ = 0 ∨ μ ∈ Set.Icc (γ ^ 2) (Γ ^ 2) := by
  by_cases hz : μ = 0
  · exact Or.inl hz
  right
  let S := stokesPressureSchur A B 0
  obtain ⟨p, hp, he⟩ := (mem_pencilSpectrum_iff_exists S Q μ).mp hμ
  have ht : Sᵀ = S := by
    exact (conjTranspose_eq_transpose_of_trivial S).symm.trans
      (stokesPressureSchur_posSemidef hA B).1.eq
  have hg : q₀ ⬝ᵥ (S *ᵥ p) = 0 := by
    calc
      _ = (q₀ ᵥ* Sᵀ) ⬝ᵥ p := by rw [ht, dotProduct_mulVec]
      _ = 0 := by rw [vecMul_transpose, hnull, zero_dotProduct]
  rw [he, dotProduct_smul, smul_eq_mul] at hg
  have hmem : p ∈ stokesPressureGauge Q q₀ :=
    (mem_stokesPressureGauge Q q₀ p).mpr ((mul_eq_zero.mp hg).resolve_left hz)
  have hpos : 0 < p ⬝ᵥ (Q *ᵥ p) := by simpa using hQ.dotProduct_mulVec_pos hp
  have heq := congrArg (p ⬝ᵥ ·) he
  rw [dotProduct_smul, smul_eq_mul] at heq
  have h₁ := hlo p hmem
  have h₂ := hhi p
  change _ ≤ p ⬝ᵥ (S *ᵥ p) at h₁
  change p ⬝ᵥ (S *ᵥ p) ≤ _ at h₂
  rw [heq] at h₁ h₂
  exact ⟨le_of_mul_le_mul_right h₁ hpos, le_of_mul_le_mul_right h₂ hpos⟩

private theorem stokesUnstabilized_right_matrix {A : Matrix n n ℝ} {T : Matrix m m ℝ}
    (hA : IsUnit A) (hT : IsUnit T) (B : Matrix m n ℝ) :
    K[A,B,0] * (stokesBlockDiagonalPreconditioner A T)⁻¹ =
      fromBlocks 1 (Bᵀ * T⁻¹) (B * A⁻¹) 0 := by
  rw [inv_fromBlocks_diag_of_isUnit hA hT, fromBlocks_multiply]
  simp [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA)]

/-- **Equations (4.18)–(4.19)** of [elman2014finite]. For the exact velocity block
and zero stabilization, the block characteristic polynomial is the pressure
characteristic polynomial composed with $X(X-1)$, times $(X-1)^{n_u-n_p}$. -/
theorem stokesUnstabilizedBlock_charpoly {A : Matrix n n ℝ} {T : Matrix m m ℝ}
    (hA : IsUnit A) (hT : IsUnit T) (B : Matrix m n ℝ)
    (hsize : Fintype.card m ≤ Fintype.card n) :
    (K[A,B,0] * (stokesBlockDiagonalPreconditioner A T)⁻¹).charpoly =
      (X - 1) ^ (Fintype.card n - Fintype.card m) *
        (stokesPressureSchur A B 0 * T⁻¹).charpoly.comp (X * (X - 1)) := by
  rw [stokesUnstabilized_right_matrix hA hT B]
  simpa [stokesPressureSchur, Matrix.mul_assoc] using
    (charpoly_fromBlocks_smul_one_zero hsize (1 : ℝ) (Bᵀ * T⁻¹) (B * A⁻¹))

private theorem stokesQuadratic_factor {q : ℝ} (hq : 0 ≤ 1 + 4 * q) :
    X * (X - 1) - C q =
      (X - C ((1 - Real.sqrt (1 + 4 * q)) / 2)) *
        (X - C ((1 + Real.sqrt (1 + 4 * q)) / 2)) := by
  apply Polynomial.funext
  intro x
  simp only [eval_sub, eval_X, eval_one, eval_mul, eval_C]
  linear_combination Real.sq_sqrt hq / 4

omit [DecidableEq n] [DecidableEq m] in
private theorem stokesPressure_card_le {B : Matrix m n ℝ} (hB : Function.Injective Bᵀ.mulVec) :
    Fintype.card m ≤ Fintype.card n := by
  simpa only [Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_injective (f := Bᵀ.mulVecLin) hB

/-- **Section 4.2.1** of [elman2014finite], exact Schur preconditioning. For a
full-row-rank divergence matrix, the characteristic polynomial has the factor at
$1$ with multiplicity $n_u-n_p$, and the golden-ratio roots each with multiplicity
$n_p$. A factor of exponent zero contributes no eigenvalue. -/
theorem stokesIdealSchurPreconditioner_spectrum {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosDef) (hB : Function.Injective Bᵀ.mulVec) :
    let S := stokesPressureSchur A B 0
    (K[A,B,0] * (stokesBlockDiagonalPreconditioner A S)⁻¹).charpoly =
      (X - 1) ^ (Fintype.card n - Fintype.card m) *
        (X - C ((1 - Real.sqrt 5) / 2)) ^ Fintype.card m *
          (X - C ((1 + Real.sqrt 5) / 2)) ^ Fintype.card m := by
  intro S
  have hS : IsUnit S := (stokesPressureSchur_posDef hA hB PosSemidef.zero).isUnit
  rw [stokesUnstabilizedBlock_charpoly hA.isUnit hS B (stokesPressure_card_le hB)]
  change (X - 1) ^ _ * (S * S⁻¹).charpoly.comp _ = _
  rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS), charpoly_one, pow_comp,
    sub_comp, X_comp, one_comp]
  have hf := stokesQuadratic_factor (q := 1) (by norm_num)
  norm_num only [C_1, mul_one, add_mul, one_mul, Nat.cast_ofNat] at hf
  rw [hf, mul_pow, mul_assoc]

omit [DecidableEq n] [DecidableEq m] in
/-- With exact velocity preconditioning and full-row-rank $B$, the pencil
eigenvectors at $1$ are precisely the nonzero velocity vectors in $ker B$ with
zero pressure component. This also holds for stabilized $C$. -/
theorem stokesBlockDiagonal_one_eigenvector {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    {C T : Matrix m m ℝ} (hB : Function.Injective Bᵀ.mulVec) (u : n → ℝ) (p : m → ℝ) :
    HasPencilEigenvector K[A,B,C] (stokesBlockDiagonalPreconditioner A T) 1 (Sum.elim u p) ↔
      u ≠ 0 ∧ B *ᵥ u = 0 ∧ p = 0 := by
  rw [HasPencilEigenvector, one_smul]
  simp only [stokesBlockDiagonalPreconditioner, fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, Sum.elim_eq_iff]
  constructor
  · rintro ⟨hne, hp, hu⟩
    have hp' : Bᵀ *ᵥ p = 0 := add_left_cancel (hp.trans (add_zero _).symm)
    have hp₀ : p = 0 := hB (by simpa using hp')
    exact ⟨fun h => hne (by simp [h, hp₀]), by simpa [hp₀] using hu, hp₀⟩
  · rintro ⟨hne, hu, rfl⟩
    exact ⟨fun h => hne (funext fun i => congrFun h (Sum.inl i)), by simp, by simp [hu]⟩


omit [DecidableEq n] [DecidableEq m] in
/-- Positive definite pressure preconditioning and positive semidefinite
stabilization give the velocity-only pencil eigenspace at one, including for
rank-deficient divergence matrices. -/
theorem stokesBlockDiagonal_one_eigenvector_of_posDef {A : Matrix n n ℝ}
    {B : Matrix m n ℝ} {C T : Matrix m m ℝ} (hC : C.PosSemidef) (hT : T.PosDef)
    (u : n → ℝ) (p : m → ℝ) :
    HasPencilEigenvector K[A,B,C] (stokesBlockDiagonalPreconditioner A T) 1 (Sum.elim u p) ↔
      u ≠ 0 ∧ B *ᵥ u = 0 ∧ p = 0 := by
  rw [HasPencilEigenvector, one_smul]
  simp only [stokesBlockDiagonalPreconditioner, fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, Sum.elim_eq_iff]
  constructor
  · rintro ⟨hne, hp, hu⟩
    have hp' : Bᵀ *ᵥ p = 0 := add_left_cancel (hp.trans (add_zero _).symm)
    have hrow : (T + C) *ᵥ p = B *ᵥ u := by
      rw [Matrix.add_mulVec, ← hu, Matrix.neg_mulVec]
      abel
    have horth : p ᵥ* B = 0 := by
      rw [← transpose_transpose B, vecMul_transpose, hp']
    have he := congrArg (fun v => p ⬝ᵥ v) hrow
    rw [dotProduct_mulVec p B, horth, zero_dotProduct] at he
    have hp₀ : p = 0 := by
      by_contra hpne
      have hpos := (hT.add_posSemidef hC).dotProduct_mulVec_pos hpne
      simp only [star_trivial] at hpos
      exact hpos.ne' he
    exact ⟨fun h => hne (by simp [h, hp₀]), by simpa [hp₀] using hu, hp₀⟩
  · rintro ⟨hne, hu, rfl⟩
    exact ⟨fun h => hne (funext fun i => congrFun h (Sum.inl i)), by simp, by simp [hu]⟩

private theorem pressurePencil_charpoly {S Q : Matrix m m ℝ}
    (hS : S.IsHermitian) (hQ : Q.PosDef) :
    ∃ d : m → ℝ, pencilSpectrum S Q = Set.range d ∧
      (S * Q⁻¹).charpoly = ∏ i, (X - C (d i)) := by
  obtain ⟨W, d, hW, hQW, hSW, hspec⟩ := exists_simultaneous_diagonalization hS hQ
  refine ⟨d, hspec, ?_⟩
  have hQi : Q⁻¹ = W * star W := by
    apply inv_eq_left_inv
    apply hW.mul_left_inj.mp
    calc
      W * star W * Q * W = W * (star W * Q * W) := by simp only [Matrix.mul_assoc]
      _ = 1 * W := by rw [hQW, mul_one, one_mul]
  rw [hQi, ← Matrix.mul_assoc, charpoly_mul_comm (S * W) (star W), ← Matrix.mul_assoc,
    hSW, charpoly_diagonal]
  rfl

/-- **Section 4.2.1** of [elman2014finite], pressure mass preconditioning. Each
pressure eigenvalue contributes its two lifted real roots, counted with
multiplicity. A zero pressure eigenvalue contributes roots $0$ and $1$, so the
formula also records the hydrostatic zero for enclosed flow with $n_p\le n_u$. -/
theorem stokesPressureMassPreconditioner_spectrum {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    {Q : Matrix m m ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hsize : Fintype.card m ≤ Fintype.card n)
    {a b : ℝ} (ha : 0 ≤ a)
    (hlo : ∀ p, a * (p ⬝ᵥ (Q *ᵥ p)) ≤ p ⬝ᵥ (stokesPressureSchur A B 0 *ᵥ p))
    (hhi : ∀ p, p ⬝ᵥ (stokesPressureSchur A B 0 *ᵥ p) ≤ b * (p ⬝ᵥ (Q *ᵥ p))) :
    ∃ d : m → ℝ, pencilSpectrum (stokesPressureSchur A B 0) Q = Set.range d ∧
      (∀ i, d i ∈ Set.Icc a b) ∧
      (K[A,B,0] * (stokesBlockDiagonalPreconditioner A Q)⁻¹).charpoly =
        (X - 1) ^ (Fintype.card n - Fintype.card m) *
          ∏ i, ((X - C ((1 - Real.sqrt (1 + 4 * d i)) / 2)) *
            (X - C ((1 + Real.sqrt (1 + 4 * d i)) / 2))) := by
  let S := stokesPressureSchur A B 0
  obtain ⟨d, hspec, hchar⟩ := pressurePencil_charpoly (stokesPressureSchur_posSemidef hA B).1 hQ
  have hd (i : m) : d i ∈ Set.Icc a b := by
    have hd' : d i ∈ pencilSpectrum S Q := by rw [hspec]; exact Set.mem_range_self i
    obtain ⟨p, hp, he⟩ := (mem_pencilSpectrum_iff_exists S Q _).mp hd'
    have hpos : 0 < p ⬝ᵥ (Q *ᵥ p) := by simpa using hQ.dotProduct_mulVec_pos hp
    have h := congrArg (p ⬝ᵥ ·) he
    rw [dotProduct_smul] at h
    have h₁ := hlo p
    have h₂ := hhi p
    change _ ≤ p ⬝ᵥ (S *ᵥ p) at h₁
    change p ⬝ᵥ (S *ᵥ p) ≤ _ at h₂
    rw [h] at h₁ h₂
    simp only [smul_eq_mul] at h₁ h₂
    exact ⟨le_of_mul_le_mul_right h₁ hpos, le_of_mul_le_mul_right h₂ hpos⟩
  refine ⟨d, hspec, hd, ?_⟩
  rw [stokesUnstabilizedBlock_charpoly hA.isUnit hQ.isUnit B hsize, hchar, prod_comp]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [sub_comp, X_comp, C_comp]
  exact stokesQuadratic_factor (by linarith [(hd i).1])

/-- **Section 4.2.1** of [elman2014finite]. Pressure Schur bounds $a\le\mu\le b$
give the two lifted real intervals and the possible eigenvalue $1$. For $a=\gamma^2>0$,
the two intervals are uniformly separated from zero whenever $a$ is uniform. -/
theorem stokesPressureMassPreconditioner_intervals {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    {Q : Matrix m m ℝ} (hA : A.PosDef) (hQ : Q.PosDef) (hsize : Fintype.card m ≤ Fintype.card n)
    {a b : ℝ} (ha : 0 ≤ a)
    (hlo : ∀ p, a * (p ⬝ᵥ (Q *ᵥ p)) ≤ p ⬝ᵥ (stokesPressureSchur A B 0 *ᵥ p))
    (hhi : ∀ p, p ⬝ᵥ (stokesPressureSchur A B 0 *ᵥ p) ≤ b * (p ⬝ᵥ (Q *ᵥ p)))
    {z : ℝ} (hz : z ∈ pencilSpectrum K[A,B,0] (stokesBlockDiagonalPreconditioner A Q)) :
    z = 1 ∨
      z ∈ Set.Icc ((1 - Real.sqrt (1 + 4 * b)) / 2) ((1 - Real.sqrt (1 + 4 * a)) / 2) ∨
      z ∈ Set.Icc ((1 + Real.sqrt (1 + 4 * a)) / 2) ((1 + Real.sqrt (1 + 4 * b)) / 2) := by
  obtain ⟨d, -, hd, hchar⟩ := stokesPressureMassPreconditioner_spectrum hA hQ hsize ha hlo hhi
  rw [pencilSpectrum_eq_spectrum_of_isUnit _
      (stokesBlockDiagonalPreconditioner_posDef hA hQ).isUnit, mem_spectrum_iff_isRoot_charpoly,
    charpoly_mul_comm, hchar, IsRoot.def] at hz
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_C, eval_prod] at hz
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h))
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
    have h₁ := Real.sqrt_le_sqrt (show 1 + 4 * a ≤ 1 + 4 * d i by linarith [(hd i).1])
    have h₂ := Real.sqrt_le_sqrt (show 1 + 4 * d i ≤ 1 + 4 * b by linarith [(hd i).2])
    rcases mul_eq_zero.mp hi with hi | hi
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-- **Section 4.2.1** of [elman2014finite]. For the ideal Schur preconditioner,
every exact preconditioned minimum-residual iterate from step three onward solves
the physical system. The iteration is taken in the inner product of the block
preconditioner, which measures physical residuals in its inverse norm.

**Reading.** Three is an upper bound on the number of steps. -/
theorem stokesIdealSchurPreconditioner_minres {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosDef) (hB : Function.Injective Bᵀ.mulVec)
    (b x₀ x : EuclideanSpace ℝ (n ⊕ m)) {k : ℕ} (hk : 3 ≤ k) :
    let S := stokesPressureSchur A B 0
    let hS := stokesPressureSchur_posDef hA hB (C := 0) PosSemidef.zero
    let M := stokesBlockDiagonalPreconditioner A S
    let hM := (stokesBlockDiagonalPreconditioner_posDef hA hS).isPreconditioner_toEuclideanLin
    Krylov.IsMinResidualIterate (hM.energyEnd (L (M⁻¹ * K[A,B,0])))
      (hM.toEnergy (L M⁻¹ b)) (hM.toEnergy x₀) k (hM.toEnergy x) →
      L K[A,B,0] x = b := by
  intro S hS M hM hx
  have hMu : IsUnit M := (stokesBlockDiagonalPreconditioner_posDef hA hS).isUnit
  let p : ℝ[X] := (X - 1) * (X ^ 2 - X - 1)
  have hdeg : p.natDegree ≤ 3 := by dsimp [p]; compute_degree
  have hzero : aeval (K[A,B,0] * M⁻¹) p = 0 := by
    have hVU : (B * A⁻¹) * (Bᵀ * S⁻¹) = 1 := by
      rw [← Matrix.mul_assoc, ← show S = B * A⁻¹ * Bᵀ by simp [S, stokesPressureSchur],
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS.isUnit)]
    rw [stokesUnstabilized_right_matrix hA.isUnit hS.isUnit B]
    simpa [p] using fromBlocks_one_zero_cubic hVU
  let e := similarityAlgEquiv M hMu
  have he : e (K[A,B,0] * M⁻¹) = M⁻¹ * K[A,B,0] := by
    rw [similarityAlgEquiv_apply, Matrix.mul_assoc, Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hMu), Matrix.mul_one]
  have hzeroL : aeval (L (M⁻¹ * K[A,B,0])) p = 0 := by
    rw [← toEuclideanLin_aeval, ← he, aeval_algHom_apply e, hzero, map_zero, map_zero]
  have hzeroE : aeval (hM.energyEnd (L (M⁻¹ * K[A,B,0]))) p = 0 := by
    change aeval (hM.toEnergy.conjAlgEquiv ℝ (L (M⁻¹ * K[A,B,0]))) p = 0
    rw [aeval_algHom_apply (hM.toEnergy.conjAlgEquiv ℝ), hzeroL, map_zero]
  have h := hx.norm_residual_le_norm_aeval p
    (natDegree_le_iff_degree_le.mp (hdeg.trans hk)) (by norm_num [p])
  rw [hzeroE, LinearMap.zero_apply, norm_zero] at h
  have hz := sub_eq_zero.mp (norm_le_zero_iff.mp h)
  rw [hM.energyEnd_apply, toEuclideanLin_mul_apply] at hz
  have heq := congrArg (L M) (hM.toEnergy.injective hz)
  simpa only [toEuclideanLin_mul_nonsing_inv_apply hMu] using heq.symm

end ElmanSilvesterWathen.Chapter04
