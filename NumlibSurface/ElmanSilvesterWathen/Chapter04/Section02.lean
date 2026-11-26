/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.RegularOpenTriangulation
import Numlib.Eigen.Pencil
import Numlib.LinearAlgebra.Matrix.SaddlePoint.DirectFactorization
import Numlib.LinearAlgebra.Matrix.SaddlePoint.ScalarDiagonal
import Numlib.Preconditioner.BlockSaddle
import Numlib.Krylov.Preconditioned
import Numlib.Krylov.Convergence.MinRes
import Numlib.LinearAlgebra.Matrix.WeightedAdjoint
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedQ1Velocity
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementSideComparison
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularCoarsePressureStability
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section05
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLipschitzDivergence
import NumlibSurface.ElmanSilvesterWathen.Chapter04.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter04.StokesStationary
import NumlibSurface.ElmanSilvesterWathen.Chapter04.ChebyshevPressure
import NumlibSurface.ElmanSilvesterWathen.Chapter04.PressurePCG
import NumlibSurface.ElmanSilvesterWathen.Chapter04.TwoIntervalMinimax
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealStokesStability
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StokesHomogeneousFirstOrder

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
* Equations (4.9)–(4.12), `stokesSchur_velocityPressure_equivalence` transfers the lower
  comparison between the kernel complements and the upper comparison between both full spaces.
* Lemma 4.2, `ElmanSilvesterWathen.Chapter04.lemma_4_2`, gives the two-sided form
  bounds equivalent to one-step stationary energy contraction.
* Remark 4.5 gives the fixed-step Chebyshev pressure inverse and both Chebyshev
  and diagonally preconditioned CG pressure error bounds.
* Theorem 4.7 and Corollary 4.8 give the general block-preconditioned spectral intervals.
  `stokesPressureMassPreconditioner_gaugedIntervals` gives the sharper exact-block intervals.
* Theorem 4.14 gives the two-interval MINRES bound, including consistent singular systems.
  The exact polynomial factor and its iteration budgets are developed here and in
  `ElmanSilvesterWathen.Chapter04.MinresIterationScaling`.

## Deviations from the source

* Equation (4.9) (correction). The lower bound is on a pressure gauge in enclosed flow.
* Equation (4.28) uses the physical cell-area weights on fitted Q₁–P₀ grids.
  The unit stabilization bound follows for equal areas within each four-cell patch.
* Equation (4.17) (reading). The displayed condition $C=0$ specifies unstabilized approximation.
* Section 4.2.1, ideal Schur preconditioning (reading). Three iterations are an upper bound.

## Not formalized

* Mesh-uniform comparisons for other finite element pairs and boundary conditions.
* Multigrid and element mass comparisons, the residual/error norm equivalence,
  and the extension of the matrix bound to a singleton spectral interval.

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

set_option linter.unusedFintypeInType false in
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

set_option linter.unusedFintypeInType false in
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

section GeneralizedBounds

local macro "form" ppSpace A:term:max ppSpace x:term:max : term => `($x ⬝ᵥ ($A *ᵥ $x))

private theorem pairing_transpose {i j : Type*} [Fintype i] [Fintype j]
    (D : Matrix i j ℝ) (x : i → ℝ) (y : j → ℝ) :
    x ⬝ᵥ (D *ᵥ y) = (Dᵀ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private theorem pairing_symm {i : Type*} [Fintype i] {D : Matrix i i ℝ}
    (hD : D.IsHermitian) (x y : i → ℝ) :
    x ⬝ᵥ (D *ᵥ y) = y ⬝ᵥ (D *ᵥ x) := by
  simpa only [star_trivial] using hD.star_dotProduct_mulVec_comm x y

/-- Completing the square bounds the quadratic dual functional by the inverse form. -/
private theorem inverse_form_ge {i : Type*} [Fintype i] [DecidableEq i]
    {V : Matrix i i ℝ} (hV : V.PosDef) (r x : i → ℝ) :
    2 * (r ⬝ᵥ x) - form V x ≤ form V⁻¹ r := by
  let y := V⁻¹ *ᵥ r
  have hy : V *ᵥ y = r := mulVec_nonsing_inv_mulVec hV.isUnit r
  have h := hV.posSemidef.dotProduct_mulVec_nonneg (x - y)
  rw [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    pairing_symm hV.1 y x, hy, dotProduct_comm x r, dotProduct_comm y r] at h
  change 2 * (r ⬝ᵥ x) - form V x ≤ r ⬝ᵥ y
  linarith

private theorem inverse_form_le {i : Type*} [Fintype i] [DecidableEq i]
    {V W : Matrix i i ℝ} (hV : V.PosDef) (hW : W.PosDef)
    (hVW : ∀ x, form V x ≤ form W x) (r : i → ℝ) :
    form W⁻¹ r ≤ form V⁻¹ r := by
  let x := W⁻¹ *ᵥ r
  have hx : W *ᵥ x = r := mulVec_nonsing_inv_mulVec hW.isUnit r
  have h := inverse_form_ge hV r x
  have hw := hVW x
  rw [hx, dotProduct_comm x r] at hw
  change r ⬝ᵥ x ≤ _
  linarith

/-- **Lemma 4.6** of [elman2014finite]. Inversion reverses quadratic-form order
on positive definite matrices. -/
theorem lemma_4_6 {i : Type*} [Fintype i] [DecidableEq i]
    {V W : Matrix i i ℝ} (hV : V.PosDef) (hW : W.PosDef) :
    (∀ x, form V x ≤ form W x) ↔ (∀ r, form W⁻¹ r ≤ form V⁻¹ r) := by
  refine ⟨inverse_form_le hV hW, fun h => ?_⟩
  simpa only [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hV.isUnit),
    nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW.isUnit)] using
    inverse_form_le hW.inv hV.inv h

private theorem form_smul {i : Type*} [Fintype i]
    (c : ℝ) (D : Matrix i i ℝ) (x : i → ℝ) :
    form (c • D) x = c * form D x := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem inverse_smul_form {i : Type*} [Fintype i] [DecidableEq i]
    {D : Matrix i i ℝ} (hD : D.PosDef) {c : ℝ} (hc : 0 < c) (x : i → ℝ) :
    form (c • D)⁻¹ x = c⁻¹ * form D⁻¹ x := by
  have hi : (c • D)⁻¹ = c⁻¹ • D⁻¹ := by
    apply inv_eq_left_inv
    rw [smul_mul_smul, inv_mul_cancel₀ hc.ne', one_smul,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det D).mp hD.isUnit)]
  rw [hi, form_smul]

/-- **Equation (4.28)** of [elman2014finite]. The stabilization form is
nonnegative and bounded above by the stated multiple of the pressure mass. -/
def stokesStabilizationBound (C Q : Matrix m m ℝ) (Υ : ℝ) : Prop :=
  C.PosSemidef ∧ ∀ q, form C q ≤ Υ * form Q q

omit [DecidableEq m] in
/-- Separate the divergence Gram form and the stabilization term. -/
theorem stokesPressureSchur_form (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix m m ℝ) (q : m → ℝ) :
    form (stokesPressureSchur A B C) q = form A⁻¹ (Bᵀ *ᵥ q) + form C q := by
  rw [stokesPressureSchur, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    pairing_transpose B]

omit [DecidableEq n] in
/-- The velocity Schur form is a Gram form in the inverse pressure metric. -/
theorem stokesVelocitySchur_form (B : Matrix m n ℝ) (Q : Matrix m m ℝ) (u : n → ℝ) :
    form (stokesVelocitySchur B Q) u = form Q⁻¹ (B *ᵥ u) := by
  rw [stokesVelocitySchur, ← mulVec_mulVec, ← mulVec_mulVec, pairing_transpose Bᵀ,
    transpose_transpose]

private theorem schur_upper_transfer {i j : Type*}
    [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    {V : Matrix i i ℝ} {W : Matrix j j ℝ} (hV : V.PosDef) (hW : W.PosDef)
    (D : Matrix i j ℝ) (Γ : ℝ)
    (h : ∀ p, form W⁻¹ (Dᵀ *ᵥ p) ≤ Γ ^ 2 * form V p)
    (x : j → ℝ) : form V⁻¹ (D *ᵥ x) ≤ Γ ^ 2 * form W x := by
  let p := V⁻¹ *ᵥ (D *ᵥ x)
  have hp : V *ᵥ p = D *ᵥ x := mulVec_nonsing_inv_mulVec hV.isUnit _
  let z := W⁻¹ *ᵥ (Dᵀ *ᵥ p)
  have hz : W *ᵥ z = Dᵀ *ᵥ p := mulVec_nonsing_inv_mulVec hW.isUnit _
  have hc := hW.star_dotProduct_mulVec_mul_le x z
  simp only [star_trivial, hz] at hc
  rw [dotProduct_comm x, ← pairing_transpose D, ← hp] at hc
  rw [dotProduct_comm z] at hc
  have hcomp := mul_le_mul_of_nonneg_left (h p)
    (show 0 ≤ form W x by simpa using hW.posSemidef.dotProduct_mulVec_nonneg x)
  have hfinal := hc.trans hcomp
  change _ * _ ≤ _ * (Γ ^ 2 * form V p) at hfinal
  have hpos : 0 ≤ form V p := by simpa using hV.posSemidef.dotProduct_mulVec_nonneg p
  change (D *ᵥ x) ⬝ᵥ p ≤ _
  rw [← hp, dotProduct_comm]
  rcases hpos.eq_or_lt with hz' | hstrict
  · rw [← hz']
    exact mul_nonneg (sq_nonneg _) (by simpa using hW.posSemidef.dotProduct_mulVec_nonneg x)
  apply le_of_mul_le_mul_right _ hstrict
  nlinarith only [hfinal]

/-- The two unstabilized upper bounds (4.11) and (4.12) of [elman2014finite]
are equivalent, with the same constant. This direction requires no rank assumption. -/
theorem stokesSchur_upper_iff {A : Matrix n n ℝ} {Q : Matrix m m ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) (B : Matrix m n ℝ) (Γ : ℝ) :
    (∀ q, form (stokesPressureSchur A B 0) q ≤ Γ ^ 2 * form Q q) ↔
      (∀ u, form (stokesVelocitySchur B Q) u ≤ Γ ^ 2 * form A u) := by
  constructor
  · intro h u
    rw [stokesVelocitySchur_form]
    apply schur_upper_transfer hQ hA B Γ _ u
    simpa [stokesPressureSchur_form] using h
  · intro h q
    rw [stokesPressureSchur_form, zero_mulVec, dotProduct_zero, add_zero]
    apply schur_upper_transfer hA hQ Bᵀ Γ _ q
    simpa [stokesVelocitySchur_form] using h

omit [DecidableEq m] in
/-- A normalized stabilized inf–sup bound with constant $d$ supplies the
pressure Schur lower bound with $\gamma^2=d^2/2$, by Chapter 3. -/
theorem stokesPressureSchur_of_stabilized_infSup {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) {C Q : Matrix m m ℝ} (hC : C.PosSemidef) (hQ : Q.PosSemidef)
    (V : Submodule ℝ (m → ℝ)) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ q ∈ V, d * Real.sqrt (form Q q) ≤ Chapter03.stokesStabilizedInfSup A B C q) :
    stokesSchurLowerBound (stokesPressureSchur A B C) Q V (d / Real.sqrt 2) := by
  intro q hq
  have hsq : (d / Real.sqrt 2) ^ 2 = d ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq]
  exact Chapter03.stokesStabilizedSchur_lower_of_infSup hA B hC hQ hd q (h q hq)

private theorem form_sub_smul {i : Type*} [Fintype i] {D : Matrix i i ℝ}
    (hD : D.IsHermitian) (q k : i → ℝ) (a : ℝ) :
    form D (q - a • k) =
      form D q - 2 * a * (k ⬝ᵥ (D *ᵥ q)) + a ^ 2 * form D k := by
  rw [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, pairing_symm hD q k]
  simp only [smul_eq_mul]
  ring

omit [DecidableEq m] in
/-- Change from the pressure-mass gauge to the preconditioner-mass gauge
by subtracting a multiple of the hydrostatic mode. The Schur form is invariant,
and among representatives the target-gauged vector minimizes its $T$ form. -/
theorem stokesSchurLowerBound_changeGauge {S Q T : Matrix m m ℝ} (hS : S.IsHermitian)
    (hQ : Q.PosDef) (hT : T.PosSemidef) {q₀ : m → ℝ} (hnull : S *ᵥ q₀ = 0)
    {γ θ : ℝ}
    (hlo : stokesSchurLowerBound S Q (stokesPressureGauge Q q₀) γ)
    (hQT : ∀ q, θ ^ 2 * form T q ≤ form Q q) :
    stokesSchurLowerBound S T (stokesPressureGauge T q₀) (γ * θ) := by
  intro q hq
  have ht := (mem_stokesPressureGauge T q₀ q).mp hq
  by_cases hq₀ : q₀ = 0
  · have hmem : q ∈ stokesPressureGauge Q q₀ :=
      (mem_stokesPressureGauge Q q₀ q).mpr (by simp [hq₀])
    rw [mul_pow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hQT q) (sq_nonneg γ)).trans (hlo q hmem)
  let a := (q₀ ⬝ᵥ (Q *ᵥ q)) / form Q q₀
  let r := q - a • q₀
  have hqpos : 0 < form Q q₀ := by simpa using hQ.dotProduct_mulVec_pos hq₀
  have har : a * form Q q₀ = q₀ ⬝ᵥ (Q *ᵥ q) := div_mul_cancel₀ _ hqpos.ne'
  have hr : r ∈ stokesPressureGauge Q q₀ := by
    apply (mem_stokesPressureGauge Q q₀ r).2
    rw [show r = q - a • q₀ from rfl, mulVec_sub, mulVec_smul, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, har, sub_self]
  have hrt : form T q ≤ form T r := by
    have hnn : 0 ≤ form T q₀ := by simpa using hT.dotProduct_mulVec_nonneg q₀
    change _ ≤ form T (q - a • q₀)
    rw [form_sub_smul hT.1, ht]
    nlinarith only [mul_nonneg (sq_nonneg a) hnn]
  have hrs : form S r = form S q := by
    change form S (q - a • q₀) = _
    rw [form_sub_smul hS, pairing_symm hS q₀ q, hnull]
    simp
  have hmass := (mul_le_mul_of_nonneg_left hrt (sq_nonneg θ)).trans (hQT r)
  rw [mul_pow, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hmass (sq_nonneg γ)).trans ((hlo r hr).trans_eq hrs)

omit [DecidableEq n] [DecidableEq m] in
private theorem stokesPencil_components (A P : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C T : Matrix m m ℝ) (μ : ℝ) (u : n → ℝ) (p : m → ℝ) :
    HasPencilEigenvector K[A,B,C] (stokesBlockDiagonalPreconditioner P T) μ (Sum.elim u p) ↔
      Sum.elim u p ≠ 0 ∧
        A *ᵥ u + Bᵀ *ᵥ p = μ • (P *ᵥ u) ∧ B *ᵥ u - C *ᵥ p = μ • (T *ᵥ p) := by
  have hsmul : μ • Sum.elim (P *ᵥ u) (T *ᵥ p) =
      Sum.elim (μ • (P *ᵥ u)) (μ • (T *ᵥ p)) := by
    funext i
    cases i <;> rfl
  rw [HasPencilEigenvector]
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
    zero_add, hsmul, Sum.elim_eq_iff, neg_mulVec, ← sub_eq_add_neg]

omit [DecidableEq n] [DecidableEq m] in
/-- The pressure component of a nonzero eigenpair is orthogonal in the
preconditioner-mass inner product to every hydrostatic mode shared by $B^T$ and $C$. -/
theorem stokesPencil_pressure_mem_gauge {B : Matrix m n ℝ} {C T : Matrix m m ℝ}
    (hC : C.IsHermitian) {q₀ : m → ℝ} (hB₀ : Bᵀ *ᵥ q₀ = 0) (hC₀ : C *ᵥ q₀ = 0)
    {μ : ℝ} (hμ : μ ≠ 0) {u : n → ℝ} {p : m → ℝ}
    (he : B *ᵥ u - C *ᵥ p = μ • (T *ᵥ p)) : p ∈ stokesPressureGauge T q₀ := by
  have h := congrArg (q₀ ⬝ᵥ ·) he
  rw [dotProduct_sub, pairing_transpose B, pairing_symm hC q₀ p, hB₀, hC₀, zero_dotProduct,
    dotProduct_zero, sub_zero, dotProduct_smul, smul_eq_mul] at h
  exact (mem_stokesPressureGauge T q₀ p).2 ((mul_eq_zero.mp h.symm).resolve_left hμ)

private theorem stokesPencil_exists_components {A P : Matrix n n ℝ} {B : Matrix m n ℝ}
    {C T : Matrix m m ℝ} {μ : ℝ}
    (hμ : μ ∈ pencilSpectrum K[A,B,C] (stokesBlockDiagonalPreconditioner P T)) :
    ∃ u : n → ℝ, ∃ p : m → ℝ, Sum.elim u p ≠ 0 ∧
      A *ᵥ u + Bᵀ *ᵥ p = μ • (P *ᵥ u) ∧ B *ᵥ u - C *ᵥ p = μ • (T *ᵥ p) := by
  obtain ⟨v, hv⟩ := (mem_pencilSpectrum_iff_exists _ _ _).mp hμ
  rw [← Sum.elim_comp_inl_inr v] at hv
  exact ⟨_, _, (stokesPencil_components A P B C T μ _ _).mp hv⟩

omit [DecidableEq m] in
private theorem negative_pencil_eliminate {A P : Matrix n n ℝ} {B : Matrix m n ℝ}
    {C T : Matrix m m ℝ} (hA : A.PosDef) (hP : P.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ)
    {u : n → ℝ} {p : m → ℝ}
    (hu : A *ᵥ u + Bᵀ *ᵥ p = (-τ) • (P *ᵥ u))
    (hp : B *ᵥ u - C *ᵥ p = (-τ) • (T *ᵥ p)) :
    form (A + τ • P)⁻¹ (Bᵀ *ᵥ p) + form C p = τ * form T p := by
  let V := A + τ • P
  have hV : V.PosDef := hA.add_posSemidef (hP.smul hτ)
  have hv : V *ᵥ u = -(Bᵀ *ᵥ p) := by
    rw [add_mulVec, smul_mulVec]
    rw [neg_smul] at hu
    rw [← add_eq_zero_iff_eq_neg, add_right_comm, hu]
    abel
  have hsolve : u = -(V⁻¹ *ᵥ (Bᵀ *ᵥ p)) := by
    have h := congrArg (V⁻¹ *ᵥ ·) hv
    rwa [nonsing_inv_mulVec_mulVec hV.isUnit, mulVec_neg] at h
  have h := congrArg (p ⬝ᵥ ·) hp
  rw [dotProduct_sub, pairing_transpose B, hsolve, dotProduct_neg, dotProduct_smul,
    smul_eq_mul] at h
  linarith only [h]

omit [DecidableEq m] in
private theorem negative_pencil_bounds {A P : Matrix n n ℝ} {B : Matrix m n ℝ}
    {C Q T : Matrix m m ℝ} (hA : A.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) (hT : T.PosDef)
    {δ γ Γ θ Θ Υ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hAP : ∀ v, δ * form P v ≤ form A v)
    (hQT : ∀ q, form Q q ≤ Θ ^ 2 * form T q)
    (hSC : stokesStabilizationBound C Q Υ)
    (hS : ∀ q, form (stokesPressureSchur A B 0) q ≤ Γ ^ 2 * form Q q)
    {u : n → ℝ} {p : m → ℝ} (hp : p ≠ 0)
    (hu : A *ᵥ u + Bᵀ *ᵥ p = (-τ) • (P *ᵥ u))
    (he : B *ᵥ u - C *ᵥ p = (-τ) • (T *ᵥ p))
    (hlo : (γ * θ) ^ 2 * form T p ≤ form (stokesPressureSchur A B C) p) :
    τ ≤ (Γ ^ 2 + Υ) * Θ ^ 2 ∧ δ * (γ ^ 2 * θ ^ 2) ≤ τ ^ 2 + δ * τ := by
  let V := A + τ • P
  let f := Bᵀ *ᵥ p
  let s := 1 + τ / δ
  have hV : V.PosDef := hA.add_posSemidef (hP.posSemidef.smul hτ.le)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : 1 ≤ s := le_add_of_nonneg_right (div_nonneg hτ.le hδ.le)
  have hpt : 0 < form T p := by simpa using hT.dotProduct_mulVec_pos hp
  have hC : 0 ≤ form C p := by simpa using hSC.1.dotProduct_mulVec_nonneg p
  have hVform (v : n → ℝ) : form V v = form A v + τ * form P v := by
    dsimp [V]
    rw [add_mulVec, dotProduct_add, form_smul]
  have hdual := negative_pencil_eliminate hA hP.posSemidef hτ.le hu he
  change form V⁻¹ f + form C p = τ * form T p at hdual
  have hVlo (v : n → ℝ) : form A v ≤ form V v := by
    rw [hVform]
    exact le_add_of_nonneg_right (mul_nonneg hτ.le (by
      simpa using hP.posSemidef.dotProduct_mulVec_nonneg v))
  have hVhi (v : n → ℝ) : form V v ≤ form (s • A) v := by
    have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ hδ).2 (by
      simpa [mul_comm δ] using hAP v)) hτ.le
    rw [hVform, form_smul]
    dsimp [s]
    rw [add_mul, one_mul]
    have heq : (τ / δ) * form A v = τ * (form A v / δ) := by ring
    rw [heq]
    exact add_le_add le_rfl h
  constructor
  · have hinv := inverse_form_le hA hV hVlo f
    have hupper := add_le_add (hS p) (hSC.2 p)
    rw [stokesPressureSchur_form, zero_mulVec, dotProduct_zero, add_zero, ← add_mul] at hupper
    have hq0 : 0 < form Q p := by simpa using hQ.dotProduct_mulVec_pos hp
    have hΥ : 0 ≤ Υ := by
      by_contra! hn
      exact (not_lt_of_ge (hC.trans (hSC.2 p))) (mul_neg_of_neg_of_pos hn hq0)
    have hΓ : 0 ≤ Γ ^ 2 + Υ := add_nonneg (sq_nonneg _) hΥ
    apply le_of_mul_le_mul_right _ hpt
    calc
      τ * form T p = form V⁻¹ f + form C p := hdual.symm
      _ ≤ form A⁻¹ f + form C p := add_le_add hinv le_rfl
      _ ≤ (Γ ^ 2 + Υ) * form Q p := hupper
      _ ≤ (Γ ^ 2 + Υ) * (Θ ^ 2 * form T p) :=
        mul_le_mul_of_nonneg_left (hQT p) hΓ
      _ = _ := by ring
  · have hinv := inverse_form_le hV (hA.smul hs) hVhi f
    rw [inverse_smul_form hA hs] at hinv
    have hmul : form A⁻¹ f ≤ form V⁻¹ f * s := by
      apply (div_le_iff₀ hs).1
      simpa only [div_eq_inv_mul] using hinv
    have hCp : form C p ≤ form C p * s := le_mul_of_one_le_right hC hs₁
    rw [stokesPressureSchur_form] at hlo
    have ha := hlo.trans (add_le_add hmul hCp)
    rw [← add_mul, hdual, mul_pow, mul_assoc] at ha
    have hτs : γ ^ 2 * θ ^ 2 ≤ τ * s := by
      apply le_of_mul_le_mul_right _ hpt
      simpa only [← mul_assoc, mul_right_comm τ (form T p) s] using ha
    have hfin := mul_le_mul_of_nonneg_left hτs hδ.le
    dsimp [s] at hfin
    field_simp at hfin
    nlinarith only [hfin]

omit [DecidableEq n] in
private theorem positive_pencil_bounds {A P : Matrix n n ℝ} {B : Matrix m n ℝ}
    {C Q T : Matrix m m ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hT : T.PosDef) (hC : C.PosSemidef) {δ Δ Θ Γ μ : ℝ} (hμ : 0 < μ) (hΘ : 0 < Θ)
    (hAP : ∀ v, δ * form P v ≤ form A v ∧ form A v ≤ Δ * form P v)
    (hQT : ∀ q, form Q q ≤ Θ ^ 2 * form T q)
    (hS : ∀ v, form (stokesVelocitySchur B Q) v ≤ Γ ^ 2 * form A v)
    {u : n → ℝ} {p : m → ℝ} (hu : u ≠ 0)
    (he : A *ᵥ u + Bᵀ *ᵥ p = μ • (P *ᵥ u))
    (hp : B *ᵥ u - C *ᵥ p = μ • (T *ᵥ p)) :
    δ ≤ μ ∧ μ ^ 2 - Δ * μ - Δ * (Θ ^ 2 * Γ ^ 2) ≤ 0 := by
  let W := μ • T + C
  let f := B *ᵥ u
  have hW : W.PosDef := (hT.smul hμ).add_posSemidef hC
  have hw : W *ᵥ p = f := by
    rw [add_mulVec, smul_mulVec, ← hp]
    exact sub_add_cancel _ _
  have hsolve : p = W⁻¹ *ᵥ f := by
    rw [← hw, nonsing_inv_mulVec_mulVec hW.isUnit]
  have huq : 0 < form P u := by simpa using hP.dotProduct_mulVec_pos hu
  have heq := congrArg (u ⬝ᵥ ·) he
  rw [dotProduct_add, pairing_transpose Bᵀ, transpose_transpose, hsolve,
    dotProduct_smul, smul_eq_mul] at heq
  change form A u + form W⁻¹ f = μ * form P u at heq
  constructor
  · have hn : 0 ≤ form W⁻¹ f := by simpa using hW.inv.posSemidef.dotProduct_mulVec_nonneg f
    apply le_of_mul_le_mul_right _ huq
    linarith only [(hAP u).1, heq, hn]
  have hWlo (q : m → ℝ) : form (μ • T) q ≤ form W q := by
    dsimp [W]
    rw [add_mulVec, dotProduct_add]
    exact le_add_of_nonneg_right (by simpa using hC.dotProduct_mulVec_nonneg q)
  have hinv := inverse_form_le (hT.smul hμ) hW hWlo f
  rw [inverse_smul_form hT hμ] at hinv
  have hmass := inverse_form_le hQ (hT.smul (pow_pos hΘ 2))
    (fun q => by rw [form_smul]; exact hQT q) f
  rw [inverse_smul_form hT (pow_pos hΘ 2)] at hmass
  have hmass' : form T⁻¹ f ≤ Θ ^ 2 * form Q⁻¹ f := by
    rw [mul_comm (Θ ^ 2)]
    apply (div_le_iff₀ (pow_pos hΘ 2)).1
    simpa only [div_eq_inv_mul] using hmass
  have hS' : form Q⁻¹ f ≤ Γ ^ 2 * form A u := by
    rw [← stokesVelocitySchur_form]
    exact hS u
  have hh := hinv.trans (mul_le_mul_of_nonneg_left
    (hmass'.trans (mul_le_mul_of_nonneg_left hS' (sq_nonneg Θ))) (inv_nonneg.mpr hμ.le))
  have hh' : μ * form W⁻¹ f ≤ (Θ ^ 2 * Γ ^ 2) * form A u := by
    rw [mul_comm μ]
    apply (le_div_iff₀ hμ).mp
    simpa only [div_eq_inv_mul, mul_assoc] using hh
  have hcoef : 0 ≤ μ + Θ ^ 2 * Γ ^ 2 :=
    add_nonneg hμ.le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hcomp := mul_le_mul_of_nonneg_left (hAP u).2 hcoef
  have hmul := congrArg (μ * ·) heq
  have hlast : (μ ^ 2 - Δ * μ - Δ * (Θ ^ 2 * Γ ^ 2)) * form P u ≤ 0 := by
    linear_combination hcomp + hh' - hmul
  exact nonpos_of_mul_nonpos_left hlast huq

private theorem negative_root_bound {δ γ θ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (h : δ * (γ ^ 2 * θ ^ 2) ≤ τ ^ 2 + δ * τ) :
    -τ ≤ (δ - Real.sqrt (δ ^ 2 + 4 * δ * γ ^ 2 * θ ^ 2)) / 2 := by
  have hd : 0 ≤ δ ^ 2 + 4 * δ * γ ^ 2 * θ ^ 2 := by positivity
  have hs : (Real.sqrt (δ ^ 2 + 4 * δ * γ ^ 2 * θ ^ 2)) ^ 2 ≤ (δ + 2 * τ) ^ 2 := by
    rw [Real.sq_sqrt hd]
    nlinarith only [h]
  have hh := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ δ + 2 * τ)).mp hs
  linarith only [hh]

private theorem positive_root_bound {Δ Θ Γ μ : ℝ} (hΔ : 0 ≤ Δ)
    (h : μ ^ 2 - Δ * μ - Δ * (Θ ^ 2 * Γ ^ 2) ≤ 0) :
    μ ≤ (Δ + Real.sqrt (Δ ^ 2 + 4 * Δ * Θ ^ 2 * Γ ^ 2)) / 2 ∧
      (Δ + Real.sqrt (Δ ^ 2 + 4 * Δ * Θ ^ 2 * Γ ^ 2)) / 2 ≤ Δ + Γ ^ 2 * Θ ^ 2 := by
  have hn : 0 ≤ Δ ^ 2 + 4 * Δ * Θ ^ 2 * Γ ^ 2 := by positivity
  have hsq := Real.sq_sqrt hn
  constructor
  · have hs : |2 * μ - Δ| ^ 2 ≤ (Real.sqrt (Δ ^ 2 + 4 * Δ * Θ ^ 2 * Γ ^ 2)) ^ 2 := by
      rw [sq_abs, hsq]
      nlinarith only [h]
    have hh := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp hs
    linarith only [hh, le_abs_self (2 * μ - Δ)]
  · have hs : (Real.sqrt (Δ ^ 2 + 4 * Δ * Θ ^ 2 * Γ ^ 2)) ^ 2 ≤
        (Δ + 2 * (Θ ^ 2 * Γ ^ 2)) ^ 2 := by
      rw [hsq]
      nlinarith only [sq_nonneg (Θ ^ 2 * Γ ^ 2)]
    have hh := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ Δ + 2 * (Θ ^ 2 * Γ ^ 2))).mp hs
    nlinarith only [hh]

omit [DecidableEq n] [DecidableEq m] in
private theorem positive_pencil_velocity_ne_zero {B : Matrix m n ℝ} {C T : Matrix m m ℝ}
    (hT : T.PosDef) (hC : C.PosSemidef) {μ : ℝ} (hμ : 0 < μ) {u : n → ℝ} {p : m → ℝ}
    (hv : Sum.elim u p ≠ 0) (hp : B *ᵥ u - C *ᵥ p = μ • (T *ᵥ p)) : u ≠ 0 := by
  intro hu
  have hpn : p ≠ 0 := fun hz => hv (by simp [hu, hz])
  have ht : 0 < form T p := by simpa using hT.dotProduct_mulVec_pos hpn
  have hc : 0 ≤ form C p := by simpa using hC.dotProduct_mulVec_nonneg p
  have he := congrArg (p ⬝ᵥ ·) hp
  rw [hu, mulVec_zero, zero_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul] at he
  linarith only [he, hc, mul_pos hμ ht]

omit [DecidableEq n] [DecidableEq m] in
private theorem negative_pencil_pressure_ne_zero
    {A P : Matrix n n ℝ} {B : Matrix m n ℝ} (hA : A.PosDef) (hP : P.PosSemidef)
    {μ : ℝ} (hμ : μ < 0) {u : n → ℝ} {p : m → ℝ} (hv : Sum.elim u p ≠ 0)
    (hu : A *ᵥ u + Bᵀ *ᵥ p = μ • (P *ᵥ u)) : p ≠ 0 := by
  intro hp
  have hun : u ≠ 0 := fun hz => hv (by simp [hp, hz])
  have ha : 0 < form A u := by simpa using hA.dotProduct_mulVec_pos hun
  have hp' : 0 ≤ form P u := by simpa using hP.dotProduct_mulVec_nonneg u
  have he := congrArg (u ⬝ᵥ ·) hu
  rw [hp, mulVec_zero, add_zero, dotProduct_smul, smul_eq_mul] at he
  linarith only [he, ha, mul_nonpos_of_nonpos_of_nonneg hμ.le hp']

/-- **Equations (4.31), (4.36) and (4.37)** of [elman2014finite]. The positive
spectrum meets the velocity lower bound and the stronger quadratic upper bound.
Only the upper pressure equivalence and the velocity-side boundedness are needed. -/
theorem stokesPositiveEigenvalue_quadraticBound {A P : Matrix n n ℝ} {B : Matrix m n ℝ}
    {C Q T : Matrix m m ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hT : T.PosDef) (hC : C.PosSemidef) {δ Δ Θ Γ μ : ℝ}
    (hΔ : 0 ≤ Δ) (hΘ : 0 < Θ)
    (hAP : ∀ v, δ * form P v ≤ form A v ∧ form A v ≤ Δ * form P v)
    (hQT : ∀ q, form Q q ≤ Θ ^ 2 * form T q)
    (hS : ∀ v, form (stokesVelocitySchur B Q) v ≤ Γ ^ 2 * form A v)
    (he : μ ∈ pencilSpectrum K[A,B,C] (stokesBlockDiagonalPreconditioner P T))
    (hμ : 0 < μ) :
    δ ≤ μ ∧ μ ^ 2 - Δ * μ - Δ * (Θ ^ 2 * Γ ^ 2) ≤ 0 ∧
      μ ≤ (Δ + Real.sqrt (Δ ^ 2 + 4 * Δ * Θ ^ 2 * Γ ^ 2)) / 2 := by
  obtain ⟨u, p, hv, hu, hp⟩ := stokesPencil_exists_components he
  have hn := positive_pencil_velocity_ne_zero hT hC hμ hv hp
  obtain ⟨hl, hh⟩ := positive_pencil_bounds hP hQ hT hC hμ hΘ hAP hQT hS hn hu hp
  exact ⟨hl, hh, (positive_root_bound hΔ hh).1⟩

/-- **Theorem 4.7, (4.29)–(4.32) and (4.44)** of [elman2014finite].
The generalized Stokes pencil has its nonzero spectrum in the two stated
intervals. In enclosed flow the Schur estimate is on the $Q$-orthogonal gauge,
whereas the eigenvector pressure is $T$-orthogonal to the hydrostatic mode.
For a full pressure space take $q_0=0$. The constants are for the given matrices. -/
theorem theorem_4_7 {A P : Matrix n n ℝ} {B : Matrix m n ℝ} {C Q T : Matrix m m ℝ}
    (hA : A.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) (hT : T.PosDef)
    {q₀ : m → ℝ} (hB₀ : Bᵀ *ᵥ q₀ = 0) (hC₀ : C *ᵥ q₀ = 0)
    {δ Δ γ Γ θ Θ Υ : ℝ} (hδ : 0 < δ) (hΔ : 0 ≤ Δ) (hΘ : 0 < Θ)
    (hAP : ∀ v, δ * form P v ≤ form A v ∧ form A v ≤ Δ * form P v)
    (hQT : ∀ q, θ ^ 2 * form T q ≤ form Q q ∧ form Q q ≤ Θ ^ 2 * form T q)
    (hlo : stokesSchurLowerBound (stokesPressureSchur A B C) Q (stokesPressureGauge Q q₀) γ)
    (hhi : ∀ v, form (stokesVelocitySchur B Q) v ≤ Γ ^ 2 * form A v)
    (hSC : stokesStabilizationBound C Q Υ)
    {μ : ℝ} (he : μ ∈ pencilSpectrum K[A,B,C] (stokesBlockDiagonalPreconditioner P T)) :
    μ = 0 ∨
      μ ∈ Set.Icc (-(Θ ^ 2 * (Γ ^ 2 + Υ)))
        ((δ - Real.sqrt (δ ^ 2 + 4 * δ * γ ^ 2 * θ ^ 2)) / 2) ∨
      μ ∈ Set.Icc δ (Δ + Γ ^ 2 * Θ ^ 2) := by
  rcases lt_trichotomy μ 0 with hμ | hμ | hμ
  · obtain ⟨u, p, hv, hu, hp⟩ := stokesPencil_exists_components he
    have hp₀ := negative_pencil_pressure_ne_zero hA hP.posSemidef hμ hv hu
    have hg := stokesPencil_pressure_mem_gauge hSC.1.1 hB₀ hC₀ hμ.ne hp
    have hS : (stokesPressureSchur A B C).IsHermitian := by
      have heq : stokesPressureSchur A B C = stokesPressureSchur A B 0 + C := by
        simp [stokesPressureSchur]
      rw [heq]
      exact ((stokesPressureSchur_posSemidef hA B).add hSC.1).1
    have hnull : stokesPressureSchur A B C *ᵥ q₀ = 0 := by
      simp [stokesPressureSchur, add_mulVec, ← mulVec_mulVec, hB₀, hC₀]
    have hlow := stokesSchurLowerBound_changeGauge hS hQ hT.posSemidef hnull hlo
      (fun q => (hQT q).1) p hg
    have hneg : 0 < -μ := neg_pos.mpr hμ
    obtain ⟨h₁, h₂⟩ := negative_pencil_bounds hA hP hQ hT hδ hneg
      (fun v => (hAP v).1) (fun q => (hQT q).2) hSC ((stokesSchur_upper_iff hA hQ B Γ).mpr hhi)
      hp₀ (by simpa only [neg_neg] using hu) (by simpa only [neg_neg] using hp) hlow
    refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · nlinarith only [h₁]
    · simpa only [neg_neg] using negative_root_bound hδ hneg h₂
  · exact Or.inl hμ
  · obtain ⟨h₁, h₂, -⟩ := stokesPositiveEigenvalue_quadraticBound
      hP hQ hT hSC.1 hΔ hΘ hAP (fun q => (hQT q).2) hhi he hμ
    obtain ⟨h₃, h₄⟩ := positive_root_bound hΔ h₂
    exact Or.inr (Or.inr ⟨h₁, h₃.trans h₄⟩)

/-- **Corollary 4.8** of [elman2014finite]. The unstabilized intervals follow by
setting $C=0$ and $\Upsilon=0$. The hydrostatic eigenvalue can still be zero. -/
theorem corollary_4_8 {A P : Matrix n n ℝ} {B : Matrix m n ℝ} {Q T : Matrix m m ℝ}
    (hA : A.PosDef) (hP : P.PosDef) (hQ : Q.PosDef) (hT : T.PosDef)
    {q₀ : m → ℝ} (hB₀ : Bᵀ *ᵥ q₀ = 0)
    {δ Δ γ Γ θ Θ : ℝ} (hδ : 0 < δ) (hΔ : 0 ≤ Δ) (hΘ : 0 < Θ)
    (hAP : ∀ v, δ * form P v ≤ form A v ∧ form A v ≤ Δ * form P v)
    (hQT : ∀ q, θ ^ 2 * form T q ≤ form Q q ∧ form Q q ≤ Θ ^ 2 * form T q)
    (hlo : stokesSchurLowerBound (stokesPressureSchur A B 0) Q (stokesPressureGauge Q q₀) γ)
    (hhi : ∀ v, form (stokesVelocitySchur B Q) v ≤ Γ ^ 2 * form A v)
    {μ : ℝ} (he : μ ∈ pencilSpectrum K[A,B,0] (stokesBlockDiagonalPreconditioner P T)) :
    μ = 0 ∨ μ ∈ Set.Icc (-(Θ ^ 2 * Γ ^ 2))
        ((δ - Real.sqrt (δ ^ 2 + 4 * δ * γ ^ 2 * θ ^ 2)) / 2) ∨
      μ ∈ Set.Icc δ (Δ + Γ ^ 2 * Θ ^ 2) := by
  have hzero : stokesStabilizationBound (0 : Matrix m m ℝ) Q 0 :=
    ⟨PosSemidef.zero, by simp⟩
  simpa only [add_zero] using theorem_4_7 hA hP hQ hT hB₀
    (zero_mulVec _) hδ hΔ hΘ hAP hQT hlo hhi hzero he

omit [DecidableEq m] in
private theorem unstabilized_pressure_action (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (p : m → ℝ) :
    stokesPressureSchur A B 0 *ᵥ p = B *ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ p)) := by
  simp [stokesPressureSchur, ← mulVec_mulVec]

/-- Exact mass preconditioning lifts each Schur eigenvalue $mu^2-mu$
to its block-pencil root $mu$ away from the exceptional value $1$.
The statement includes the zero eigenvalue and requires no dimension inequality. -/
theorem stokesPressureMassPreconditioner_pencil_iff
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {Q : Matrix m m ℝ} (hA : A.PosDef)
    {μ : ℝ} (h₁ : μ ≠ 1) :
    μ ∈ pencilSpectrum K[A,B,0] (stokesBlockDiagonalPreconditioner A Q) ↔
      μ ^ 2 - μ ∈ pencilSpectrum (stokesPressureSchur A B 0) Q := by
  have hn : μ - 1 ≠ 0 := sub_ne_zero.mpr h₁
  have hmul : (μ - 1) * μ = μ ^ 2 - μ := by ring
  constructor
  · intro he
    obtain ⟨u, p, hv, hu, hp⟩ := stokesPencil_exists_components he
    have hb : B *ᵥ u = μ • (Q *ᵥ p) := by simpa using hp
    have ha : Bᵀ *ᵥ p = (μ - 1) • (A *ᵥ u) := by
      rw [sub_smul, one_smul, ← hu, add_sub_cancel_left]
    have hpn : p ≠ 0 := by
      intro hz
      have ha' : (μ - 1) • (A *ᵥ u) = 0 := by simpa only [hz, mulVec_zero] using ha.symm
      have huu := (smul_eq_zero.mp ha').resolve_left hn
      have hzero := congrArg (A⁻¹ *ᵥ ·) huu
      rw [nonsing_inv_mulVec_mulVec hA.isUnit, mulVec_zero] at hzero
      exact hv (by simp [hzero, hz])
    refine (mem_pencilSpectrum_iff_exists _ _ _).2 ⟨p, hpn, ?_⟩
    rw [unstabilized_pressure_action, ha, mulVec_smul, nonsing_inv_mulVec_mulVec hA.isUnit,
      mulVec_smul, hb, smul_smul, hmul]
  · intro he
    obtain ⟨p, hpn, hp⟩ := (mem_pencilSpectrum_iff_exists _ _ _).1 he
    let u := (μ - 1)⁻¹ • (A⁻¹ *ᵥ (Bᵀ *ᵥ p))
    have ha : (μ - 1) • (A *ᵥ u) = Bᵀ *ᵥ p := by
      dsimp only [u]
      rw [mulVec_smul, mulVec_nonsing_inv_mulVec hA.isUnit, smul_smul,
        mul_inv_cancel₀ hn, one_smul]
    have hu : A *ᵥ u + Bᵀ *ᵥ p = μ • (A *ᵥ u) := by
      rw [← ha, sub_smul, one_smul]
      abel
    have hb : B *ᵥ u = μ • (Q *ᵥ p) := by
      dsimp only [u]
      rw [mulVec_smul, ← unstabilized_pressure_action, hp, ← hmul, ← smul_smul,
        smul_smul (μ - 1)⁻¹ (μ - 1), inv_mul_cancel₀ hn, one_smul]
    have hv : Sum.elim u p ≠ 0 := by
      intro hz
      apply hpn
      exact funext fun i => congrFun hz (Sum.inr i)
    exact (mem_pencilSpectrum_iff_exists _ _ _).2
      ⟨_, (stokesPencil_components A A B 0 Q μ u p).2 ⟨hv, hu, by simpa using hb⟩⟩

/-- **Section 4.2.1** of [elman2014finite]. For exact velocity and pressure
mass preconditioning, positive Schur bounds on the pressure gauge give the
two lifted intervals. Zero is allowed and the velocity-only eigenvalue can be
one. There is no restriction on the relative dimensions of the two spaces. -/
theorem stokesPressureMassPreconditioner_gaugedIntervals
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {Q : Matrix m m ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) {q₀ : m → ℝ} (hB₀ : Bᵀ *ᵥ q₀ = 0)
    {γ Γ : ℝ}
    (hlo : stokesSchurLowerBound (stokesPressureSchur A B 0) Q (stokesPressureGauge Q q₀) γ)
    (hhi : ∀ q, form (stokesPressureSchur A B 0) q ≤ Γ ^ 2 * form Q q)
    {μ : ℝ} (he : μ ∈ pencilSpectrum K[A,B,0] (stokesBlockDiagonalPreconditioner A Q)) :
    μ = 0 ∨ μ = 1 ∨
      μ ∈ Set.Icc ((1 - Real.sqrt (1 + 4 * Γ ^ 2)) / 2) ((1 - Real.sqrt (1 + 4 * γ ^ 2)) / 2) ∨
      μ ∈ Set.Icc ((1 + Real.sqrt (1 + 4 * γ ^ 2)) / 2) ((1 + Real.sqrt (1 + 4 * Γ ^ 2)) / 2) := by
  by_cases h₀ : μ = 0
  · exact Or.inl h₀
  by_cases h₁ : μ = 1
  · exact Or.inr (Or.inl h₁)
  have hn : μ ^ 2 - μ ≠ 0 := by
    intro hh
    rcases mul_eq_zero.mp (show μ * (μ - 1) = 0 by nlinarith only [hh]) with hz | hz
    · exact h₀ hz
    · exact h₁ (sub_eq_zero.mp hz)
  have hnull : stokesPressureSchur A B 0 *ᵥ q₀ = 0 := by
    rw [unstabilized_pressure_action, hB₀, mulVec_zero, mulVec_zero]
  have hm := (stokesPressureMassPreconditioner_pencil_iff hA h₁).mp he
  have hbounds := (stokesPressureSchur_pencil_gauge_bounds hA hQ hnull hlo hhi hm).resolve_left hn
  obtain ⟨hl, hh⟩ := hbounds
  have hls := Real.sqrt_le_sqrt (show 1 + 4 * γ ^ 2 ≤ 1 + 4 * (μ ^ 2 - μ) by linarith)
  have hhs := Real.sqrt_le_sqrt (show 1 + 4 * (μ ^ 2 - μ) ≤ 1 + 4 * Γ ^ 2 by linarith)
  have hr : Real.sqrt (1 + 4 * (μ ^ 2 - μ)) = |2 * μ - 1| := by
    rw [show 1 + 4 * (μ ^ 2 - μ) = (2 * μ - 1) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rw [hr] at hls hhs
  rcases le_or_gt (2 * μ - 1) 0 with hneg | hpos
  · rw [abs_of_nonpos hneg] at hls hhs
    exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
  · rw [abs_of_nonneg hpos.le] at hls hhs
    exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

omit [DecidableEq m] in
/-- The kernel of the pressure Gram matrix is exactly the kernel of $B^T$. -/
theorem stokesPressureSchur_mulVec_eq_zero_iff {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (q : m → ℝ) :
    stokesPressureSchur A B 0 *ᵥ q = 0 ↔ Bᵀ *ᵥ q = 0 := by
  constructor
  · intro hz
    by_contra hne
    have hpos : 0 < form A⁻¹ (Bᵀ *ᵥ q) := by simpa using hA.inv.dotProduct_mulVec_pos hne
    have he := stokesPressureSchur_form A B 0 q
    simp only [hz, dotProduct_zero, zero_mulVec, add_zero] at he
    exact hpos.ne' he.symm
  · intro h
    rw [unstabilized_pressure_action, h, mulVec_zero, mulVec_zero]

omit [DecidableEq n] in
/-- The kernel of the velocity Gram matrix is exactly the kernel of $B$. -/
theorem stokesVelocitySchur_mulVec_eq_zero_iff (B : Matrix m n ℝ) {Q : Matrix m m ℝ}
    (hQ : Q.PosDef) (u : n → ℝ) :
    stokesVelocitySchur B Q *ᵥ u = 0 ↔ B *ᵥ u = 0 := by
  constructor
  · intro hz
    by_contra hne
    have hpos : 0 < form Q⁻¹ (B *ᵥ u) := by simpa using hQ.inv.dotProduct_mulVec_pos hne
    have he := stokesVelocitySchur_form B Q u
    rw [hz, dotProduct_zero] at he
    exact hpos.ne' he.symm
  · intro h
    simp [stokesVelocitySchur, ← mulVec_mulVec, h]

/-- The pressure and velocity Gram pencils have the same nonzero spectrum.
The characteristic identity also accounts for multiplicities. -/
theorem stokesSchur_pencilSpectrum_nonzero_iff {A : Matrix n n ℝ} {Q : Matrix m m ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) (B : Matrix m n ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    μ ∈ pencilSpectrum (stokesPressureSchur A B 0) Q ↔
      μ ∈ pencilSpectrum (stokesVelocitySchur B Q) A := by
  rw [pencilSpectrum_eq_spectrum_of_isUnit _ hQ.isUnit,
    pencilSpectrum_eq_spectrum_of_isUnit _ hA.isUnit, mem_spectrum_iff_isRoot_charpoly,
    mem_spectrum_iff_isRoot_charpoly, IsRoot.def, IsRoot.def]
  have he := congrArg (eval μ) (stokesSchur_velocityPressure_charpoly A B Q)
  simp only [eval_mul, eval_pow, eval_X] at he
  constructor
  · intro hz
    rw [hz, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hμ)
  · intro hz
    rw [hz, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hμ)

private theorem congruence_form {i : Type*} [Fintype i]
    (D W : Matrix i i ℝ) (y : i → ℝ) : form D (W *ᵥ y) = form (Wᵀ * D * W) y := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, pairing_transpose Wᵀ, transpose_transpose]

private theorem lower_on_kernel_gauge_iff {i : Type*} [Fintype i] [DecidableEq i]
    {S Q : Matrix i i ℝ} (hS : S.IsHermitian) (hQ : Q.PosDef) (γ : ℝ) :
    (∀ q ∈ Chapter03.stokesSchurGauge S Q, γ ^ 2 * form Q q ≤ form S q) ↔
      ∀ μ ∈ pencilSpectrum S Q, μ ≠ 0 → γ ^ 2 ≤ μ := by
  constructor
  · intro hlo μ hμ hn
    obtain ⟨q, hq⟩ := (mem_pencilSpectrum_iff_exists S Q μ).1 hμ
    have hh := hlo q (Chapter03.stokesEigenvector_mem_schurGauge hS.isSymm hn hq)
    rw [hq.2, dotProduct_smul, smul_eq_mul] at hh
    exact le_of_mul_le_mul_right hh (by simpa using hQ.dotProduct_mulVec_pos hq.1)
  · intro h q hq
    obtain ⟨W, d, hW, hWQ, hWS, hspec⟩ := exists_simultaneous_diagonalization hS hQ
    let y := W⁻¹ *ᵥ q
    have hqy : W *ᵥ y = q := mulVec_nonsing_inv_mulVec hW q
    have hQ' : Wᵀ * Q * W = 1 := by simpa [star_eq_conjTranspose] using hWQ
    have hS' : Wᵀ * S * W = diagonal d := by simpa [star_eq_conjTranspose] using hWS
    have hzero (k : i) (hk : d k = 0) : y k = 0 := by
      have hcol := (hasPencilEigenvector_col_of_conj_eq_diagonal hW hWQ hWS k).2
      have hnull : S *ᵥ W.col k = 0 := by simpa [hk] using hcol
      have hp := ((Chapter03.mem_stokesSchurGauge S Q q).mp hq) _ hnull
      have hy : ((Wᵀ * Q * W) *ᵥ y) k = (W.col k) ⬝ᵥ (Q *ᵥ q) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, hqy]
        rfl
      rwa [hQ', one_mulVec, hp] at hy
    rw [← hqy, congruence_form Q W, congruence_form S W, hQ', hS', one_mulVec]
    simp only [dotProduct, Finset.mul_sum, mulVec_diagonal]
    apply Finset.sum_le_sum
    intro k _
    by_cases hz : d k = 0
    · simp [hzero k hz]
    have hdk : γ ^ 2 ≤ d k := h _ (hspec ▸ Set.mem_range_self k) hz
    have hh := mul_le_mul_of_nonneg_right hdk (mul_self_nonneg (y k))
    nlinarith only [hh]

/-- **Equations (4.9)–(4.12)** of [elman2014finite]. For the unstabilized
Gram forms the lower comparison is equivalent on the orthogonal complements of
their respective kernels. The pressure kernel is $ker B^T$ and the velocity
kernel is $ker B$. The upper comparison is equivalent on the entire spaces. -/
theorem stokesSchur_velocityPressure_equivalence {A : Matrix n n ℝ} {Q : Matrix m m ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) (B : Matrix m n ℝ) (γ Γ : ℝ) :
    ((∀ q ∈ Chapter03.stokesSchurGauge (stokesPressureSchur A B 0) Q,
        γ ^ 2 * form Q q ≤ form (stokesPressureSchur A B 0) q) ↔
      (∀ u ∈ Chapter03.stokesSchurGauge (stokesVelocitySchur B Q) A,
        γ ^ 2 * form A u ≤ form (stokesVelocitySchur B Q) u)) ∧
    ((∀ q, form (stokesPressureSchur A B 0) q ≤ Γ ^ 2 * form Q q) ↔
      (∀ u, form (stokesVelocitySchur B Q) u ≤ Γ ^ 2 * form A u)) := by
  have hV : (stokesVelocitySchur B Q).IsHermitian := by
    simpa [stokesVelocitySchur] using
      (hQ.inv.posSemidef.conjTranspose_mul_mul_same B).1
  refine ⟨?_, stokesSchur_upper_iff hA hQ B Γ⟩
  rw [lower_on_kernel_gauge_iff (stokesPressureSchur_posSemidef hA B).1 hQ,
    lower_on_kernel_gauge_iff hV hA]
  exact ⟨fun hp μ hμ hn => hp μ ((stokesSchur_pencilSpectrum_nonzero_iff hA hQ B hn).2 hμ) hn,
    fun hv μ hμ hn => hv μ ((stokesSchur_pencilSpectrum_nonzero_iff hA hQ B hn).1 hμ) hn⟩

/-- **Theorem 4.14** of [elman2014finite], with the attained interval
polynomial factor $2ρ^k/(1+ρ^{2k})$. Any iterate whose degree budget is at
least $2k$ can use this competitor. A singular system requires consistency. -/
theorem stokesMinRes_twoInterval_exactBound {i : Type*} [Fintype i] [DecidableEq i]
    {K M : Matrix i i ℝ} (hK : K.IsHermitian) (hM : M.PosDef)
    {a b c d : ℝ} (hb : 0 < b) (hab : b < a) (hc : 0 < c) (hcd : c < d)
    (hlen : a - b = d - c)
    (hspec : ∀ μ ∈ pencilSpectrum K M, μ ≠ 0 → μ ∈ Set.Icc (-a) (-b) ∪ Set.Icc c d)
    {rhs x₀ x : EuclideanSpace ℝ i} {k j : ℕ} (hkj : 2 * k ≤ j)
    (hcons : 0 ∈ pencilSpectrum K M → ∃ y, L K y = rhs)
    (hx : preconditionedStokesMinRes K hM rhs x₀ j x) :
    let ρ := (Real.sqrt (a * d) - Real.sqrt (b * c)) /
      (Real.sqrt (a * d) + Real.sqrt (b * c))
    energyNorm (L M) (L M⁻¹ (rhs - L K x)) ≤
      (2 * ρ ^ k / (1 + ρ ^ (2 * k))) * energyNorm (L M) (L M⁻¹ (rhs - L K x₀)) := by
  intro ρ
  let P := hM.isPreconditioner_toEuclideanLin
  let A := L M⁻¹ ∘ₗ L K
  let T := P.energyEnd A
  let r₀ := P.toEnergy (L M⁻¹ rhs) - T (P.toEnergy x₀)
  let rate := 2 * ρ ^ k / (1 + ρ ^ (2 * k))
  have hK' := isSymmetric_toEuclideanLin_iff.mpr hK
  have hT : T.IsSymmetric := by
    intro v w
    obtain ⟨v, rfl⟩ := P.toEnergy.surjective v
    obtain ⟨w, rfl⟩ := P.toEnergy.surjective w
    rw [P.inner_energyEnd_left, P.inner_energyEnd_right, hK']
  have hspecT {μ : ℝ} (hμ : Module.End.HasEigenvalue T μ) : μ ∈ pencilSpectrum K M := by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    obtain ⟨w, rfl⟩ := P.toEnergy.surjective v
    have hw : L (M⁻¹ * K) w = μ • w := by
      rw [toEuclideanLin_mul_apply]
      apply P.toEnergy.injective
      rw [map_smul, ← P.energyEnd_apply]
      exact Module.End.mem_eigenspace_iff.mp hv.1
    have hw₀ : w ≠ 0 := fun h => hv.2 (by rw [h, map_zero])
    rw [pencilSpectrum_eq_spectrum_of_isUnit K hM.isUnit, ← hasEigenvalue_toEuclideanLin_iff]
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hw, hw₀⟩
  have ha : 0 < a := hb.trans hab
  have hd : 0 < d := hc.trans hcd
  have hprod : b * c ≤ a * d :=
    (mul_le_mul_of_nonneg_right hab.le hc.le).trans (mul_le_mul_of_nonneg_left hcd.le ha.le)
  have hρ : 0 ≤ ρ := div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hprod)) (by positivity)
  have hrate : 0 ≤ rate := by dsimp [rate]; positivity
  let p := minresTwoIntervalPolynomial a b c d k
  have hp : p.degree ≤ j := degree_le_of_natDegree_le
    ((minresTwoIntervalPolynomial_natDegree hb hab hc hcd k).le.trans hkj)
  have hp₀ : p.eval 0 = 1 := minresTwoIntervalPolynomial_eval_zero hb hab hc hcd k
  have hbdd : BddAbove ((fun t => |p.eval t|) '' (Set.Icc (-a) (-b) ∪ Set.Icc c d)) :=
    ((isCompact_Icc.union isCompact_Icc).image p.continuous.abs).bddAbove
  have hpb' {μ : ℝ} (hμ : Module.End.HasEigenvalue T μ) (hn : μ ≠ 0) : ‖p.eval μ‖ ≤ rate := by
    have h := le_csSup hbdd
      (Set.mem_image_of_mem (fun t => |p.eval t|) (hspec μ (hspecT hμ) hn))
    calc
      ‖p.eval μ‖ = |p.eval μ| := Real.norm_eq_abs _
      _ ≤ minresTwoIntervalUniformError a b c d p := h
      _ = rate := minresTwoIntervalPolynomial_uniformError_ratio hb hab hc hcd hlen k
  have hbound : ‖aeval T p r₀‖ ≤ rate * ‖r₀‖ := by
    by_cases h0 : 0 ∈ pencilSpectrum K M
    · obtain ⟨y, hy⟩ := hcons h0
      have hr : r₀ ∈ LinearMap.range T := by
        refine ⟨P.toEnergy y - P.toEnergy x₀, ?_⟩
        rw [map_sub, P.energyEnd_apply, LinearMap.comp_apply, hy]
      exact hT.norm_aeval_apply_le_of_mem_range p hrate (fun _ => hpb') hr
    · exact hT.norm_aeval_apply_le p (fun μ hμ =>
        hpb' hμ (fun hz => h0 (hz ▸ hspecT hμ))) _
  change Krylov.IsMinResidualIterate T (P.toEnergy (L M⁻¹ rhs)) (P.toEnergy x₀)
    j (P.toEnergy x) at hx
  have hresult := (hx.norm_residual_le_norm_aeval p hp hp₀).trans hbound
  have hres (y : EuclideanSpace ℝ i) :
      P.toEnergy (L M⁻¹ rhs) - T (P.toEnergy y) = P.toEnergy (L M⁻¹ (rhs - L K y)) := by
    rw [P.energyEnd_apply, LinearMap.comp_apply, map_sub, map_sub]
  change _ ≤ rate * ‖P.toEnergy (L M⁻¹ rhs) - T (P.toEnergy x₀)‖ at hresult
  rw [hres x, hres x₀] at hresult
  simpa only [rate, WithEnergy.norm_equiv] using hresult

/-- **Theorem 4.14** of [elman2014finite]. Two intervals of equal length
enclosing the nonzero spectrum give the even-step weighted MINRES bound.
A singular system requires consistency. The interval endpoints can be fixed
for a matrix family whenever the spectral bounds hold uniformly. -/
theorem theorem_4_14 {i : Type*} [Fintype i] [DecidableEq i]
    {K M : Matrix i i ℝ} (hK : K.IsHermitian) (hM : M.PosDef)
    {a b c d : ℝ} (hb : 0 < b) (hab : b < a) (hc : 0 < c) (hcd : c < d)
    (hlen : a - b = d - c)
    (hspec : ∀ μ ∈ pencilSpectrum K M, μ ≠ 0 → μ ∈ Set.Icc (-a) (-b) ∪ Set.Icc c d)
    {rhs x₀ x : EuclideanSpace ℝ i} {k : ℕ}
    (hcons : 0 ∈ pencilSpectrum K M → ∃ y, L K y = rhs)
    (hx : preconditionedStokesMinRes K hM rhs x₀ (2 * k) x) :
    energyNorm (L M) (L M⁻¹ (rhs - L K x)) ≤
      2 * ((Real.sqrt (a * d) - Real.sqrt (b * c)) /
        (Real.sqrt (a * d) + Real.sqrt (b * c))) ^ k *
        energyNorm (L M) (L M⁻¹ (rhs - L K x₀)) := by
  let ρ := (Real.sqrt (a * d) - Real.sqrt (b * c)) /
    (Real.sqrt (a * d) + Real.sqrt (b * c))
  have hprod : b * c ≤ a * d :=
    (mul_le_mul_of_nonneg_right hab.le hc.le).trans
      (mul_le_mul_of_nonneg_left hcd.le (hb.trans hab).le)
  have hρ : 0 ≤ ρ := div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hprod)) (by positivity)
  have hden : 1 ≤ 1 + ρ ^ (2 * k) := le_add_of_nonneg_right (pow_nonneg hρ _)
  have hrate : (2 * ρ ^ k) / (1 + ρ ^ (2 * k)) ≤ 2 * ρ ^ k :=
    div_le_self (by positivity) hden
  exact (stokesMinRes_twoInterval_exactBound hK hM hb hab hc hcd hlen hspec le_rfl hcons hx).trans
    (mul_le_mul_of_nonneg_right hrate (energyNorm_nonneg _ _))

/-- A fixed pressure Schur gap and upper bound give an iteration budget
depending only on those constants and the tolerance. Quantifying the matrices
and their dimensions after the budget makes the estimate uniform. The
enclosed-flow case permits the hydrostatic zero on a consistent right-hand side. -/
theorem stokesPressureMassPreconditioner_minres_uniform {γ Γ ε : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ {n' m' : Type*} [Fintype n'] [Fintype m'] [DecidableEq n'] [DecidableEq m']
      {A : Matrix n' n' ℝ} {B : Matrix m' n' ℝ} {Q : Matrix m' m' ℝ}
      (hA : A.PosDef) (hQ : Q.PosDef) {q₀ : m' → ℝ} (_ : Bᵀ *ᵥ q₀ = 0)
      (_ : stokesSchurLowerBound (stokesPressureSchur A B 0) Q (stokesPressureGauge Q q₀) γ)
      (_ : ∀ q, form (stokesPressureSchur A B 0) q ≤ Γ ^ 2 * form Q q)
      {rhs x₀ x : EuclideanSpace ℝ (n' ⊕ m')},
      let K := K[A,B,0]
      let M := stokesBlockDiagonalPreconditioner A Q
      (0 ∈ pencilSpectrum K M → ∃ y, L K y = rhs) →
      preconditionedStokesMinRes K (stokesBlockDiagonalPreconditioner_posDef hA hQ)
        rhs x₀ (2 * k) x →
      energyNorm (L M) (L M⁻¹ (rhs - L K x)) ≤
        ε * energyNorm (L M) (L M⁻¹ (rhs - L K x₀)) := by
  let s := Real.sqrt (1 + 4 * γ ^ 2)
  let t := Real.sqrt (1 + 4 * Γ ^ 2)
  let b := min 1 ((s - 1) / 2)
  let a := 2 + t
  have hs : 1 < s := by
    change 1 < Real.sqrt (1 + 4 * γ ^ 2)
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    nlinarith only [sq_pos_of_pos hγ]
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hb : 0 < b := lt_min (by norm_num) (by linarith)
  have hb₁ : b ≤ 1 := min_le_left _ _
  have hbs : b ≤ (s - 1) / 2 := min_le_right _ _
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : b < a := by dsimp [a]; linarith
  let ρ := (a - b) / (a + b)
  have hρ : ρ < 1 :=
    (div_lt_one (add_pos ha hb)).2 (by linarith)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity) hρ
  refine ⟨k, ?_⟩
  intro n' m' _ _ _ _ A B Q hA hQ q₀ hB₀ hlo hhi rhs x₀ x K M hcons hx
  have hbds (μ : ℝ) (he : μ ∈ pencilSpectrum K M) (hn : μ ≠ 0) :
      μ ∈ Set.Icc (-a) (-b) ∪ Set.Icc b a := by
    rcases stokesPressureMassPreconditioner_gaugedIntervals hA hQ hB₀ hlo hhi he with
      hz | h₁ | hneg | hpos
    · exact False.elim (hn hz)
    · right
      rw [h₁]
      exact ⟨hb₁, by dsimp [a]; linarith⟩
    · left
      change (1 - t) / 2 ≤ μ ∧ μ ≤ (1 - s) / 2 at hneg
      change -(2 + t) ≤ μ ∧ μ ≤ -b
      exact ⟨by linarith [hneg.1], by linarith [hneg.2]⟩
    · right
      change (1 + s) / 2 ≤ μ ∧ μ ≤ (1 + t) / 2 at hpos
      change b ≤ μ ∧ μ ≤ 2 + t
      exact ⟨by linarith [hpos.1], by linarith [hpos.2]⟩
  have hm := theorem_4_14 (stokesMatrix_isHermitian B hA.1 isHermitian_zero)
    (stokesBlockDiagonalPreconditioner_posDef hA hQ) hb hab hb hab rfl hbds hcons hx
  rw [Real.sqrt_mul_self ha.le, Real.sqrt_mul_self hb.le] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (show 2 * ρ ^ k ≤ ε by linarith)
    (energyNorm_nonneg _ _))

end GeneralizedBounds


section FittedQ1P0

open Chapter01 Chapter03 MeasureTheory Module TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
variable {I J : Type*} [Fintype I] [Fintype J]
variable {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}

/-- The physical four-cell stabilization matrix in any pressure basis. -/
def stokesRectangleQ1P0JumpMatrix
    (D : StokesRectangleMacroelementPartition (J := J) M R)
    {Y : Submodule ℝ (StokesPressure Ω)} (ψ : Basis m ℝ Y) :
    Matrix m m ℝ :=
  SesqForm.gramMatrix (stokesRectangleMacroelementPressureForm D (1 / 4))
    (fun i => (ψ i : StokesPressure Ω))

/-- Assemble the enclosed fitted Q₁–P₀ matrices with the physical jump of
(3.84) and (8.57). The pressure basis belongs to the cellwise constant
carrier intersected with the physical volume-mean-zero space. -/
def stokesFittedQ1P0Matrices (D : StokesRectangleMacroelementPartition (J := J) M R)
    (hI : M.triangulation.InteriorEdgesSubset)
    (φ : Basis n ℝ (stokesRectangleQ1VelocityTestSpace M R hI))
    (ψ : Basis m ℝ (stokesRectanglePZeroMeanZero M)) : StokesMatrixForms n m :=
  stokesMatrixForms Ω φ ψ (stokesRectangleQ1P0JumpMatrix D ψ)

variable (D : StokesRectangleMacroelementPartition (J := J) M R)

omit [DecidableEq m] [IsFiniteMeasure (volume.restrict (Ω : Set V))] in
/-- The assembled stabilization pairs the represented pressures by their
physical jumps, with the trial pressure in the column slot. -/
theorem stokesRectangleQ1P0JumpMatrix_pairing {Y : Submodule ℝ (StokesPressure Ω)}
    (ψ : Basis m ℝ Y) (q r : m → ℝ) :
    r ⬝ᵥ (stokesRectangleQ1P0JumpMatrix D ψ *ᵥ q) =
      stokesRectangleMacroelementPressureForm D (1 / 4)
        (ψ.equivFun.symm q) (ψ.equivFun.symm r) := by
  have hsum (x : m → ℝ) : (ψ.equivFun.symm x : StokesPressure Ω) =
      ∑ i, x i • (ψ i : StokesPressure Ω) := by
    change Y.subtype (ψ.equivFun.symm x) = _
    rw [ψ.equivFun_symm_apply, map_sum]
    simp
  rw [hsum q, hsum r]
  exact SesqForm.dotProduct_gramMatrix_mulVec_real
    (stokesRectangleMacroelementPressureForm D (1 / 4))
    (fun i => (ψ i : StokesPressure Ω)) q r

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
/-- The assembled stabilization pairs the represented pressures by their
physical jumps, with the trial pressure in the column slot. -/
theorem stokesFittedQ1P0_stabilization_pairing
    (hI : M.triangulation.InteriorEdgesSubset)
    (φ : Basis n ℝ (stokesRectangleQ1VelocityTestSpace M R hI))
    (ψ : Basis m ℝ (stokesRectanglePZeroMeanZero M)) (q r : m → ℝ) :
    r ⬝ᵥ ((stokesFittedQ1P0Matrices D hI φ ψ).stabilization *ᵥ q) =
      stokesRectangleMacroelementPressureForm D (1 / 4)
        (ψ.equivFun.symm q) (ψ.equivFun.symm r) :=
  stokesRectangleQ1P0JumpMatrix_pairing D ψ q r

private theorem fourCycle_jump_le (p : Fin 4 → ℝ) :
    (∑ k, (p k - p (k + 1)) ^ 2) ≤ 4 * ∑ k, p k ^ 2 := by
  simp [Fin.sum_univ_succ]
  nlinarith only [sq_nonneg (p 0 + p 1), sq_nonneg (p 1 + p 2),
    sq_nonneg (p 2 + p 3), sq_nonneg (p 3 + p 0)]

omit [Fintype J] [IsFiniteMeasure (volume.restrict (Ω : Set V))] in
/-- Four-cell macroelement mean area is controlled by each cell area and the aspect cap. -/
theorem stokesRectangleMacroelementMeanArea_le_cellArea [Finite J]
    (j : J) (ref : StokesRectangleMacroelementReference (id : Fin 4 → Fin 4)
      (fun k => k + 1) D j)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (i : I) (hi : i ∈ stokesRectangleMacroelementCells D j) :
    stokesRectangleMacroelementMeanArea D j ≤ ρ ^ 8 * ((M.cells i).width * (M.cells i).height) := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let S := stokesRectangleMacroelementCells D j
  let area (k : I) := (M.cells k).width * (M.cells k).height
  have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi⟩)
  have howner (k : I) (hk : k ∈ S) : D.owner k = j := (Finset.mem_filter.mp hk).2
  apply (div_le_iff₀ hcard).2
  calc
    ∑ k ∈ S, area k ≤ ∑ _k ∈ S, ρ ^ 8 * area i := by
      apply Finset.sum_le_sum
      intro k hk
      have hw : (M.cells k).width ≤ ρ ^ 4 * (M.cells i).width :=
        stokesRectangleMacroelement_sideLength_le ref hρ ha (k, 0) (i, 0)
          (howner k hk) (howner i hi)
      have hh : (M.cells k).height ≤ ρ ^ 4 * (M.cells i).height :=
        stokesRectangleMacroelement_sideLength_le ref hρ ha (k, 1) (i, 1)
          (howner k hk) (howner i hi)
      calc
        area k ≤ (ρ ^ 4 * (M.cells i).width) * (ρ ^ 4 * (M.cells i).height) :=
          mul_le_mul hw hh (M.cells k).height_pos.le
            (mul_nonneg (pow_nonneg (zero_le_one.trans hρ) _) (M.cells i).width_pos.le)
        _ = _ := by dsimp only [area]; ring
    _ = _ := by simp [area, nsmul_eq_mul, mul_comm]

omit [Fintype J] [IsFiniteMeasure (volume.restrict (Ω : Set V))] in
private theorem macroelement_jump_le_weighted_sum
    (j : J) (ref : StokesRectangleMacroelementReference (id : Fin 4 → Fin 4)
      (fun k => k + 1) D j) {Υ : ℝ}
    (hmean : ∀ i ∈ stokesRectangleMacroelementCells D j,
      stokesRectangleMacroelementMeanArea D j ≤ Υ * ((M.cells i).width * (M.cells i).height))
    (p : I → ℝ) :
    (1 / 4 : ℝ) * (stokesRectangleMacroelementMeanArea D j *
        ∑ e : ↥(D.internal j), stokesRectanglePZeroJump D p j e ^ 2) ≤
      Υ * ∑ i ∈ stokesRectangleMacroelementCells D j,
        ((M.cells i).width * (M.cells i).height) * p i ^ 2 := by
  classical
  let S := stokesRectangleMacroelementCells D j
  let a := stokesRectangleMacroelementMeanArea D j
  let f (k : Fin 4) := p (ref.cells k).val
  have ha₀ : 0 ≤ a := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun i _ => mul_nonneg (M.cells i).width_pos.le (M.cells i).height_pos.le
  have hj : (∑ k, (f k - f (k + 1)) ^ 2) =
      ∑ e : ↥(D.internal j), stokesRectanglePZeroJump D p j e ^ 2 := by
    refine Fintype.sum_equiv ref.sides _ _ fun k => ?_
    dsimp only [f]
    unfold stokesRectanglePZeroJump
    rcases ref.endpoints k with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
      simp only [id_eq] at hl <;> rw [hl, hr]
    ring
  have hc : (∑ k, f k ^ 2) = ∑ i ∈ S, p i ^ 2 := by
    calc
      _ = ∑ i : ↥S, p i.val ^ 2 := Fintype.sum_equiv ref.cells _ _ (fun _ => rfl)
      _ = _ := by rw [Finset.univ_eq_attach]; exact Finset.sum_attach S (fun i => p i ^ 2)
  calc
    _ = (1 / 4 : ℝ) * (a * ∑ k, (f k - f (k + 1)) ^ 2) := by rw [hj]
    _ ≤ (1 / 4 : ℝ) * (a * (4 * ∑ k, f k ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (fourCycle_jump_le f) ha₀) (by norm_num)
    _ = ∑ i ∈ S, a * p i ^ 2 := by rw [hc, ← Finset.mul_sum]; ring
    _ ≤ ∑ i ∈ S, (Υ * ((M.cells i).width * (M.cells i).height)) * p i ^ 2 :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hmean i hi) (sq_nonneg _)
    _ = _ := by rw [Finset.mul_sum]; simp only [mul_assoc, S]

omit [IsFiniteMeasure (volume.restrict (Ω : Set V))] in
/-- The physical four-cell jump is bounded in the full cellwise constant pressure norm. -/
theorem stokesRectangleQ1P0_jump_upper
    (refs : ∀ j, StokesRectangleMacroelementReference (id : Fin 4 → Fin 4)
      (fun k => k + 1) D j)
    {Υ : ℝ} (hmean : ∀ j i, i ∈ stokesRectangleMacroelementCells D j →
      stokesRectangleMacroelementMeanArea D j ≤ Υ * ((M.cells i).width * (M.cells i).height))
    (q : LinearMap.range (stokesRectanglePZeroExpansion M)) :
    stokesRectangleMacroelementPressureForm D (1 / 4) q q ≤
      Υ * ‖(q : StokesPressure Ω)‖ ^ 2 := by
  classical
  obtain ⟨p, hp⟩ := q.property
  rw [← hp, stokesRectangleMacroelementPressureForm_expansion,
    stokesRectanglePZeroExpansion_norm_sq, stokesRectangleMacroelementJump, Finset.mul_sum]
  simp only [← pow_two]
  rw [← Finset.sum_fiberwise Finset.univ D.owner]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => macroelement_jump_le_weighted_sum D j (refs j) (hmean j) p

omit [Fintype m] [DecidableEq m] [IsFiniteMeasure (volume.restrict (Ω : Set V))] in
/-- The physical four-cell jump matrix is positive semidefinite. -/
theorem stokesRectangleQ1P0JumpMatrix_posSemidef [Finite m]
    {Y : Submodule ℝ (StokesPressure Ω)} (ψ : Basis m ℝ Y) :
    (stokesRectangleQ1P0JumpMatrix D ψ).PosSemidef := by
  let : Fintype m := Fintype.ofFinite m
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [isHermitian_iff_isSymm]
    ext i j
    change stokesRectangleMacroelementPressureForm D (1 / 4) (ψ i) (ψ j) =
      stokesRectangleMacroelementPressureForm D (1 / 4) (ψ j) (ψ i)
    simp only [stokesRectangleMacroelementPressureForm_apply, stokesRectangleMacroelementJump]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro q
    rw [star_trivial, stokesRectangleQ1P0JumpMatrix_pairing]
    rw [stokesRectangleMacroelementPressureForm_apply]
    exact stokesRectangleMacroelementJump_nonneg D (by norm_num) _

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
/-- **Equation (4.28)** for the assembled four-cell Q₁–P₀ jump.
Any uniform bound for the ratio of macroelement mean area to fine-cell
area bounds the penalty relative to the pressure mass. This gives
$\Upsilon=1$ when the cells within each macroelement have equal area. -/
theorem stokesFittedQ1P0_stabilization_bound [Finite n]
    (hI : M.triangulation.InteriorEdgesSubset)
    (φ : Basis n ℝ (stokesRectangleQ1VelocityTestSpace M R hI))
    (ψ : Basis m ℝ (stokesRectanglePZeroMeanZero M))
    (refs : ∀ j, StokesRectangleMacroelementReference (id : Fin 4 → Fin 4)
      (fun k => k + 1) D j)
    {Υ : ℝ} (hmean : ∀ j i, i ∈ stokesRectangleMacroelementCells D j →
      stokesRectangleMacroelementMeanArea D j ≤ Υ * ((M.cells i).width * (M.cells i).height)) :
    let K := stokesFittedQ1P0Matrices D hI φ ψ
    stokesStabilizationBound K.stabilization K.pressureMass Υ := by
  let : Fintype n := Fintype.ofFinite n
  let K := stokesFittedQ1P0Matrices D hI φ ψ
  refine ⟨stokesRectangleQ1P0JumpMatrix_posSemidef D ψ, fun q => ?_⟩
  change q ⬝ᵥ ((stokesFittedQ1P0Matrices D hI φ ψ).stabilization *ᵥ q) ≤
    Υ * (q ⬝ᵥ ((stokesMatrixForms Ω φ ψ K.stabilization).pressureMass *ᵥ q))
  rw [stokesFittedQ1P0_stabilization_pairing,
    (stokesMatrixForms_quadratic Ω φ ψ K.stabilization 0 q).2]
  exact stokesRectangleQ1P0_jump_upper D refs hmean
    ⟨ψ.equivFun.symm q, (ψ.equivFun.symm q).property.1⟩

set_option maxHeartbeats 1800000 in
-- Bound the mixed residual of a pure pressure vector in the two assembled energies.
omit [DecidableEq m] in
private theorem fittedQ1P0_stabilizedInfSup
    (hI : M.triangulation.InteriorEdgesSubset)
    (φ : Basis n ℝ (stokesRectangleQ1VelocityTestSpace M R hI))
    (ψ : Basis m ℝ (stokesRectanglePZeroMeanZero M))
    {c t : ℝ} (ht : 1 ≤ t)
    (hstable : ∀ z : StokesDiscretePair Ω (stokesRectangleQ1VelocityTestSpace M R hI)
        (stokesRectanglePZeroMeanZero M),
      c * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω (stokesRectangleQ1VelocityTestSpace M R hI)
        (stokesRectanglePZeroMeanZero M) -
        Chapter08.scaledIdealNavierStokesPressurePenalty Ω
          (stokesRectangleQ1VelocityTestSpace M R hI) (stokesRectanglePZeroMeanZero M) D) z‖)
    (hA : (stokesFittedQ1P0Matrices D hI φ ψ).velocity.PosDef)
    (hC : stokesStabilizationBound (stokesFittedQ1P0Matrices D hI φ ψ).stabilization
      (stokesFittedQ1P0Matrices D hI φ ψ).pressureMass (t ^ 2)) (q : m → ℝ) :
    let K := stokesFittedQ1P0Matrices D hI φ ψ
    (c / t) * Real.sqrt (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤
      Chapter03.stokesStabilizedInfSup K.velocity K.divergence K.stabilization q := by
  let X := stokesRectangleQ1VelocityTestSpace M R hI
  let Y := stokesRectanglePZeroMeanZero M
  let K := stokesFittedQ1P0Matrices D hI φ ψ
  let S₀ := Chapter03.stokesPressureSchur K.velocity K.divergence
  let s := Real.sqrt (q ⬝ᵥ (S₀ *ᵥ q))
  let j := Real.sqrt (q ⬝ᵥ (K.stabilization *ᵥ q))
  let z : StokesDiscretePair Ω X Y := WithLp.toLp 1 (0, ψ.equivFun.symm q)
  let F := stokesDiscreteMixedForm Ω X Y - Chapter08.scaledIdealNavierStokesPressurePenalty Ω X Y D
  have ht₀ := zero_le_one.trans ht
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hj : 0 ≤ j := Real.sqrt_nonneg _
  have hmass (r : m → ℝ) : r ⬝ᵥ (K.pressureMass *ᵥ r) = ‖ψ.equivFun.symm r‖ ^ 2 :=
    (stokesMatrixForms_quadratic Ω φ ψ K.stabilization 0 r).2
  have hz : ‖z‖ = Real.sqrt (q ⬝ᵥ (K.pressureMass *ᵥ q)) := by
    rw [hmass, Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_eq_of_L1]
    change ‖(0 : X)‖ + ‖ψ.equivFun.symm q‖ = _
    rw [norm_zero, zero_add]
  have hdiv (v : X) : |stokesPressureForm Ω (ψ.equivFun.symm q) v| ≤ s * ‖v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    let x := φ.equivFun v
    have hx : x ≠ 0 := fun hx => hv (φ.equivFun.injective (hx.trans φ.equivFun.map_zero.symm))
    have he : 0 < x ⬝ᵥ (K.velocity *ᵥ x) := by simpa using hA.dotProduct_mulVec_pos hx
    have hquot := (Chapter03.stokesPressureSchur_isGreatest hA K.divergence q).2
      (Set.mem_range_self x)
    have hmul := (div_le_iff₀ (Real.sqrt_pos.2 he)).mp hquot
    have hv' : φ.equivFun.symm x = v := φ.equivFun.symm_apply_apply v
    have hg : Real.sqrt (x ⬝ᵥ (K.velocity *ᵥ x)) ≤ ‖v‖ := by
      change Real.sqrt (x ⬝ᵥ ((stokesMatrixForms Ω φ ψ K.stabilization).velocity *ᵥ x)) ≤ _
      rw [(stokesMatrixForms_quadratic Ω φ ψ K.stabilization x q).1, hv',
        stokesVelocityForm_apply]
      simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]
      exact Chapter08.stokesVelocityGradientNorm_le _
    rw [← abs_neg (stokesPressureForm Ω (ψ.equivFun.symm q) v),
      ← hv', ← stokesMatrixForms_divergence_pairing Ω φ ψ K.stabilization x q, hv']
    exact hmul.trans (mul_le_mul_of_nonneg_left hg hs)
  have hpen (r : Y) : |stokesRectangleMacroelementPressureForm D (1 / 4) (ψ.equivFun.symm q) r| ≤
      t * j * ‖r‖ := by
    let y := ψ.equivFun r
    have hr' : ψ.equivFun.symm y = r := ψ.equivFun.symm_apply_apply r
    have hqr : 0 ≤ q ⬝ᵥ (K.stabilization *ᵥ q) := by
      simpa using hC.1.dotProduct_mulVec_nonneg q
    have hyy := hC.2 y
    rw [hmass y, hr'] at hyy
    have hsq := (hC.1.sq_dotProduct_mulVec_le y q).trans (mul_le_mul_of_nonneg_right hyy hqr)
    rw [← hr', ← stokesFittedQ1P0_stabilization_pairing D hI φ ψ q y, hr']
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, mul_pow, show j ^ 2 = q ⬝ᵥ (K.stabilization *ᵥ q) from Real.sq_sqrt hqr]
    exact hsq.trans_eq (by ring)
  have hF : ‖F z‖ ≤ t * (s + j) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ht₀ (add_nonneg hs hj))
    intro w
    have hrow : F z w = -stokesPressureForm Ω (ψ.equivFun.symm q) w.fst -
        stokesRectangleMacroelementPressureForm D (1 / 4) (ψ.equivFun.symm q) w.snd := by
      change stokesDiscreteMixedForm Ω X Y z w -
        stokesRectangleMacroelementPressureForm D (1 / 4) (ψ.equivFun.symm q) w.snd = _
      rw [stokesDiscreteMixedForm_apply, stokesMixedForms_apply]
      change stokesVelocityForm Ω 0 w.fst - stokesPressureForm Ω w.snd 0 -
        stokesPressureForm Ω (ψ.equivFun.symm q) w.fst - _ = _
      simp
    rw [hrow, Real.norm_eq_abs, WithLp.prod_norm_eq_of_L1]
    have h₁ : s ≤ t * (s + j) :=
      calc
        s = 1 * s := (one_mul _).symm
        _ ≤ t * s := mul_le_mul_of_nonneg_right ht hs
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hj) ht₀
    have h₂ : t * j ≤ t * (s + j) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs) ht₀
    have hw := abs_sub (-stokesPressureForm Ω (ψ.equivFun.symm q) w.fst)
      (stokesRectangleMacroelementPressureForm D (1 / 4) (ψ.equivFun.symm q) w.snd)
    rw [abs_neg] at hw
    refine hw.trans ((add_le_add (hdiv w.fst) (hpen w.snd)).trans ?_)
    rw [mul_add (t * (s + j))]
    exact add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  change (c / t) * Real.sqrt (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ s + j
  rw [div_mul_eq_mul_div, ← hz]
  apply (div_le_iff₀ (zero_lt_one.trans_le ht)).mpr
  rw [mul_comm (s + j) t]
  exact (hstable z).trans hF

set_option maxHeartbeats 5500000 in
-- Use the same enclosed trace, smooth tests, and macroelement stability as Proposition 8.8.
private theorem fittedQ1P0_mixed_stability
    {I J : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
    [∀ k, LinearOrder (J k)] [∀ k, Nonempty (I k)]
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hc : IsConnected (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (M : ∀ k, PoissonRectangleQ1Mesh Ω (I k))
    (R : ∀ k, PoissonRectangleSideRefinement (M k))
    (D : ∀ k, StokesRectangleMacroelementPartition (J := J k) (M k) (R k))
    (nodes : ∀ k, StokesRectangleMacroelementNodes (D k))
    (refs : ∀ k j, StokesRectangleMacroelementReference (id : Fin 4 → Fin 4)
      (fun a => a + 1) (D k) j)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ k i, ((M k).cells i).aspect ≤ ρ)
    (hh : ∀ k, (M k).meshSize ≤ 1) :
    let hI := fun k => (M k).triangulation.interiorEdgesSubset_of_regularOpen hreg
    let X := fun k => stokesRectangleQ1VelocityTestSpace (M k) (R k) (hI k)
    let Y := fun k => stokesRectanglePZeroMeanZero (M k)
    ∃ c > 0, ∀ k (z : StokesDiscretePair Ω (X k) (Y k)),
      c * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω (X k) (Y k) -
        Chapter08.scaledIdealNavierStokesPressurePenalty Ω (X k) (Y k) (D k)) z‖ := by
  dsimp only
  let hI := fun k => (M k).triangulation.interiorEdgesSubset_of_regularOpen hreg
  let X := fun k => stokesRectangleQ1VelocityTestSpace (M k) (R k) (hI k)
  have hcover (k : ℕ) : frontier (Ω : Set V) ⊆
      (M k).essentialSides (poissonRectangleDirichletSides (M k) (R k)) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      (M k).triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoercive⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hball
  obtain ⟨Ldiv, hL, G, hGnorm, hG⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain hLipschitz hb hc
  have hdiv (q : stokesMeanZeroPressure Ω) : ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ Ldiv * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) v := by
    refine ⟨G q, (G.le_opNorm q).trans (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg _)), ?_⟩
    change ‖q‖ ^ 2 ≤ ⟪(q : StokesPressure Ω), stokesDivergence Ω (G q)⟫_ℝ
    have he : stokesDivergence Ω (G q) = (q : StokesPressure Ω) := congrArg Subtype.val (hG q)
    rw [he]
    exact (real_inner_self_eq_norm_sq (q : StokesPressure Ω)).ge
  obtain ⟨C, hC, htest⟩ := exists_stokesRectangle_coarseDivergenceTest_of_macroelement_nodes
    ρ Ldiv hρ hL.le
  apply Chapter08.exists_stokesRectangleIdeal_bStable M R D (fun k j => ⟨refs k j⟩) X hα hC.le
  · intro k v
    exact hcoercive v (stokesRectangleQ1VelocityTestSpace_le_zeroBoundary
      (M k) (R k) (hI k) (hcover k) v.property)
  · intro k p
    apply htest (D k) (nodes k) (refs k) (ha k) (hh k) (stokesZeroBoundaryVelocity Ω) (X k)
      ((M k).triangulation.traceFamily (hI k)) (fun _ hv => hv)
      (stokesSmoothZeroBoundaryVelocities Ω)
      (dense_stokesSmoothZeroBoundaryVelocities Ω) _ hdiv p
    intro v hv
    obtain ⟨g, hg, hrep, hzero⟩ :=
      stokesSmoothZeroBoundaryVelocities_hasRepresentative Ω v hv
    have hSides := poissonRectangleEssentialSides_subset_frontier (M k) (R k)
      (poissonRectangleDirichletSides (M k) (R k)) (fun e he => by
        simpa only [poissonRectangleDirichletSides, Finset.mem_filter, Finset.mem_univ, true_and]
          using he)
    exact ⟨g, hg, hrep, fun a e he x hx => hzero a (hSides (Set.mem_iUnion₂.mpr ⟨e, he, hx⟩))⟩

local macro "form" ppSpace A:term:max ppSpace x:term:max : term => `($x ⬝ᵥ ($A *ᵥ $x))

private theorem fittedQ1P0_blockPencil_subset
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C Q : Matrix m m ℝ}
    (hA : A.PosDef) (hQ : Q.PosDef) {γ Υ : ℝ} (hγ : 0 < γ)
    (hlo : ∀ q, γ ^ 2 * form Q q ≤ form (stokesPressureSchur A B C) q)
    (hhi : ∀ q, form (stokesPressureSchur A B 0) q ≤ form Q q)
    (hC : stokesStabilizationBound C Q Υ) :
    pencilSpectrum K[A,B,C] (stokesBlockDiagonalPreconditioner A Q) ⊆
      Set.Icc (-(1 + Υ)) ((1 - Real.sqrt (1 + 4 * γ ^ 2)) / 2) ∪ Set.Icc 1 2 := by
  intro μ hμ
  have hvel := (stokesSchur_upper_iff hA hQ B 1).mp (by simpa only [one_pow, one_mul] using hhi)
  have h := theorem_4_7 hA hA hQ hQ
    (show Bᵀ *ᵥ 0 = 0 by simp) (show C *ᵥ 0 = 0 by simp)
    (δ := 1) (Δ := 1) (θ := 1) (Θ := 1) (γ := γ)
    zero_lt_one zero_le_one zero_lt_one (fun v => by simp) (fun q => by simp)
    (fun q _ => hlo q) hvel hC hμ
  rcases h with he | h
  · subst μ
    obtain ⟨u, q, hn, hu, hq⟩ := stokesPencil_exists_components hμ
    have hzero : form (stokesPressureSchur A B C) q = 0 := by
      have hel := negative_pencil_eliminate hA hA.posSemidef (τ := 0) le_rfl
        (by simpa only [neg_zero] using hu) (by simpa only [neg_zero] using hq)
      simpa only [stokesPressureSchur_form, zero_smul, add_zero, zero_mul] using hel
    have hq₀ : q = 0 := by
      by_contra hne
      have hpos : 0 < γ ^ 2 * form Q q :=
        mul_pos (pow_pos hγ 2) (by simpa using hQ.dotProduct_mulVec_pos hne)
      exact hpos.not_ge (hzero ▸ hlo q)
    have hu₀ : A *ᵥ u = 0 := by simpa [hq₀] using hu
    have heq := congrArg (A⁻¹ *ᵥ ·) hu₀
    rw [nonsing_inv_mulVec_mulVec hA.isUnit, mulVec_zero] at heq
    exact (hn (by rw [heq, hq₀]; ext i; cases i <;> rfl)).elim
  · simpa only [Set.mem_union, one_pow, one_mul, mul_one, one_add_one_eq_two] using h

set_option maxHeartbeats 5500000 in
-- The selected mesh level carries two independent coefficient spaces and the physical trace.
/-- **Equations (4.9), (4.11)–(4.12), (4.28), and (4.44)** of [elman2014finite] for
fitted enclosed rectangular Q₁–P₀ with the four-cell jump of (8.57) at
$\beta=1/4$. One lower constant works for every level and every choice of
bases of the physical zero-trace velocity and mean-zero pressure spaces.
For aspect cap $\rho$ the stabilization comparison uses $\Upsilon=\rho^8$,
accounting for the cell-area weights in the pressure mass. The block pencil
uses the exact stiffness and pressure mass preconditioner. -/
theorem stokesFittedQ1P0SpectralEquivalence
    {I J : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
    [∀ k, LinearOrder (J k)] [∀ k, Nonempty (I k)]
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hc : IsConnected (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (M : ∀ k, PoissonRectangleQ1Mesh Ω (I k))
    (R : ∀ k, PoissonRectangleSideRefinement (M k))
    (D : ∀ k, StokesRectangleMacroelementPartition (J := J k) (M k) (R k))
    (nodes : ∀ k, StokesRectangleMacroelementNodes (D k))
    (refs : ∀ k j, StokesRectangleMacroelementReference (id : Fin 4 → Fin 4)
      (fun a => a + 1) (D k) j)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ k i, ((M k).cells i).aspect ≤ ρ)
    (hh : ∀ k, (M k).meshSize ≤ 1) :
    ∃ γ > 0, ∀ k {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p],
      let hI := (M k).triangulation.interiorEdgesSubset_of_regularOpen hreg
      ∀ (φ : Basis v ℝ (stokesRectangleQ1VelocityTestSpace (M k) (R k) hI))
        (ψ : Basis p ℝ (stokesRectanglePZeroMeanZero (M k))),
        let K := stokesFittedQ1P0Matrices (D k) hI φ ψ
        let S := stokesPressureSchur K.velocity K.divergence K.stabilization
        K.velocity.PosDef ∧ K.pressureMass.PosDef ∧
        stokesStabilizationBound K.stabilization K.pressureMass (ρ ^ 8) ∧
        (∀ q, γ ^ 2 * form K.pressureMass q ≤ form S q ∧
          form S q ≤ (1 + ρ ^ 8) * form K.pressureMass q) ∧
        pencilSpectrum S K.pressureMass ⊆ Set.Icc (γ ^ 2) (1 + ρ ^ 8) ∧
        pencilSpectrum K[K.velocity,K.divergence,K.stabilization]
            (stokesBlockDiagonalPreconditioner K.velocity K.pressureMass) ⊆
          Set.Icc (-(1 + ρ ^ 8)) ((1 - Real.sqrt (1 + 4 * γ ^ 2)) / 2) ∪ Set.Icc 1 2 := by
  obtain ⟨c, hc₀, hstable⟩ :=
    fittedQ1P0_mixed_stability hLipschitz hb hc hreg M R D nodes refs hρ ha hh
  have ht : 1 ≤ ρ ^ 4 := one_le_pow₀ hρ
  let d := c / ρ ^ 4
  have hd : 0 < d := div_pos hc₀ (zero_lt_one.trans_le ht)
  let γ := d / Real.sqrt 2
  have hγ : 0 < γ := div_pos hd (Real.sqrt_pos.2 (by norm_num))
  refine ⟨γ, hγ, ?_⟩
  intro k v p _ _ _ _ hI φ ψ K S
  have hcover : frontier (Ω : Set V) ⊆
      (M k).essentialSides (poissonRectangleDirichletSides (M k) (R k)) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      (M k).triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  have hzero (u : stokesRectangleQ1VelocityTestSpace (M k) (R k) hI) :=
    stokesRectangleQ1VelocityTestSpace_le_zeroBoundary (M k) (R k) hI hcover u.property
  have hA : K.velocity.PosDef :=
    stokesMatrixForms_velocity_posDef_of_zeroTrace Ω hb φ ψ K.stabilization hzero
  have hQ : K.pressureMass.PosDef := stokesMatrixForms_pressureMass_posDef Ω φ ψ K.stabilization
  have hC : stokesStabilizationBound K.stabilization K.pressureMass (ρ ^ 8) :=
    stokesFittedQ1P0_stabilization_bound (D k) hI φ ψ (refs k)
      (fun j => stokesRectangleMacroelementMeanArea_le_cellArea (D k) j (refs k j) hρ (ha k))
  have hC' : stokesStabilizationBound K.stabilization K.pressureMass ((ρ ^ 4) ^ 2) := by
    rw [← pow_mul]
    exact hC
  have hlo : stokesSchurLowerBound S K.pressureMass ⊤ γ :=
    stokesPressureSchur_of_stabilized_infSup hA K.divergence hC.1 hQ.posSemidef ⊤ hd.le
      (fun q _ => fittedQ1P0_stabilizedInfSup (D k) hI φ ψ ht (hstable k) hA hC' q)
  have hhi (q : p → ℝ) : form (stokesPressureSchur K.velocity K.divergence 0) q ≤
      form K.pressureMass q := by
    rw [stokesPressureSchur, add_zero]
    exact stokesMatrixForms_schur_upper_dirichlet Ω φ ψ K.stabilization hzero hA q
  have hform (q : p → ℝ) : γ ^ 2 * form K.pressureMass q ≤ form S q ∧
      form S q ≤ (1 + ρ ^ 8) * form K.pressureMass q := by
    refine ⟨hlo q (Submodule.mem_top), ?_⟩
    change form (stokesPressureSchur K.velocity K.divergence K.stabilization) q ≤ _
    rw [stokesPressureSchur_form, add_mul, one_mul]
    have hq := hhi q
    rw [stokesPressureSchur_form, zero_mulVec, dotProduct_zero, add_zero] at hq
    exact add_le_add hq (hC.2 q)
  refine ⟨hA, hQ, hC, hform, ?_, fittedQ1P0_blockPencil_subset hA hQ hγ
    (fun q => (hform q).1) hhi hC⟩
  intro μ hm
  obtain ⟨q, hq, he⟩ := (mem_pencilSpectrum_iff_exists S K.pressureMass μ).mp hm
  have hp : 0 < form K.pressureMass q := by simpa using hQ.dotProduct_mulVec_pos hq
  obtain ⟨hl, hu⟩ := hform q
  rw [he, dotProduct_smul, smul_eq_mul] at hl hu
  exact ⟨le_of_mul_le_mul_right hl hp, le_of_mul_le_mul_right hu hp⟩

end

end FittedQ1P0

end ElmanSilvesterWathen.Chapter04
