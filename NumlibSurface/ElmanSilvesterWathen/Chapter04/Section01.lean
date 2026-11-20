/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Numlib.Eigen.Inertia
import Numlib.Krylov.Convergence.GMRES.BlockBound
import Numlib.Krylov.Convergence.Polynomial
import Numlib.Krylov.Preconditioned
import Numlib.LinearAlgebra.Matrix.LeastSquares
import Numlib.LinearAlgebra.Matrix.SaddlePoint.DirectFactorization
import Numlib.Stationary.SaddleUzawa

/-!
# Elman, Silvester and Wathen, Section 4.1: The preconditioned MINRES method

The Stokes saddle matrix has a symmetric block factorization. MINRES for this system
minimizes the Euclidean residual norm or, with positive-definite preconditioning, the
inverse-preconditioner residual norm [elman2014finite]. Exact Uzawa iteration can be
expressed as a Richardson step on the pressure Schur complement.

## Main definitions

* `ElmanSilvesterWathen.Chapter04.discreteStokesMatrix`: the velocity–pressure matrix.
* `ElmanSilvesterWathen.Chapter04.preconditionedStokesMinRes`: the preconditioned minimum-residual
  condition in the preconditioner inner product.
* `ElmanSilvesterWathen.Chapter04.stokesUzawaStep`: the velocity solve and pressure correction.

## Main results

* `ElmanSilvesterWathen.Chapter04.stokesMinRes_polynomial`: the residual polynomial minimizes the
  residual norm among normalized polynomials of the given degree.
* `ElmanSilvesterWathen.Chapter04.preconditionedStokesMinRes_iff`: the search space and weighted
  residual minimization in the physical coordinates.
* `ElmanSilvesterWathen.Chapter04.stokesUzawaStep_snd`: the pressure step is Richardson iteration
  on the pressure Schur complement.

## Not formalized

* The inertia congruence leaves the separate sign counts for the pressure block open.
* The short recurrence and its breakdown analysis in Algorithm 4.1 require a separate proof.
* Removing the zero eigenvalue from the bound for consistent singular systems is pending.
* Mesh-independent smoothing and multigrid convergence require mesh and coarse-space hypotheses.
  Numerical iteration counts concern the specific discretizations and experiments in the source.
-/

namespace ElmanSilvesterWathen.Chapter04

open Matrix Polynomial Krylov
open scoped Matrix

/-! ### The Stokes matrix -/

section BlockMatrix

variable {n m : Type*}

/-- **Equation (4.1)** of [elman2014finite]. The symmetric Stokes block form uses the negative
divergence matrix $B$ off diagonal and the negative stabilization $-C$ on the pressure block. -/
def discreteStokesMatrix (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks A Bᵀ B (-C)

variable [Fintype n] [Fintype m]

/-- The velocity and pressure rows of the Stokes matrix applied to a split vector. -/
theorem discreteStokesMatrix_mulVec (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix m m ℝ)
    (u : n → ℝ) (p : m → ℝ) :
    discreteStokesMatrix A B C *ᵥ Sum.elim u p =
      Sum.elim (A *ᵥ u + Bᵀ *ᵥ p) (B *ᵥ u - C *ᵥ p) := by
  simp [discreteStokesMatrix, fromBlocks_mulVec, sub_eq_add_neg, neg_mulVec]

omit [Fintype n] [Fintype m] in
/-- Symmetry of the velocity and pressure diagonal blocks implies symmetry of the saddle matrix. -/
theorem discreteStokesMatrix_isHermitian {A : Matrix n n ℝ} {C : Matrix m m ℝ}
    (hA : A.IsHermitian) (B : Matrix m n ℝ) (hC : C.IsHermitian) :
    (discreteStokesMatrix A B C).IsHermitian := by
  have hA' : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hC' : Cᵀ = C := by simpa [conjTranspose_eq_transpose_of_trivial] using hC.eq
  change (discreteStokesMatrix A B C)ᴴ = _
  rw [conjTranspose_eq_transpose_of_trivial, discreteStokesMatrix, fromBlocks_transpose,
    transpose_transpose, transpose_neg, hA', hC']

variable [DecidableEq n] [DecidableEq m]

/-- **Equation (4.2)** of [elman2014finite]. The Stokes matrix factors as $LDL^T$,
where $L$ is unit lower triangular and $D$ contains the negative pressure Schur complement. -/
theorem stokesMatrix_blockLDL {A : Matrix n n ℝ} (hA : A.IsSymm) (hAu : IsUnit A)
    (B : Matrix m n ℝ) (C : Matrix m m ℝ) :
    let L : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks 1 0 (B * A⁻¹) 1
    discreteStokesMatrix A B C =
      L * fromBlocks A 0 0 (-(C + B * A⁻¹ * Bᵀ)) * Lᵀ := by
  simpa [discreteStokesMatrix, fromBlocks_transpose] using
    (fromBlocks_transpose_neg_eq_block_ldl (A := A) (LA := 1) (DA := A)
      (C := C) (LS := 1) (DS := C + B * A⁻¹ * Bᵀ) B isUnit_one hAu hA
      (by simp) (by simp)).2

/-- An unstabilized system with a pressure degree of freedom has a singular point diagonal.
Thus the standard point Jacobi and forward Gauss–Seidel splittings, which require an invertible
point diagonal, do not apply directly to this system. -/
theorem unstabilizedStokes_diagonal_not_isUnit [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) :
    ¬ IsUnit (diagPart (discreteStokesMatrix A B 0)) := by
  classical
  let i : n ⊕ m := Sum.inr (Classical.choice inferInstance)
  rw [isUnit_iff_isUnit_det, diagPart, det_diagonal, Finset.prod_eq_zero (i := i)]
  · simp
  · exact Finset.mem_univ _
  · simp [i, discreteStokesMatrix]

/-- Chapter 4 discussion of [elman2014finite]. With invertible $A$, the Uzawa step
solves the velocity equation at the old pressure and corrects the pressure using
the resulting pressure-row residual, including the stabilization term $Cp$. -/
noncomputable def stokesUzawaStep (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix m m ℝ) (ω : ℝ) (f : n → ℝ) (g p : m → ℝ) :
    (n → ℝ) × (m → ℝ) :=
  let u := A⁻¹ *ᵥ (f - Bᵀ *ᵥ p)
  (u, p + ω • (B *ᵥ u - C *ᵥ p - g))

omit [DecidableEq m] in
/-- The velocity component applies the velocity block inverse. -/
theorem stokesUzawaStep_fst (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix m m ℝ)
    (ω : ℝ) (f : n → ℝ) (g p : m → ℝ) :
    (stokesUzawaStep A B C ω f g p).1 = A⁻¹ *ᵥ (f - Bᵀ *ᵥ p) := rfl

omit [DecidableEq m] in
/-- For an invertible velocity block, the Uzawa velocity component satisfies
the momentum row with the old pressure. -/
theorem stokesUzawaStep_momentum (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix m m ℝ)
    (hA : IsUnit A) (ω : ℝ) (f : n → ℝ) (g p : m → ℝ) :
    A *ᵥ (stokesUzawaStep A B C ω f g p).1 + Bᵀ *ᵥ p = f := by
  rw [stokesUzawaStep_fst, mulVec_mulVec,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA), one_mulVec, sub_add_cancel]

omit [DecidableEq m] in
/-- The unstabilized Stokes step is the standard saddle-point Uzawa step. -/
theorem stokesUzawaStep_zero_stabilization (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (ω : ℝ) (f : n → ℝ) (g p : m → ℝ) :
    stokesUzawaStep A B 0 ω f g p = saddleUzawaStep A B ω f g p := by
  simp [stokesUzawaStep, saddleUzawaStep]

omit [DecidableEq m] in
/-- Eliminating the velocity in exact Uzawa gives Richardson iteration for
$S=BA^{-1}B^T+C$ with pressure right-hand side $BA^{-1}f-g$. -/
theorem stokesUzawaStep_snd (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix m m ℝ)
    (ω : ℝ) (f : n → ℝ) (g p : m → ℝ) :
    (stokesUzawaStep A B C ω f g p).2 =
      p + ω • ((B * A⁻¹) *ᵥ f - g - (B * A⁻¹ * Bᵀ + C) *ᵥ p) := by
  simp only [stokesUzawaStep, mulVec_sub, mulVec_mulVec, add_mulVec, Matrix.mul_assoc]
  congr 2
  abel

/-- A pressure error with respect to a Schur solution propagates by $I-\omega S$. This
identity alone requires no convergence assumption on the damping parameter. -/
theorem stokesUzawaStep_pressureError (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix m m ℝ) (ω : ℝ) (f : n → ℝ) (g p pStar : m → ℝ)
    (hp : (B * A⁻¹ * Bᵀ + C) *ᵥ pStar = (B * A⁻¹) *ᵥ f - g) :
    (stokesUzawaStep A B C ω f g p).2 - pStar =
      (1 - ω • (B * A⁻¹ * Bᵀ + C)) *ᵥ (p - pStar) := by
  rw [stokesUzawaStep_snd, ← hp, sub_mulVec, one_mulVec, smul_mulVec, mulVec_sub]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype m] [DecidableEq m] in
/-- The block diagonal matrix in the Stokes congruence is Hermitian for symmetric
velocity and stabilization blocks. -/
theorem stokesMatrix_ldl_diagonal_isHermitian {A : Matrix n n ℝ} {C : Matrix m m ℝ}
    (hA : A.IsHermitian) (B : Matrix m n ℝ) (hC : C.IsHermitian) :
    (fromBlocks A (0 : Matrix n m ℝ) (0 : Matrix m n ℝ)
      (-(C + B * A⁻¹ * Bᵀ))).IsHermitian := by
  have hinv : A⁻¹.IsHermitian := hA.inv
  have hBA : (B * A⁻¹ * Bᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      isHermitian_conjTranspose_mul_mul Bᵀ hinv
  exact hA.fromBlocks (by simp) (hC.add hBA).neg

/-- **Equation (4.2)** of [elman2014finite]. The Stokes saddle matrix and the diagonal blocks
$A$ and $-(C+BA^{-1}B^T)$ have the same inertia by Sylvester's law. -/
theorem stokesMatrix_inertia_congr {A : Matrix n n ℝ} {C : Matrix m m ℝ}
    (hA : A.IsHermitian) (hAu : IsUnit A) (B : Matrix m n ℝ) (hC : C.IsHermitian) :
    (discreteStokesMatrix_isHermitian hA B hC).inertia =
      (stokesMatrix_ldl_diagonal_isHermitian hA B hC).inertia := by
  let L : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks 1 0 (B * A⁻¹) 1
  have hL : IsUnit L := by
    rw [isUnit_iff_isUnit_det, show L.det = 1 by dsimp [L]; rw [det_fromBlocks_zero₁₂]; simp]
    exact isUnit_one
  have hsymm : A.IsSymm := by
    change Aᵀ = A
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hEq :
      discreteStokesMatrix A B C =
        (Lᵀ)ᴴ * fromBlocks A 0 0 (-(C + B * A⁻¹ * Bᵀ)) * Lᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      stokesMatrix_blockLDL hsymm hAu B C
  let hD := stokesMatrix_ldl_diagonal_isHermitian hA B hC
  exact (Matrix.IsHermitian.inertia_congr hEq _ _).trans
    (hD.inertia_conj ((isUnit_transpose L).2 hL))

/-- If the pressure sequence follows exact Uzawa, the error after $k$ steps is obtained
by applying the $k$th power of the pressure iteration matrix. -/
theorem stokesUzawa_pressureError_pow (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix m m ℝ) (ω : ℝ) (f : n → ℝ) (g pStar : m → ℝ)
    (hp : (B * A⁻¹ * Bᵀ + C) *ᵥ pStar = (B * A⁻¹) *ᵥ f - g)
    (p : ℕ → m → ℝ) (hstep : ∀ k, p (k + 1) = (stokesUzawaStep A B C ω f g (p k)).2)
    (k : ℕ) :
    p k - pStar = (1 - ω • (B * A⁻¹ * Bᵀ + C)) ^ k *ᵥ (p 0 - pStar) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hstep, stokesUzawaStep_pressureError A B C ω f g (p k) pStar hp, ih,
      pow_succ', mulVec_mulVec]

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
/-- Positive-definite velocity and stabilization blocks guarantee nonsingularity of every
principal Vanka patch whose index map is injective. -/
theorem stokesVankaPatch_isUnit_of_posDef [Finite n] [Finite m]
    {A : Matrix n n ℝ} {C : Matrix m m ℝ}
    (hA : A.PosDef) (B : Matrix m n ℝ) (hC : C.PosDef) {κ : Type*}
    [Fintype κ] [DecidableEq κ] (j : κ → n ⊕ m) (hj : Function.Injective j) :
    IsUnit ((discreteStokesMatrix A B C).submatrix j j) :=
  isUnit_submatrix_fromBlocks_transpose_neg_of_posDef B hA hC j hj

end BlockMatrix

/-! ### Minimum residual iteration -/

section Minres

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "V" => EuclideanSpace ℝ ι
local notation "L" => Matrix.toEuclideanLin

/-- **Equations (4.3)–(4.5)** of [elman2014finite]. The MINRES residual is attained by
a polynomial of degree at most $k$ with $p(0)=1$, and its norm is minimal among all such
polynomial residuals. The polynomial characterization also holds without symmetry. -/
theorem stokesMinRes_polynomial {K : Matrix ι ι ℝ} {b x₀ x : V} {k : ℕ}
    (hx : IsMinResidualIterate (L K) b x₀ k x) :
    let r₀ := b - L K x₀
    ∃ p : ℝ[X], p.degree ≤ k ∧ p.eval 0 = 1 ∧ b - L K x = aeval (L K) p r₀ ∧
      ∀ q : ℝ[X], q.degree ≤ k → q.eval 0 = 1 →
        ‖aeval (L K) p r₀‖ ≤ ‖aeval (L K) q r₀‖ :=
  minResidual_residualPolynomial hx

/-- **Equation (4.5)** of [elman2014finite]. Each normalized polynomial gives a residual
bound via its maximum absolute value on the real eigenvalues of the symmetric matrix. -/
theorem stokesMinRes_spectralBound {K : Matrix ι ι ℝ} (hK : K.IsHermitian)
    {b x₀ x : V} {k : ℕ} (hx : IsMinResidualIterate (L K) b x₀ k x)
    (p : ℝ[X]) (hp : p.degree ≤ k) (hp₀ : p.eval 0 = 1) {c : ℝ}
    (hc : ∀ μ : ℝ, Module.End.HasEigenvalue (L K) μ → |p.eval μ| ≤ c) :
    ‖b - L K x‖ ≤ c * ‖b - L K x₀‖ :=
  (hx.norm_residual_le_norm_aeval p hp hp₀).trans
    ((isSymmetric_toEuclideanLin_iff.mpr hK).norm_aeval_apply_le p
      (fun μ hμ => by simpa only [Real.norm_eq_abs] using hc μ hμ) _)

/-- **Equation (4.6)** of [elman2014finite]. Preconditioned MINRES is the ordinary
minimum-residual condition for $M^{-1}K$ in the $M$-inner product. -/
noncomputable def preconditionedStokesMinRes (K : Matrix ι ι ℝ) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (b x₀ : V) (k : ℕ) (x : V) : Prop :=
  let P := hM.isPreconditioner_toEuclideanLin
  IsMinResidualIterate (P.energyEnd (L M⁻¹ ∘ₗ L K))
    (P.toEnergy (L M⁻¹ b)) (P.toEnergy x₀) k (P.toEnergy x)

/-- The physical residual is minimized in the inverse-preconditioner norm, represented by
the $M$-energy norm of $M^{-1}(b-Kx)$, over the left-preconditioned Krylov search space. -/
theorem preconditionedStokesMinRes_iff (K : Matrix ι ι ℝ) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (b x₀ : V) (k : ℕ) (x : V) :
    let S := subspace (L M⁻¹ ∘ₗ L K) (L M⁻¹ (b - L K x₀)) k
    preconditionedStokesMinRes K hM b x₀ k x ↔
      x - x₀ ∈ S ∧ ∀ y, y - x₀ ∈ S →
        energyNorm (L M) (L M⁻¹ (b - L K x)) ≤ energyNorm (L M) (L M⁻¹ (b - L K y)) := by
  intro S
  let P := hM.isPreconditioner_toEuclideanLin
  let A := L M⁻¹ ∘ₗ L K
  have hr : P.toEnergy (L M⁻¹ b) - P.energyEnd A (P.toEnergy x₀) =
      P.toEnergy (L M⁻¹ (b - L K x₀)) := by
    rw [P.energyEnd_apply, LinearMap.comp_apply, map_sub, map_sub]
  change IsMinResidual (P.energyEnd A) (P.toEnergy (L M⁻¹ b)) (P.toEnergy x₀)
    (subspace (P.energyEnd A)
      (P.toEnergy (L M⁻¹ b) - P.energyEnd A (P.toEnergy x₀)) k) (P.toEnergy x) ↔ _
  rw [hr, P.subspace_energyEnd]
  exact P.isMinResidual_energyEnd_iff (L K) b x₀ S x

/-- The residual of the preconditioned system is the transport of $M^{-1}(b-Kx)$. -/
private theorem stokesEnergy_residual (K : Matrix ι ι ℝ) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (b x : V) :
    let P := hM.isPreconditioner_toEuclideanLin
    P.toEnergy (L M⁻¹ b) - P.energyEnd (L M⁻¹ ∘ₗ L K) (P.toEnergy x) =
      P.toEnergy (L M⁻¹ (b - L K x)) := by
  intro P
  rw [P.energyEnd_apply, LinearMap.comp_apply, map_sub, map_sub]

/-- **Equation (4.6)** of [elman2014finite]. For an invertible factor $H$, transforming the
unknown by $H^T$ and the equations by $H^{-1}$ gives an equivalent linear system. -/
theorem stokesMinRes_factored_system (K H : Matrix ι ι ℝ) (hH : IsUnit H) (b x : V) :
    L (H⁻¹ * K * Hᵀ⁻¹) (L Hᵀ x) = L H⁻¹ b ↔ L K x = b := by
  have hHt := (isUnit_transpose H).2 hH
  have hcancel : Hᵀ⁻¹ * Hᵀ = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hHt)
  have he : (H⁻¹ * K * Hᵀ⁻¹) * Hᵀ = H⁻¹ * K := by
    rw [Matrix.mul_assoc, hcancel, Matrix.mul_one]
  rw [← toEuclideanLin_mul_apply, he, toEuclideanLin_mul_apply]
  exact (Function.LeftInverse.injective (toEuclideanLin_mul_nonsing_inv_apply hH)).eq_iff

/-- When $M=HH^T$, the symmetrically preconditioned coefficient $H^{-1}KH^{-T}$
is similar to $M^{-1}K$ by conjugation with $H^T$. -/
theorem stokesMinRes_factored_similarity (K H : Matrix ι ι ℝ) (hH : IsUnit H) :
    Hᵀ⁻¹ * (H⁻¹ * K * Hᵀ⁻¹) * Hᵀ = (H * Hᵀ)⁻¹ * K := by
  have hHt := (isUnit_transpose H).2 hH
  have hcancel : Hᵀ⁻¹ * Hᵀ = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hHt)
  simp only [Matrix.mul_inv_rev, Matrix.mul_assoc, hcancel, Matrix.mul_one]

/-- When $M=HH^T$, the Euclidean norm of the transformed residual $H^{-1}r$
is the inverse-preconditioner residual norm. -/
theorem stokesMinRes_factored_residualNorm {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {H : Matrix ι ι ℝ} (hfac : M = H * Hᵀ) (r : V) :
    ‖L H⁻¹ r‖ = energyNorm (L M) (L M⁻¹ r) := by
  have h := hM.isPreconditioner_toEuclideanLin.norm_toEnergy_inv_sq r
  rw [WithEnergy.norm_equiv] at h
  have hfactor : (H⁻¹)ᴴ * H⁻¹ = M⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, hfac, Matrix.mul_inv_rev]
  have hs : ‖L H⁻¹ r‖ ^ 2 = RCLike.re (inner ℝ r (L M⁻¹ r)) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), ← toEuclideanLin_conjTranspose_inner_right,
      ← toEuclideanLin_mul_apply, hfactor]
  nlinarith [norm_nonneg (L H⁻¹ r), energyNorm_nonneg (L M) (L M⁻¹ r)]

/-- **Equation (4.6)** of [elman2014finite]. The weighted formulation is exactly
Euclidean MINRES on the symmetrically transformed system with iterate $H^Tx$. -/
theorem preconditionedStokesMinRes_iff_factored (K : Matrix ι ι ℝ) {M H : Matrix ι ι ℝ}
    (hM : M.PosDef) (hH : IsUnit H) (hfac : M = H * Hᵀ) (b x₀ : V) (k : ℕ) (x : V) :
    preconditionedStokesMinRes K hM b x₀ k x ↔
      IsMinResidualIterate (L (H⁻¹ * K * Hᵀ⁻¹)) (L H⁻¹ b) (L Hᵀ x₀) k (L Hᵀ x) := by
  let T := L (H⁻¹ * K * Hᵀ⁻¹)
  let changeCoords := L Hᵀ
  let A := L M⁻¹ ∘ₗ L K
  let S := subspace A (L M⁻¹ (b - L K x₀)) k
  have hHt := (isUnit_transpose H).2 hH
  have hXinj : Function.Injective changeCoords :=
    Function.LeftInverse.injective (toEuclideanLin_nonsing_inv_mul_apply hHt)
  have hXsurj : Function.Surjective changeCoords :=
    Function.RightInverse.surjective (toEuclideanLin_mul_nonsing_inv_apply hHt)
  have hT (y : V) : T (changeCoords y) = L H⁻¹ (L K y) := by
    dsimp [T, changeCoords]
    rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, nonsing_inv_mul Hᵀ
      ((isUnit_iff_isUnit_det _).1 hHt), Matrix.mul_one, toEuclideanLin_mul_apply]
  have hX (r : V) : changeCoords (L M⁻¹ r) = L H⁻¹ r := by
    dsimp [changeCoords]
    rw [← toEuclideanLin_mul_apply, hfac, Matrix.mul_inv_rev,
      mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hHt)]
  have hres (y : V) : L H⁻¹ b - T (changeCoords y) = L H⁻¹ (b - L K y) := by
    rw [hT, map_sub]
  have hsemi : Function.Semiconj changeCoords A T := fun y => by
    simp only [A, LinearMap.comp_apply, hX, hT]
  have hsub : S.map changeCoords = subspace T (L H⁻¹ b - T (changeCoords x₀)) k := by
    rw [hres, ← hX]
    exact map_subspace_of_semiconj hsemi _ _
  have hmem (y : V) : changeCoords y - changeCoords x₀ ∈ S.map changeCoords ↔ y - x₀ ∈ S := by
    rw [← map_sub]
    constructor
    · rintro ⟨w, hw, he⟩
      exact hXinj he ▸ hw
    · exact Submodule.mem_map_of_mem
  have hnorm (y : V) : ‖L H⁻¹ b - T (changeCoords y)‖ =
      energyNorm (L M) (L M⁻¹ (b - L K y)) := by
    rw [hres, stokesMinRes_factored_residualNorm hM hfac]
  refine (preconditionedStokesMinRes_iff K hM b x₀ k x).trans ?_
  change (_ ∧ _) ↔ IsMinResidual T (L H⁻¹ b) (changeCoords x₀)
    (subspace T (L H⁻¹ b - T (changeCoords x₀)) k) (changeCoords x)
  rw [← hsub]
  constructor
  · intro ⟨hx, hmin⟩
    refine ⟨(hmem x).2 hx, fun z hz => ?_⟩
    obtain ⟨y, rfl⟩ := hXsurj z
    rw [hnorm x, hnorm y]
    exact hmin y ((hmem y).1 hz)
  · intro hx
    refine ⟨(hmem x).1 hx.mem, fun y hy => ?_⟩
    simpa only [hnorm x, hnorm y] using hx.min (changeCoords y) ((hmem y).2 hy)

/-- **Equation (4.7)** of [elman2014finite]. Any degree-$k$ normalized polynomial gives
a bound on the weighted residual using its absolute values on the eigenvalues of $M^{-1}K$.
This statement also covers a zero initial residual. -/
theorem preconditionedStokesMinRes_spectralBound {K M : Matrix ι ι ℝ}
    (hK : K.IsHermitian) (hM : M.PosDef) {b x₀ x : V} {k : ℕ}
    (hx : preconditionedStokesMinRes K hM b x₀ k x)
    (p : ℝ[X]) (hp : p.degree ≤ k) (hp₀ : p.eval 0 = 1) {c : ℝ}
    (hc : ∀ μ : ℝ, Module.End.HasEigenvalue (L M⁻¹ ∘ₗ L K) μ → |p.eval μ| ≤ c) :
    energyNorm (L M) (L M⁻¹ (b - L K x)) ≤
      c * energyNorm (L M) (L M⁻¹ (b - L K x₀)) := by
  let P := hM.isPreconditioner_toEuclideanLin
  let A := L M⁻¹ ∘ₗ L K
  let T := P.energyEnd A
  have hK' := isSymmetric_toEuclideanLin_iff.mpr hK
  have hT : T.IsSymmetric := by
    intro v w
    obtain ⟨v, rfl⟩ := P.toEnergy.surjective v
    obtain ⟨w, rfl⟩ := P.toEnergy.surjective w
    rw [P.inner_energyEnd_left, P.inner_energyEnd_right, hK']
  have hspec (μ : ℝ) (hμ : Module.End.HasEigenvalue T μ) : ‖p.eval μ‖ ≤ c := by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    obtain ⟨w, rfl⟩ := P.toEnergy.surjective v
    have hw : A w = μ • w := P.toEnergy.injective (by
      rw [map_smul, ← P.energyEnd_apply]
      exact Module.End.mem_eigenspace_iff.mp hv.1)
    have hw₀ : w ≠ 0 := fun h => hv.2 (by rw [h, map_zero])
    exact (Real.norm_eq_abs _).trans_le (hc μ
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hw, hw₀⟩))
  change IsMinResidualIterate T (P.toEnergy (L M⁻¹ b)) (P.toEnergy x₀) k (P.toEnergy x) at hx
  have h := (hx.norm_residual_le_norm_aeval p hp hp₀).trans
    (hT.norm_aeval_apply_le p hspec _)
  rw [stokesEnergy_residual K hM b x, stokesEnergy_residual K hM b x₀] at h
  simpa only [WithEnergy.norm_equiv] using h

/-- **Equation (4.7)** of [elman2014finite]. For nonzero initial weighted residual, the
relative residual is bounded by the spectral minimax infimum for $M^{-1}K$. The supremum
over its finite real eigenvalue set represents the maximum in the source. -/
theorem preconditionedStokesMinRes_minimax {K M : Matrix ι ι ℝ}
    (hK : K.IsHermitian) (hM : M.PosDef) {b x₀ x : V} {k : ℕ}
    (hx : preconditionedStokesMinRes K hM b x₀ k x)
    (hr : 0 < energyNorm (L M) (L M⁻¹ (b - L K x₀))) :
    energyNorm (L M) (L M⁻¹ (b - L K x)) / energyNorm (L M) (L M⁻¹ (b - L K x₀)) ≤
      ⨅ p : {p : ℝ[X] // p.degree ≤ k ∧ p.eval 0 = 1},
        ⨆ μ : {μ : ℝ // Module.End.HasEigenvalue (L M⁻¹ ∘ₗ L K) μ}, |p.1.eval μ.1| := by
  let : Finite {μ : ℝ // Module.End.HasEigenvalue (L M⁻¹ ∘ₗ L K) μ} :=
    Set.finite_coe_iff.mpr (Module.End.finite_hasEigenvalue (L M⁻¹ ∘ₗ L K))
  have : Nonempty {p : ℝ[X] // p.degree ≤ (k : WithBot ℕ) ∧ p.eval 0 = 1} :=
    ⟨⟨1, by simp, by simp⟩⟩
  refine le_ciInf fun p => (div_le_iff₀ hr).2 ?_
  refine preconditionedStokesMinRes_spectralBound hK hM hx p.1 p.2.1 p.2.2 fun μ hμ => ?_
  let u : {μ : ℝ // Module.End.HasEigenvalue (L M⁻¹ ∘ₗ L K) μ} := ⟨μ, hμ⟩
  exact le_ciSup (Set.finite_range (fun v : {μ : ℝ //
    Module.End.HasEigenvalue (L M⁻¹ ∘ₗ L K) μ} => |p.1.eval v.1|)).bddAbove u

/-- A consistent symmetric Stokes system and its squared normal equations have the same
solutions, even when the Stokes matrix has a hydrostatic pressure nullspace. -/
theorem stokesNormalEquations_iff_of_consistent {K : Matrix ι ι ℝ} (hK : K.IsHermitian)
    {b xStar : V} (hStar : L K xStar = b) (x : V) :
    L (K * K) x = L K b ↔ L K x = b := by
  have h : L (K * K) x = L K b ↔ K.IsLeastSquaresSolution b x := by
    rw [isLeastSquaresSolution_iff_normalEquations, hK.eq]
  rw [h]
  constructor
  · intro hmin
    have hh := hmin xStar
    rw [hStar, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at hh
    exact hh
  · intro hx y
    rw [hx, sub_self, norm_zero]
    exact norm_nonneg _

end Minres

end ElmanSilvesterWathen.Chapter04
