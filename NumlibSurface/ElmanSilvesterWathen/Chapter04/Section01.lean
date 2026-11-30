/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Numlib.LinearAlgebra.Eigenspace.Inertia
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Convergence.GMRES.BlockBound
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Convergence.Polynomial
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Lanczos
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Preconditioned
import Numlib.LinearAlgebra.Matrix.LeastSquares
import Numlib.LinearAlgebra.Matrix.SaddlePoint.DirectFactorization
import Numlib.NumericalAnalysis.LinearAlgebra.Stationary.SaddleUzawa

/-!
# Elman, Silvester and Wathen, Section 4.1: The preconditioned MINRES method

The Stokes saddle matrix has a symmetric block factorization. MINRES for this system minimizes the
Euclidean residual norm or, with positive-definite preconditioning, the inverse-preconditioner
residual norm [elman2014finite]. Exact Uzawa iteration can be expressed as a Richardson step on the
pressure Schur complement.

## Main definitions

* `ElmanSilvesterWathen.Chapter04.discreteStokesMatrix`: the velocity–pressure matrix.
* `ElmanSilvesterWathen.Chapter04.preconditionedStokesMinRes`: the preconditioned minimum-residual
  condition in the preconditioner inner product.
* `ElmanSilvesterWathen.Chapter04.algorithm_4_1`: the weighted MINRES short recurrence.
* `ElmanSilvesterWathen.Chapter04.stokesUzawaStep`: the velocity solve and pressure correction.

## Main results

* `ElmanSilvesterWathen.Chapter04.stokesMinRes_polynomial`: the residual polynomial minimizes the
  residual norm among normalized polynomials of the given degree.
* `ElmanSilvesterWathen.Chapter04.preconditionedStokesMinRes_iff`: the search space and weighted
  residual minimization in the physical coordinates.
* `ElmanSilvesterWathen.Chapter04.algorithm_4_1_factored`: the split-coordinate recurrence.
* `ElmanSilvesterWathen.Chapter04.algorithm_4_1_left`: the left-preconditioned recurrence.
* `ElmanSilvesterWathen.Chapter04.preconditionedStokesMinRes_correct`: weighted minimization and the
  recurrence residual norm, including terminal QR breakdown.
* `ElmanSilvesterWathen.Chapter04.stokesUzawaStep_snd`: the pressure step is Richardson iteration on
  the pressure Schur complement.

## Implementation notes

* `Chapter04.StokesMinresInertia` gives the exact block sign counts and the nonzero-spectrum MINRES
  bound for consistent systems.

## Not formalized

* Algorithm 4.1 is treated in exact arithmetic. Floating-point tolerances and stability are open.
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

/-! ### The short recurrence in Algorithms 2.4 and 4.1 -/

namespace StokesMinres

/-- A stopping event in the exact-arithmetic recurrence. A zero Lanczos
remainder can occur on a successfully completed QR step. -/
inductive StopReason
  | initialResidualZero
  | lanczosEnd
  | zeroQRPivot
  deriving DecidableEq

/-- At the start of source step $j$, the state stores the two raw Lanczos
vectors, the current solve $z_j$, the two update directions, and the previous
two rotations. The iterate is $x_{j-1}$ and `eta` precedes rotation $j$. -/
structure State (E : Type*) where
  prevV : E
  v : E
  z : E
  prevW : E
  w : E
  x : E
  prevGamma : ℝ
  gamma : ℝ
  prevC : ℝ
  c : ℝ
  prevS : ℝ
  s : ℝ
  eta : ℝ
  stop : Option StopReason

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The inverse-preconditioner norm, implemented by a single preconditioner
application. The expression is a norm when the inverse is positive definite. -/
noncomputable def inverseNorm (P : E →ₗ[ℝ] E) (v : E) : ℝ :=
  Real.sqrt (inner ℝ v (P v))

/-- The inverse norm of the identity operator is one. -/
theorem inverseNorm_id (v : E) : inverseNorm LinearMap.id v = ‖v‖ := by
  rw [inverseNorm, LinearMap.id_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The two Givens parameters and the three entries of the upper triangular band. -/
structure QRColumn where
  diagonal : ℝ
  firstSuper : ℝ
  secondSuper : ℝ
  cosine : ℝ
  sine : ℝ

/-- The four scalar formulas $\alpha_0,\ldots,\alpha_3$ in Algorithm 4.1
and the corresponding Givens rotation. -/
noncomputable def qrColumn (prevC c prevS s γ δ γnext : ℝ) : QRColumn :=
  let a₀ := c * δ - prevC * s * γ
  let a₁ := Real.sqrt (a₀ ^ 2 + γnext ^ 2)
  ⟨a₁, s * δ + prevC * c * γ, prevS * γ, a₀ / a₁, γnext / a₁⟩

/-- The raw next Lanczos vector and its preconditioned image, together with
the normalized search vector and the QR column for this step. -/
structure NextColumn (E : Type*) where
  normalizedZ : E
  nextV : E
  nextZ : E
  nextGamma : ℝ
  qr : QRColumn

/-- Compute the Lanczos and QR data for one live step. The first step omits
the previous Lanczos term, since the initialized previous scale is zero. -/
noncomputable def nextColumn (K P : E →ₗ[ℝ] E) (st : State E) : NextColumn E :=
  let z := st.gamma⁻¹ • st.z
  let kz := K z
  let δ := inner ℝ kz z
  let v := kz - (δ / st.gamma) • st.v -
    (if st.prevGamma = 0 then 0 else (st.gamma / st.prevGamma) • st.prevV)
  let zNext := P v
  let γ := Real.sqrt (inner ℝ v zNext)
  ⟨z, v, zNext, γ, qrColumn st.prevC st.c st.prevS st.s st.gamma δ γ⟩

/-- Initialize Algorithm 4.1. A zero initial weighted residual is a terminal
state before any Lanczos normalization. -/
noncomputable def init (K P : E →ₗ[ℝ] E) (b x₀ : E) : State E :=
  let v := b - K x₀
  let z := P v
  let γ := Real.sqrt (inner ℝ v z)
  ⟨0, v, z, 0, 0, x₀, 0, γ, 1, 1, 0, 0, γ,
    if γ = 0 then some .initialResidualZero else none⟩

/-- The solution-direction and iterate updates once the QR pivot is known. -/
noncomputable def finish (st : State E) (col : NextColumn E) : State E :=
  let w := col.qr.diagonal⁻¹ •
    (col.normalizedZ - col.qr.secondSuper • st.prevW - col.qr.firstSuper • st.w)
  ⟨st.v, col.nextV, col.nextZ, st.w, w, st.x + (col.qr.cosine * st.eta) • w,
    st.gamma, col.nextGamma, st.c, col.qr.cosine, st.s, col.qr.sine, -col.qr.sine * st.eta,
    if col.nextGamma = 0 then some .lanczosEnd else none⟩

/-- Advance the recurrence in exact arithmetic. A zero QR pivot preserves
the current iterate and records breakdown. A zero next Lanczos remainder
still permits the current QR update if its pivot is nonzero. Later calls
preserve a stopped state. -/
noncomputable def step (K P : E →ₗ[ℝ] E) (st : State E) : State E :=
  if st.stop ≠ none then st
  else if st.gamma = 0 then { st with stop := some .lanczosEnd }
  else
    let col := nextColumn K P st
    if col.qr.diagonal = 0 then { st with stop := some .zeroQRPivot }
    else finish st col

/-- The state after `k` loop calls. The state is constant after a stopping event. -/
noncomputable def run (K P : E →ₗ[ℝ] E) (b x₀ : E) : ℕ → State E
  | 0 => init K P b x₀
  | k + 1 => step K P (run K P b x₀ k)

/-- The algorithm run at the next index is obtained by applying one step to the current run. -/
theorem run_succ (K P : E →ₗ[ℝ] E) (b x₀ : E) (k : ℕ) :
    run K P b x₀ (k + 1) = step K P (run K P b x₀ k) := rfl

/-- Once the iteration is stopped, its next step leaves the state unchanged. -/
theorem step_of_stopped (K P : E →ₗ[ℝ] E) (st : State E) (h : st.stop ≠ none) :
    step K P st = st := by simp [step, h]

/-- For a live iteration state, one algorithm step follows the specified update rule. -/
theorem step_of_live (K P : E →ₗ[ℝ] E) (st : State E)
    (hs : st.stop = none) (hγ : st.gamma ≠ 0)
    (hρ : (nextColumn K P st).qr.diagonal ≠ 0) :
    step K P st = finish st (nextColumn K P st) := by
  simp [step, hs, hγ, hρ]

/-- The stored preconditioned vector is the exact solve for the current raw
Lanczos vector, even in the stopped state. -/
theorem run_z (K P : E →ₗ[ℝ] E) (b x₀ : E) (k : ℕ) :
    (run K P b x₀ k).z = P (run K P b x₀ k).v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run_succ]
    simp only [step]
    split_ifs <;> first | exact ih | rfl

/-- Apply the change of coordinates `f` to raw Lanczos vectors and `g` to
preconditioned vectors, solution directions and iterates. -/
def State.map (f g : E →ₗ[ℝ] F) (st : State E) : State F :=
  ⟨f st.prevV, f st.v, g st.z, g st.prevW, g st.w, g st.x,
    st.prevGamma, st.gamma, st.prevC, st.c, st.prevS, st.s, st.eta, st.stop⟩

private def NextColumn.map (f g : E →ₗ[ℝ] F) (col : NextColumn E) : NextColumn F :=
  ⟨g col.normalizedZ, f col.nextV, g col.nextZ, col.nextGamma, col.qr⟩

section Transport

variable (K P : E →ₗ[ℝ] E) (K' P' : F →ₗ[ℝ] F) (f g : E →ₗ[ℝ] F)
variable (hK : ∀ x, f (K x) = K' (g x)) (hP : ∀ v, g (P v) = P' (f v))
variable (hinner : ∀ v x, inner ℝ (f v) (g x) = inner ℝ v x)
include hK hP hinner

private theorem init_map (b x₀ : E) :
    (init K P b x₀).map f g = init K' P' (f b) (g x₀) := by
  simp only [init, State.map, map_zero, ← hK, ← map_sub, ← hP, hinner]

private theorem nextColumn_map (st : State E) :
    (nextColumn K P st).map f g = nextColumn K' P' (st.map f g) := by
  simp only [nextColumn, NextColumn.map, State.map, ← map_smul, ← hK, hinner]
  split_ifs <;> simp only [sub_zero, ← map_sub, ← hP, hinner]

omit hK hP hinner in
private theorem finish_map (st : State E) (col : NextColumn E) :
    (finish st col).map f g = finish (st.map f g) (col.map f g) := by
  simp only [finish, NextColumn.map, State.map, map_add, map_sub, map_smul]
  rfl

/-- The short recurrence commutes with a pair of dual changes of coordinates.
The stopping decisions and the QR scalars are unchanged. -/
theorem step_map (st : State E) :
    (step K P st).map f g = step K' P' (st.map f g) := by
  have h := nextColumn_map K P K' P' f g hK hP hinner st
  simp only [step]
  rw [← h]
  have hs : (st.map f g).stop = st.stop := rfl
  have hγ : (st.map f g).gamma = st.gamma := rfl
  have hρ : ((nextColumn K P st).map f g).qr.diagonal =
      (nextColumn K P st).qr.diagonal := rfl
  simp only [hs, hγ, hρ]
  split_ifs <;> first | rfl | exact finish_map f g st _

/-- Mapping an algorithm state commutes with running the iteration. -/
theorem run_map (b x₀ : E) (k : ℕ) :
    (run K P b x₀ k).map f g = run K' P' (f b) (g x₀) k := by
  induction k with
  | zero => exact init_map K P K' P' f g hK hP hinner b x₀
  | succ k ih =>
    rw [run_succ, run_succ, step_map K P K' P' f g hK hP hinner, ih]

end Transport

section CompanionQR

/-- Source rotation indices shifted by one, with the initial dummy rotation. -/
private noncomputable def sourceCos (h : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => givensC h j

private noncomputable def sourceSin (h : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => givensS h j

private noncomputable def sourceScale (h : ℕ → ℕ → ℝ) (β₀ : ℝ) : ℕ → ℝ
  | 0 => β₀
  | j + 1 => h (j + 1) j

private theorem rotate_upper (h : ℕ → ℕ → ℝ) (j k : ℕ) :
    rotated h (j + 1) j k =
      givensC h j * rotated h j j k + givensS h j * rotated h j (j + 1) k := by
  simp only [rotated_succ_apply, eq_self, ite_true, starRingEnd_apply, star_trivial]

private theorem rotate_lower (h : ℕ → ℕ → ℝ) (j k : ℕ) :
    rotated h (j + 1) (j + 1) k =
      -givensS h j * rotated h j j k + givensC h j * rotated h j (j + 1) k := by
  rw [rotated_succ_apply, ite_eq_right (by omega), ite_eq_left rfl]

private theorem rotate_other (h : ℕ → ℕ → ℝ) (j i k : ℕ) (h₁ : i ≠ j) (h₂ : i ≠ j + 1) :
    rotated h (j + 1) i k = rotated h j i k := by
  rw [rotated_succ_apply, ite_eq_right h₁, ite_eq_right h₂]

variable (h : ℕ → ℕ → ℝ) (htri : ∀ i j, i + 1 < j → h i j = 0)
include htri

private theorem rotated_twoAhead (j : ℕ) : rotated h j j (j + 2) = 0 := by
  cases j with
  | zero => exact htri _ _ (by omega)
  | succ j =>
    rw [rotate_lower, rotated_eq_zero_of_add_two_lt h htri j j (j + 1 + 2) (by omega),
      rotated_eq_of_le h j (j + 1) (j + 1 + 2) le_rfl, htri _ _ (by omega)]
    ring

private theorem rotated_oneAhead (j : ℕ) :
    rotated h j j (j + 1) = sourceCos h j * h j (j + 1) := by
  cases j with
  | zero => simp [rotated, sourceCos]
  | succ j =>
    rw [rotate_lower, rotated_twoAhead h htri, rotated_eq_of_le h j (j + 1) (j + 1 + 1) le_rfl]
    simp [sourceCos]

variable (hsym : ∀ i j, h i j = h j i)
include hsym

private theorem rotated_before_pivot (β₀ : ℝ) (j : ℕ) :
    rotated h j j j =
      sourceCos h j * h j j -
        sourceCos h (j - 1) * sourceSin h j * sourceScale h β₀ j := by
  cases j with
  | zero => simp [rotated, sourceCos, sourceSin]
  | succ j =>
    rw [rotate_lower, rotated_oneAhead h htri, rotated_eq_of_le h j (j + 1) (j + 1) le_rfl,
      hsym j (j + 1)]
    simp only [sourceCos, sourceSin, sourceScale, Nat.add_sub_cancel]
    ring

private theorem rotated_first_super (j : ℕ) :
    rotated h (j + 2) j (j + 1) =
      sourceSin h (j + 1) * h (j + 1) (j + 1) +
        sourceCos h j * sourceCos h (j + 1) * h (j + 1) j := by
  rw [rotate_other h (j + 1) j (j + 1) (by omega) (by omega), rotate_upper,
    rotated_oneAhead h htri, rotated_eq_of_le h j (j + 1) (j + 1) le_rfl, hsym j (j + 1)]
  simp only [sourceCos, sourceSin]
  ring

omit hsym in
private theorem rotated_second_super (j : ℕ) :
    rotated h (j + 3) j (j + 2) = sourceSin h (j + 1) * h (j + 1) (j + 2) := by
  rw [rotate_other h (j + 2) j (j + 2) (by omega) (by omega),
    rotate_other h (j + 1) j (j + 2) (by omega) (by omega),
    rotate_upper, rotated_twoAhead h htri, rotated_eq_of_le h j (j + 1) (j + 2) le_rfl]
  simp [sourceSin]

/-- A source QR column computed from the Lanczos coefficients, at the
zero-based column corresponding to source step $j+1$. -/
private noncomputable def sourceQR (h : ℕ → ℕ → ℝ) (β₀ : ℝ) (j : ℕ) : QRColumn :=
  qrColumn (sourceCos h (j - 1)) (sourceCos h j) (sourceSin h (j - 1)) (sourceSin h j)
    (sourceScale h β₀ j) (h j j) (h (j + 1) j)

private theorem sourceQR_diagonal (β₀ : ℝ) (j : ℕ) :
    (sourceQR h β₀ j).diagonal = givensRho h j := by
  simp only [sourceQR, qrColumn, givensRho, rotated_before_pivot h htri hsym β₀,
    rotated_eq_of_le h j (j + 1) j le_rfl, Real.norm_eq_abs, sq_abs]

private theorem sourceQR_cosine (β₀ : ℝ) (j : ℕ) :
    (sourceQR h β₀ j).cosine = givensC h j := by
  change _ / (sourceQR h β₀ j).diagonal = _
  rw [sourceQR_diagonal h htri hsym, givensC, rotated_before_pivot h htri hsym β₀]
  rfl

private theorem sourceQR_sine (β₀ : ℝ) (j : ℕ) :
    (sourceQR h β₀ j).sine = givensS h j := by
  change h (j + 1) j / (sourceQR h β₀ j).diagonal = _
  rw [sourceQR_diagonal h htri hsym, givensS, rotated_eq_of_le h j (j + 1) j le_rfl]
  rfl

omit htri hsym in
private theorem sourceQR_firstSuper (htri : ∀ i j, i + 1 < j → h i j = 0)
    (hsym : ∀ i j, h i j = h j i) (β₀ : ℝ) (j : ℕ) :
    (sourceQR h β₀ (j + 1)).firstSuper = rotated h (j + 2) j (j + 1) := by
  rw [rotated_first_super h htri hsym]
  simp only [sourceQR, qrColumn, sourceScale, Nat.add_sub_cancel]

private theorem sourceQR_secondSuper (β₀ : ℝ) (j : ℕ) :
    (sourceQR h β₀ (j + 2)).secondSuper = rotated h (j + 3) j (j + 2) := by
  rw [rotated_second_super h htri, hsym (j + 1) (j + 2)]
  simp only [sourceQR, qrColumn, sourceScale]
  rfl

end CompanionQR

section CompanionRun

variable (A : E →ₗ[ℝ] E) (r : E)

/-- The unnormalized vectors associated with the companion Arnoldi basis. -/
private noncomputable def arnoldiRaw : ℕ → E
  | 0 => r
  | j + 1 => Arnoldi.w A r j

private noncomputable def arnoldiPrevRaw : ℕ → E
  | 0 => 0
  | j + 1 => arnoldiRaw A r j

private noncomputable def arnoldiPrevScale : ℕ → ℝ
  | 0 => 0
  | j + 1 => sourceScale (Arnoldi.coeff A r) ‖r‖ j

private theorem sourceScale_eq_norm_raw (j : ℕ) :
    sourceScale (Arnoldi.coeff A r) ‖r‖ j = ‖arnoldiRaw A r j‖ := by
  cases j with
  | zero => rfl
  | succ j => exact Arnoldi.coeff_succ_self A r j

private theorem normalized_raw_eq_vec (j : ℕ) :
    (sourceScale (Arnoldi.coeff A r) ‖r‖ j)⁻¹ • arnoldiRaw A r j = Arnoldi.vec A r j := by
  rw [sourceScale_eq_norm_raw]
  cases j with
  | zero =>
    by_cases hr : r = 0
    · have hv : Arnoldi.vec A r 0 = 0 :=
        (Arnoldi.vec_eq_zero_iff_pow_apply_mem A r 0).2 (by simp [hr])
      rw [hv]
      simp [arnoldiRaw, hr]
    · exact (Arnoldi.vec_zero A r hr).symm
  | succ j => exact (Arnoldi.vec_succ_eq A r j).symm

private theorem arnoldi_raw_succ (hA : A.IsSymmetric) (j : ℕ) :
    let h := Arnoldi.coeff A r
    let γ := sourceScale h ‖r‖ j
    arnoldiRaw A r (j + 1) = A (Arnoldi.vec A r j) -
        (h j j / γ) • arnoldiRaw A r j -
        (if arnoldiPrevScale A r j = 0 then 0
          else (γ / arnoldiPrevScale A r j) • arnoldiPrevRaw A r j) := by
  intro h γ
  have hdiag : (h j j / γ) • arnoldiRaw A r j = h j j • Arnoldi.vec A r j := by
    rw [← normalized_raw_eq_vec A r j, smul_smul]
    rfl
  rw [hdiag]
  cases j with
  | zero =>
    simp [arnoldiRaw, arnoldiPrevScale, Arnoldi.w, h]
  | succ j =>
    change Arnoldi.w A r (j + 1) = _
    rw [Lanczos.w_succ_eq r hA, Lanczos.coe_alpha r hA]
    congr 1
    change Lanczos.beta A r j • Arnoldi.vec A r j = _
    rw [← normalized_raw_eq_vec A r j]
    have hβ : Lanczos.beta A r j = γ := Lanczos.coe_beta A r j
    rw [hβ]
    change _ = if sourceScale (Arnoldi.coeff A r) ‖r‖ j = 0 then 0 else _
    split_ifs with hz
    · simp [hz]
    · rw [smul_smul]
      rfl

/-- The two initialized update directions are zero. Subsequent directions
are the banded triangular column solves in source order. -/
private noncomputable def arnoldiDirection : ℕ → E
  | 0 => 0
  | 1 => 0
  | j + 2 =>
    let col := sourceQR (Arnoldi.coeff A r) ‖r‖ j
    col.diagonal⁻¹ • (Arnoldi.vec A r j -
      col.secondSuper • arnoldiDirection j - col.firstSuper • arnoldiDirection (j + 1))

private noncomputable def companionState (x₀ : E) (j : ℕ) : State E :=
  let h := Arnoldi.coeff A r
  let γ := sourceScale h ‖r‖ j
  ⟨arnoldiPrevRaw A r j, arnoldiRaw A r j, arnoldiRaw A r j,
    arnoldiDirection A r j, arnoldiDirection A r (j + 1),
    x₀ + ∑ i ∈ Finset.range j, gvec h (‖r‖ : ℝ) i • arnoldiDirection A r (i + 2),
    arnoldiPrevScale A r j, γ, sourceCos h (j - 1), sourceCos h j,
    sourceSin h (j - 1), sourceSin h j, Krylov.gamma h (‖r‖ : ℝ) j,
    if γ = 0 then
      (if j = 0 then some .initialResidualZero else some .lanczosEnd)
    else none⟩

private theorem companion_nextColumn (hA : A.IsSymmetric) (x₀ : E) (j : ℕ) :
    nextColumn A LinearMap.id (companionState A r x₀ j) =
      ⟨Arnoldi.vec A r j, arnoldiRaw A r (j + 1), arnoldiRaw A r (j + 1),
        sourceScale (Arnoldi.coeff A r) ‖r‖ (j + 1), sourceQR (Arnoldi.coeff A r) ‖r‖ j⟩ := by
  have hn :
      Real.sqrt (inner ℝ (arnoldiRaw A r (j + 1)) (arnoldiRaw A r (j + 1))) =
        sourceScale (Arnoldi.coeff A r) ‖r‖ (j + 1) := by
    rw [sourceScale_eq_norm_raw, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hd : inner ℝ (A (Arnoldi.vec A r j)) (Arnoldi.vec A r j) = Arnoldi.coeff A r j j :=
    real_inner_comm _ _
  have hw := arnoldi_raw_succ A r hA j
  dsimp only at hw
  simp only [nextColumn, companionState, normalized_raw_eq_vec, hd, LinearMap.id_apply, sourceQR]
  let build (v : E) : NextColumn E :=
    let h := Arnoldi.coeff A r
    let γ := Real.sqrt (inner ℝ v v)
    ⟨Arnoldi.vec A r j, v, v, γ,
      qrColumn (sourceCos h (j - 1)) (sourceCos h j) (sourceSin h (j - 1)) (sourceSin h j)
        (sourceScale h ‖r‖ j) (h j j) γ⟩
  refine (congrArg build hw.symm).trans ?_
  dsimp only [build]
  rw [hn]
  rfl

private theorem companion_finish (hA : A.IsSymmetric) (x₀ : E) (j : ℕ) :
    finish (companionState A r x₀ j) (nextColumn A LinearMap.id (companionState A r x₀ j)) =
      companionState A r x₀ (j + 1) := by
  let h := Arnoldi.coeff A r
  have htri (i k : ℕ) (hi : i + 1 < k) : h i k = 0 :=
    Arnoldi.coeff_eq_zero_of_isSymmetric hA r hi
  have hsym (i k : ℕ) : h i k = h k i := by
    simpa only [starRingEnd_apply, star_trivial] using Arnoldi.coeff_conj_of_isSymmetric hA r i k
  rw [companion_nextColumn A r hA]
  simp only [finish, companionState, arnoldiPrevRaw, arnoldiPrevScale, Nat.add_sub_cancel,
    Nat.succ_ne_zero, Finset.sum_range_succ, ← add_assoc, gamma_succ]
  change _ = _
  have hc := sourceQR_cosine h htri hsym ‖r‖ j
  have hs := sourceQR_sine h htri hsym ‖r‖ j
  change _ at hc hs
  rw [hc, hs]
  simp only [gvec, sourceCos, sourceSin, starRingEnd_apply, star_trivial]
  rfl

private theorem arnoldi_scale_ne_zero_of_lt [FiniteDimensional ℝ E] {j : ℕ}
    (hj : j < grade A r) : sourceScale (Arnoldi.coeff A r) ‖r‖ j ≠ 0 := by
  intro hz
  have hv := Arnoldi.norm_vec_eq_one_of_lt_grade A r hj
  rw [← normalized_raw_eq_vec A r j, hz, _root_.inv_zero, zero_smul, norm_zero] at hv
  exact zero_ne_one hv

private theorem run_id_eq_companion [FiniteDimensional ℝ E] (hA : A.IsSymmetric)
    (b x₀ : E) (j : ℕ) (hj : j ≤ grade A (b - A x₀))
    (hρ : ∀ i < j, givensRho (Arnoldi.coeff A (b - A x₀)) i ≠ 0) :
    run A LinearMap.id b x₀ j = companionState A (b - A x₀) x₀ j := by
  let r := b - A x₀
  let h := Arnoldi.coeff A r
  have htri (i k : ℕ) (hi : i + 1 < k) : h i k = 0 :=
    Arnoldi.coeff_eq_zero_of_isSymmetric hA r hi
  have hsym (i k : ℕ) : h i k = h k i := by
    simpa only [starRingEnd_apply, star_trivial] using Arnoldi.coeff_conj_of_isSymmetric hA r i k
  induction j with
  | zero =>
    simp only [run, init, LinearMap.id_coe, id_eq, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_real_eq_id, Real.sqrt_sq (norm_nonneg _), norm_eq_zero,
      companionState, arnoldiPrevRaw, arnoldiRaw, arnoldiDirection, Finset.range_zero,
      Finset.sum_empty, add_zero, arnoldiPrevScale, sourceScale, sourceCos, zero_tsub,
      sourceSin, gamma, ↓reduceIte, State.mk.injEq, true_and]
    exact congrArg (fun t : ℝ => if t = 0 then some StopReason.initialResidualZero else none)
      (inverseNorm_id (b - A x₀))
  | succ j ih =>
    have hj' : j < grade A r := hj
    have hγ := arnoldi_scale_ne_zero_of_lt A r hj'
    have hlive : (companionState A r x₀ j).stop = none := by simp [companionState, hγ]
    have hpivot : (nextColumn A LinearMap.id (companionState A r x₀ j)).qr.diagonal ≠ 0 := by
      rw [companion_nextColumn A r hA, sourceQR_diagonal h htri hsym]
      exact hρ j (by omega)
    rw [run_succ, ih (by omega) (fun i hi => hρ i (by omega)),
      step_of_live A LinearMap.id _ hlive hγ hpivot, companion_finish A r hA]

private theorem direction_pivot (j : ℕ)
    (hρ : givensRho (Arnoldi.coeff A r) j ≠ 0)
    (hA : A.IsSymmetric) :
    givensRho (Arnoldi.coeff A r) j • arnoldiDirection A r (j + 2) =
      Arnoldi.vec A r j -
        (sourceQR (Arnoldi.coeff A r) ‖r‖ j).secondSuper • arnoldiDirection A r j -
        (sourceQR (Arnoldi.coeff A r) ‖r‖ j).firstSuper • arnoldiDirection A r (j + 1) := by
  rw [arnoldiDirection, sourceQR_diagonal (Arnoldi.coeff A r)
    (fun i k hi => Arnoldi.coeff_eq_zero_of_isSymmetric hA r hi)
    (fun i k => by simpa using Arnoldi.coeff_conj_of_isSymmetric hA r i k),
    smul_inv_smul₀ hρ]

private theorem direction_column_own (hA : A.IsSymmetric) (j : ℕ)
    (hρ : givensRho (Arnoldi.coeff A r) j ≠ 0) :
    ∑ i ∈ Finset.range (j + 1), rotated (Arnoldi.coeff A r) (j + 1) i j •
      arnoldiDirection A r (i + 2) = Arnoldi.vec A r j := by
  let h := Arnoldi.coeff A r
  have htri (i k : ℕ) (hi : i + 1 < k) : h i k = 0 :=
    Arnoldi.coeff_eq_zero_of_isSymmetric hA r hi
  have hsym (i k : ℕ) : h i k = h k i := by
    simpa using Arnoldi.coeff_conj_of_isSymmetric hA r i k
  change ∑ i ∈ Finset.range (j + 1), rotated h (j + 1) i j •
    arnoldiDirection A r (i + 2) = _
  have hp := direction_pivot A r j hρ hA
  change givensRho h j • _ = _ at hp
  rw [Finset.sum_range_succ, rotated_succ_self]
  change _ + (givensRho h j : ℝ) • _ = _
  rw [hp]
  rcases j with _ | j
  · simp [arnoldiDirection]
  rcases j with _ | j
  · rw [Finset.sum_range_succ, ← sourceQR_firstSuper h htri hsym ‖r‖ 0]
    simp only [Finset.sum_range_zero, zero_add, show arnoldiDirection A r 1 = 0 from rfl,
      smul_zero, sub_zero]
    abel
  · have hz : ∑ i ∈ Finset.range j, rotated h (j + 3) i (j + 2) •
        arnoldiDirection A r (i + 2) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [rotated_eq_zero_of_add_two_lt h htri _ _ _
          (by have := Finset.mem_range.mp hi; omega), zero_smul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hz, zero_add,
      ← sourceQR_secondSuper h htri hsym ‖r‖ j,
      ← sourceQR_firstSuper h htri hsym ‖r‖ (j + 1)]
    abel

private theorem direction_column (hA : A.IsSymmetric) {m j : ℕ} (hj : j < m)
    (hρ : givensRho (Arnoldi.coeff A r) j ≠ 0) :
    ∑ i ∈ Finset.range m, rotated (Arnoldi.coeff A r) m i j •
      arnoldiDirection A r (i + 2) = Arnoldi.vec A r j := by
  let h := Arnoldi.coeff A r
  have hh : Matrix.IsUpperHessenberg (n := ℕ) h := Arnoldi.isUpperHessenberg_coeff A r
  change ∑ i ∈ Finset.range m, rotated h m i j • arnoldiDirection A r (i + 2) = _
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with he | hl
    · subst j
      exact direction_column_own A r hA m hρ
    · rw [Finset.sum_range_succ, rotated_eq_zero_of_lt h hh (m + 1) m j (by omega) hl,
        zero_smul, add_zero]
      calc
        _ = ∑ i ∈ Finset.range m, rotated h m i j • arnoldiDirection A r (i + 2) :=
          Finset.sum_congr rfl fun i _ => by rw [rotated_succ_eq_of_lt h hh m j hl i]
        _ = _ := ih hl

/-- The unweighted source recurrence computes the companion's minimal-residual
iterate and its residual norm through every completed, nonzero-pivot QR step. -/
theorem run_id_correct [FiniteDimensional ℝ E] (hA : A.IsSymmetric)
    (b x₀ : E) (m : ℕ) (hm : m ≤ grade A (b - A x₀))
    (hρ : ∀ j < m, givensRho (Arnoldi.coeff A (b - A x₀)) j ≠ 0) :
    IsMinResidualIterate A b x₀ m (run A LinearMap.id b x₀ m).x ∧
      |(run A LinearMap.id b x₀ m).eta| = ‖b - A (run A LinearMap.id b x₀ m).x‖ := by
  let r := b - A x₀
  let h := Arnoldi.coeff A r
  obtain ⟨x, hx⟩ := exists_isMinResidualIterate A b x₀ m
  obtain ⟨y, hy, hxy⟩ := hx.exists_mulVec_rotated_eq hm
  rw [run_id_eq_companion A hA b x₀ m hm hρ]
  have hsum (j : Fin m) : ∑ i : Fin m, rotated h m i j •
      arnoldiDirection A r (i + 2) = Arnoldi.vec A r j := by
    rw [Fin.sum_univ_eq_sum_range (fun i => rotated h m i j • arnoldiDirection A r (i + 2))]
    exact direction_column A r hA j.isLt (hρ j j.isLt)
  have he : (companionState A r x₀ m).x = x := by
    change x₀ + ∑ i ∈ Finset.range m, gvec h (‖r‖ : ℝ) i •
      arnoldiDirection A r (i + 2) = x
    rw [hxy, ← Fin.sum_univ_eq_sum_range]
    congr 1
    calc
      _ = ∑ i : Fin m, (∑ j : Fin m, rotated h m i j * y j) •
          arnoldiDirection A r (i + 2) :=
        Finset.sum_congr rfl fun i _ => by
          have hi : (∑ j : Fin m, rotated h m i j * y j) = gvec h (‖r‖ : ℝ) i :=
            congrFun hy i
          rw [hi]
      _ = ∑ j : Fin m, y j • (∑ i : Fin m, rotated h m i j • arnoldiDirection A r (i + 2)) := by
        simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i _ => by rw [mul_comm]
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [hsum]
  rw [he]
  refine ⟨hx, ?_⟩
  change |Krylov.gamma h (‖r‖ : ℝ) m| = ‖b - A x‖
  rw [hx.norm_residual_eq_norm_gamma_of_givensRho_ne_zero hm hρ, Real.norm_eq_abs]
  rfl

private theorem run_eq_of_stopped (A P : E →ₗ[ℝ] E) (b x₀ : E) {m n : ℕ}
    (hmn : m ≤ n) (hs : (run A P b x₀ m).stop ≠ none) :
    run A P b x₀ n = run A P b x₀ m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [run_succ, ih, step_of_stopped _ _ _ hs]

/-- At a singular final QR pivot, no direction is added. The preceding iterate
is already minimal on the enlarged Krylov space, and its residual is unchanged. -/
theorem run_id_correct_at_zeroQRPivot [FiniteDimensional ℝ E] (hA : A.IsSymmetric)
    (b x₀ : E) (m : ℕ) (hm : m + 1 = grade A (b - A x₀))
    (hp : givensRho (Arnoldi.coeff A (b - A x₀)) m = 0) :
    (run A LinearMap.id b x₀ (m + 1)).stop = some .zeroQRPivot ∧
    IsMinResidualIterate A b x₀ (m + 1) (run A LinearMap.id b x₀ (m + 1)).x ∧
      |(run A LinearMap.id b x₀ (m + 1)).eta| =
        ‖b - A (run A LinearMap.id b x₀ (m + 1)).x‖ := by
  let r := b - A x₀
  let h := Arnoldi.coeff A r
  have hρ : ∀ j < m, givensRho h j ≠ 0 := fun j hj =>
    givensRho_arnoldi_ne_zero (A := A) (b := b) (x₀ := x₀) (by omega)
  have hstate := run_id_eq_companion A hA b x₀ m (by omega) hρ
  have hprev := run_id_correct A hA b x₀ m (by omega) hρ
  have hml : m < grade A r := show m < grade A (b - A x₀) by omega
  have hn := arnoldi_scale_ne_zero_of_lt A r hml
  have hg : (run A LinearMap.id b x₀ m).gamma ≠ 0 := by
    rw [hstate]
    exact hn
  have hlive : (run A LinearMap.id b x₀ m).stop = none := by
    rw [hstate]
    exact ite_eq_right hn
  have hpivot : (nextColumn A LinearMap.id (run A LinearMap.id b x₀ m)).qr.diagonal = 0 := by
    rw [hstate, companion_nextColumn A r hA, sourceQR_diagonal h
      (fun i k hi => Arnoldi.coeff_eq_zero_of_isSymmetric hA r hi)
      (fun i k => by simpa using Arnoldi.coeff_conj_of_isSymmetric hA r i k)]
    exact hp
  have hstop : run A LinearMap.id b x₀ (m + 1) =
      { run A LinearMap.id b x₀ m with stop := some .zeroQRPivot } := by
    rw [run_succ]
    simp [step, hlive, hg, hpivot]
  rw [hstop]
  refine ⟨rfl, ⟨subspace_mono A r (Nat.le_succ m) hprev.1.mem, ?_⟩, hprev.2⟩
  intro z hz
  obtain ⟨y, hy⟩ := (mem_subspace_iff_exists_coeffs A r (m + 1) _).mp hz
  have hze : z = x₀ + ∑ j, y j • Arnoldi.vec A r j := by rw [← hy]; abel
  have hnorm := norm_residual_eq_norm_firstVec_sub_mulVec (A := A) (b := b) (x₀ := x₀) hm.le y
  rw [← hze, Arnoldi.hessenberg_eq] at hnorm
  have hs := norm_sq_firstVec_sub_mulVec_eq_of_breakdown h
    (Arnoldi.isUpperHessenberg_coeff A r) hρ hp (‖r‖ : ℝ) y
  have hs' := (congrArg (fun t : ℝ => t ^ 2) hnorm).trans hs
  have he : ‖b - A (run A LinearMap.id b x₀ m).x‖ = ‖Krylov.gamma h (‖r‖ : ℝ) m‖ := by
    rw [← hprev.2, hstate, Real.norm_eq_abs]
    rfl
  rw [he]
  nlinarith only [hs', norm_nonneg (Krylov.gamma h (‖r‖ : ℝ) m), norm_nonneg (b - A z),
    sq_nonneg ‖(WithLp.toLp 2 ((fun i : Fin (m + 1) => gvec h (‖r‖ : ℝ) (i : ℕ)) -
          (hessenbergSqOf (rotated h (m + 1)) (m + 1)).mulVec y) :
            EuclideanSpace ℝ (Fin (m + 1)))‖]

/-- The source recurrence with terminal-state handling is a minimal-residual
iteration for all step indices, including after either terminal breakdown. -/
theorem run_id_correct_all [FiniteDimensional ℝ E] (hA : A.IsSymmetric)
    (b x₀ : E) (m : ℕ) :
    IsMinResidualIterate A b x₀ m (run A LinearMap.id b x₀ m).x ∧
      |(run A LinearMap.id b x₀ m).eta| = ‖b - A (run A LinearMap.id b x₀ m).x‖ := by
  let r := b - A x₀
  let g := grade A r
  let h := Arnoldi.coeff A r
  rcases lt_or_ge m g with hmg | hgm
  · change m < grade A (b - A x₀) at hmg
    exact run_id_correct A hA b x₀ m hmg.le
      (fun j hj => givensRho_arnoldi_ne_zero (by omega))
  suffices hg : (run A LinearMap.id b x₀ g).stop ≠ none ∧
      IsMinResidualIterate A b x₀ g (run A LinearMap.id b x₀ g).x ∧
      |(run A LinearMap.id b x₀ g).eta| = ‖b - A (run A LinearMap.id b x₀ g).x‖ by
    rw [run_eq_of_stopped A LinearMap.id b x₀ hgm hg.1]
    refine ⟨?_, hg.2.2⟩
    change IsMinResidual A b x₀ (subspace A r m) _
    rw [subspace_eq_of_grade_le A r hgm]
    exact hg.2.1
  rcases Nat.eq_zero_or_pos g with hg | hg
  · have hr : r = 0 := (grade_eq_zero_iff A r).mp hg |>.resolve_right
      (fun hfinite => hfinite inferInstance)
    rw [hg]
    have h0 : (run A LinearMap.id b x₀ 0).stop = some .initialResidualZero := by
      change (init A LinearMap.id b x₀).stop = _
      simp [init, show b - A x₀ = 0 from hr]
    exact ⟨by rw [h0]; simp, run_id_correct A hA b x₀ 0 (Nat.zero_le _) (by omega)⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  have hj' : j + 1 = grade A r := hj.symm
  by_cases hp : givensRho h j = 0
  · obtain ⟨hs, hc⟩ := run_id_correct_at_zeroQRPivot A hA b x₀ j hj' hp
    rw [hj]
    exact ⟨by rw [hs]; simp, hc⟩
  have hρ (i : ℕ) (hi : i < g) : givensRho h i ≠ 0 := by
    rcases eq_or_ne i j with rfl | hij
    · exact hp
    · change i < grade A (b - A x₀) at hi
      change j + 1 = grade A (b - A x₀) at hj'
      exact givensRho_arnoldi_ne_zero (A := A) (b := b) (x₀ := x₀) (by omega)
  refine ⟨?_, run_id_correct A hA b x₀ g le_rfl hρ⟩
  rw [run_id_eq_companion A hA b x₀ g le_rfl hρ]
  have hz : sourceScale h ‖r‖ g = 0 := by
    rw [hj]
    exact (Arnoldi.coeff_succ_self_eq_zero_iff A r j).2 hj'.ge
  have hs : (companionState A r x₀ g).stop = some .lanczosEnd := by
    change (if sourceScale h ‖r‖ g = 0 then
      (if g = 0 then some StopReason.initialResidualZero else some StopReason.lanczosEnd)
      else none) = _
    exact (ite_eq_left hz).trans (ite_eq_right hg.ne')
  rw [hs]
  simp

end CompanionRun

end StokesMinres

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

/-- **Algorithm 4.1** of [elman2014finite], with a single iterate name.
The implementation uses $K$ and the action of $M^{-1}$. The split factor
occurs only in the coordinate-equivalence theorem. -/
noncomputable def algorithm_4_1 (K M : Matrix ι ι ℝ) (b x₀ : V) (k : ℕ) :
    StokesMinres.State V :=
  StokesMinres.run (L K) (L M⁻¹) b x₀ k

/-- The preconditioner application in Algorithm 4.1 solves $Mz=v$. -/
theorem algorithm_4_1_solve (K : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (b x₀ : V) (k : ℕ) :
    L M (algorithm_4_1 K M b x₀ k).z = (algorithm_4_1 K M b x₀ k).v := by
  unfold algorithm_4_1
  rw [StokesMinres.run_z]
  exact toEuclideanLin_mul_nonsing_inv_apply hM.isUnit _

/-- The normalization scalar used by Algorithm 4.1 equals the $M$-norm of
the left-preconditioned vector. -/
theorem algorithm_4_1_inverseNorm {M : Matrix ι ι ℝ} (hM : M.PosDef) (r : V) :
    StokesMinres.inverseNorm (L M⁻¹) r = energyNorm (L M) (L M⁻¹ r) := by
  have h := hM.isPreconditioner_toEuclideanLin.norm_toEnergy_inv_sq r
  rw [WithEnergy.norm_equiv] at h
  change energyNorm (L M) (L M⁻¹ r) ^ 2 = inner ℝ r (L M⁻¹ r) at h
  rw [StokesMinres.inverseNorm, ← h, Real.sqrt_sq (energyNorm_nonneg _ _)]

/-- The inverse-weighted norm used by the short recurrence equals the
Euclidean residual norm in the split coordinates. -/
theorem algorithm_4_1_inverseNorm_factored {M H : Matrix ι ι ℝ}
    (hM : M.PosDef) (hfac : M = H * Hᵀ) (r : V) :
    StokesMinres.inverseNorm (L M⁻¹) r = ‖L H⁻¹ r‖ :=
  (algorithm_4_1_inverseNorm hM r).trans (stokesMinRes_factored_residualNorm hM hfac r).symm

/-- The initial zero-residual event is equivalent to solving the original system. -/
theorem algorithm_4_1_initialResidualZero_iff (K : Matrix ι ι ℝ) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (b x₀ : V) :
    (algorithm_4_1 K M b x₀ 0).stop = some .initialResidualZero ↔ L K x₀ = b := by
  let P := hM.isPreconditioner_toEuclideanLin
  have he : StokesMinres.inverseNorm (L M⁻¹) (b - L K x₀) = 0 ↔ L K x₀ = b := by
    rw [algorithm_4_1_inverseNorm hM]
    change ‖P.toEnergy (L M⁻¹ (b - L K x₀))‖ = 0 ↔ _
    rw [norm_eq_zero]
    constructor
    · intro h
      have h₁ := P.toEnergy.injective (h.trans (map_zero _).symm)
      have h₂ := (Function.LeftInverse.injective
        (toEuclideanLin_mul_nonsing_inv_apply hM.isUnit)) (h₁.trans (map_zero _).symm)
      exact (sub_eq_zero.mp h₂).symm
    · intro h
      simp [h]
  change (if StokesMinres.inverseNorm (L M⁻¹) (b - L K x₀) = 0
    then some StokesMinres.StopReason.initialResidualZero else none) = _ ↔ _
  simp [he]

/-- Transporting raw vectors by $H^{-1}$ and all solution-coordinate
vectors by $H^T$ gives exactly the unpreconditioned Algorithm 2.4 recurrence
for the split system. The companion recurrence uses identity preconditioning,
so its stored raw and preconditioned vectors coincide. -/
theorem algorithm_4_1_factored (K : Matrix ι ι ℝ) {M H : Matrix ι ι ℝ}
    (hH : IsUnit H) (hfac : M = H * Hᵀ) (b x₀ : V) (k : ℕ) :
    (algorithm_4_1 K M b x₀ k).map (L H⁻¹) (L Hᵀ) =
      StokesMinres.run (L (H⁻¹ * K * Hᵀ⁻¹)) LinearMap.id (L H⁻¹ b) (L Hᵀ x₀) k := by
  have hHt := (isUnit_transpose H).2 hH
  apply StokesMinres.run_map
  · intro x
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, Matrix.mul_assoc
      (H⁻¹ * K), nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hHt), Matrix.mul_one]
  · intro r
    rw [LinearMap.id_apply, ← toEuclideanLin_mul_apply, hfac, Matrix.mul_inv_rev,
      mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hHt)]
  · intro r x
    rw [← conjTranspose_eq_transpose_of_trivial,
      toEuclideanLin_conjTranspose_inner_right,
      toEuclideanLin_mul_nonsing_inv_apply hH]

/-- The same run in the $M$-inner product is ordinary MINRES on the left
operator $M^{-1}K$. This agrees with split coordinates, including every
Lanczos scale, QR scalar, and stopping decision. -/
theorem algorithm_4_1_left (K : Matrix ι ι ℝ) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (b x₀ : V) (k : ℕ) :
    let P := hM.isPreconditioner_toEuclideanLin
    (algorithm_4_1 K M b x₀ k).map (P.toEnergy.toLinearMap ∘ₗ L M⁻¹) P.toEnergy.toLinearMap =
      StokesMinres.run (P.energyEnd (L M⁻¹ ∘ₗ L K)) LinearMap.id
        (P.toEnergy (L M⁻¹ b)) (P.toEnergy x₀) k := by
  intro P
  apply StokesMinres.run_map
  · intro x
    exact (P.energyEnd_apply (L M⁻¹ ∘ₗ L K) x).symm
  · intro v
    rfl
  · intro v x
    change inner ℝ (P.toEnergy (L M⁻¹ v)) (P.toEnergy x) = inner ℝ v x
    calc
      _ = inner ℝ (P.toEnergy x) (P.toEnergy (L M⁻¹ v)) := real_inner_comm _ _
      _ = inner ℝ x v := P.inner_toEnergy_inv x v
      _ = _ := real_inner_comm _ _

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

/-- Algorithm 4.1 realizes the weighted minimum-residual iterate and the
absolute value of its recurrence scalar is the weighted residual norm.
The recurrence stays at a minimizing iterate after termination, including
after a singular final QR pivot. The proof works in the left-preconditioned
inner product and requires only a symmetric system and an SPD preconditioner. -/
theorem preconditionedStokesMinRes_correct {K M : Matrix ι ι ℝ}
    (hK : K.IsHermitian) (hM : M.PosDef) (b x₀ : V) (k : ℕ) :
    preconditionedStokesMinRes K hM b x₀ k (algorithm_4_1 K M b x₀ k).x ∧
      |(algorithm_4_1 K M b x₀ k).eta| =
        StokesMinres.inverseNorm (L M⁻¹) (b - L K (algorithm_4_1 K M b x₀ k).x) := by
  let P := hM.isPreconditioner_toEuclideanLin
  let T := P.energyEnd (L M⁻¹ ∘ₗ L K)
  let st := algorithm_4_1 K M b x₀ k
  have hK' := isSymmetric_toEuclideanLin_iff.mpr hK
  have hT : T.IsSymmetric := by
    intro v w
    obtain ⟨v, rfl⟩ := P.toEnergy.surjective v
    obtain ⟨w, rfl⟩ := P.toEnergy.surjective w
    rw [P.inner_energyEnd_left, P.inner_energyEnd_right, hK']
  have hres (x : V) :
      P.toEnergy (L M⁻¹ b) - T (P.toEnergy x) = P.toEnergy (L M⁻¹ (b - L K x)) :=
    stokesEnergy_residual K hM b x
  have h := StokesMinres.run_id_correct_all T hT (P.toEnergy (L M⁻¹ b)) (P.toEnergy x₀) k
  have hmap := algorithm_4_1_left K hM b x₀ k
  change st.map _ _ =
    StokesMinres.run T LinearMap.id (P.toEnergy (L M⁻¹ b)) (P.toEnergy x₀) k at hmap
  rw [← hmap] at h
  refine ⟨h.1, ?_⟩
  change |st.eta| = _
  have heta : |st.eta| = ‖P.toEnergy (L M⁻¹ b) - T (P.toEnergy st.x)‖ := h.2
  rw [heta, hres, algorithm_4_1_inverseNorm hM, ← WithEnergy.norm_equiv]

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
