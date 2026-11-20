/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Preconditioner.BlockSaddle
import Numlib.DomainDecomposition.Schur

/-!
# Elman, Silvester and Wathen, Section 9.1: General strategies for preconditioning

Section 9.1 of [elman2014finite] studies block preconditioners for the linear systems obtained
from steady Navier–Stokes discretizations. The velocity block $F$ may be nonsymmetric.
The pressure Schur operator is $BF^{-1}B^T+C$. The block identities specialize results from
`Numlib.Preconditioner.BlockSaddle` and `Numlib.LinearAlgebra.Matrix.SchurComplement`.

## Main definitions

* Equations (9.1), (9.2) and (9.10), `ElmanSilvesterWathen.Chapter09.navierStokesSystemMatrix`
  is the stabilized saddle matrix.
* Equation (9.3), `ElmanSilvesterWathen.Chapter09.navierStokesBlockDiagonal` is the block
  diagonal preconditioner.
* Equations (9.6) and (9.11), `ElmanSilvesterWathen.Chapter09.navierStokesSchurComplement`
  is the positive-sign pressure Schur operator.
* Equation (9.7), `ElmanSilvesterWathen.Chapter09.navierStokesBlockTriangular` is the upper
  block triangular preconditioner.

## Main results

* Equation (9.8) and Problem 9.3, `ElmanSilvesterWathen.Chapter09.equation_9_8_spectrum`
  gives the characteristic polynomial of the right-preconditioned matrix.
* Theorem 9.2, `ElmanSilvesterWathen.Chapter09.theorem_9_2` identifies the physical
  iterates of exact diagonal and triangular right-preconditioned GMRES.
* Equation (9.9), `ElmanSilvesterWathen.Chapter09.equation_9_9` characterizes the
  two solves for the triangular preconditioner.
* `ElmanSilvesterWathen.Chapter09.navierStokes_blockLU` gives the exact block factorization.
* `ElmanSilvesterWathen.Chapter09.navierStokes_ideal_rightPreconditioned` gives the unit
  lower triangular matrix obtained with the exact upper factor.

## Proof outline

For Theorem 9.2, the initial residual is supported on the pressure coordinates. The triangular
method reduces to a pressure Krylov iteration. For the diagonal method, the even and odd Krylov
spaces split into a pressure subspace and its image in the velocity coordinates. The two
consecutive spaces give the same optimal pressure residual and admit a zero velocity residual.

## Conventions

* GMRES acts on Euclidean coordinates in exact arithmetic without restarts. A physical iterate
  $x$ corresponds to the preconditioned variable $Mx$.

The comparison of GMRES iterates uses a nonsingular physical coefficient matrix.
For enclosed flow the constant-pressure mode needs to be removed before using this result.

## Not formalized

* Theorem 9.1 and the block diagonal generalized eigenvalue analysis in (9.4)–(9.5).
* The exact-preconditioner GMRES iteration counts following (9.6) and (9.10).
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
