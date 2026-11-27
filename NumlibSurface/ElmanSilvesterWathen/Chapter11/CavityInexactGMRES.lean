/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Sylvester
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityNodalLSC

/-!
# Inexact right-preconditioned GMRES on a fitted cavity mesh

The fixed linear block solves act in the triangular order of (11.30).
The reference matrix is the full thermofluid system with exact-block
diagonal-mass LSC, including the buoyancy correction. A normalized
pressure-block residual polynomial gives a fixed-mesh contraction under explicit
Euclidean operator residual tolerances.

## Deviations from the source

* **Sections 9.4 and 11.3** (reading). The estimates are for a fixed linear
  preconditioner on one linearized system. The forcing condition for the
  outer nonlinear step and the iteration counts of Figure 11.11 have
  separate scopes.
-/

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator Polynomial

namespace ElmanSilvesterWathen.Chapter11

noncomputable section

set_option backward.isDefEq.respectTransparency false

section PolynomialContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem matrix_norm_one_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  rw [cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

private theorem norm_matrix_pow_le {A : Matrix ι ι ℝ} {M : ℝ}
    (hA : ‖A‖ ≤ M) (j : ℕ) : ‖A ^ j‖ ≤ max 1 M ^ j := by
  cases j with
  | zero => simpa only [pow_zero] using (matrix_norm_one_le (ι := ι))
  | succ j =>
    exact (norm_pow_le' _ (Nat.succ_pos _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hA.trans (le_max_right _ _)) _)

private theorem norm_matrix_pow_sub_le (A A' : Matrix ι ι ℝ)
    {M : ℝ} (hM : 1 ≤ M) (hA : ‖A‖ ≤ M) (hA' : ‖A'‖ ≤ M) (j : ℕ) :
    ‖A' ^ j - A ^ j‖ ≤ (j : ℝ) * M ^ j * ‖A' - A‖ := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ A', pow_succ A, show A' ^ j * A' - A ^ j * A =
      (A' ^ j - A ^ j) * A' + A ^ j * (A' - A) by noncomm_ring]
    calc
      _ ≤ ‖(A' ^ j - A ^ j) * A'‖ + ‖A ^ j * (A' - A)‖ := norm_add_le _ _
      _ ≤ ((j : ℝ) * M ^ j * ‖A' - A‖) * M + M ^ j * ‖A' - A‖ :=
        add_le_add ((l2_opNorm_mul _ _).trans
          (mul_le_mul ih hA' (norm_nonneg _) (by positivity)))
          ((l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right
              (by simpa only [max_eq_right hM] using norm_matrix_pow_le hA j)
              (norm_nonneg _)))
      _ ≤ ((j : ℝ) * M ^ j * ‖A' - A‖) * M + (M ^ j * M) * ‖A' - A‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (pow_nonneg hM₀ _) hM) (norm_nonneg _)) _
      _ = _ := by push_cast; rw [pow_succ M]; ring

/-- A computable coefficient bound for the sensitivity of the normalized
residual polynomial on the unit operator-norm neighbourhood of `A`. -/
def cavityGMRESPolynomialScale (A : Matrix ι ι ℝ) (p : ℝ[X]) : ℝ :=
  max 1 (∑ j ∈ p.support, ‖p.coeff j‖ * ((j : ℝ) * (1 + ‖A‖) ^ j))

private theorem norm_aeval_matrix_sub_le (A A' : Matrix ι ι ℝ) (p : ℝ[X])
    {M : ℝ} (hM : 1 ≤ M) (hA : ‖A‖ ≤ M) (hA' : ‖A'‖ ≤ M) :
    ‖aeval A' p - aeval A p‖ ≤
      (∑ j ∈ p.support, ‖p.coeff j‖ * ((j : ℝ) * M ^ j)) * ‖A' - A‖ := by
  have hexpand (X : Matrix ι ι ℝ) :
      aeval X p = ∑ j ∈ p.support, p.coeff j • X ^ j := by
    have hp : p = ∑ j ∈ p.support, monomial j (p.coeff j) := (sum_monomial_eq p).symm
    conv_lhs => rw [hp]
    simp only [map_sum, aeval_monomial, Algebra.smul_def]
  rw [hexpand A', hexpand A, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_matrix_pow_sub_le A A' hM hA hA' j) (norm_nonneg _)

private theorem norm_aeval_matrix_le_half (A A' : Matrix ι ι ℝ) (p : ℝ[X])
    (hpA : aeval A p = 0)
    (hclose : ‖A' - A‖ ≤ (2 * cavityGMRESPolynomialScale A p)⁻¹) :
    ‖aeval A' p‖ ≤ 1 / 2 := by
  let L := cavityGMRESPolynomialScale A p
  have hL : 1 ≤ L := le_max_left _ _
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hclose' : ‖A' - A‖ ≤ 1 :=
    hclose.trans (inv_le_one_of_one_le₀ (by linarith))
  have hA' : ‖A'‖ ≤ 1 + ‖A‖ := by
    simpa only [sub_add_cancel] using
      (norm_add_le (A' - A) A).trans (add_le_add_left hclose' ‖A‖)
  have hsens := norm_aeval_matrix_sub_le A A' p
    (le_add_of_nonneg_right (norm_nonneg A)) (le_add_of_nonneg_left zero_le_one) hA'
  rw [hpA, sub_zero] at hsens
  calc
    _ ≤ _ := hsens
    _ ≤ L * ‖A' - A‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    _ ≤ L * (2 * L)⁻¹ := mul_le_mul_of_nonneg_left hclose hL₀.le
    _ = _ := by rw [← div_eq_mul_inv, mul_comm (2 : ℝ) L, div_mul_cancel_left₀ hL₀.ne', one_div]

set_option maxHeartbeats 650000 in
-- Relate evaluation in the matrix and Euclidean operator algebras.
/-- A normalized residual polynomial with bounded operator norm can be
repeated to bound the minimum residual at multiples of its degree. -/
theorem boussinesqGMRES_of_polynomial_bound (A : Matrix ι ι ℝ) (p : ℝ[X])
    (hp₀ : p.eval 0 = 1) {q : ℝ} (hpA : ‖aeval A p‖ ≤ q)
    (b y₀ y : EuclideanSpace ℝ ι) {j m : ℕ} (hm : p.natDegree * j ≤ m)
    (hy : Krylov.IsMinResidualIterate (toEuclideanLin A) b y₀ m y) :
    ‖b - toEuclideanLin A y‖ ≤ q ^ j * ‖b - toEuclideanLin A y₀‖ := by
  have hdeg : (p ^ j).degree ≤ m :=
    natDegree_le_iff_degree_le.mp (by
      rw [natDegree_pow]
      simpa only [Nat.mul_comm] using hm)
  have hnorm : ‖aeval A (p ^ j)‖ ≤ q ^ j := by
    rw [map_pow]
    cases j with
    | zero => simpa only [pow_zero] using (matrix_norm_one_le (ι := ι))
    | succ j =>
      exact (norm_pow_le' _ (Nat.succ_pos _)).trans (pow_le_pow_left₀ (norm_nonneg _) hpA _)
  let r := b - toEuclideanLin A y₀
  have hmv : ‖toEuclideanLin (aeval A (p ^ j)) r‖ ≤ q ^ j * ‖r‖ :=
    (l2_opNorm_mulVec (aeval A (p ^ j)) r).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  rw [toEuclideanLin_aeval] at hmv
  exact (hy.norm_residual_le_norm_aeval (p ^ j) hdeg (by rw [eval_pow, hp₀, one_pow])).trans hmv

private theorem cavityGMRES_of_nearbyMatrix (A A' : Matrix ι ι ℝ) (p : ℝ[X])
    (hp₀ : p.eval 0 = 1) (hpA : aeval A p = 0)
    (hclose : ‖A' - A‖ ≤ (2 * cavityGMRESPolynomialScale A p)⁻¹)
    (b y₀ y : EuclideanSpace ℝ ι) {j m : ℕ} (hm : p.natDegree * j ≤ m)
    (hy : Krylov.IsMinResidualIterate (toEuclideanLin A') b y₀ m y) :
    ‖b - toEuclideanLin A' y‖ ≤ (1 / 2 : ℝ) ^ j * ‖b - toEuclideanLin A' y₀‖ := by
  exact boussinesqGMRES_of_polynomial_bound A' p hp₀
    (norm_aeval_matrix_le_half A A' p hpA hclose) b y₀ y hm hy

end PolynomialContraction

section TriangularSolves

variable {v p t : Type*}

local notation "Idx" => (v ⊕ p) ⊕ t

/-- The diagonal part of the upper block preconditioner, with the sign
of the pressure diagonal in (11.30). -/
def boussinesqSolveDiagonal (F : Matrix v v ℝ) (S : Matrix p p ℝ) (H : Matrix t t ℝ) :
    Matrix Idx Idx ℝ :=
  fromBlocks (fromBlocks F 0 0 (-S)) 0 0 H

/-- The exact divergence-transpose and buoyancy couplings used in the
back-substitution into momentum. -/
def boussinesqSolveCoupling (B : Matrix p v ℝ) (U : Matrix v t ℝ) : Matrix Idx Idx ℝ :=
  fromBlocks (fromBlocks 0 Bᵀ 0 0) (fromRows (-U) 0) 0 0

variable [Fintype v] [Fintype p] [Fintype t]
variable [DecidableEq v] [DecidableEq p] [DecidableEq t]

/-- Fixed linear approximations to the three inverse applications in
(11.30). Heat and signed pressure are computed first, then the exact
couplings update the right-hand side of the momentum solve. -/
def boussinesqInexactRightSolve (B : Matrix p v ℝ) (U : Matrix v t ℝ)
    (XF : Matrix v v ℝ) (XS : Matrix p p ℝ) (XH : Matrix t t ℝ) : Matrix Idx Idx ℝ :=
  let X := boussinesqSolveDiagonal XF XS XH
  X - X * boussinesqSolveCoupling B U * X

omit [DecidableEq v] [DecidableEq p] [DecidableEq t] in
private theorem solveCoupling_mul_diagonal_mul_solveCoupling (B : Matrix p v ℝ) (U : Matrix v t ℝ)
    (XF : Matrix v v ℝ) (XS : Matrix p p ℝ) (XH : Matrix t t ℝ) :
    boussinesqSolveCoupling B U * boussinesqSolveDiagonal XF XS XH *
      boussinesqSolveCoupling B U = 0 := by
  simp [boussinesqSolveCoupling, boussinesqSolveDiagonal, fromBlocks_multiply,
    fromBlocks_mul_fromRows]

omit [DecidableEq v] [DecidableEq p] [DecidableEq t] in
/-- The assembled approximate inverse has the physical triangular
solve order, including the exact sign of the buoyancy update. -/
theorem boussinesqInexactRightSolve_mulVec (B : Matrix p v ℝ) (U : Matrix v t ℝ)
    (XF : Matrix v v ℝ) (XS : Matrix p p ℝ) (XH : Matrix t t ℝ)
    (f : v → ℝ) (g : p → ℝ) (h : t → ℝ) :
    let θ := XH *ᵥ h
    let q := -(XS *ᵥ g)
    let u := XF *ᵥ (f - Bᵀ *ᵥ q + U *ᵥ θ)
    boussinesqInexactRightSolve B U XF XS XH *ᵥ Sum.elim (Sum.elim f g) h =
      Sum.elim (Sum.elim u q) θ := by
  intro θ q u
  have hD (a : v → ℝ) (b : p → ℝ) (c : t → ℝ) :
      boussinesqSolveDiagonal XF XS XH *ᵥ Sum.elim (Sum.elim a b) c =
        Sum.elim (Sum.elim (XF *ᵥ a) (-(XS *ᵥ b))) (XH *ᵥ c) := by
    simp [boussinesqSolveDiagonal, fromBlocks_mulVec, neg_mulVec]
  have hR (a : v → ℝ) (b : p → ℝ) (c : t → ℝ) :
      boussinesqSolveCoupling B U *ᵥ Sum.elim (Sum.elim a b) c =
        Sum.elim (Sum.elim (Bᵀ *ᵥ b - U *ᵥ c) 0) 0 := by
    simp only [boussinesqSolveCoupling, fromBlocks_mulVec, fromRows_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, zero_mulVec, zero_add, add_zero, neg_mulVec]
    ext i
    rcases i with (i | i) | i <;> simp [sub_eq_add_neg]
  rw [boussinesqInexactRightSolve, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    hD, hR, hD]
  change Sum.elim (Sum.elim (XF *ᵥ f) q) θ -
    Sum.elim (Sum.elim (XF *ᵥ (Bᵀ *ᵥ q - U *ᵥ θ)) (-(XS *ᵥ 0))) (XH *ᵥ 0) = _
  dsimp only [u]
  rw [show f - Bᵀ *ᵥ q + U *ᵥ θ = f - (Bᵀ *ᵥ q - U *ᵥ θ) by abel]
  ext i
  rcases i with (i | i) | i <;> simp [mulVec_sub]

omit [Fintype v] [Fintype p] [Fintype t] [DecidableEq v] [DecidableEq p] [DecidableEq t] in
private theorem triangular_eq_solveDiagonal_add_solveCoupling
    (F : Matrix v v ℝ) (B : Matrix p v ℝ) (U : Matrix v t ℝ)
    (H : Matrix t t ℝ) (S : Matrix p p ℝ) :
    boussinesqTriangularApproximation F B U H S =
      boussinesqSolveDiagonal F S H + boussinesqSolveCoupling B U := by
  simp [boussinesqTriangularApproximation, boussinesqSolveDiagonal, boussinesqSolveCoupling,
    fromBlocks_add]

private theorem isUnit_solveDiagonal_of_triangular
    (F : Matrix v v ℝ) (B : Matrix p v ℝ) (U : Matrix v t ℝ)
    (H : Matrix t t ℝ) (S : Matrix p p ℝ)
    (h : IsUnit (boussinesqTriangularApproximation F B U H S)) :
    IsUnit (boussinesqSolveDiagonal F S H) := by
  rw [isUnit_iff_isUnit_det] at h ⊢
  simpa only [boussinesqTriangularApproximation, boussinesqSolveDiagonal,
    det_fromBlocks_zero₂₁] using h


/-- A normalized residual polynomial built from the pressure diagonal and
the identity diagonal shared by velocity and heat. -/
def boussinesqGMRESPolynomial (F : Matrix v v ℝ) (B : Matrix p v ℝ)
    (S : Matrix p p ℝ) : ℝ[X] :=
  let q := (boussinesqSchur F B * S⁻¹).charpoly
  C (q.eval 0)⁻¹ * q * (1 - Polynomial.X)

private theorem boussinesqGMRESPolynomial_spec (F : Matrix v v ℝ) (B : Matrix p v ℝ)
    (U : Matrix v t ℝ) (H : Matrix t t ℝ) (S : Matrix p p ℝ)
    (hF : IsUnit F) (hS : IsUnit S) (hH : IsUnit H) (hSchur : IsUnit (boussinesqSchur F B)) :
    let A := boussinesqSystemMatrix F B U H * (boussinesqTriangularApproximation F B U H S)⁻¹
    let q := boussinesqGMRESPolynomial F B S
    q.eval 0 = 1 ∧ q.natDegree ≤ Fintype.card p + 1 ∧ aeval A q = 0 := by
  intro A q
  let Z := boussinesqSchur F B * S⁻¹
  let J : Matrix Idx p ℝ := fromRows (fromRows 0 1) 0
  let L : Matrix p Idx ℝ := fromCols (fromCols (B * F⁻¹) (Z - 1)) (B * F⁻¹ * U * H⁻¹)
  have hZ : IsUnit Z := hSchur.mul (isUnit_nonsing_inv_iff.mpr hS)
  have hdet := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have hden : Z.charpoly.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    intro hz
    exact hdet.ne_zero (by rw [Matrix.det_eq_sign_charpoly_coeff, hz, mul_zero])
  have hfactor : A = boussinesqRightFactor F B U H S :=
    boussinesq_rightPreconditioned F B U H S hF hS hH
  have hJ : A * J = J * Z := by
    rw [hfactor]
    simp [boussinesqRightFactor, J, Z, fromBlocks_mul_fromRows, fromRows_mul]
  have hAL : A - 1 = J * L := by
    rw [hfactor]
    simp only [J, fromRows_mul]
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp [boussinesqRightFactor, Z, L, Matrix.one_apply]
  have hzero : aeval A Z.charpoly * (A - 1) = 0 := by
    rw [hAL, ← Matrix.mul_assoc, Matrix.aeval_mul_eq_mul_aeval_of_mul_eq_mul hJ,
      aeval_self_charpoly, Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · change (C (Z.charpoly.eval 0)⁻¹ * Z.charpoly * (1 - Polynomial.X)).eval 0 = 1
    simp [hden]
  · change (C (Z.charpoly.eval 0)⁻¹ * Z.charpoly * (1 - Polynomial.X)).natDegree ≤ _
    refine natDegree_mul_le.trans (add_le_add ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans_eq Z.charpoly_natDegree_eq_dim
    · exact (natDegree_sub_le _ _).trans (by simp)
  · change aeval A (C (Z.charpoly.eval 0)⁻¹ * Z.charpoly * (1 - Polynomial.X)) = 0
    rw [map_mul, map_mul, map_sub, map_one, aeval_X, mul_assoc, ← neg_sub A 1,
      mul_neg, hzero, neg_zero, mul_zero]

/-- Application error amplification for a fixed linear heat, pressure and
momentum back-substitution. The use of `max 1` makes the reciprocal
tolerance well defined also on empty blocks. -/
def boussinesqInexactGMRESTolerance (F : Matrix v v ℝ) (B : Matrix p v ℝ) (U : Matrix v t ℝ)
    (H : Matrix t t ℝ) (S : Matrix p p ℝ) : ℝ :=
  let A := boussinesqSystemMatrix F B U H * (boussinesqTriangularApproximation F B U H S)⁻¹
  let amplification := max 1
    (‖A‖ * (1 + 2 * ‖boussinesqSolveCoupling B U‖ * ‖(boussinesqSolveDiagonal F S H)⁻¹‖))
  (2 * cavityGMRESPolynomialScale A (boussinesqGMRESPolynomial F B S) * amplification)⁻¹

/-- The same tolerance can be used for the velocity and heat stages,
and is strictly positive for every finite assembled coefficient size. -/
theorem boussinesqInexactGMRESTolerance_pos (F : Matrix v v ℝ) (B : Matrix p v ℝ)
    (U : Matrix v t ℝ) (H : Matrix t t ℝ) (S : Matrix p p ℝ) :
    0 < boussinesqInexactGMRESTolerance F B U H S := by
  unfold boussinesqInexactGMRESTolerance cavityGMRESPolynomialScale
  dsimp only
  exact inv_pos.mpr (mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))

private theorem boussinesqInexactGMRESTolerance_le_one (F : Matrix v v ℝ) (B : Matrix p v ℝ)
    (U : Matrix v t ℝ) (H : Matrix t t ℝ) (S : Matrix p p ℝ) :
    boussinesqInexactGMRESTolerance F B U H S ≤ 1 := by
  unfold boussinesqInexactGMRESTolerance cavityGMRESPolynomialScale
  dsimp only
  apply inv_le_one_of_one_le₀
  have h₂ : (1 : ℝ) ≤ 2 := by norm_num
  simpa only [one_mul] using
    (mul_le_mul (mul_le_mul h₂ (le_max_left _ _) zero_le_one (by norm_num))
      (le_max_left _ _) zero_le_one (by positivity))

set_option maxHeartbeats 650000 in
-- Keep the assembled block products in the Euclidean operator norm.
/-- The block-diagonal operator residual bound is relative to its input
right-hand side and uniform over all such right-hand sides. The tolerances
give a factor of one half per pressure dimension plus one GMRES steps. -/
theorem boussinesq_inexact_gmres (F : Matrix v v ℝ) (B : Matrix p v ℝ) (U : Matrix v t ℝ)
    (H : Matrix t t ℝ) (S : Matrix p p ℝ)
    (hF : IsUnit F) (hS : IsUnit S) (hH : IsUnit H) (hSchur : IsUnit (boussinesqSchur F B))
    (XF : Matrix v v ℝ) (XS : Matrix p p ℝ) (XH : Matrix t t ℝ)
    (hsolve : ‖1 - boussinesqSolveDiagonal F S H * boussinesqSolveDiagonal XF XS XH‖ ≤
      boussinesqInexactGMRESTolerance F B U H S)
    (b y₀ y : EuclideanSpace ℝ Idx) {j m : ℕ} (hm : (Fintype.card p + 1) * j ≤ m)
    (hy : Krylov.IsMinResidualIterate
      (toEuclideanLin (boussinesqSystemMatrix F B U H * boussinesqInexactRightSolve B U XF XS XH))
      b y₀ m y) :
    let K := boussinesqSystemMatrix F B U H
    let Y := boussinesqInexactRightSolve B U XF XS XH
    ‖b - toEuclideanLin K (toEuclideanLin Y y)‖ ≤
      (1 / 2 : ℝ) ^ j * ‖b - toEuclideanLin K (toEuclideanLin Y y₀)‖ := by
  intro K Y
  let P := boussinesqTriangularApproximation F B U H S
  let D := boussinesqSolveDiagonal F S H
  let R := boussinesqSolveCoupling B U
  let X := boussinesqSolveDiagonal XF XS XH
  let E := (1 : Matrix Idx Idx ℝ) - D * X
  let A := K * P⁻¹
  let q := boussinesqGMRESPolynomial F B S
  let L := cavityGMRESPolynomialScale A q
  let c := max 1 (‖A‖ * (1 + 2 * ‖R‖ * ‖D⁻¹‖))
  have hL : 1 ≤ L := le_max_left _ _
  have hc : 1 ≤ c := le_max_left _ _
  have hLc : 0 < 2 * L * c := by positivity
  have hsolve' : ‖E‖ ≤ (2 * L * c)⁻¹ := hsolve
  have hE : ‖E‖ ≤ 1 :=
    hsolve'.trans (inv_le_one_of_one_le₀
      (by simpa only [one_mul] using (mul_le_mul (show (1 : ℝ) ≤ 2 * L by linarith)
        hc zero_le_one (by positivity))))
  have hP : IsUnit P := boussinesqTriangularApproximation_isUnit F B U H S hF hS hH
  have hD := isUnit_solveDiagonal_of_triangular F B U H S hP
  have hX : ‖X‖ ≤ 2 * ‖D⁻¹‖ := by
    have hDX : D * X = 1 - E := by dsimp only [E]; abel
    have hDXn : ‖D * X‖ ≤ 2 := by
      rw [hDX]
      exact (norm_sub_le _ _).trans (by linarith [matrix_norm_one_le (ι := Idx)])
    have hXeq : X = D⁻¹ * (D * X) := by
      rw [← mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hD), one_mul]
    calc
      ‖X‖ = ‖D⁻¹ * (D * X)‖ := congrArg norm hXeq
      _ ≤ ‖D⁻¹‖ * ‖D * X‖ := l2_opNorm_mul _ _
      _ ≤ 2 * ‖D⁻¹‖ := by
        rw [mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left hDXn (norm_nonneg _)
  have hRXR : R * X * R = 0 := solveCoupling_mul_diagonal_mul_solveCoupling B U XF XS XH
  have hPY : P * Y - 1 = -(E * (1 - R * X)) := by
    change P * (X - X * R * X) - 1 = -(E * (1 - R * X))
    rw [show P = D + R from triangular_eq_solveDiagonal_add_solveCoupling F B U H S]
    calc
      _ = (D * X - 1) * (1 - R * X) - (R * X * R) * X := by noncomm_ring
      _ = _ := by rw [hRXR, zero_mul, sub_zero, ← neg_mul]; congr 1; dsimp only [E]; abel
  have hAP : A * P = K := by
    dsimp only [A]
    rw [mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hP), mul_one]
  have hdiff : K * Y - A = A * (P * Y - 1) := by rw [mul_sub, ← mul_assoc, hAP, mul_one]
  have hinner : ‖1 - R * X‖ ≤ 1 + 2 * ‖R‖ * ‖D⁻¹‖ := by
    calc
      _ ≤ ‖(1 : Matrix Idx Idx ℝ)‖ + ‖R * X‖ := norm_sub_le _ _
      _ ≤ 1 + ‖R‖ * (2 * ‖D⁻¹‖) := add_le_add matrix_norm_one_le
        ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg _)))
      _ = _ := by ring
  have hclose : ‖K * Y - A‖ ≤ (2 * L)⁻¹ := by
    rw [hdiff, hPY, mul_neg, norm_neg]
    calc
      _ ≤ ‖A‖ * (‖E‖ * ‖1 - R * X‖) := (l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_left (l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ ‖A‖ * (‖E‖ * (1 + 2 * ‖R‖ * ‖D⁻¹‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (norm_nonneg _)) (norm_nonneg _)
      _ = (‖A‖ * (1 + 2 * ‖R‖ * ‖D⁻¹‖)) * ‖E‖ := by ring
      _ ≤ c * ‖E‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ ≤ c * (2 * L * c)⁻¹ := mul_le_mul_of_nonneg_left hsolve' (by positivity)
      _ = _ := by
        rw [← div_eq_mul_inv, mul_comm (2 * L) c, div_mul_cancel_left₀ (show c ≠ 0 by positivity)]
  obtain ⟨hq₀, hqdeg, hqA⟩ := boussinesqGMRESPolynomial_spec F B U H S hF hS hH hSchur
  have hres := cavityGMRES_of_nearbyMatrix A (K * Y) q hq₀ hqA hclose b y₀ y
    ((Nat.mul_le_mul_right j hqdeg).trans hm) hy
  simpa only [toEuclideanLin_mul_apply] using hres

end TriangularSolves

private theorem norm_fromBlocks_diagonal_le {v t : Type*} [Fintype v] [Fintype t]
    [DecidableEq v] [DecidableEq t]
    (A : Matrix v v ℝ) (B : Matrix t t ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hA : ‖A‖ ≤ ε) (hB : ‖B‖ ≤ ε) :
    ‖fromBlocks A 0 0 B‖ ≤ ε := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro x
  let a : EuclideanSpace ℝ v := (EuclideanSpace.equiv v ℝ).symm (fun i => x (Sum.inl i))
  let b : EuclideanSpace ℝ t := (EuclideanSpace.equiv t ℝ).symm (fun i => x (Sum.inr i))
  let y : EuclideanSpace ℝ v := (EuclideanSpace.equiv v ℝ).symm (A *ᵥ a)
  let z : EuclideanSpace ℝ t := (EuclideanSpace.equiv t ℝ).symm (B *ᵥ b)
  have hx : (x : (v ⊕ t) → ℝ) = Sum.elim (a : v → ℝ) (b : t → ℝ) := by
    funext i
    cases i <;> rfl
  have hir : ‖x‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    rfl
  have hor :
      ‖(EuclideanSpace.equiv (v ⊕ t) ℝ).symm (fromBlocks A 0 0 B *ᵥ x)‖ ^ 2 =
        ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    change (∑ i, ((fromBlocks A 0 0 B *ᵥ x) (Sum.inl i)) ^ 2) +
      (∑ i, ((fromBlocks A 0 0 B *ᵥ x) (Sum.inr i)) ^ 2) =
      (∑ i, ((A *ᵥ a) i) ^ 2) + (∑ i, ((B *ᵥ b) i) ^ 2)
    rw [hx]
    simp [fromBlocks_mulVec]
  change ‖(EuclideanSpace.equiv (v ⊕ t) ℝ).symm (fromBlocks A 0 0 B *ᵥ x)‖ ≤ ε * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp
  rw [hor, mul_pow, hir, mul_add]
  have hy : ‖y‖ ≤ ε * ‖a‖ := (l2_opNorm_mulVec A a).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hz : ‖z‖ ≤ ε * ‖b‖ := (l2_opNorm_mulVec B b).trans
    (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  rw [← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hy 2)
    (pow_le_pow_left₀ (norm_nonneg _) hz 2)

section IndependentSolves

variable {v p t : Type*} [Fintype v] [Fintype p] [Fintype t]
variable [DecidableEq v] [DecidableEq p] [DecidableEq t]

/-- The same tolerance can be imposed independently on the relative
Euclidean operator residual of each of the three solves. -/
theorem boussinesqSolveDiagonal_residual_le
    (F XF : Matrix v v ℝ) (S XS : Matrix p p ℝ) (H XH : Matrix t t ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hF : ‖1 - F * XF‖ ≤ ε) (hS : ‖1 - S * XS‖ ≤ ε) (hH : ‖1 - H * XH‖ ≤ ε) :
    ‖1 - boussinesqSolveDiagonal F S H * boussinesqSolveDiagonal XF XS XH‖ ≤ ε := by
  have heq : 1 - boussinesqSolveDiagonal F S H * boussinesqSolveDiagonal XF XS XH =
      fromBlocks (fromBlocks (1 - F * XF) 0 0 (1 - S * XS)) 0 0 (1 - H * XH) := by
    simp only [boussinesqSolveDiagonal, fromBlocks_multiply, neg_mul, mul_neg, neg_neg]
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [Matrix.one_apply]
  rw [heq]
  exact norm_fromBlocks_diagonal_le
    (fromBlocks (1 - F * XF) 0 0 (1 - S * XS)) (1 - H * XH) hε
    (norm_fromBlocks_diagonal_le (1 - F * XF) (1 - S * XS) hε hF hS) hH

end IndependentSolves

section LSCPressureSolves

open Chapter09

variable {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]

/-- The two approximate pressure-Laplacian applications in the practical
LSC inverse. The compressed convection–diffusion product is exact. -/
def lscInexactPressureInverse (T F : Matrix v v ℝ) (B : Matrix p v ℝ)
    (XL XR : Matrix p p ℝ) : Matrix p p ℝ :=
  XL * pressureCommutatorCompressed T F B * XR

/-- A uniform relative residual bound `δ ≤ 1` on each pressure-Laplacian
solve yields a relative residual bound on the composite LSC pressure stage. -/
theorem lscInexactPressureInverse_residual_le (T F : Matrix v v ℝ) (B : Matrix p v ℝ)
    (XL XR : Matrix p p ℝ)
    (hG : IsUnit (pressureDivergenceLaplacian T B))
    (hC : IsUnit (pressureCommutatorCompressed T F B))
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hL : ‖1 - pressureDivergenceLaplacian T B * XL‖ ≤ δ)
    (hR : ‖1 - pressureDivergenceLaplacian T B * XR‖ ≤ δ) :
    let G := pressureDivergenceLaplacian T B
    let C := pressureCommutatorCompressed T F B
    let S := leastSquaresCommutatorPreconditioner T F B
    ‖1 - S * lscInexactPressureInverse T F B XL XR‖ ≤
      (3 * ‖S‖ * ‖C‖ * ‖G⁻¹‖ ^ 2) * δ := by
  intro G C S
  let Z := G⁻¹
  have hG' := (isUnit_iff_isUnit_det G).mp hG
  have herr (X : Matrix p p ℝ) (hX : ‖1 - G * X‖ ≤ δ) : ‖X - Z‖ ≤ ‖Z‖ * δ := by
    have hdiff : X - Z = -(Z * (1 - G * X)) := by
      rw [mul_sub, mul_one, ← mul_assoc, nonsing_inv_mul _ hG', one_mul, neg_sub]
    rw [hdiff, norm_neg]
    exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg _))
  have hXL : ‖XL - Z‖ ≤ ‖Z‖ * δ := herr XL hL
  have hXR : ‖XR - Z‖ ≤ ‖Z‖ * δ := herr XR hR
  have hXR' : ‖XR‖ ≤ 2 * ‖Z‖ := by
    have h := (norm_add_le (XR - Z) Z).trans (add_le_add_left hXR ‖Z‖)
    rw [sub_add_cancel] at h
    exact h.trans (by nlinarith [mul_nonneg (norm_nonneg Z) (sub_nonneg.mpr hδ₁)])
  have hS : IsUnit S := (hG.mul (isUnit_nonsing_inv_iff.mpr hC)).mul hG
  have hSinv : S⁻¹ = Z * C * Z := leastSquaresCommutatorPreconditioner_inv T F B hG hC
  have hres : 1 - S * lscInexactPressureInverse T F B XL XR =
      -(S * ((XL - Z) * C * XR + Z * C * (XR - Z))) := by
    have hone : S * (Z * C * Z) = 1 := by
      rw [← hSinv, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS)]
    change 1 - S * (XL * C * XR) = _
    nth_rw 1 [← hone]
    noncomm_ring
  have hbound (A B D : Matrix p p ℝ) :
      ‖A * B * D‖ ≤ ‖A‖ * ‖B‖ * ‖D‖ :=
    (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
  rw [hres, norm_neg]
  calc
    _ ≤ ‖S‖ * (‖(XL - Z) * C * XR‖ + ‖Z * C * (XR - Z)‖) :=
      (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
    _ ≤ ‖S‖ * ((‖Z‖ * δ * ‖C‖ * (2 * ‖Z‖)) + ‖Z‖ * ‖C‖ * (‖Z‖ * δ)) :=
      mul_le_mul_of_nonneg_left (add_le_add ((hbound _ _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right hXL (norm_nonneg _)) hXR'
          (norm_nonneg _) (by positivity)))
        ((hbound _ _ _).trans (mul_le_mul_of_nonneg_left hXR (by positivity)))) (norm_nonneg _)
    _ = _ := by change _ = (3 * ‖S‖ * ‖C‖ * ‖Z‖ ^ 2) * δ; ring

variable {t : Type*} [Fintype t] [DecidableEq t]

/-- The full physical residual contraction with fixed linear solves. The
four tolerances are stated in the Euclidean coefficient operator norm. -/
def BoussinesqInexactLSCContractive (K : Matrix ((v ⊕ p) ⊕ t) ((v ⊕ p) ⊕ t) ℝ)
    (F : Matrix v v ℝ) (B : Matrix p v ℝ) (U : Matrix v t ℝ)
    (Ht : Matrix t t ℝ) (Wv : Matrix v v ℝ) : Prop :=
  let S := leastSquaresCommutatorPreconditioner Wv F B
  let Gp := pressureDivergenceLaplacian Wv B
  let Cp := pressureCommutatorCompressed Wv F B
  let tol := boussinesqInexactGMRESTolerance F B U Ht S
  let tolP := tol / max 1 (3 * ‖S‖ * ‖Cp‖ * ‖Gp⁻¹‖ ^ 2)
  ∀ (XF : Matrix v v ℝ) (XL XR : Matrix p p ℝ) (XH : Matrix t t ℝ),
    ‖1 - F * XF‖ ≤ tol → ‖1 - Ht * XH‖ ≤ tol →
    ‖1 - Gp * XL‖ ≤ tolP → ‖1 - Gp * XR‖ ≤ tolP →
    let Y := boussinesqInexactRightSolve B U XF (lscInexactPressureInverse Wv F B XL XR) XH
    ∀ (b y₀ y : EuclideanSpace ℝ ((v ⊕ p) ⊕ t)) {j m : ℕ}, (Fintype.card p + 1) * j ≤ m →
      Krylov.IsMinResidualIterate (toEuclideanLin (K * Y)) b y₀ m y →
      ‖b - toEuclideanLin K (toEuclideanLin Y y)‖ ≤
        (1 / 2 : ℝ) ^ j * ‖b - toEuclideanLin K (toEuclideanLin Y y₀)‖

set_option maxHeartbeats 650000 in
-- Apply the individual tolerances to the signed block diagonal.
/-- The inexact LSC stages give the full-system contraction whenever the
exact factors are invertible. -/
theorem boussinesq_inexact_lsc_gmres
    (F : Matrix v v ℝ) (B : Matrix p v ℝ) (U : Matrix v t ℝ)
    (Ht : Matrix t t ℝ) (Wv : Matrix v v ℝ)
    (hF : IsUnit F) (hH : IsUnit Ht) (hSchur : IsUnit (boussinesqSchur F B))
    (hGp : IsUnit (pressureDivergenceLaplacian Wv B))
    (hCp : IsUnit (pressureCommutatorCompressed Wv F B))
    (hS : IsUnit (leastSquaresCommutatorPreconditioner Wv F B)) :
    BoussinesqInexactLSCContractive (boussinesqSystemMatrix F B U Ht) F B U Ht Wv := by
  unfold BoussinesqInexactLSCContractive
  intro S Gp Cp tol tolP XF XL XR XH hXF hXH hXL hXR Y b y₀ y j m hm hy
  let XS := lscInexactPressureInverse Wv F B XL XR
  have htol : 0 < tol := boussinesqInexactGMRESTolerance_pos F B U Ht S
  let fac := 3 * ‖S‖ * ‖Cp‖ * ‖Gp⁻¹‖ ^ 2
  have hfac : 1 ≤ max 1 fac := le_max_left _ _
  have hfac₀ : 0 < max 1 fac := zero_lt_one.trans_le hfac
  have htolP : 0 ≤ tolP := div_nonneg htol.le hfac₀.le
  have htolP' : tolP ≤ 1 :=
    (div_le_self htol.le hfac).trans (boussinesqInexactGMRESTolerance_le_one F B U Ht S)
  have hXS : ‖1 - S * XS‖ ≤ tol := by
    have h := lscInexactPressureInverse_residual_le Wv F B XL XR hGp hCp htolP htolP' hXL hXR
    calc
      _ ≤ fac * tolP := h
      _ ≤ max 1 fac * tolP := mul_le_mul_of_nonneg_right (le_max_right _ _) htolP
      _ = tol := mul_div_cancel₀ tol hfac₀.ne'
  have hsolve := boussinesqSolveDiagonal_residual_le F XF S XS Ht XH htol.le hXF hXS hXH
  exact boussinesq_inexact_gmres F B U Ht S hF hS hH hSchur XF XS XH hsolve b y₀ y hm hy

end LSCPressureSolves

section FittedCavity

open MeasureTheory Module SobolevMultiIndex TopologicalSpace
open Chapter01 Chapter03 Chapter04 Chapter08 Chapter09 Chapter10

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
  PoissonRectangleQ1Mesh.tensorNodeFintype
attribute [local instance] cavityQ2FreeNodeFintype cavityQ2FreeNodeDecidableEq

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
variable {I : Type} [Finite I] [Nontrivial I]

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity L H

private theorem cavityInexactGMRES_bounded (L H : ℝ) :
    Bornology.IsBounded (rectangularCavity L H : Set V) :=
  (rectangularCavityBoundaryData
    (lt_max_of_lt_right zero_lt_one : 0 < max L 1)
    (lt_max_of_lt_right zero_lt_one : 0 < max H 1)).isBounded.subset
    (fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans_le (le_max_left _ _)⟩,
      ⟨hx.2.1, hx.2.2.trans_le (le_max_left _ _)⟩⟩)

local instance cavityInexactGMRESMeasureFinite :
    IsFiniteMeasure (volume.restrict (rectangularCavity L H : Set V)) :=
  isFiniteMeasure_restrict.mpr (cavityInexactGMRES_bounded L H).measure_lt_top.ne

local instance cavityInexactGMRESVertexDecidableEq
    (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I) : DecidableEq M.Vertex :=
  Classical.decEq _

variable (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I)
  (R : PoissonRectangleSideRefinement M)
  (heating : CavityHeating) (anchor : M.Vertex)

local notation "Xv" => stokesRectangleQ2VelocitySpace M
local notation "Qp" => stokesRectangleQ1MeanZero M
local notation "St" => cavityFittedTemperatureSpace M hL hH heating
local notation "φ" => cavityQ2NodalVelocityBasis hL hH M R
local notation "ψ" => stokesFittedTaylorHoodPressureBasis M anchor
local notation "χ" => cavityFittedTemperatureBasis M hL hH heating
local notation "E" => cavityL4Embedding hL hH
local notation "υ" => CavityQ2FreeNode M × Fin 2
local notation "πF" => {x : M.Vertex // x ≠ anchor}
local notation "τF" => Fin (finrank ℝ St)
local notation "B" => mixedStokesDivergence G φ ψ
local notation "Wv" => cavityQ2NodalLSCWeight hL hH M R

set_option synthInstance.maxHeartbeats 700000 in
-- The physical nodal, gauge, and thermal coefficient spaces are independent.
set_option maxHeartbeats 1000000 in
-- Instantiate the contraction using the assembled velocity, pressure, and heat blocks.
/-- **Section 11.3** of [elman2014finite]. On a fixed fitted cavity mesh,
with the actual Q₂ nodal velocities, anchored mean-zero Q₁ pressure, and
mixed-boundary Q₂ temperature, fixed linear approximations to momentum,
heat, and the two LSC pressure-Laplacian solves give a full-system GMRES
contraction. The bound allows a bounded conservative tangential wind
and nonnegative step and
diffusion parameters. Its tolerance and iteration factor depend on the
assembled matrices. -/
theorem cavityQ2NodalLSC_inexactGMRES
    {ρ : ℝ} (_hρ : 1 ≤ ρ) (_hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (D : BoussinesqStepData G) (W : EnclosedPCDWind (rectangularCavityBoundaryData hL hH))
    (_hw : ∀ i, fn (D.wind i) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x i)
    (_hk : 0 ≤ D.step) (_hν : 0 ≤ D.viscosity) (_hε : 0 ≤ D.diffusivity) :
    let F : Matrix υ υ ℝ := boussinesqVelocityMatrix E D Xv φ
    let Ht : Matrix τF τF ℝ := boussinesqTemperatureMatrix E D St χ
    let U : Matrix υ τF ℝ := (D.step / 2) • equation_11_29 Xv St φ χ D
    let K := cavityQ2NodalBoussinesqMatrix hL hH M R heating anchor D
    BoussinesqInexactLSCContractive (v := υ) (p := πF) (t := τF) K F B U Ht Wv := by
  intro F Ht U K
  have hWv : (Wv).PosDef := posDef_diagonal_iff.mpr fun i =>
    (unsteadyVelocityMass_posDef G φ).diag_pos (i := i)
  let tr := rectangularCavity_traceFamily hL hH
  have hd := rectangularCavity_hasSmoothDensity hL hH
  have hFpos (x : υ → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (F *ᵥ x) :=
    boussinesqVelocityMatrix_quadratic_pos_of_convection_self_eq_zero φ E D _hk _hν
      (fun u => boussinesqVelocityConvection_enclosed_self E D.wind W tr hd _hw u) hx
  have hF : IsUnit F := by
    apply isUnit_of_posDef_hermitianPart
    apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos _).mpr
    simpa only [star_trivial, RCLike.re_to_real] using hFpos
  have hB := cavityQ2NodalDivergence_transpose_injective hL hH M R anchor _hρ _hshape
  have hSchur := boussinesqSchur_isUnit hF hFpos hB
  obtain ⟨hGp, hCp, hS⟩ := leastSquaresCommutator_factors_of_injective hWv B hB hFpos
  have hH' : IsUnit Ht := boussinesqTemperatureMatrix_isUnit St χ E D _hε _hk (fun x => by
    change 0 ≤ x ⬝ᵥ (Matrix.of (fun i j =>
      boussinesqTemperatureConvection G E D.wind (χ j) (χ i)) *ᵥ x)
    rw [boussinesq_basis_form_pair χ (boussinesqTemperatureConvection G E D.wind) x x,
      boussinesqTemperatureConvection_enclosed_self E D.wind W tr hd _hw])
  have hK : K = boussinesqSystemMatrix F B U Ht :=
    boussinesqBlockMatrix_eq_systemMatrix E D Xv Qp St φ ψ χ
  rw [hK]
  exact boussinesq_inexact_lsc_gmres F B U Ht Wv hF hH' hSchur hGp.isUnit
    (isUnit_of_posDef_hermitianPart hCp) hS

end FittedCavity

end

end ElmanSilvesterWathen.Chapter11
