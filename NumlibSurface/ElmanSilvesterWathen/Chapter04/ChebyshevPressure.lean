/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.LinearAlgebra.Preconditioner.Chebyshev
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.LinearAlgebra.Matrix.Special.InverseDecay
import Mathlib.Algebra.Order.Star.Real

/-!
# Elman, Silvester and Wathen, Chapter 4: Chebyshev approximation of the pressure mass inverse

The fixed-step Chebyshev pressure solve of Remark 4.5 of [elman2014finite] uses the diagonal of the
pressure mass matrix to scale the symmetric system. Its zero-start response is a positive polynomial
of the scaled matrix, transported back by the same diagonal on both sides.
-/

open Matrix Polynomial Polynomial.Chebyshev
open scoped Matrix InnerProductSpace

namespace ElmanSilvesterWathen.Chapter04

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "L" => Matrix.toEuclideanLin
local notation "qform[" A "," x "]" => x ⬝ᵥ (A *ᵥ x)

/-- Diagonal scaling by the inverse square roots of the pressure mass
diagonal. -/
noncomputable def stokesPressureDiagonalScaling (Q : Matrix n n ℝ) : Matrix n n ℝ :=
  diagonal (fun i => (Real.sqrt (Q i i))⁻¹)

/-- The symmetric diagonally scaled pressure mass matrix. -/
noncomputable def stokesScaledPressureMass (Q : Matrix n n ℝ) : Matrix n n ℝ :=
  stokesPressureDiagonalScaling Q * Q * stokesPressureDiagonalScaling Q

private noncomputable def chebyshevResponsePolynomial (k : ℕ) (a b : ℝ) : ℝ[X] :=
  (1 - shifted k a b 0).divX

/-- The zero-start fixed-step Chebyshev approximation to the pressure mass
inverse. The polynomial is the quotient of one minus the error polynomial by
the indeterminate. -/
noncomputable def stokesChebyshevPressureInverse (Q : Matrix n n ℝ) (k : ℕ) (a b : ℝ) :
    Matrix n n ℝ :=
  stokesPressureDiagonalScaling Q *
    aeval (stokesScaledPressureMass Q) (chebyshevResponsePolynomial k a b) *
      stokesPressureDiagonalScaling Q

omit [Fintype n] in
private theorem pressureScaling_star (Q : Matrix n n ℝ) :
    (stokesPressureDiagonalScaling Q)ᴴ = stokesPressureDiagonalScaling Q := by
  rw [stokesPressureDiagonalScaling, diagonal_conjTranspose]
  simp only [star_trivial]

omit [Fintype n] in
private theorem pressureScaling_posDef {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    (stokesPressureDiagonalScaling Q).PosDef :=
  posDef_diagonal_iff.mpr fun i => inv_pos.mpr (Real.sqrt_pos.mpr (hQ.diag_pos (i := i)))

private theorem pressureScaling_normalizes {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    stokesPressureDiagonalScaling Q * diagonal (fun i => Q i i) *
      stokesPressureDiagonalScaling Q = 1 := by
  rw [stokesPressureDiagonalScaling, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  have hi : 0 < Q i i := hQ.diag_pos
  have hs := Real.sq_sqrt hi.le
  change (Real.sqrt (Q i i))⁻¹ * Q i i * (Real.sqrt (Q i i))⁻¹ = 1
  field_simp [(Real.sqrt_pos.mpr hi).ne']
  nlinarith only [hs]

private theorem scaledPressureMass_posDef {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    (stokesScaledPressureMass Q).PosDef := by
  have h := hQ.conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr (pressureScaling_posDef hQ).isUnit)
  simpa only [pressureScaling_star, stokesScaledPressureMass] using h

/-- The pressure mass comparison with its diagonal is the quadratic-form
bound on the symmetric scaled operator in Euclidean coordinates. -/
theorem stokesScaledPressureMass_boundedBy {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {a b : ℝ} (h : ∀ x : n → ℝ,
      a * qform[diagonal (fun i => Q i i), x] ≤ qform[Q, x] ∧
      qform[Q, x] ≤ b * qform[diagonal (fun i => Q i i), x]) :
    (L (stokesScaledPressureMass Q)).IsSymmetricBoundedBy a b := by
  let W := stokesPressureDiagonalScaling Q
  let D := diagonal (fun i => Q i i)
  have hw (M : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
      ⟪L (W * M * W) v, v⟫_ℝ = qform[M, WithLp.ofLp (L W v)] := by
    rw [show W * M * W = Wᴴ * M * W by rw [pressureScaling_star],
      inner_toEuclideanLin_conjTranspose_mul_mul_apply]
    change ⟪WithLp.toLp 2 (M *ᵥ WithLp.ofLp (L W v)),
      WithLp.toLp 2 (WithLp.ofLp (L W v))⟫_ℝ = _
    rw [EuclideanSpace.inner_toLp_toLp_real, dotProduct_comm]
  have hd (v : EuclideanSpace ℝ n) : qform[D, WithLp.ofLp (L W v)] = ‖v‖ ^ 2 := by
    rw [← hw D v, show W * D * W = 1 from pressureScaling_normalizes hQ,
      toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
  refine ⟨(scaledPressureMass_posDef hQ).isSymmetricCoercive_toEuclideanLin.isSymmetric, ?_, ?_⟩
  · intro v
    rw [RCLike.re_to_real, ← hd v]
    exact (hw Q v).symm ▸ (h (WithLp.ofLp (L W v))).1
  · intro v
    rw [RCLike.re_to_real, ← hd v]
    exact (hw Q v).symm ▸ (h (WithLp.ofLp (L W v))).2

private theorem zero_notMem_positiveInterval {a b : ℝ} (ha : 0 < a) :
    (0 : ℝ) ∉ Set.Icc a b := fun h => (not_le_of_gt ha) h.1

private theorem X_mul_responsePolynomial (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    X * chebyshevResponsePolynomial k a b = 1 - shifted k a b 0 := by
  let p : ℝ[X] := 1 - shifted k a b 0
  have hzero : p.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    change (1 - shifted k a b 0).eval 0 = 0
    rw [eval_sub, eval_one, shifted_eval_self k hab (zero_notMem_positiveInterval ha), sub_self]
  change X * p.divX = p
  have h := X_mul_divX_add p
  rw [hzero, C_0, add_zero] at h
  exact h

private theorem chebyshev_value_lt_succ {z : ℝ} (hz : 1 < z) (k : ℕ) :
    (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval z <
      (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval z := by
  open Polynomial.Chebyshev in
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    have h : 0 < (T ℝ ((k + 1 : ℕ) : ℤ)).eval z :=
      zero_lt_one.trans_le (one_le_eval_T hz.le (k + 1))
    have hrec := congrArg (fun p : ℝ[X] => p.eval z) (T_add_two ℝ (k : ℤ))
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hrec
    push_cast at ih h ⊢
    rw [show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring, hrec]
    nlinarith [mul_pos (sub_pos.mpr hz) h]

/-- On a positive interval of nonzero width, each additional Chebyshev
step strictly improves the uniform error bound. -/
theorem chebyshevMassFactor_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictAnti fun k : ℕ =>
      1 / (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval ((b + a) / (b - a)) := by
  have hz : 1 < (b + a) / (b - a) := by
    rw [lt_div_iff₀ (sub_pos.mpr hab)]
    linarith
  apply strictAnti_nat_of_succ_lt
  intro k
  apply one_div_lt_one_div_of_lt
    (zero_lt_one.trans_le (Polynomial.Chebyshev.one_le_eval_T hz.le k))
  exact chebyshev_value_lt_succ hz k

private theorem one_lt_chebyshev_value {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k) :
    1 < (T ℝ (k : ℤ)).eval x := by
  cases k with
  | zero => exact (Nat.lt_irrefl _ hk).elim
  | succ k => exact (one_le_eval_T hx.le k).trans_lt (chebyshev_value_lt_succ hx k)

private theorem responsePolynomial_pos {a b t : ℝ} (ha : 0 < a) (hab : a < b)
    {k : ℕ} (hk : 0 < k) (ht : t ∈ Set.Icc a b) :
    0 < (chebyshevResponsePolynomial k a b).eval t := by
  have hx : 1 < (b + a) / (b - a) := by
    rw [lt_div_iff₀ (sub_pos.mpr hab)]
    linarith
  have hz := one_lt_chebyshev_value hx hk
  have habs := abs_eval_shifted_le k hab (γ := 0) ht
  rw [mul_zero, sub_zero, abs_of_pos (zero_lt_one.trans hz)] at habs
  have hv : (shifted k a b 0).eval t < 1 :=
    (le_abs_self _).trans_lt (habs.trans_lt ((div_lt_one (zero_lt_one.trans hz)).mpr hz))
  have he := congrArg (fun p : ℝ[X] => p.eval t) (X_mul_responsePolynomial k ha hab)
  simp only [eval_mul, eval_X, eval_sub, eval_one] at he
  exact (mul_pos_iff_of_pos_left (ha.trans_le ht.1)).mp (he ▸ sub_pos.mpr hv)

private theorem scaled_response_posDef {H : Matrix n n ℝ} {a b : ℝ}
    (hH : (L H).IsSymmetricBoundedBy a b) (ha : 0 < a) (hab : a < b)
    {k : ℕ} (hk : 0 < k) :
    (aeval H (chebyshevResponsePolynomial k a b)).PosDef := by
  have hsym := isSymmetric_toEuclideanLin_iff.mp hH.isSymmetric
  let U := hsym.eigenvectorUnitary
  have hd : (diagonal (fun i => (chebyshevResponsePolynomial k a b).eval
      (hsym.eigenvalues i))).PosDef := by
    apply posDef_diagonal_iff.mpr
    intro i
    apply responsePolynomial_pos ha hab hk
    have he := (hsym.hasEigenvalue_toEuclideanLin_iff (hsym.eigenvalues i)).mpr ⟨i, rfl⟩
    simpa only [RCLike.re_to_real] using hH.re_mem_Icc_of_hasEigenvalue he
  rw [hsym.aeval_eq_conj, Unitary.conjStarAlgAut_apply]
  have hu : IsUnit ((U : Matrix n n ℝ)ᴴ) :=
    Unitary.isUnit_coe (U := star U)
  simpa only [conjTranspose_conjTranspose, star_eq_conjTranspose] using
    hd.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hu)

private theorem scaled_response_mul_apply (H : Matrix n n ℝ) (k : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : EuclideanSpace ℝ n) :
    L H (aeval (L H) (chebyshevResponsePolynomial k a b) x) =
      x - aeval (L H) (shifted k a b 0) x := by
  have h := congrArg (fun p : ℝ[X] => aeval (L H) p x) (X_mul_responsePolynomial k ha hab)
  simpa only [map_mul, aeval_X, Module.End.mul_apply, map_sub, map_one,
    LinearMap.sub_apply, Module.End.one_apply] using h

private theorem scaled_response_apply_mul (H : Matrix n n ℝ) (k : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : EuclideanSpace ℝ n) :
    aeval (L H) (chebyshevResponsePolynomial k a b) (L H x) =
      x - aeval (L H) (shifted k a b 0) x := by
  have hm : chebyshevResponsePolynomial k a b * X = 1 - shifted k a b 0 := by
    rw [mul_comm, X_mul_responsePolynomial k ha hab]
  have h := congrArg (fun p : ℝ[X] => aeval (L H) p x) hm
  simpa only [map_mul, aeval_X, Module.End.mul_apply, map_sub, map_one,
    LinearMap.sub_apply, Module.End.one_apply] using h

/-- The polynomial pressure response is the actual Chebyshev iterate from
zero, with the load and output scaled by the inverse square root diagonal. -/
theorem stokesChebyshevPressureInverse_apply {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (r : EuclideanSpace ℝ n) :
    let W := stokesPressureDiagonalScaling Q
    let H := stokesScaledPressureMass Q
    L (stokesChebyshevPressureInverse Q k a b) r =
      L W (Preconditioner.Chebyshev.iterate (L H) (L W r) 0
        ((b + a) / 2) ((b - a) / 2) k).x := by
  dsimp only
  let H := stokesScaledPressureMass Q
  let W := stokesPressureDiagonalScaling Q
  let z := L W r
  let u := (Preconditioner.Chebyshev.iterate (L H) z 0 ((b + a) / 2) ((b - a) / 2) k).x
  have hr : z - L H u = aeval (L H) (shifted k a b 0) z := by
    have h := Preconditioner.Chebyshev.residual_iterate_eq (A := L H) (b := z) (x₀ := 0) ha hab k
    rw [Preconditioner.Chebyshev.residual_eq] at h
    simpa only [map_zero, sub_zero, Algebra.algebraMap_self, Polynomial.map_id] using h
  have hx : aeval (L H) (chebyshevResponsePolynomial k a b) z = u := by
    apply (scaledPressureMass_posDef hQ).isSymmetricCoercive_toEuclideanLin.isCoercive.injective
    rw [scaled_response_mul_apply H k ha hab, ← hr, sub_sub_cancel]
  simp only [stokesChebyshevPressureInverse, toEuclideanLin_mul_apply, toEuclideanLin_aeval]
  exact congrArg (L W) hx

/-- In scaled coordinates the physical pressure error is the normalized
shifted Chebyshev error polynomial (2.13). -/
theorem stokesChebyshevPressureInverse_error {Q : Matrix n n ℝ}
    (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : EuclideanSpace ℝ n) :
    let W := stokesPressureDiagonalScaling Q
    let H := stokesScaledPressureMass Q
    L W x - L (stokesChebyshevPressureInverse Q k a b) (L Q (L W x)) =
      L W (aeval (L H) (shifted k a b 0) x) := by
  dsimp only
  rw [stokesChebyshevPressureInverse, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    toEuclideanLin_aeval, ← map_sub]
  rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, ← stokesScaledPressureMass,
    scaled_response_apply_mul _ k ha hab, sub_sub_cancel]

private theorem scaledChebyshev_energy_le {H : Matrix n n ℝ} {a b : ℝ}
    (hH : (L H).IsSymmetricBoundedBy a b) (ha : 0 < a) (hab : a < b)
    (k : ℕ) (x : EuclideanSpace ℝ n) :
    let η := 1 / (T ℝ (k : ℤ)).eval ((b + a) / (b - a))
    energyNorm (L H) (aeval (L H) (shifted k a b 0) x) ≤ η * energyNorm (L H) x ∧
      energyNorm (L H) (aeval (L H) (shifted k a b 0) x) ≤
        2 * ((Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)) ^ k * energyNorm (L H) x := by
  have h := hH.energyNorm_aeval_map_apply_le ha (shifted k a b 0) x
  have hu : 1 < (b + a) / (b - a) := by
    rw [lt_div_iff₀ (sub_pos.mpr hab)]
    linarith
  have hv := zero_lt_one.trans_le (one_le_eval_T hu.le k)
  simp only [Algebra.algebraMap_self, Polynomial.map_id,
    sSup_abs_eval_shifted k hab (zero_notMem_positiveInterval ha),
    mul_zero, sub_zero, abs_of_pos hv] at h
  have hκ : 1 < b / a := (one_lt_div ha).mpr hab
  have hr : (b / a + 1) / (b / a - 1) = (b + a) / (b - a) := by
    rw [div_eq_div_iff (sub_ne_zero.mpr hκ.ne') (sub_ne_zero.mpr hab.ne')]
    field_simp
  have hrate := one_div_eval_T_le_two_mul_pow hκ k
  rw [hr] at hrate
  exact ⟨h, h.trans (mul_le_mul_of_nonneg_right hrate (energyNorm_nonneg _ _))⟩

/-- **Remark 4.5** of [elman2014finite]. For an SPD pressure mass matrix with
uniform comparison to its diagonal, any positive fixed count of zero-start
Chebyshev steps defines an SPD approximate inverse. The physical pressure
error in the mass norm contracts by the reciprocal Chebyshev value and
satisfies (2.17) with interval ratio $b/a$. -/
theorem remark_4_5 {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h : ∀ x : n → ℝ, a * qform[diagonal (fun i => Q i i), x] ≤ qform[Q, x] ∧
      qform[Q, x] ≤ b * qform[diagonal (fun i => Q i i), x])
    {k : ℕ} (hk : 0 < k) :
    let R := stokesChebyshevPressureInverse Q k a b
    let η := 1 / (T ℝ (k : ℤ)).eval ((b + a) / (b - a))
    R.PosDef ∧ 0 < η ∧ η < 1 ∧ ∀ x : EuclideanSpace ℝ n,
      energyNorm (L Q) (x - L R (L Q x)) ≤ η * energyNorm (L Q) x ∧
      energyNorm (L Q) (x - L R (L Q x)) ≤
        2 * ((Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)) ^ k * energyNorm (L Q) x := by
  let W := stokesPressureDiagonalScaling Q
  let H := stokesScaledPressureMass Q
  let R := stokesChebyshevPressureInverse Q k a b
  have hW : IsUnit W := (pressureScaling_posDef hQ).isUnit
  have hH := stokesScaledPressureMass_boundedBy hQ h
  have hR : R.PosDef := by
    have hs := (scaled_response_posDef hH ha hab hk).conjTranspose_mul_mul_same
      (mulVec_injective_iff_isUnit.mpr hW)
    simpa only [pressureScaling_star, R, stokesChebyshevPressureInverse, W] using hs
  have hnorm (x : EuclideanSpace ℝ n) : energyNorm (L Q) (L W x) = energyNorm (L H) x := by
    unfold energyNorm
    rw [show H = Wᴴ * Q * W by rw [pressureScaling_star]; rfl,
      inner_toEuclideanLin_conjTranspose_mul_mul_apply]
  have hu : 1 < (b + a) / (b - a) := by
    rw [lt_div_iff₀ (sub_pos.mpr hab)]
    linarith
  have hv := one_lt_chebyshev_value hu hk
  change R.PosDef ∧ _
  refine ⟨hR, one_div_pos.mpr (zero_lt_one.trans hv),
    (div_lt_one (zero_lt_one.trans hv)).mpr hv, fun x => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, L W y = x :=
    ⟨L W⁻¹ x, toEuclideanLin_mul_nonsing_inv_apply hW x⟩
  rw [stokesChebyshevPressureInverse_error (Q := Q) k ha hab y, hnorm, hnorm]
  exact scaledChebyshev_energy_le hH ha hab k y

/-- The first Chebyshev step from zero is diagonal iteration with the
reciprocal interval midpoint as its scalar weight. -/
theorem stokesChebyshevPressureInverse_one {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    stokesChebyshevPressureInverse Q 1 a b = ((b + a) / 2)⁻¹ • (diagonal Q.diag)⁻¹ := by
  let W := stokesPressureDiagonalScaling Q
  have hW : W * W = (diagonal Q.diag)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    dsimp [W, stokesPressureDiagonalScaling]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext i
    have h := hQ.diag_pos (i := i)
    change Q i i * ((Real.sqrt (Q i i))⁻¹ * (Real.sqrt (Q i i))⁻¹) = 1
    field_simp [(Real.sqrt_pos.mpr h).ne']
    nlinarith only [Real.sq_sqrt h.le]
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro r
  rw [stokesChebyshevPressureInverse_apply hQ 1 ha hab,
    Preconditioner.Chebyshev.iterate_succ, Preconditioner.Chebyshev.iterate_zero,
    Preconditioner.Chebyshev.step_x]
  change L W (0 + ((b + a) / 2)⁻¹ • (L W r - L (stokesScaledPressureMass Q) 0)) = _
  rw [map_zero, sub_zero, zero_add, map_smul, ← toEuclideanLin_mul_apply, hW,
    toEuclideanLin_smul_apply]

/-- Fixed-step Chebyshev gives a symmetric relative quadratic-form error
bound for the mass inverse applied to the physical load. -/
theorem stokesChebyshevPressureInverse_relative {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h : ∀ x, a * (x ⬝ᵥ (diagonal Q.diag *ᵥ x)) ≤ x ⬝ᵥ (Q *ᵥ x) ∧
      x ⬝ᵥ (Q *ᵥ x) ≤ b * (x ⬝ᵥ (diagonal Q.diag *ᵥ x)))
    {k : ℕ} (hk : 0 < k) (r : n → ℝ) :
    let P := stokesChebyshevPressureInverse Q k a b
    let η := 1 / (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval ((b + a) / (b - a))
    P.PosDef ∧ 0 < η ∧ η < 1 ∧
      |r ⬝ᵥ (Q⁻¹ *ᵥ r) - r ⬝ᵥ (P *ᵥ r)| ≤ η * (r ⬝ᵥ (Q⁻¹ *ᵥ r)) := by
  let P := stokesChebyshevPressureInverse Q k a b
  obtain ⟨hP, hη, hη₁, hE⟩ := remark_4_5 hQ ha hab h hk
  refine ⟨hP, hη, hη₁, ?_⟩
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 (Q⁻¹ *ᵥ r)
  let e := x - L P (L Q x)
  have hQx : L Q x = WithLp.toLp 2 r := by
    rw [toEuclideanLin_apply, show WithLp.ofLp x = Q⁻¹ *ᵥ r from rfl,
      mulVec_mulVec, Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit),
      one_mulVec]
  have hQc := hQ.isSymmetricCoercive_toEuclideanLin
  have henergy : energyNorm (L Q) x ^ 2 = r ⬝ᵥ (Q⁻¹ *ᵥ r) := by
    rw [hQc.energyNorm_sq, hQx]
    exact EuclideanSpace.inner_toLp_toLp_real _ _
  have hinner : energyInner (L Q) x e = r ⬝ᵥ (Q⁻¹ *ᵥ r) - r ⬝ᵥ (P *ᵥ r) := by
    change ⟪L Q x, x - L P (L Q x)⟫_ℝ = _
    rw [hQx, inner_sub_right, toEuclideanLin_apply]
    simp only [x, EuclideanSpace.inner_toLp_toLp_real]
  have hbound := (hQc.abs_energyInner_le x e).trans
    (mul_le_mul_of_nonneg_left (hE x).1 (energyNorm_nonneg _ _))
  rw [hinner, Real.norm_eq_abs, mul_left_comm, ← pow_two, henergy] at hbound
  exact hbound

end ElmanSilvesterWathen.Chapter04
