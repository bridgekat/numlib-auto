/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Numlib.Analysis.Matrix.ToEuclideanLin
import NumlibSurface.Texts.Ye.Chapter02.Section01.JohnCutScalar
import NumlibSurface.Texts.Ye.Chapter02.Section01.JohnUniqueness

/-!
# Ye, Section 2.1: Central cuts through the John center

Each central half of a convex body has an inscribed ellipsoid of maximal volume,
and that volume is at most $843/1000$ times the original John volume.

The intermediate ellipsoid construction is due to
[Tarasov, Khachiyan, and Érlikh](https://www.mathnet.ru/eng/dan7782).
The estimate for the volume in terms of a semiaxis follows
[Khachiyan](https://doi.org/10.1007/BF02187786).
Two applications of the estimate and explicit scalar bounds give the coefficient
stated in Theorem 2.3 of [ye1997interior].
-/

open Filter Matrix MeasureTheory Metric Set
open scoped ENNReal Matrix MatrixOrder Polynomial Topology

namespace Ye

private theorem subset_of_unit_support_bounds {m : Type*} [Fintype m]
    {S E : Set (EuclideanSpace ℝ m)} (hc : Convex ℝ S) (hclosed : IsClosed S)
    (hzero : 0 ∈ S)
    (h : ∀ a : EuclideanSpace ℝ m, (∀ y ∈ S, inner ℝ a y ≤ 1) →
      ∀ z ∈ E, inner ℝ a z ≤ 1) : E ⊆ S := by
  intro z hz
  by_contra hzS
  obtain ⟨f, u, hf, huf⟩ := geometric_hahn_banach_closed_point hc hclosed hzS
  have hu : 0 < u := by simpa only [map_zero] using hf 0 hzero
  let a := u⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m)).symm f
  have ha (x : EuclideanSpace ℝ m) : inner ℝ a x = u⁻¹ * f x := by
    rw [show a = u⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m)).symm f from rfl,
      real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  have hsup (y : EuclideanSpace ℝ m) (hy : y ∈ S) : inner ℝ a y ≤ 1 := by
    rw [ha]
    exact (mul_le_mul_of_nonneg_left (hf y hy).le (inv_nonneg.mpr hu.le)).trans_eq
      (inv_mul_cancel₀ hu.ne')
  have hsep : 1 < inner ℝ a z := by
    rw [ha, ← inv_mul_cancel₀ hu.ne']
    exact mul_lt_mul_of_pos_left huf (inv_pos.mpr hu)
  exact (not_lt_of_ge (h a hsup z hz)) hsep

variable {m : Type*} [Fintype m] [DecidableEq m]

local notation "V" => EuclideanSpace ℝ m
local notation "B" => closedBall (0 : V) 1
local notation "op" => Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ)

private theorem det_toEuclideanCLM (A : Matrix m m ℝ) :
    (op A).det = A.det := by
  change LinearMap.det (Matrix.toEuclideanLin A) = A.det
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

private noncomputable def ellipsoidLinearPart (A : Matrix m m ℝ) (hA : A.det ≠ 0) :
    V ≃L[ℝ] V :=
  (op A).toContinuousLinearEquivOfDetNeZero (by
    rw [det_toEuclideanCLM]
    exact hA)

private theorem ellipsoidLinearPart_apply {A : Matrix m m ℝ} (hA : A.det ≠ 0) (z : V) :
    ellipsoidLinearPart A hA z = op A z := rfl

private theorem det_ellipsoidLinearPart {A : Matrix m m ℝ} (hA : A.det ≠ 0) :
    LinearMap.det (ellipsoidLinearPart A hA).toLinearEquiv.toLinearMap = A.det :=
  det_toEuclideanCLM _

private theorem symm_toEuclideanCLM {A : Matrix m m ℝ} (hA : A.IsHermitian) (x y : V) :
    inner ℝ (op A x) y = inner ℝ x (op A y) :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr hA x y

omit [DecidableEq m] in
private theorem norm_add_inner_le_of_support (a z w : V)
    (h : ∀ v ∈ B, inner ℝ z a + inner ℝ w v ≤ 1) :
    inner ℝ z a + ‖w‖ ≤ 1 := by
  by_cases hw₀ : w = 0
  · simpa only [hw₀, inner_zero_left, norm_zero] using h 0 (mem_closedBall_self zero_le_one)
  · have hw : 0 < ‖w‖ := norm_pos_iff.mpr hw₀
    let v := ‖w‖⁻¹ • w
    have hv : v ∈ B := by
      rw [mem_closedBall, dist_zero_right, show v = ‖w‖⁻¹ • w from rfl, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw), inv_mul_cancel₀ hw.ne']
    have hinner : inner ℝ w v = ‖w‖ := by
      rw [show v = ‖w‖⁻¹ • w from rfl, real_inner_smul_right,
        real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
    simpa only [hinner] using h v hv

omit [Fintype m] [DecidableEq m] in
variable [Finite m] in
private theorem ellipsoidQuadraticUpdate_posDef {A : Matrix m m ℝ} (hA : A.PosDef) (a : V) :
    (A + (1 / 4 : ℝ) • Matrix.vecMulVec a.ofLp a.ofLp).PosDef := by
  refine hA.add_posSemidef (.smul ?_ (by norm_num))
  simpa using Matrix.posSemidef_vecMulVec_self_star a.ofLp

-- The matrix algebra used by the functional calculus requires decidable coordinates.
set_option linter.unusedDecidableInType false in
private theorem posDef_sqrt {A : Matrix m m ℝ} (hA : A.PosDef) : (CFC.sqrt A).PosDef := by
  have hsq := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  apply (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).posDef_iff_isUnit.mpr
  exact isUnit_of_mul_isUnit_left (hsq.symm ▸ hA.isUnit)

private theorem quadratic_update_apply (A : Matrix m m ℝ) (a z : V) :
    op (A + (1 / 4 : ℝ) • vecMulVec a.ofLp a.ofLp) z =
      op A z + (inner ℝ a z / 4) • a := by
  rw [map_add, map_smul, add_apply, smul_apply, Matrix.toEuclideanCLM_vecMulVec,
    InnerProductSpace.rankOne_apply, smul_smul]
  congr 1
  ring_nf

private theorem intermediateEllipsoid_subset {S : Set V} (hc : Convex ℝ S)
    (hclosed : IsClosed S) (hB : B ⊆ S) {A : Matrix m m ℝ} (hA : A.PosDef) (a : V)
    (hsub : affineEllipsoid a (ellipsoidLinearPart A hA.det_pos.ne') ⊆ S) :
    let C := A + (1 / 4 : ℝ) • Matrix.vecMulVec a.ofLp a.ofLp
    let T := CFC.sqrt C
    let hT : T.PosDef := posDef_sqrt (ellipsoidQuadraticUpdate_posDef hA a)
    affineEllipsoid ((1 / 2 : ℝ) • a) (ellipsoidLinearPart T hT.det_pos.ne') ⊆ S := by
  dsimp only
  let C := A + (1 / 4 : ℝ) • Matrix.vecMulVec a.ofLp a.ofLp
  let T := CFC.sqrt C
  have hC : C.PosDef := ellipsoidQuadraticUpdate_posDef hA a
  have hT : T.PosDef := posDef_sqrt hC
  have hsq : T * T = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  let L := ellipsoidLinearPart T hT.det_pos.ne'
  change affineEllipsoid ((1 / 2 : ℝ) • a) L ⊆ S
  apply subset_of_unit_support_bounds hc hclosed (hB (mem_closedBall_self zero_le_one))
  intro z hz
  have hzn : ‖z‖ ≤ 1 := by
    have h := norm_add_inner_le_of_support 0 z z fun v hv ↦ by
      simpa only [inner_zero_right, zero_add] using hz _ (hB hv)
    simpa only [inner_zero_right, zero_add] using h
  have hAz : inner ℝ z a + ‖op A z‖ ≤ 1 := by
    apply norm_add_inner_le_of_support
    intro v hv
    have hd := hz _ (hsub ⟨v, hv, rfl⟩)
    change inner ℝ z (a + ellipsoidLinearPart A hA.det_pos.ne' v) ≤ 1 at hd
    rw [ellipsoidLinearPart_apply, inner_add_right, ← symm_toEuclideanCLM hA.isHermitian] at hd
    exact hd
  have hCz : inner ℝ z (op C z) =
      inner ℝ z (op A z) + (inner ℝ z a / 2) ^ 2 := by
    rw [quadratic_update_apply, inner_add_right, real_inner_smul_right, real_inner_comm z a]
    ring_nf
  have hTz : ‖op T z‖ ^ 2 = inner ℝ z (op C z) := by
    rw [← real_inner_self_eq_norm_sq, symm_toEuclideanCLM hT.isHermitian,
      ← mul_apply_eq_comp, ← map_mul, hsq]
  have hAz' : inner ℝ z (op A z) ≤ ‖op A z‖ := by
    have hh := mul_le_mul_of_nonneg_right hzn (norm_nonneg (op A z))
    exact (real_inner_le_norm _ _).trans (by simpa only [one_mul] using hh)
  have hpos : 0 ≤ 1 - inner ℝ z a / 2 := by
    linarith [norm_nonneg (op A z)]
  have hTz' : ‖op T z‖ ≤ 1 - inner ℝ z a / 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) hpos).mp
    rw [hTz, hCz]
    nlinarith only [hAz, hAz']
  rintro _ ⟨v, hv, rfl⟩
  have hvn : ‖v‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hv
  change inner ℝ z ((1 / 2 : ℝ) • a + L v) ≤ 1
  rw [inner_add_right, real_inner_smul_right, show L v = op T v from rfl,
    ← symm_toEuclideanCLM hT.isHermitian]
  have hi : inner ℝ (op T z) v ≤ ‖op T z‖ := by
    have hh := mul_le_mul_of_nonneg_left hvn (norm_nonneg (op T z))
    exact (real_inner_le_norm _ _).trans (by simpa only [mul_one] using hh)
  linarith only [hTz', hi]

private theorem hasDerivAt_det_one_add_smul (A : Matrix m m ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t • A).det) A.trace 0 := by
  let p : ℝ[X] := (Matrix.det (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C)).divX.divX
  have h := (((hasDerivAt_id (0 : ℝ)).const_mul A.trace).const_add 1).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul (p.hasDerivAt 0))
  convert h using 1
  · funext t
    simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, id_eq]
    rw [Matrix.det_one_add_smul]
    dsimp only [p]
    ring_nf
  · simp

private theorem trace_le_card_of_unitBall_maximum {S : Set V} (hc : Convex ℝ S)
    (hB : IsJohnEllipsoid S B) {A : Matrix m m ℝ} (hA : A.PosDef) (a : V)
    (hsub : affineEllipsoid a (ellipsoidLinearPart A hA.det_pos.ne') ⊆ S) :
    A.trace ≤ (Fintype.card m : ℝ) := by
  let F : ℝ → ℝ := fun t ↦ (1 + t • (A - 1)).det
  have hF₀ : F 0 = 1 := by simp [F]
  have hderiv : HasDerivAt F (A.trace - (Fintype.card m : ℝ)) 0 := by
    have hd := hasDerivAt_det_one_add_smul (A - 1)
    rw [Matrix.trace_sub A (1 : Matrix m m ℝ), Matrix.trace_one] at hd
    exact hd
  by_contra! hlt
  have hderiv_pos := sub_pos.mpr hlt
  have hsl := hderiv.tendsto_slope_zero_right.eventually_const_lt hderiv_pos
  have htε : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 ∧ 1 < F t := by
    filter_upwards [hsl, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)), htε] with t hh ht hlt
    have ht' : 0 < t := ht
    simp only [zero_add, smul_eq_mul, hF₀] at hh
    exact ⟨⟨ht', hlt⟩, sub_pos.mp (pos_of_mul_pos_right hh (inv_nonneg.mpr ht'.le))⟩
  obtain ⟨t, ht, hdet⟩ := he.exists
  let M : Matrix m m ℝ := 1 + t • (A - 1)
  have hM : 1 < M.det := hdet
  let L := ellipsoidLinearPart M (zero_lt_one.trans hM).ne'
  have hfit : affineEllipsoid (t • a) L ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    have hzB := hB.2.1 hz
    have hzA := hsub ⟨z, hz, rfl⟩
    change a + op A z ∈ S at hzA
    change t • a + op M z ∈ S
    have heq : t • a + op M z =
        (1 - t) • z + t • (a + op A z) := by
      rw [show M = 1 + t • (A - 1) from rfl, map_add, map_smul, map_sub, map_one,
        add_apply, smul_apply,
        sub_apply, one_apply_eq_self]
      module
    rw [heq]
    exact hc hzB hzA (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel _ _)
  have hmax := (volume_affineEllipsoid_le_unitBall_iff_det (t • a) L).mp
    (hB.2.2 _ ⟨_, L, rfl⟩ hfit)
  change |LinearMap.det (ellipsoidLinearPart M _).toLinearEquiv.toLinearMap| ≤ 1 at hmax
  rw [det_ellipsoidLinearPart, abs_of_nonneg (zero_le_one.trans hM.le)] at hmax
  exact (not_le_of_gt hM) hmax

private theorem matrix_apply_inverse {A : Matrix m m ℝ} (hA : A.PosDef) (a : V) :
    op A (op A⁻¹ a) = a := by
  rw [← mul_apply_eq_comp, ← map_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hA.isUnit), map_one, one_apply_eq_self]

private theorem matrix_inverse_apply {A : Matrix m m ℝ} (hA : A.PosDef) (a : V) :
    op A⁻¹ (op A a) = a := by
  rw [← mul_apply_eq_comp, ← map_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hA.isUnit), map_one, one_apply_eq_self]

private theorem quadratic_update_det {A : Matrix m m ℝ} (hA : A.PosDef) (a : V) :
    (A + (1 / 4 : ℝ) • vecMulVec a.ofLp a.ofLp).det =
        A.det * (1 + inner ℝ a (op A⁻¹ a) / 4) := by
  let u := op A⁻¹ a
  have hAu : A *ᵥ u.ofLp = a.ofLp :=
    congrArg WithLp.ofLp (matrix_apply_inverse hA a)
  have hfactor : A + (1 / 4 : ℝ) • vecMulVec a.ofLp a.ofLp =
      A * (1 + (1 / 4 : ℝ) • vecMulVec u.ofLp a.ofLp) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_vecMulVec, hAu]
  rw [hfactor, Matrix.det_mul, ← Matrix.smul_vecMulVec, Matrix.vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, smul_eq_mul]
  have he : a.ofLp ⬝ᵥ u.ofLp = u.ofLp ⬝ᵥ a.ofLp := dotProduct_comm _ _
  rw [he]
  change A.det * (1 + (1 / 4) * (u.ofLp ⬝ᵥ a.ofLp)) =
    A.det * (1 + (u.ofLp ⬝ᵥ a.ofLp) / 4)
  ring_nf

private theorem volume_profile_at_eigenvalue {A : Matrix m m ℝ} (hA : A.PosDef)
    (htrace : A.trace ≤ (Fintype.card m : ℝ)) (i : m) :
    A.det ≤ hA.1.eigenvalues i * Real.exp (1 - hA.1.eigenvalues i) := by
  let eigen := hA.1.eigenvalues
  have heigen (j : m) : 0 < eigen j := hA.eigenvalues_pos j
  have htrace' : (∑ j, eigen j) ≤ (Fintype.card m : ℝ) := by
    rw [hA.1.trace_eq_sum_eigenvalues] at htrace
    exact htrace
  have hsum : (∑ j ∈ Finset.univ.erase i, (eigen j - 1)) ≤ 1 - eigen i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.cast_sub]
    · rw [Nat.cast_one]
      have hsplit := Finset.sum_erase_add _ eigen (Finset.mem_univ i)
      linarith only [htrace', hsplit]
    · have : Nonempty m := ⟨i⟩
      exact Nat.succ_le_of_lt Fintype.card_pos
  have hprod : (∏ j ∈ Finset.univ.erase i, eigen j) ≤ Real.exp (1 - eigen i) := calc
    _ ≤ ∏ j ∈ Finset.univ.erase i, Real.exp (eigen j - 1) := by
      apply Finset.prod_le_prod₀ (fun j _ ↦ (heigen j).le)
      intro j _
      simpa only [sub_add_cancel] using Real.add_one_le_exp (eigen j - 1)
    _ = Real.exp (∑ j ∈ Finset.univ.erase i, (eigen j - 1)) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hsum
  rw [hA.1.det_eq_prod_eigenvalues, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_comm]
  exact mul_le_mul_of_nonneg_left hprod (heigen i).le

private theorem volume_profile_le_of_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : (x - y) * (1 - y) ≤ 0) :
    x * Real.exp (1 - x) ≤ y * Real.exp (1 - y) := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul hx.ne' (Real.exp_ne_zero _), Real.log_mul hy.ne' (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp]
  have ht : x / y - 1 ≤ x - y := by
    rw [sub_le_iff_le_add, div_le_iff₀ hy]
    nlinarith only [h]
  have hl := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hl
  linarith only [hl, ht]

private theorem volume_profile_of_between_eigenvalues {A : Matrix m m ℝ}
    (hA : A.PosDef) (htrace : A.trace ≤ (Fintype.card m : ℝ)) {i j : m} {x : ℝ}
    (hi : hA.1.eigenvalues i ≤ x) (hj : x ≤ hA.1.eigenvalues j) :
    A.det ≤ x * Real.exp (1 - x) := by
  have hx := (hA.eigenvalues_pos i).trans_le hi
  by_cases h : x ≤ 1
  · exact (volume_profile_at_eigenvalue hA htrace i).trans
      (volume_profile_le_of_div (hA.eigenvalues_pos i) hx
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (sub_nonneg.mpr h)))
  · exact (volume_profile_at_eigenvalue hA htrace j).trans
      (volume_profile_le_of_div (hA.eigenvalues_pos j) hx
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hj) (sub_nonpos.mpr (le_of_not_ge h))))

private theorem quadratic_bounds {A : Matrix m m ℝ} (hA : A.PosDef) (i j : m)
    (hi : ∀ k, hA.1.eigenvalues i ≤ hA.1.eigenvalues k)
    (hj : ∀ k, hA.1.eigenvalues k ≤ hA.1.eigenvalues j) (x : V) :
    hA.1.eigenvalues i * ‖x‖ ^ 2 ≤ inner ℝ x (op A x) ∧
      inner ℝ x (op A x) ≤ hA.1.eigenvalues j * ‖x‖ ^ 2 := by
  have hb := hA.1.isSymmetricBoundedBy_toEuclideanLin fun k ↦ ⟨hi k, hj k⟩
  rw [real_inner_comm (op A x) x]
  exact ⟨hb.le_re_inner x, hb.re_inner_le x⟩

private theorem eigenvector_apply {A : Matrix m m ℝ} (hA : A.PosDef) (i : m) :
    op A (hA.1.eigenvectorBasis i) = hA.1.eigenvalues i • hA.1.eigenvectorBasis i :=
  PiLp.ext fun j ↦ congrFun (hA.1.mulVec_eigenvectorBasis i) j

private theorem intermediate_volume_profile [Nonempty m] {S : Set V} (hc : Convex ℝ S)
    (hclosed : IsClosed S) (hB : IsJohnEllipsoid S B) {A : Matrix m m ℝ} (hA : A.PosDef)
    (a : V) (ha : a ≠ 0)
    (hsub : affineEllipsoid a (ellipsoidLinearPart A hA.det_pos.ne') ⊆ S)
    (i j : m) (hi : ∀ k, hA.1.eigenvalues i ≤ hA.1.eigenvalues k)
    (hj : ∀ k, hA.1.eigenvalues k ≤ hA.1.eigenvalues j) :
    let α := hA.1.eigenvalues i
    let s := inner ℝ a (op A⁻¹ a)
    A.det ≤ α * Real.exp (2 - 2 * Real.sqrt (α * (1 + s / 4))) := by
  dsimp only
  let α := hA.1.eigenvalues i
  let u := op A⁻¹ a
  let s := inner ℝ a u
  let C := A + (1 / 4 : ℝ) • vecMulVec a.ofLp a.ofLp
  let T := CFC.sqrt C
  have hα : 0 < α := hA.eigenvalues_pos i
  have hAu : op A u = a := matrix_apply_inverse hA a
  have hu : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hAu
    exact ha hAu.symm
  have hαu : α * ‖u‖ ^ 2 ≤ s := by
    have h := (quadratic_bounds hA i j hi hj u).1
    rw [hAu, real_inner_comm a u] at h
    exact h
  have hs : 0 < s := (mul_pos hα (pow_pos (norm_pos_iff.mpr hu) _)).trans_le hαu
  have hC : C.PosDef := ellipsoidQuadraticUpdate_posDef hA a
  have hT : T.PosDef := posDef_sqrt hC
  have hT₂ : T * T = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hTsub := intermediateEllipsoid_subset hc hclosed hB.2.1 hA a hsub
  have htrace : T.trace ≤ (Fintype.card m : ℝ) :=
    trace_le_card_of_unitBall_maximum hc hB hT _ hTsub
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ hT.1.eigenvalues Finset.univ_nonempty
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image Finset.univ hT.1.eigenvalues Finset.univ_nonempty
  have hTB (z : V) := quadratic_bounds hT k l
    (fun k ↦ hk k (Finset.mem_univ _)) (fun l ↦ hl l (Finset.mem_univ _)) z
  have hT₂B (z : V) : ‖op T z‖ ^ 2 = inner ℝ z (op C z) := by
    rw [← real_inner_self_eq_norm_sq, symm_toEuclideanCLM hT.isHermitian,
      ← mul_apply_eq_comp, ← map_mul, hT₂]
  have hTB₂ (z : V) : hT.1.eigenvalues k ^ 2 * ‖z‖ ^ 2 ≤ inner ℝ z (op C z) ∧
      inner ℝ z (op C z) ≤ hT.1.eigenvalues l ^ 2 * ‖z‖ ^ 2 := by
    rw [← hT₂B]
    constructor
    · rw [← mul_pow]
      apply (sq_le_sq₀ (mul_nonneg (hT.eigenvalues_pos k).le (norm_nonneg z)) (norm_nonneg _)).mpr
      by_cases hz : z = 0
      · simp [hz]
      · have hz' := norm_pos_iff.mpr hz
        apply (mul_le_mul_iff_left₀ hz').mp
        rw [mul_assoc, ← pow_two]
        exact (hTB z).1.trans (by simpa only [mul_comm] using real_inner_le_norm z (op T z))
    · have hTbound := hT.1.isSymmetricBoundedBy_toEuclideanLin (lmin := hT.1.eigenvalues k)
        (lmax := hT.1.eigenvalues l) (fun x ↦ ⟨hk x (Finset.mem_univ _), hl x (Finset.mem_univ _)⟩)
      have hl₀ := (hT.eigenvalues_pos l).le
      have hop : ‖op T‖ ≤ hT.1.eigenvalues l :=
        ContinuousLinearMap.norm_le_of_isSymmetricBoundedBy hl₀
          (hTbound.mono ((neg_nonpos.mpr hl₀).trans (hT.eigenvalues_pos k).le) le_rfl)
      have hnorm : ‖op T z‖ ≤ hT.1.eigenvalues l * ‖z‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hl₀ (norm_nonneg z))).mpr hnorm
  let v := hA.1.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hA.1.eigenvectorBasis.norm_eq_one i
  have hAv : op A v = α • v := eigenvector_apply hA i
  have hav : inner ℝ a v = α * inner ℝ u v := by
    rw [← hAu, symm_toEuclideanCLM hA.isHermitian, hAv, real_inner_smul_right]
  have hav₂ : inner ℝ a v ^ 2 ≤ α * s := by
    have hvu : |inner ℝ u v| ≤ ‖u‖ := by
      simpa only [hv, mul_one] using abs_real_inner_le_norm u v
    have hsq : inner ℝ u v ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← sq_abs (inner ℝ u v)]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hvu
    rw [hav, mul_pow]
    exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans (by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left hαu hα.le)
  have hCv : inner ℝ v (op C v) = α + inner ℝ a v ^ 2 / 4 := by
    rw [quadratic_update_apply A a v, hAv, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one, real_inner_comm a v]
    ring_nf
  have hlo : hT.1.eigenvalues k ^ 2 ≤ α * (1 + s / 4) := by
    have h := (hTB₂ v).1
    rw [hv, one_pow, mul_one, hCv] at h
    nlinarith only [h, hav₂]
  have hCu : inner ℝ u (op C u) = s * (1 + s / 4) := by
    rw [quadratic_update_apply A a u, hAu, inner_add_right, real_inner_smul_right,
      real_inner_comm a u]
    change s + s / 4 * s = _
    ring_nf
  have hhi : α * (1 + s / 4) ≤ hT.1.eigenvalues l ^ 2 := by
    have h := (hTB₂ u).2
    rw [hCu] at h
    apply (mul_le_mul_iff_left₀ (pow_pos (norm_pos_iff.mpr hu) 2)).mp
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hαu (by positivity)).trans h
  let x := Real.sqrt (α * (1 + s / 4))
  have hx : 0 < x := by dsimp [x]; positivity
  have hx₂ : x ^ 2 = α * (1 + s / 4) := by dsimp [x]; rw [Real.sq_sqrt (by positivity)]
  have hdetT := volume_profile_of_between_eigenvalues hT htrace
    ((sq_le_sq₀ (hT.eigenvalues_pos k).le hx.le).mp (hx₂ ▸ hlo))
    ((sq_le_sq₀ hx.le (hT.eigenvalues_pos l).le).mp (hx₂ ▸ hhi))
  have hdetsq : T.det ^ 2 = A.det * (1 + s / 4) := by
    rw [pow_two, ← Matrix.det_mul, hT₂]
    exact quadratic_update_det hA a
  have hdet₂ : T.det ^ 2 ≤ (x * Real.exp (1 - x)) ^ 2 :=
    (sq_le_sq₀ hT.det_pos.le (by positivity)).mpr hdetT
  rw [hdetsq, mul_pow, hx₂, pow_two (Real.exp (1 - x)), ← Real.exp_add,
    show 1 - x + (1 - x) = 2 - 2 * x by ring] at hdet₂
  apply (mul_le_mul_iff_left₀ (show 0 < 1 + s / 4 by positivity)).mp
  rw [mul_right_comm]
  exact hdet₂

private theorem det_le_of_center_outside_openEllipsoid [Nonempty m] {S : Set V}
    (hc : Convex ℝ S) (hclosed : IsClosed S) (hB : IsJohnEllipsoid S B)
    {A : Matrix m m ℝ} (hA : A.PosDef) (a : V)
    (hsub : affineEllipsoid a (ellipsoidLinearPart A hA.det_pos.ne') ⊆ S)
    (hcut : 1 ≤ ‖op A⁻¹ a‖) : A.det ≤ 843 / 1000 := by
  let u := op A⁻¹ a
  let s := inner ℝ a u
  let C := A + (1 / 4 : ℝ) • vecMulVec a.ofLp a.ofLp
  let T := CFC.sqrt C
  let b := (1 / 2 : ℝ) • a
  let t := inner ℝ b (op T⁻¹ b)
  have ha : a ≠ 0 := by
    intro h
    rw [h, map_zero, norm_zero] at hcut
    norm_num at hcut
  have hb : b ≠ 0 := smul_ne_zero (by norm_num) ha
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ hA.1.eigenvalues Finset.univ_nonempty
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ hA.1.eigenvalues Finset.univ_nonempty
  let α := hA.1.eigenvalues i
  have hα : 0 < α := hA.eigenvalues_pos i
  have hAu : op A u = a := matrix_apply_inverse hA a
  have hs : α ≤ s := calc
    _ ≤ α * ‖u‖ ^ 2 := by
      have h := (sq_le_sq₀ zero_le_one (norm_nonneg u)).mpr hcut
      rw [one_pow] at h
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h hα.le
    _ ≤ s := by
      have h := (quadratic_bounds hA i j (fun k ↦ hi k (Finset.mem_univ _))
        (fun k ↦ hj k (Finset.mem_univ _)) u).1
      rw [hAu, real_inner_comm a u] at h
      exact h
  have hs₀ : 0 < s := hα.trans_le hs
  have hC : C.PosDef := ellipsoidQuadraticUpdate_posDef hA a
  have hT : T.PosDef := posDef_sqrt hC
  have hT₂ : T * T = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hTsub := intermediateEllipsoid_subset hc hclosed hB.2.1 hA a hsub
  have htrace : T.trace ≤ (Fintype.card m : ℝ) :=
    trace_le_card_of_unitBall_maximum hc hB hT _ hTsub
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ hT.1.eigenvalues Finset.univ_nonempty
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image Finset.univ hT.1.eigenvalues Finset.univ_nonempty
  let β := hT.1.eigenvalues k
  have hβ : 0 < β := hT.eigenvalues_pos k
  have hβ' : β ≤ 1 := by
    have hsum := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset m)) ↦
      hk l (Finset.mem_univ _)
    have h₀ : (0 : ℝ) < Fintype.card m := by
      exact_mod_cast Fintype.card_pos (α := m)
    rw [hT.1.trace_eq_sum_eigenvalues] at htrace
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    apply (mul_le_mul_iff_right₀ h₀).mp
    simpa only [mul_one] using hsum.trans htrace
  have hCu : op C u = (1 + s / 4) • a := by
    rw [quadratic_update_apply, hAu, add_smul, one_smul]
  have hTlu : op T u = (1 + s / 4) • op T⁻¹ a := by
    have h := congrArg (op T⁻¹) hCu
    rw [map_smul, ← hT₂, map_mul, mul_apply_eq_comp, matrix_inverse_apply hT] at h
    exact h
  have hTb : op T⁻¹ b = (2 * (1 + s / 4))⁻¹ • op T u := by
    rw [show b = (1 / 2 : ℝ) • a from rfl, map_smul, hTlu, smul_smul]
    congr 1
    field_simp [show 1 + s / 4 ≠ 0 by positivity]
  have hTnorm : ‖op T u‖ ^ 2 = s * (1 + s / 4) := by
    rw [← real_inner_self_eq_norm_sq, symm_toEuclideanCLM hT.isHermitian, ← mul_apply_eq_comp,
      ← map_mul, hT₂, hCu, real_inner_smul_right, real_inner_comm a u]
    exact mul_comm _ _
  have hnorm : ‖op T⁻¹ b‖ ^ 2 = s / (4 + s) := by
    rw [hTb, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hTnorm]
    have hden : 0 < 4 + s := by positivity
    field_simp
    ring_nf
  have ht : β * (s / (4 + s)) ≤ t := by
    rw [← hnorm]
    have h := (quadratic_bounds hT k l (fun j ↦ hk j (Finset.mem_univ _))
      (fun j ↦ hl j (Finset.mem_univ _)) (op T⁻¹ b)).1
    rw [matrix_apply_inverse hT, real_inner_comm b (op T⁻¹ b)] at h
    exact h
  have hD := intermediate_volume_profile hc hclosed hB hA a ha hsub i j
    (fun k ↦ hi k (Finset.mem_univ _)) (fun k ↦ hj k (Finset.mem_univ _))
  have hE := intermediate_volume_profile hc hclosed hB hT b hb hTsub k l
    (fun j ↦ hk j (Finset.mem_univ _)) (fun j ↦ hl j (Finset.mem_univ _))
  have hDE : T.det ^ 2 = A.det * (1 + s / 4) := by
    rw [pow_two, ← Matrix.det_mul, hT₂]
    exact quadratic_update_det hA a
  exact johnCut_scalar_bound hα hβ hβ' hs ht hD hE hT.det_pos.le hDE

private theorem exists_posDef_affineEllipsoid (a : V) (L : V ≃L[ℝ] V) :
    ∃ (A : Matrix m m ℝ) (hA : A.PosDef),
      affineEllipsoid a L = affineEllipsoid a (ellipsoidLinearPart A hA.det_pos.ne') := by
  let basis := (EuclideanSpace.basisFun m ℝ).toBasis
  let M := LinearMap.toMatrix basis basis L.toLinearEquiv.toLinearMap
  have hM : toEuclideanLin M = L.toLinearEquiv.toLinearMap := by
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix _ _ _
  have hdetM : M.det ≠ 0 := by
    rw [LinearMap.det_toMatrix]
    exact (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  obtain ⟨U, A, hpolar⟩ := Matrix.exists_isPolarDecomposition_conjTranspose M le_rfl
  have hMA : M = A * Uᴴ := hpolar.eq_mul_conjTranspose
  have hdetA : A.det ≠ 0 := by
    rw [hMA, Matrix.det_mul] at hdetM
    exact left_ne_zero_of_mul hdetM
  have hA : A.PosDef := hpolar.posSemidef.posDef_iff_det_ne_zero.mpr hdetA
  let G := Matrix.unitaryLinearIsometryEquiv hpolar.mem_unitaryGroup
  have hLG (z : V) : L (G z) = op A z := by
    rw [show G z = toEuclideanLin U z from Matrix.unitaryLinearIsometryEquiv_apply _ z]
    change L.toLinearEquiv.toLinearMap (toEuclideanLin U z) = toEuclideanLin A z
    rw [← hM, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hMA, Matrix.mul_assoc,
      hpolar.conjTranspose_mul_self, Matrix.mul_one]
  refine ⟨A, hA, ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨G.symm z, ?_, ?_⟩
    · simpa only [mem_closedBall, dist_zero_right, G.symm.norm_map] using hz
    · change a + op A (G.symm z) = a + L z
      rw [← hLG, G.apply_symm_apply]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨G z, ?_, ?_⟩
    · simpa only [mem_closedBall, dist_zero_right, G.norm_map] using hz
    · change a + L (G z) = a + op A z
      rw [hLG]

private theorem norm_one_le_of_zero_notMem_interior {A : Matrix m m ℝ}
    (hA : A.PosDef) (a : V)
    (h : 0 ∉ interior (affineEllipsoid a (ellipsoidLinearPart A hA.det_pos.ne'))) :
    1 ≤ ‖op A⁻¹ a‖ := by
  by_contra! hn
  let L := ellipsoidLinearPart A hA.det_pos.ne'
  let f : V → V := fun z ↦ a + L z
  have hopen : IsOpenMap f := (isOpenMap_add_left a).comp L.isOpenMap
  have hmem : -(op A⁻¹ a) ∈ interior B := by
    apply ball_subset_interior_closedBall
    simpa only [mem_ball, dist_zero_right, norm_neg] using hn
  apply h
  apply hopen.image_interior_subset _
  refine ⟨-(op A⁻¹ a), hmem, ?_⟩
  change a + op A (-(op A⁻¹ a)) = 0
  rw [map_neg, matrix_apply_inverse hA, add_neg_cancel]

omit [DecidableEq m] in
private theorem unitBall_volume_le_of_zero_notMem_interior [Nonempty m] {S F : Set V}
    (hc : Convex ℝ S) (hclosed : IsClosed S) (hB : IsJohnEllipsoid S B)
    (hF : IsAffineEllipsoid F) (hsub : F ⊆ S) (hcut : 0 ∉ interior F) :
    volume F ≤ ENNReal.ofReal (843 / 1000) * volume B := by
  classical
  obtain ⟨a, L, rfl⟩ := hF
  obtain ⟨A, hA, heq⟩ := exists_posDef_affineEllipsoid a L
  rw [heq] at hsub hcut ⊢
  have hdet := det_le_of_center_outside_openEllipsoid hc hclosed hB hA a hsub
    (norm_one_le_of_zero_notMem_interior hA a hcut)
  rw [volume_affineEllipsoid, det_ellipsoidLinearPart, abs_of_nonneg hA.det_pos.le]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hdet) zero_le

omit [DecidableEq m] in
private theorem johnEllipsoid_volume_le_of_center_notMem_interior [Nonempty m] {S F : Set V}
    (hS : convexBody S) {c : V} {L : V ≃L[ℝ] V}
    (hE : IsJohnEllipsoid S (affineEllipsoid c L))
    (hF : IsAffineEllipsoid F) (hsub : F ⊆ S) (hcut : c ∉ interior F) :
    volume F ≤ ENNReal.ofReal (843 / 1000) * volume (affineEllipsoid c L) := by
  classical
  let f : V → V := fun x ↦ -(L.symm c) + L.symm x
  let g : V → V := fun x ↦ c + L x
  let T := f '' S
  have hfg (x : V) : f (g x) = x := by simp [f, g, map_add]
  have hgf (x : V) : g (f x) = x := by simp [f, g, map_add]
  have hg_image (Y : Set V) : g '' (f '' Y) = Y := by
    rw [image_image, show (fun x ↦ g (f x)) = id from funext hgf, image_id]
  have hB : f '' affineEllipsoid c L = B := by
    change f '' (g '' B) = B
    rw [image_image, show (fun x ↦ f (g x)) = id from funext hfg, image_id]
  have hmax := hE.affine_image (-(L.symm c)) L.symm
  change IsJohnEllipsoid T (f '' affineEllipsoid c L) at hmax
  rw [hB] at hmax
  have hconv : Convex ℝ T := by
    change Convex ℝ ((fun x ↦ -(L.symm c) + L.symm x) '' S)
    rw [← image_image]
    exact (hS.2.1.linear_image L.symm.toLinearEquiv.toLinearMap).vadd (-(L.symm c))
  have hclosed : IsClosed T := (hS.1.image (continuous_const.add L.symm.continuous)).isClosed
  have hcut' : 0 ∉ interior (f '' F) := by
    intro h
    have hopen : IsOpenMap g := (isOpenMap_add_left c).comp L.isOpenMap
    have h' : g 0 ∈ interior (g '' (f '' F)) :=
      hopen.image_interior_subset _ ⟨0, h, rfl⟩
    rw [hg_image, show g 0 = c by simp [g]] at h'
    exact hcut h'
  have hF' : IsAffineEllipsoid (f '' F) := by
    obtain ⟨a, K, rfl⟩ := hF
    exact ⟨_, K.trans L.symm, image_affineEllipsoid _ a L.symm K⟩
  have hvol := unitBall_volume_le_of_zero_notMem_interior hconv hclosed hmax hF'
    (image_mono hsub) hcut'
  have hmain := mul_le_mul_of_nonneg_left hvol
    (zero_le (a := ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|))
  rw [← mul_left_comm, ← volume_affineEllipsoid c L] at hmain
  obtain ⟨a, K, hK⟩ := hF'
  rw [hK, ← volume_image_affineEllipsoid c a L K, ← hK] at hmain
  change volume (g '' (f '' F)) ≤ _ at hmain
  rwa [hg_image] at hmain

omit [DecidableEq m] in
private theorem exists_positive_projection_in_ball {c a : V} {r : ℝ}
    (hr : 0 < r) (ha : a ≠ 0) :
    ∃ x ∈ ball c r, 0 < inner ℝ a (x - c) := by
  let δ := r / (2 * ‖a‖)
  have ha₀ : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨c + δ • a, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_comm c, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ]
    dsimp [δ]
    field_simp
    nlinarith [mul_pos hr ha₀]
  · rw [add_comm c, add_sub_cancel_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos hδ (pow_pos ha₀ 2)

omit [DecidableEq m] in
private theorem center_notMem_interior_cut {c a : V} (ha : a ≠ 0) {F : Set V}
    (hsub : F ⊆ {x | inner ℝ a (x - c) ≤ 0}) : c ∉ interior F := by
  intro h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨x, hx, hxpos⟩ := exists_positive_projection_in_ball hr ha (c := c)
  exact (not_le_of_gt hxpos) (hsub (hball hx))

omit [DecidableEq m] in
private theorem convexBody_inter_halfSpace_le {S : Set V} (hS : convexBody S)
    {c a : V} (hc : c ∈ interior S) (ha : a ≠ 0) :
    convexBody (S ∩ {x | inner ℝ a (x - c) ≤ 0}) := by
  have hcont : Continuous fun x : V ↦ inner ℝ a (x - c) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  refine ⟨hS.1.inter_right (isClosed_le hcont continuous_const), hS.2.1.inter ?_, ?_⟩
  · have hconv := convex_halfSpace_le (innerSL ℝ a).toLinearMap.isLinear (inner ℝ a c)
    convert hconv using 1
    ext x
    simp only [mem_ofPred_eq, inner_sub_right, sub_nonpos, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply]
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
    obtain ⟨x, hx, hxpos⟩ := exists_positive_projection_in_ball hr (neg_ne_zero.mpr ha) (c := c)
    have hneg : inner ℝ a (x - c) < 0 := by simpa only [inner_neg_left, neg_pos] using hxpos
    have hS' : x ∈ interior S := (isOpen_ball.subset_interior_iff.mpr hball) hx
    have hopen : IsOpen {y | inner ℝ a (y - c) < 0} := isOpen_lt hcont continuous_const
    have hsubset : {y | inner ℝ a (y - c) < 0} ⊆ {y | inner ℝ a (y - c) ≤ 0} := by
      intro y hy
      exact le_of_lt (show inner ℝ a (y - c) < 0 from hy)
    have hhalf : x ∈ interior {y | inner ℝ a (y - c) ≤ 0} :=
      (hopen.subset_interior_iff.mpr hsubset) hneg
    rw [interior_inter]
    exact ⟨x, hS', hhalf⟩

omit [DecidableEq m] in
/-- The central hyperplane of a John ellipsoid divides the original convex body
into two compact convex bodies with nonempty interior. -/
theorem johnEllipsoid_centralCut_convexBody {S : Set V} (hS : convexBody S)
    {c : V} {L : V ≃L[ℝ] V} (hE : IsJohnEllipsoid S (affineEllipsoid c L))
    {a : V} (ha : a ≠ 0) :
    convexBody (S ∩ {x | inner ℝ a (x - c) ≤ 0}) ∧
      convexBody (S ∩ {x | 0 ≤ inner ℝ a (x - c)}) := by
  have hmem : c ∈ interior (affineEllipsoid c L) :=
    ((isOpenMap_add_left c).comp L.isOpenMap).image_interior_subset _
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one), by simp⟩
  have hc : c ∈ interior S := interior_mono hE.2.1 hmem
  exact ⟨convexBody_inter_halfSpace_le hS hc ha,
    by simpa only [inner_neg_left, neg_nonpos] using
      convexBody_inter_halfSpace_le hS hc (neg_ne_zero.mpr ha)⟩

omit [DecidableEq m] in
/-- **Theorem 2.3** of [ye1997interior], one closed half-space. The John volume
inside a central cut is at most $843/1000$ times the original John volume. -/
theorem johnEllipsoid_centralCut_volume_le [Nonempty m] {S F : Set V}
    (hS : convexBody S) {c : V} {L : V ≃L[ℝ] V}
    (hE : IsJohnEllipsoid S (affineEllipsoid c L)) {a : V} (ha : a ≠ 0)
    (hF : IsJohnEllipsoid (S ∩ {x | inner ℝ a (x - c) ≤ 0}) F) :
    volume F ≤ ENNReal.ofReal (843 / 1000) * volume (affineEllipsoid c L) :=
  johnEllipsoid_volume_le_of_center_notMem_interior hS hE hF.1
    (hF.2.1.trans inter_subset_left)
    (center_notMem_interior_cut ha (hF.2.1.trans inter_subset_right))

omit [DecidableEq m] in
/-- **Theorem 2.3** of [ye1997interior]. Each closed central half of a convex body
has John volume at most $843/1000$ times that of the body. -/
theorem theorem_2_3 [Nonempty m] {S Fneg Fpos : Set V}
    (hS : convexBody S) {c : V} {L : V ≃L[ℝ] V}
    (hE : IsJohnEllipsoid S (affineEllipsoid c L)) {a : V} (ha : a ≠ 0)
    (hneg : IsJohnEllipsoid (S ∩ {x | inner ℝ a (x - c) ≤ 0}) Fneg)
    (hpos : IsJohnEllipsoid (S ∩ {x | 0 ≤ inner ℝ a (x - c)}) Fpos) :
    volume Fneg ≤ ENNReal.ofReal (843 / 1000) * volume (affineEllipsoid c L) ∧
      volume Fpos ≤ ENNReal.ofReal (843 / 1000) * volume (affineEllipsoid c L) := by
  refine ⟨johnEllipsoid_centralCut_volume_le hS hE ha hneg, ?_⟩
  exact johnEllipsoid_centralCut_volume_le hS hE (neg_ne_zero.mpr ha)
    (by simpa only [inner_neg_left, neg_nonpos] using hpos)

end Ye
