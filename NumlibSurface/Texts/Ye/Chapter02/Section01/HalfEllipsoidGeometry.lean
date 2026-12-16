/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import NumlibSurface.Texts.Ye.Chapter02.Section01

/-!
# Ye, Section 2.1: Geometric construction of enclosing ellipsoids

The enclosing ellipsoid for a coordinate half of the unit ball is given by
explicit axis radii. A reflection aligns an arbitrary cut normal with a coordinate.
This is §2.1 of [ye1997interior].
-/

open Matrix MeasureTheory Metric Set
open scoped ENNReal Matrix

namespace Ye

private theorem halfEllipsoid_ratio (d : ℕ) (hd : 1 < d) :
    let D := (d : ℝ)
    let a := D / (D + 1)
    let q := 1 - 1 / D ^ 2
    a * ((Real.sqrt q)⁻¹) ^ (d - 1) ≤ Real.exp (-1 / (2 * (D + 1))) := by
  let D := (d : ℝ)
  let a := D / (D + 1)
  let q := 1 - 1 / D ^ 2
  have hD : 1 < D := by
    change 1 < (d : ℝ)
    exact_mod_cast hd
  have hD₀ : 0 < D := by linarith
  have hD₁ : 0 < D + 1 := by positivity
  have hD₂ : 0 < D ^ 2 - 1 := by nlinarith
  have ha : 0 < a := div_pos hD₀ hD₁
  have hq : 0 < q := sub_pos.mpr <| (div_lt_iff₀ (by positivity : 0 < D ^ 2)).mpr (by linarith)
  have hroot : 0 < (Real.sqrt q)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hq)
  have hla : Real.log a ≤ -1 / (D + 1) := by
    have h := Real.log_le_sub_one_of_pos ha
    convert h using 1
    dsimp [a]
    field_simp
    ring
  have hlq : -Real.log q ≤ 1 / (D ^ 2 - 1) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv] at h
    convert h using 1
    dsimp [q]
    field_simp
    ring
  change a * ((Real.sqrt q)⁻¹) ^ (d - 1) ≤ Real.exp (-1 / (2 * (D + 1)))
  rw [← Real.log_le_log_iff (mul_pos ha (pow_pos hroot _)) (Real.exp_pos _),
    Real.log_mul ha.ne' (pow_ne_zero _ hroot.ne'), Real.log_pow, Real.log_inv,
    Real.log_sqrt hq.le, Real.log_exp, Nat.cast_sub (Nat.le_of_lt hd), Nat.cast_one]
  have hmul := mul_le_mul_of_nonneg_left hlq (show 0 ≤ (D - 1) / 2 by linarith)
  have heq : (D - 1) / 2 * (1 / (D ^ 2 - 1)) = 1 / (2 * (D + 1)) := by
    field_simp
    ring
  rw [heq] at hmul
  let t := 1 / (2 * (D + 1))
  have htwo : -1 / (D + 1) = -2 * t := by
    dsimp [t]
    field_simp
  have hmul' : (D - 1) * -(Real.log q / 2) ≤ t := by
    convert hmul using 1
    ring
  change Real.log a + (D - 1) * -(Real.log q / 2) ≤ -1 / (2 * (D + 1))
  rw [neg_div]
  calc
    Real.log a + (D - 1) * -(Real.log q / 2) ≤ -2 * t + t :=
      add_le_add (hla.trans_eq htwo) hmul'
    _ = -t := by ring

variable {m : Type*} [Fintype m]

private theorem exists_diagonal_affineLinearPart (d : m → ℝ) (hd : ∀ i, d i ≠ 0) :
    ∃ K : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m,
      (∀ x i, K x i = d i * x i) ∧
        LinearMap.det K.toLinearEquiv.toLinearMap = ∏ i, d i := by
  classical
  let T := Matrix.toEuclideanLin (Matrix.diagonal d)
  have hdet : LinearMap.det T = ∏ i, d i := by
    dsimp only [T]
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun m ℝ).toBasis,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin, Matrix.det_diagonal]
  have hne : LinearMap.det T ≠ 0 := hdet.symm ▸ Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hd i)
  let K := (T.equivOfDetNeZero hne).toContinuousLinearEquiv
  refine ⟨K, ?_, hdet⟩
  intro x i
  change T x i = d i * x i
  simp [T, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]


open Classical in
/-- The coordinate half of the unit ball has an enclosing ellipsoid with center
$1/(D+1)$ along the cut axis, axis radius $D/(D+1)$, and transverse radius
$D/\sqrt{D^2-1}$ when the dimension $D$ exceeds one. Its determinant is at most
$\exp(-1/(2(D+1)))$. -/
theorem exists_enclosingEllipsoid_coordinateHalfBall
    (i : m) (hd : 1 < Fintype.card m) :
    let D := (Fintype.card m : ℝ)
    let c : EuclideanSpace ℝ m := WithLp.toLp 2 (fun j ↦ if j = i then 1 / (D + 1) else 0)
    let s : m → ℝ := fun j ↦ if j = i then D / (D + 1) else (Real.sqrt (1 - 1 / D ^ 2))⁻¹
    ∃ K : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m,
      (∀ x j, K x j = s j * x j) ∧
        {x ∈ closedBall 0 1 | 0 ≤ x i} ⊆ affineEllipsoid c K ∧
        |LinearMap.det K.toLinearEquiv.toLinearMap| ≤
          Real.exp (-1 / (2 * (D + 1))) := by
  classical
  let D := (Fintype.card m : ℝ)
  let u := 1 / (D + 1)
  let a := D / (D + 1)
  let q := 1 - 1 / D ^ 2
  let b := (Real.sqrt q)⁻¹
  let c : EuclideanSpace ℝ m := WithLp.toLp 2 (fun j ↦ if j = i then u else 0)
  let s : m → ℝ := fun j ↦ if j = i then a else b
  have hD : 1 < D := by
    change 1 < (Fintype.card m : ℝ)
    exact_mod_cast hd
  have hD₀ : 0 < D := by linarith
  have hD₁ : 0 < D + 1 := by positivity
  have ha : 0 < a := div_pos hD₀ hD₁
  have hq : 0 < q := sub_pos.mpr <| (div_lt_iff₀ (by positivity : 0 < D ^ 2)).mpr (by nlinarith)
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr hq)
  have hb2 : b ^ 2 = q⁻¹ := by dsimp [b]; rw [inv_pow, Real.sq_sqrt hq.le]
  have hs (j : m) : 0 < s j := by
    dsimp only [s]
    split_ifs <;> assumption
  obtain ⟨K, hK, hdet⟩ := exists_diagonal_affineLinearPart s fun j ↦ (hs j).ne'
  have hprod : ∏ j, s j = a * b ^ (Fintype.card m - 1) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_comm]
    have hh : ∏ j ∈ Finset.univ.erase i, s j = ∏ _j ∈ Finset.univ.erase i, b := by
      apply Finset.prod_congr rfl
      intro j hj
      exact ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [hh, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    simp [s]
  refine ⟨K, hK, ?_, ?_⟩
  · intro x hx
    let t := x i
    let R := ∑ j ∈ Finset.univ.erase i, (x j) ^ 2
    have ht₀ : 0 ≤ t := hx.2
    have hxnorm : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx.1
    have ht₁ : t ≤ 1 := (le_abs_self _).trans ((PiLp.norm_apply_le x i).trans hxnorm)
    have hR : R ≤ 1 - t ^ 2 := by
      have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      rw [PiLp.norm_sq_eq_of_L2] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsq
      change R + t ^ 2 ≤ 1 at hsq
      linarith
    have hKi (j : m) : K.symm (x - c) j = (x j - c j) / s j := by
      have he := hK (K.symm (x - c)) j
      rw [K.apply_symm_apply] at he
      exact (eq_div_iff (hs j).ne').mpr (by simpa [PiLp.sub_apply, mul_comm] using he.symm)
    have hnorm : ‖K.symm (x - c)‖ ^ 2 = ((t - u) / a) ^ 2 + q * R := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, hKi]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_comm]
      have hsum : (∑ j ∈ Finset.univ.erase i, ((x j - c j) / s j) ^ 2) = q * R := by
        rw [show R = ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 from rfl, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        simp [c, s, Finset.ne_of_mem_erase hj, div_pow, hb2, mul_comm]
      rw [hsum]
      simp [c, s, t]
    have heq : ((t - u) / a) ^ 2 + q * (1 - t ^ 2) =
        1 + (2 * (D + 1) / D ^ 2) * (t * (t - 1)) := by
      dsimp [u, a, q]
      field_simp
      ring
    have hmain : ‖K.symm (x - c)‖ ^ 2 ≤ 1 := calc
      ‖K.symm (x - c)‖ ^ 2 = ((t - u) / a) ^ 2 + q * R := hnorm
      _ ≤ ((t - u) / a) ^ 2 + q * (1 - t ^ 2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hR hq.le) _
      _ ≤ 1 := by
        rw [heq]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonneg_of_nonpos ht₀ (sub_nonpos.mpr ht₁)))
    exact mem_affineEllipsoid.mpr (by nlinarith [norm_nonneg (K.symm (x - c))])
  · rw [hdet, hprod, abs_of_pos (mul_pos ha (pow_pos hb _))]
    exact halfEllipsoid_ratio (Fintype.card m) hd

/-- In dimension one the half interval is enclosed by shifting the center by one half and
scaling the unit interval by one half. This satisfies the same determinant bound. -/
theorem exists_enclosingEllipsoid_coordinateHalfBall_oneDim
    (i : m) (hd : Fintype.card m = 1) :
    ∃ (c : EuclideanSpace ℝ m) (K : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m),
      {x ∈ closedBall (0 : EuclideanSpace ℝ m) 1 | 0 ≤ x i} ⊆ affineEllipsoid c K ∧
        |LinearMap.det K.toLinearEquiv.toLinearMap| ≤
          Real.exp (-1 / (2 * ((Fintype.card m : ℝ) + 1))) := by
  classical
  have : Subsingleton m := Fintype.card_le_one_iff_subsingleton.mp hd.le
  let c : EuclideanSpace ℝ m := WithLp.toLp 2 (fun _ ↦ 1 / 2)
  obtain ⟨K, hK, hdet⟩ := exists_diagonal_affineLinearPart (fun _ : m ↦ (1 / 2 : ℝ))
    (fun _ ↦ by norm_num)
  refine ⟨c, K, ?_, ?_⟩
  · intro x hx
    have hxnorm : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx.1
    have hxi : x i ≤ 1 := (le_abs_self _).trans ((PiLp.norm_apply_le x i).trans hxnorm)
    have hxlo : 0 ≤ x i := hx.2
    have hKi : K.symm (x - c) i = 2 * x i - 1 := by
      have he := hK (K.symm (x - c)) i
      rw [K.apply_symm_apply] at he
      change x i - 1 / 2 = 1 / 2 * K.symm (x - c) i at he
      linarith
    have hnorm : ‖K.symm (x - c)‖ ^ 2 = (2 * x i - 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_eq_single i _ (fun hi ↦ (hi (Finset.mem_univ i)).elim), hKi]
      intro j _ hj
      exact (hj (Subsingleton.elim j i)).elim
    have habs : |2 * x i - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    apply mem_affineEllipsoid.mpr
    have hsquare : (2 * x i - 1) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (2 * x i - 1), abs_nonneg (2 * x i - 1)]
    nlinarith [norm_nonneg (K.symm (x - c))]
  · rw [hdet, Finset.prod_const, Finset.card_univ, hd]
    norm_num
    exact (by norm_num : (1 / 2 : ℝ) ≤ -(1 / 4 : ℝ) + 1).trans
      (Real.add_one_le_exp (-(1 / 4 : ℝ)))

open Classical in
/-- For a nonzero normal $a$, an orthogonal change of coordinates sends the unit vector
in the direction of $a$ to a coordinate unit vector. The corresponding coordinate is the
inner product against the normalized $a$. -/
theorem exists_align_cut_normal [Nonempty m] (a : EuclideanSpace ℝ m) (ha : a ≠ 0) :
    ∃ (i : m) (Q : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ m),
      Q (‖a‖⁻¹ • a) = EuclideanSpace.single i (1 : ℝ) ∧
        ∀ z, Q z i = ‖a‖⁻¹ * inner ℝ a z := by
  classical
  let i : m := Classical.arbitrary m
  let e := EuclideanSpace.single i (1 : ℝ)
  let u := ‖a‖⁻¹ • a
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have he : ‖e‖ = 1 := by simp [e]
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖a‖⁻¹ • a from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha'), inv_mul_cancel₀ ha'.ne']
  let Q : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ m :=
    (ℝ ∙ (u - e))ᗮ.reflection
  have hQ : Q u = e := Submodule.reflection_sub (hu.trans he.symm)
  refine ⟨i, Q, hQ, fun z ↦ ?_⟩
  calc
    Q z i = inner ℝ e (Q z) := by simp [e, EuclideanSpace.inner_single_left]
    _ = inner ℝ u z := by rw [← hQ, Q.inner_map_map]
    _ = _ := real_inner_smul_left _ _ _


end Ye
