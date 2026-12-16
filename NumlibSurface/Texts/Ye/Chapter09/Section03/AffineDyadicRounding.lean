/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Floor.Ring
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedPhaseI

/-!
# Ye, Section 9.3.3: Dyadic rounding inside a rational affine subspace
-/

open Matrix
open scoped Matrix

namespace Ye

namespace BinaryRational

/-- Round a real number down to the binary grid of mesh 2⁻ᵖ. -/
noncomputable def dyadicFloor (p : ℕ) (v : ℝ) : BinaryRational :=
  ⟨⌊v * (2 : ℝ) ^ p⌋, 2 ^ p, pow_pos (by decide) _⟩

/-- A dyadic floor moves its argument by less than one grid interval. -/
theorem dyadicFloor_error (p : ℕ) (v : ℝ) :
    0 ≤ v - (dyadicFloor p v).value ∧ v - (dyadicFloor p v).value < ((2 : ℝ) ^ p)⁻¹ := by
  let d := (2 : ℝ) ^ p
  have hd : 0 < d := by positivity
  have he : (dyadicFloor p v).value = ⌊v / d⁻¹⌋ * d⁻¹ := by
    simp [dyadicFloor, value, d, div_eq_mul_inv]
  rw [he]
  exact ⟨Int.sub_floor_div_mul_nonneg _ (inv_pos.mpr hd),
    Int.sub_floor_div_mul_lt _ (inv_pos.mpr hd)⟩

/-- A bounded coordinate has a dyadic floor whose integer numerator fits
the sum of the coordinate exponent and the chosen grid precision. -/
theorem dyadicFloor_numerator_le (p r : ℕ) {v : ℝ} (hv : |v| ≤ (2 : ℝ) ^ r) :
    ((dyadicFloor p v).numerator.natAbs : ℝ) ≤ 2 ^ (p + r + 1) := by
  let d := (2 : ℝ) ^ p
  let e := (2 : ℝ) ^ (p + r)
  have hd : 0 ≤ d := by positivity
  have he : 1 ≤ e := one_le_pow₀ (by norm_num)
  have h := Int.floor_le (v * d)
  have h' := Int.lt_floor_add_one (v * d)
  have hde : |v * d| ≤ e := by
    rw [abs_mul, abs_of_nonneg hd, mul_comm, show e = d * 2 ^ r by simp [d, e, pow_add]]
    exact mul_le_mul_of_nonneg_left hv hd
  change (⌊v * d⌋.natAbs : ℝ) ≤ _
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, pow_add, pow_one]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hde).1, h', he], by
    linarith only [(abs_le.mp hde).2, h, he]⟩

end BinaryRational

variable {i j k : Type*} [Fintype i] [Fintype j]

/-- Reconstruct a point of a rational affine chart after rounding its
independent parameters. The output shares denominator D·2ᵖ. -/
noncomputable def affineDyadicRound (D : ℕ) (hD : 0 < D) (b : i → ℤ)
    (V : Matrix i j ℤ) (p : ℕ) (v : j → ℝ) (r : i) : BinaryRational :=
  ⟨(2 ^ p : ℤ) * b r + ∑ c, V r c * (BinaryRational.dyadicFloor p (v c)).numerator,
    D * 2 ^ p, Nat.mul_pos hD (pow_pos (by decide) _)⟩

omit [Fintype i] in
/-- Rounding the independent parameters preserves the affine representation exactly. -/
theorem affineDyadicRound_value (D : ℕ) (hD : 0 < D) (b : i → ℤ)
    (V : Matrix i j ℤ) (p : ℕ) (v : j → ℝ) :
    (fun r ↦ (affineDyadicRound D hD b V p v r).value) =
      ((D : ℝ)⁻¹ • (fun r ↦ (b r : ℝ))) +
        (D : ℝ)⁻¹ • (V.map (Int.castRingHom ℝ) *ᵥ fun c ↦
          (BinaryRational.dyadicFloor p (v c)).value) := by
  funext r
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  simp only [affineDyadicRound, BinaryRational.value, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sum,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mulVec_apply_eq_sum, Matrix.map_apply,
    Int.coe_castRingHom, BinaryRational.dyadicFloor]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  field_simp [hd.ne']

/-- A displacement obtained by rounding kernel coordinates preserves each
equation of the original affine system exactly. -/
theorem affineDyadicRound_preserves {D : ℕ} (hD : 0 < D) (b : i → ℤ) (V : Matrix i j ℤ)
    (A : Matrix k i ℝ) (rhs : k → ℝ)
    (hb : A *ᵥ ((D : ℝ)⁻¹ • (fun r ↦ (b r : ℝ))) = rhs)
    (hV : A * V.map (Int.castRingHom ℝ) = 0) (p : ℕ) (v : j → ℝ) :
    A *ᵥ (fun r ↦ (affineDyadicRound D hD b V p v r).value) = rhs := by
  rw [affineDyadicRound_value, mulVec_add, hb, mulVec_smul, mulVec_mulVec, hV, zero_mulVec,
    smul_zero, add_zero]

omit [Fintype i] in
/-- The coordinate error of the affine reconstruction is bounded by the
kernel dimension times the largest basis coefficient and the mesh. -/
theorem affineDyadicRound_error {D : ℕ} (hD : 0 < D) (b : i → ℤ) (V : Matrix i j ℤ)
    (p : ℕ) (v : j → ℝ) {M : ℝ} (hM : 0 ≤ M) (hV : ∀ r c, |(V r c : ℝ)| ≤ M)
    (r : i) :
    |(affineDyadicRound D hD b V p v r).value -
      ((D : ℝ)⁻¹ • (fun t ↦ (b t : ℝ)) +
        (D : ℝ)⁻¹ • (V.map (Int.castRingHom ℝ) *ᵥ v)) r| ≤
      (D : ℝ)⁻¹ * ((Fintype.card j : ℝ) * M * ((2 : ℝ) ^ p)⁻¹) := by
  let w := fun c ↦ (BinaryRational.dyadicFloor p (v c)).value
  let W := V.map (Int.castRingHom ℝ)
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have he : (affineDyadicRound D hD b V p v r).value -
      ((D : ℝ)⁻¹ • (fun t ↦ (b t : ℝ)) + (D : ℝ)⁻¹ • (W *ᵥ v)) r =
        (D : ℝ)⁻¹ * ((W *ᵥ (w - v)) r) := by
    have h := congrFun (affineDyadicRound_value D hD b V p v) r
    change _ = ((D : ℝ)⁻¹ • (fun t ↦ (b t : ℝ)) + (D : ℝ)⁻¹ • (W *ᵥ w)) r at h
    rw [h, mulVec_sub]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  change |(affineDyadicRound D hD b V p v r).value -
      ((D : ℝ)⁻¹ • (fun t ↦ (b t : ℝ)) + (D : ℝ)⁻¹ • (W *ᵥ v)) r| ≤ _
  rw [he, abs_mul, abs_of_nonneg (inv_nonneg.mpr hd.le)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd.le)
  rw [mulVec_apply_eq_sum]
  calc
    _ ≤ ∑ c : j, |W r c * (w c - v c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : j, M * ((2 : ℝ) ^ p)⁻¹ := by
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul]
      refine mul_le_mul (hV r c) ?_ (abs_nonneg _) hM
      rw [abs_sub_comm, abs_of_nonneg (BinaryRational.dyadicFloor_error p (v c)).1]
      exact (BinaryRational.dyadicFloor_error p (v c)).2.le
    _ = _ := by simp [mul_assoc]

omit [Fintype i] in
/-- A mesh chosen against a strict coordinate floor gives a relative
rounding guarantee and preserves positivity. -/
theorem affineDyadicRound_relative {D : ℕ} (hD : 0 < D) (b : i → ℤ) (V : Matrix i j ℤ)
    (p : ℕ) (v : j → ℝ) {M δ κ : ℝ} (hM : 0 ≤ M) (hV : ∀ r c, |(V r c : ℝ)| ≤ M)
    (hδ : 0 < δ) (hκ : 0 ≤ κ) (hκ' : κ < 1)
    (hr : (D : ℝ)⁻¹ * ((Fintype.card j : ℝ) * M * ((2 : ℝ) ^ p)⁻¹) ≤ κ * δ)
    (r : i) :
    let u := ((D : ℝ)⁻¹ • (fun t ↦ (b t : ℝ)) +
      (D : ℝ)⁻¹ • (V.map (Int.castRingHom ℝ) *ᵥ v)) r
    let w := (affineDyadicRound D hD b V p v r).value
    δ ≤ u → 0 < w ∧ |w - u| ≤ κ * u := by
  intro u w hu
  have he : |w - u| ≤ κ * u := (affineDyadicRound_error hD b V p v hM hV r).trans
    (hr.trans (mul_le_mul_of_nonneg_left hu hκ))
  have hp : 0 < u * (1 - κ) := mul_pos (hδ.trans_le hu) (sub_pos.mpr hκ')
  exact ⟨by nlinarith only [hp, (abs_le.mp he).1], he⟩

omit [Fintype i] in
/-- The rational reconstruction uses a width linear in the input chart
exponent, the precision, the parameter exponent, and the chart dimension. -/
theorem affineDyadicRound_bitSize_le {D : ℕ} (hD : 0 < D) (b : i → ℤ) (V : Matrix i j ℤ)
    (p L R : ℕ) (v : j → ℝ) (hDen : (D : ℝ) ≤ 2 ^ L)
    (hb : ∀ r, |(b r : ℝ)| ≤ 2 ^ L) (hV : ∀ r c, |(V r c : ℝ)| ≤ 2 ^ L)
    (hv : ∀ c, |v c| ≤ (2 : ℝ) ^ R) (r : i) :
    (affineDyadicRound D hD b V p v r).bitSize ≤
      2 * (L + p + R + Fintype.card j + 2) + 3 := by
  let N := Fintype.card j
  let E := L + p + R + N + 2
  let t : j → ℤ := fun c ↦ (BinaryRational.dyadicFloor p (v c)).numerator
  have ht (c : j) : |(t c : ℝ)| ≤ (2 : ℝ) ^ (p + R + 1) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact BinaryRational.dyadicFloor_numerator_le p R (hv c)
  apply BinaryRational.bitSize_le_of_magnitudes (L := E)
  · have hN : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast N.lt_two_pow_self.le
    have hsum : |(∑ c, (V r c : ℝ) * t c)| ≤ (2 : ℝ) ^ (L + p + R + 1 + N) := by
      calc
        _ ≤ ∑ c : j, |(V r c : ℝ) * t c| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c : j, ((2 : ℝ) ^ L) * 2 ^ (p + R + 1) := by
          apply Finset.sum_le_sum
          intro c _
          rw [abs_mul]
          exact mul_le_mul (hV r c) (ht c) (abs_nonneg _) (by positivity)
        _ = (N : ℝ) * ((2 : ℝ) ^ L * 2 ^ (p + R + 1)) := by simp [N]
        _ ≤ (2 : ℝ) ^ N * ((2 : ℝ) ^ L * 2 ^ (p + R + 1)) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
        _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
    have hbase : |(2 : ℝ) ^ p * (b r : ℝ)| ≤ (2 : ℝ) ^ (L + p + R + 1 + N) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ p)]
      refine (mul_le_mul_of_nonneg_left (hb r) (by positivity)).trans ?_
      rw [← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      omega
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    change |(↑((2 ^ p : ℤ) * b r + ∑ c, V r c * t c) : ℝ)| ≤ _
    push_cast
    calc
      _ ≤ |(2 : ℝ) ^ p * (b r : ℝ)| + |∑ c, (V r c : ℝ) * t c| := abs_add_le _ _
      _ ≤ (2 : ℝ) ^ (L + p + R + 1 + N) + 2 ^ (L + p + R + 1 + N) := add_le_add hbase hsum
      _ = _ := by
        rw [← two_mul, ← pow_succ']
        congr 1
        dsimp [E]
        omega
  · change ((D * 2 ^ p : ℕ) : ℝ) ≤ _
    push_cast
    refine (mul_le_mul_of_nonneg_right hDen (by positivity)).trans ?_
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    dsimp [E]
    omega

end Ye
