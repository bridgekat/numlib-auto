/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.IntegerAffineChart
import NumlibSurface.Texts.Ye.Chapter09.Section03.ProjectedStep

/-!
# Ye, Section 9.3.3: Width of rational Gram projection

One compatible integer Gram solve supplies the multiplier. Uniqueness of
the transposed matrix times that multiplier identifies the projection even
when the Gram matrix is singular.
-/

open Matrix WithLp
open scoped Matrix

namespace Ye

/-- A bounded common denominator and bounded signed numerators represent the vector. -/
def HasBinaryCommonRepresentation {ι : Type*} (E : ℕ) (x : ι → ℝ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ 2 ^ E ∧
    ∃ a : ι → ℤ, ∀ i, |(a i : ℝ)| ≤ 2 ^ E ∧ x i = (a i : ℝ) / D

/-- The common representation yields a binary encoding of width at most `2E+3` per coordinate. -/
theorem HasBinaryCommonRepresentation.exists_encoding {ι : Type*} {E : ℕ} {x : ι → ℝ}
    (h : HasBinaryCommonRepresentation E x) :
    ∃ v : ι → BinaryRational, ∀ j, (v j).value = x j ∧ (v j).bitSize ≤ 2 * E + 3 := by
  obtain ⟨D, hD, hDsize, a, ha⟩ := h
  refine ⟨fun j ↦ ⟨a j, D, hD⟩, fun j ↦ ⟨?_, ?_⟩⟩
  · simp only [BinaryRational.value]
    exact (ha j).2.symm
  · apply BinaryRational.bitSize_le_of_magnitudes (a := ⟨a j, D, hD⟩) (L := E) _ hDsize
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact (ha j).1

private theorem sparseWidth_le_of_abs_le_pow {z : ℤ} {E : ℕ}
    (h : |(z : ℝ)| ≤ 2 ^ E) : sparseIntegerWidth z ≤ E + 1 := by
  have he : (z.natAbs : ℝ) ≤ (2 : ℝ) ^ E := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact h
  have hlog : z.natAbs.log2 ≤ E := by
    rw [Nat.log2_eq_log_two, ← Nat.log_pow Nat.one_lt_two E]
    exact Nat.log_mono_right (by exact_mod_cast he)
  unfold sparseIntegerWidth
  split <;> omega

/-- The dot product of two integer vectors has an exponent bounded by the sum of the
coordinate exponents and the dimension. -/
theorem abs_cast_int_dot_le {ι : Type*} [Fintype ι] {a b : ι → ℤ} {U V : ℕ}
    (ha : ∀ i, |(a i : ℝ)| ≤ 2 ^ U) (hb : ∀ i, |(b i : ℝ)| ≤ 2 ^ V) :
    |((a ⬝ᵥ b : ℤ) : ℝ)| ≤ 2 ^ (Fintype.card ι + U + V) := by
  simp only [dotProduct, Int.cast_sum, Int.cast_mul]
  calc
    _ ≤ ∑ i : ι, |(a i : ℝ) * (b i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, (2 : ℝ) ^ U * 2 ^ V := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (ha i) (hb i) (abs_nonneg _) (by positivity)
    _ = (Fintype.card ι : ℝ) * ((2 : ℝ) ^ U * 2 ^ V) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [pow_add, pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Fintype.card ι).lt_two_pow_self.le)
        (by positivity)

variable {m ι : Type*} [Fintype m] [Fintype ι]

private theorem gram_pinv_solves [DecidableEq m] (F : Matrix m ι ℝ) (g : ι → ℝ) :
    (F * Fᵀ) *ᵥ (Fᵀ.pinv *ᵥ g) = F *ᵥ g := by
  have he := conjTranspose_mul_mul_pinv Fᵀ
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at he
  rw [mulVec_mulVec, Matrix.mul_assoc, he]

private theorem transposeGram_mulVec_eq [DecidableEq m] (F : Matrix m ι ℝ)
    (g : ι → ℝ) (v : m → ℝ) (hv : (F * Fᵀ) *ᵥ v = F *ᵥ g) :
    Fᵀ *ᵥ v = Fᵀ *ᵥ (Fᵀ.pinv *ᵥ g) := by
  let d := v - Fᵀ.pinv *ᵥ g
  let u := Fᵀ *ᵥ d
  have hFu : F *ᵥ u = 0 := by
    rw [show u = Fᵀ *ᵥ d from rfl, mulVec_mulVec, show d = v - Fᵀ.pinv *ᵥ g from rfl,
      mulVec_sub, hv, gram_pinv_solves, sub_self]
  have hu : u = 0 := by
    have he : u ⬝ᵥ u = 0 := by
      calc
        _ = u ⬝ᵥ (Fᵀ *ᵥ d) := rfl
        _ = d ⬝ᵥ (F *ᵥ u) := dotProduct_transpose_mulVec F u d
        _ = _ := by rw [hFu, dotProduct_zero]
    rw [Matrix.dotProduct_self_eq_norm_sq, pow_eq_zero_iff (by decide), norm_eq_zero] at he
    exact toLp_injective 2 he
  change Fᵀ *ᵥ (v - Fᵀ.pinv *ᵥ g) = 0 at hu
  rwa [mulVec_sub, sub_eq_zero] at hu

/-- A common representation exponent for a rational Gram multiplier and residual. -/
def rationalGramProjectionWidth (rows cols U V : ℕ) : ℕ :=
  let B := cols + 2 * U + V
  let W := rows ^ 2 * (B + 1) + B
  4 * W + rows + 2 + V + U + rows + 1

/-- The rational normal equations admit a multiplier and exact projected direction of
polynomial width. An integer affine chart supplies one Gram solution, and all solutions
give the same transposed component. -/
theorem rationalGramProjection_commonRepresentation [DecidableEq m]
    (F : Matrix m ι ℤ) (g : ι → ℤ) (Df Dg U V : ℕ)
    (hDf : 0 < Df) (hDg : 0 < Dg) (hDfW : (Df : ℝ) ≤ 2 ^ U) (hDgW : (Dg : ℝ) ≤ 2 ^ V)
    (hF : ∀ i j, |(F i j : ℝ)| ≤ 2 ^ U) (hg : ∀ j, |(g j : ℝ)| ≤ 2 ^ V) :
    let f : Matrix m ι ℝ := (Df : ℝ)⁻¹ • F.map (Int.castRingHom ℝ)
    let r : ι → ℝ := (Dg : ℝ)⁻¹ • (fun j ↦ (g j : ℝ))
    let E := rationalGramProjectionWidth (Fintype.card m) (Fintype.card ι) U V
    ∃ v : m → ℝ, (f * fᵀ) *ᵥ v = f *ᵥ r ∧ HasBinaryCommonRepresentation E v ∧
      HasBinaryCommonRepresentation E (r - fᵀ *ᵥ (fᵀ.pinv *ᵥ r)) := by
  intro f r E
  let B := Fintype.card ι + 2 * U + V
  let W := Fintype.card m ^ 2 * (B + 1) + B
  let A := F.map (Int.castRingHom ℝ)
  let y : ι → ℝ := fun j ↦ g j
  let H := F * Fᵀ
  let b := F *ᵥ g
  have hH : H.map (Int.castRingHom ℝ) = A * Aᵀ := by
    change (F * Fᵀ).map (Int.castRingHom ℝ) = _
    rw [Matrix.map_mul]
    rfl
  have hb : (fun i ↦ (b i : ℝ)) = A *ᵥ y := by
    funext i
    exact (Int.castRingHom ℝ).map_mulVec F g i
  have hAm (i j : m) : |(H i j : ℝ)| ≤ (2 : ℝ) ^ B := by
    change |((F i ⬝ᵥ F j : ℤ) : ℝ)| ≤ _
    exact (abs_cast_int_dot_le (hF i) (hF j)).trans
      (pow_le_pow_right₀ (by norm_num) (by dsimp only [B]; omega))
  have hbm (i : m) : |(b i : ℝ)| ≤ (2 : ℝ) ^ W := by
    change |((F i ⬝ᵥ g : ℤ) : ℝ)| ≤ _
    exact (abs_cast_int_dot_le (hF i) hg).trans
      (pow_le_pow_right₀ (by norm_num) (by dsimp only [W, B]; omega))
  have hW : (∑ i, ∑ j, sparseIntegerWidth (H i j)) ≤ W := by
    calc
      _ ≤ ∑ _i : m, ∑ _j : m, (B + 1) :=
        Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ sparseWidth_le_of_abs_le_pow (hAm i j)
      _ ≤ W := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← mul_assoc, ← pow_two]
        exact Nat.le_add_right _ _
  have hcompat : ∃ x : m → ℝ, H.map (Int.castRingHom ℝ) *ᵥ x = fun i ↦ (b i : ℝ) := by
    rw [hH, hb]
    exact ⟨Aᵀ.pinv *ᵥ y, gram_pinv_solves A y⟩
  obtain ⟨chart, hden, hnum, _⟩ := exists_integerAffineChart H b W hW hbm hcompat
  let T := 4 * W + Fintype.card m + 2
  let C := chart.denominator
  let z : m → ℤ := chart.origin
  let x : m → ℝ := (C : ℝ)⁻¹ • fun i ↦ (z i : ℝ)
  let v := ((Df : ℝ) / Dg) • x
  have hEq : (A * Aᵀ) *ᵥ x = A *ᵥ y := by
    have hc := chart.origin_eq
    rwa [hH, hb] at hc
  have hcf : (Df : ℝ) ≠ 0 := by exact_mod_cast hDf.ne'
  have hcg : (Dg : ℝ) ≠ 0 := by exact_mod_cast hDg.ne'
  have hcc : (C : ℝ) ≠ 0 := by exact_mod_cast chart.denominator_pos.ne'
  have hsolve : (f * fᵀ) *ᵥ v = f *ᵥ r := by
    have he : f * fᵀ = ((Df : ℝ)⁻¹ * (Df : ℝ)⁻¹) • (A * Aᵀ) := by
      change ((Df : ℝ)⁻¹ • A) * ((Df : ℝ)⁻¹ • A)ᵀ = _
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [he, smul_mulVec, show v = ((Df : ℝ) / Dg) • x from rfl, mulVec_smul, hEq,
      show f = (Df : ℝ)⁻¹ • A from rfl, show r = (Dg : ℝ)⁻¹ • y from rfl, smul_mulVec,
      mulVec_smul, smul_smul, smul_smul]
    congr 1
    field_simp [hcf, hcg]
  have hvec : fᵀ *ᵥ v = (Dg : ℝ)⁻¹ • (Aᵀ *ᵥ x) := by
    change ((Df : ℝ)⁻¹ • A)ᵀ *ᵥ (((Df : ℝ) / Dg) • x) = _
    rw [transpose_smul, smul_mulVec, mulVec_smul, smul_smul]
    congr 1
    field_simp [hcf, hcg]
  let D := Dg * C
  have hD : 0 < D := Nat.mul_pos hDg chart.denominator_pos
  have hDs : (D : ℝ) ≤ 2 ^ E := by
    change ((Dg * C : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    refine (mul_le_mul hDgW hden (by positivity) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num)
      (by dsimp only [E, T, rationalGramProjectionWidth, W, B]; omega)
  refine ⟨v, hsolve, ⟨D, hD, hDs, fun i ↦ (Df : ℤ) * z i, fun i ↦ ⟨?_, ?_⟩⟩,
    ⟨D, hD, hDs, fun j ↦ (C : ℤ) * g j - (Fᵀ *ᵥ z) j, fun j ↦ ⟨?_, ?_⟩⟩⟩
  · rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Df : ℝ))]
    refine (mul_le_mul hDfW (hnum i) (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num)
      (by dsimp only [E, T, rationalGramProjectionWidth, W, B]; omega)
  · simp only [v, x, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, D, Nat.cast_mul]
    field_simp [hcc, hcg]
  · have h₁ : |(((C : ℤ) * g j : ℤ) : ℝ)| ≤ (2 : ℝ) ^ (T + V) := by
      rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (C : ℝ)),
        pow_add]
      exact mul_le_mul hden (hg j) (abs_nonneg _) (by positivity)
    have h₂ : |((Fᵀ *ᵥ z) j : ℝ)| ≤ (2 : ℝ) ^ (Fintype.card m + U + T) :=
      abs_cast_int_dot_le (fun i ↦ hF i j) hnum
    rw [Int.cast_sub]
    refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
    let S := T + V + U + Fintype.card m
    calc
      _ ≤ (2 : ℝ) ^ S + (2 : ℝ) ^ S := add_le_add
        (pow_le_pow_right₀ (by norm_num) (by dsimp only [S]; omega))
        (pow_le_pow_right₀ (by norm_num) (by dsimp only [S]; omega))
      _ = _ := by
        rw [← two_mul, ← pow_succ']
        rfl
  · rw [← transposeGram_mulVec_eq f r v hsolve, hvec]
    have he : ((Fᵀ *ᵥ z) j : ℝ) = (Aᵀ *ᵥ (fun i ↦ (z i : ℝ))) j :=
      (Int.castRingHom ℝ).map_mulVec Fᵀ z j
    simp only [r, x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_smul, Int.cast_sub,
      Int.cast_mul, Int.cast_natCast, D, Nat.cast_mul, he]
    field_simp [hcc, hcg]

end Ye
