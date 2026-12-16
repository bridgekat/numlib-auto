/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseGlcpProjection
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalGramWidth

/-!
# Ye, Section 9.3.3: Binary width of the projected GLCP gradient

The scaled matrix and the unprojected direction use common integer
denominators. The common coordinate denominator cancels in the ratio
between the coordinate products and the complementarity gap.
-/

open Matrix
open scoped Matrix

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

/-- A common representation exponent in the packed GLCP normal system. -/
def glcpEncodedProjectionExponent (a : m × (n ⊕ n ⊕ d) → BinaryRational)
    (x : n ⊕ n ⊕ d → BinaryRational) (ν : BinaryRational) : ℕ :=
  let L := ∑ i, (a i).bitSize
  let S := ∑ j, (x j).bitSize
  rationalGramProjectionWidth (Fintype.card m) (Fintype.card (n ⊕ n ⊕ d))
    (L + S) (ν.bitSize + Fintype.card n + 2 * S + 1)

private theorem exists_integerScaledConstraint [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d)
    (a : m × (n ⊕ n ⊕ d) → BinaryRational) (x : n ⊕ n ⊕ d → BinaryRational)
    (ha : ∀ i j, (a (i, j)).value = glcpPotentialConstraint A B C i j)
    (hx : ∀ j, (x j).value = glcpPotentialCoordinates p j) :
    let U := (∑ i, (a i).bitSize) + ∑ j, (x j).bitSize
    ∃ (F : Matrix m (n ⊕ n ⊕ d) ℤ) (D : ℕ), 0 < D ∧ (D : ℝ) ≤ 2 ^ U ∧
      (∀ i j, |(F i j : ℝ)| ≤ 2 ^ U) ∧
      glcpPotentialScaledConstraint A B C p = (D : ℝ)⁻¹ • F.map (Int.castRingHom ℝ) := by
  intro U
  let : DecidableEq m := Classical.decEq m
  let Da := BinaryRational.rowDenominator a
  let Dx := BinaryRational.rowDenominator x
  let u (i : m) (j : n ⊕ n ⊕ d) := BinaryRational.clearedEntry a (i, j)
  let v (j : n ⊕ n ⊕ d) := BinaryRational.clearedEntry x j
  let F : Matrix m (n ⊕ n ⊕ d) ℤ := fun i j ↦ u i j * v j
  have hDa : 0 < Da := BinaryRational.rowDenominator_pos a
  have hDx : 0 < Dx := BinaryRational.rowDenominator_pos x
  refine ⟨F, Da * Dx, Nat.mul_pos hDa hDx, ?_, ?_, ?_⟩
  · rw [Nat.cast_mul]
    change _ ≤ (2 : ℝ) ^ ((∑ i, (a i).bitSize) + ∑ j, (x j).bitSize)
    rw [pow_add]
    exact mul_le_mul (BinaryRational.rowDenominator_le_pow a)
      (BinaryRational.rowDenominator_le_pow x)
      (by positivity) (by positivity)
  · intro i j
    change |((u i j * v j : ℤ) : ℝ)| ≤
      (2 : ℝ) ^ ((∑ i, (a i).bitSize) + ∑ j, (x j).bitSize)
    rw [Int.cast_mul, abs_mul, pow_add]
    exact mul_le_mul (BinaryRational.abs_cast_clearedEntry_le a (i, j))
      (BinaryRational.abs_cast_clearedEntry_le x j) (abs_nonneg _) (by positivity)
  · ext i j
    have hu : (u i j : ℝ) = (Da : ℝ) * glcpPotentialConstraint A B C i j :=
      (BinaryRational.cast_clearedEntry a (i, j)).trans (by rw [ha i j])
    have hv : (v j : ℝ) = (Dx : ℝ) * glcpPotentialCoordinates p j :=
      (BinaryRational.cast_clearedEntry x j).trans (by rw [hx j])
    have hDa' : (Da : ℝ) ≠ 0 := by exact_mod_cast hDa.ne'
    have hDx' : (Dx : ℝ) ≠ 0 := by exact_mod_cast hDx.ne'
    rw [glcpPotentialScaledConstraint, Matrix.mul_diagonal]
    change glcpPotentialConstraint A B C i j * glcpPotentialCoordinates p j =
      ((Da * Dx : ℕ) : ℝ)⁻¹ * ((u i j * v j : ℤ) : ℝ)
    rw [Int.cast_mul, Nat.cast_mul, hu, hv]
    field_simp [hDa', hDx']

omit [Fintype m] in
private theorem exists_integerScaledGradient [Nonempty n]
    (p : GlcpPotentialPoint n d) (ρ : ℝ) (hΔ : 0 < glcpObjective p)
    (x : n ⊕ n ⊕ d → BinaryRational) (ν : BinaryRational)
    (hx : ∀ j, (x j).value = glcpPotentialCoordinates p j)
    (hν : ν.value = (Fintype.card n : ℝ) + ρ) :
    let V := ν.bitSize + Fintype.card n + 2 * (∑ j, (x j).bitSize) + 1
    ∃ (g : n ⊕ n ⊕ d → ℤ) (D : ℕ), 0 < D ∧ (D : ℝ) ≤ 2 ^ V ∧
      (∀ j, |(g j : ℝ)| ≤ 2 ^ V) ∧
      glcpPotentialScaledGradient p ρ = (D : ℝ)⁻¹ • (fun j ↦ (g j : ℝ)) := by
  intro V
  classical
  let S := ∑ i, (x i).bitSize
  let n₀ := Fintype.card n
  let dx := BinaryRational.rowDenominator x
  let u := BinaryRational.clearedEntry x
  let ux : n → ℤ := fun i ↦ u (Sum.inl i)
  let us : n → ℤ := fun i ↦ u (Sum.inr (Sum.inl i))
  let b : n ⊕ n ⊕ d → ℤ :=
    Sum.elim (fun i ↦ ux i * us i) (Sum.elim (fun i ↦ ux i * us i) 0)
  have hbzero (i : d) : b (Sum.inr (Sum.inr i)) = 0 := by simp [b]
  let Δ := ux ⬝ᵥ us
  let D : ℕ := ν.denominator * Δ.natAbs
  let g (i : n ⊕ n ⊕ d) : ℤ := ν.numerator * b i - (D : ℤ)
  have hdx : 0 < (dx : ℝ) := by exact_mod_cast BinaryRational.rowDenominator_pos x
  have hu (i : n ⊕ n ⊕ d) : (u i : ℝ) = (dx : ℝ) * glcpPotentialCoordinates p i :=
    (BinaryRational.cast_clearedEntry x i).trans (by rw [hx i])
  have hb (i : n) : ((ux i * us i : ℤ) : ℝ) = (dx : ℝ) ^ 2 * (p.1 i * p.2.1 i) := by
    simp only [ux, us, Int.cast_mul, hu, glcpPotentialCoordinates, Sum.elim_inl, Sum.elim_inr]
    ring
  have hΔe : (Δ : ℝ) = (dx : ℝ) ^ 2 * glcpObjective p := by
    change ((∑ i, ux i * us i : ℤ) : ℝ) = (dx : ℝ) ^ 2 * ∑ i, p.1 i * p.2.1 i
    rw [Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hb i
  have hΔR : 0 < (Δ : ℝ) := by rw [hΔe]; positivity
  have hΔZ : 0 < Δ := by exact_mod_cast hΔR
  have hD : 0 < D := Nat.mul_pos ν.denominator_pos (Int.natAbs_pos.mpr hΔZ.ne')
  have hDen : (D : ℝ) = (ν.denominator : ℝ) * (Δ : ℝ) := by
    have he : (Δ.natAbs : ℝ) = (Δ : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hΔZ.le]
    change ((ν.denominator * Δ.natAbs : ℕ) : ℝ) = _
    rw [Nat.cast_mul, he]
  have hΔsize : (Δ : ℝ) ≤ (2 : ℝ) ^ (n₀ + 2 * S) := by
    rw [← abs_of_pos hΔR, two_mul]
    exact (abs_cast_int_dot_le (fun i ↦ BinaryRational.abs_cast_clearedEntry_le x (Sum.inl i))
      (fun i ↦ BinaryRational.abs_cast_clearedEntry_le x (Sum.inr (Sum.inl i)))).trans_eq
      (by rw [Nat.add_assoc])
  let W := ν.bitSize + n₀ + 2 * S
  have hDs : (D : ℝ) ≤ (2 : ℝ) ^ W := by
    rw [hDen]
    have hh := mul_le_mul ν.magnitude_le_pow.2 hΔsize hΔR.le (by positivity)
    simpa only [W, ← pow_add, Nat.add_assoc] using hh
  have hbs (i : n ⊕ n ⊕ d) : |(b i : ℝ)| ≤ (2 : ℝ) ^ (2 * S) := by
    have hi (j : n) : |((ux j * us j : ℤ) : ℝ)| ≤ (2 : ℝ) ^ (2 * S) := by
      rw [Int.cast_mul, abs_mul, two_mul, pow_add]
      exact mul_le_mul (BinaryRational.abs_cast_clearedEntry_le x (Sum.inl j))
        (BinaryRational.abs_cast_clearedEntry_le x (Sum.inr (Sum.inl j)))
        (abs_nonneg _) (by positivity)
    rcases i with i | (i | i)
    · exact hi i
    · exact hi i
    · rw [hbzero, Int.cast_zero, abs_zero]
      positivity
  refine ⟨g, D, hD, hDs.trans ?_, ?_, ?_⟩
  · exact pow_le_pow_right₀ (by norm_num) (show W ≤ W + 1 by omega)
  · intro i
    have hn : |(ν.numerator : ℝ)| ≤ (2 : ℝ) ^ ν.bitSize := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact ν.magnitude_le_pow.1
    have hfirst : |(ν.numerator : ℝ) * (b i : ℝ)| ≤ (2 : ℝ) ^ W := by
      rw [abs_mul]
      refine (mul_le_mul hn (hbs i) (abs_nonneg _) (by positivity)).trans ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by dsimp only [W]; omega)
    simp only [g, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    calc
      _ ≤ |(ν.numerator : ℝ) * (b i : ℝ)| + |(D : ℝ)| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ W + (2 : ℝ) ^ W := add_le_add hfirst (by simpa using hDs)
      _ = _ := by rw [← two_mul, ← pow_succ']
  · funext i
    have hdν : (ν.denominator : ℝ) ≠ 0 := by exact_mod_cast ν.denominator_pos.ne'
    have hνnum : ((ν.numerator : ℝ) / ν.denominator) = (Fintype.card n : ℝ) + ρ := hν
    have he (j : n) : ((ν.numerator : ℝ) * ((ux j * us j : ℤ) : ℝ)) / D =
        (((Fintype.card n : ℝ) + ρ) / glcpObjective p) * (p.1 j * p.2.1 j) := by
      rw [hDen, hΔe, hb, ← hνnum]
      field_simp [hdx.ne', hΔ.ne', hdν]
    have hratio (i : n ⊕ n ⊕ d) :
        ((D : ℝ)⁻¹ • (fun j ↦ (g j : ℝ))) i =
          (ν.numerator : ℝ) * (b i : ℝ) / D - 1 := by
      have hDn : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      simp only [g, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
        div_eq_inv_mul, mul_sub, inv_mul_cancel₀ hDn]
    rw [hratio]
    rcases i with i | (i | i)
    · change _ = (ν.numerator : ℝ) * ((ux i * us i : ℤ) : ℝ) / D - 1
      rw [he]
      rfl
    · change _ = (ν.numerator : ℝ) * ((ux i * us i : ℤ) : ℝ) / D - 1
      rw [he]
      change (((Fintype.card n : ℝ) + ρ) / glcpObjective p) * (p.2.1 i * p.1 i) - 1 = _
      rw [mul_comm (p.2.1 i)]
    · rw [hbzero, Int.cast_zero]
      change (((Fintype.card n : ℝ) + ρ) / glcpObjective p) * (p.2.2 i * 0) - 1 =
        (ν.numerator : ℝ) * (0 : ℝ) / D - 1
      simp

/-- Rational inputs at a positive gap give a bounded-width exact normal-equation solution
and projected gradient. The bound applies to redundant as well as independent rows. -/
theorem glcpEncodedProjectedGradient_exists [Nonempty n] [DecidableEq m] [DecidableEq n]
    [DecidableEq d] (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d)
    (ρ : ℝ) (hΔ : 0 < glcpObjective p)
    (a : m × (n ⊕ n ⊕ d) → BinaryRational) (x : n ⊕ n ⊕ d → BinaryRational)
    (ν : BinaryRational)
    (ha : ∀ i j, (a (i, j)).value = glcpPotentialConstraint A B C i j)
    (hx : ∀ j, (x j).value = glcpPotentialCoordinates p j)
    (hν : ν.value = (Fintype.card n : ℝ) + ρ) :
    let F := glcpPotentialScaledConstraint A B C p
    let r := glcpPotentialScaledGradient p ρ
    let E := glcpEncodedProjectionExponent a x ν
    ∃ (v : m → BinaryRational) (g : n ⊕ n ⊕ d → BinaryRational),
      (F * Fᵀ) *ᵥ (fun i ↦ (v i).value) = F *ᵥ r ∧
      (∀ i, (v i).bitSize ≤ 2 * E + 3) ∧
      ∀ j, (g j).value = glcpPotentialProjectedGradient A B C p ρ j ∧
        (g j).bitSize ≤ 2 * E + 3 := by
  intro F r E
  obtain ⟨Z, Df, hDf, hDfW, hZ, hf⟩ := exists_integerScaledConstraint A B C p a x ha hx
  obtain ⟨y, Dg, hDg, hDgW, hy, hr⟩ := exists_integerScaledGradient p ρ hΔ x ν hx hν
  have hv := rationalGramProjection_commonRepresentation Z y Df Dg _ _ hDf hDg hDfW hDgW hZ hy
  change F = _ at hf
  change r = _ at hr
  change ∃ v, (_ * _) *ᵥ v = _ ∧ HasBinaryCommonRepresentation E v ∧
    HasBinaryCommonRepresentation E (_ - _ *ᵥ (_ *ᵥ _)) at hv
  rw [← hf, ← hr] at hv
  obtain ⟨v, hv, hvW, hgW⟩ := hv
  obtain ⟨vEnc, hvEnc⟩ := hvW.exists_encoding
  obtain ⟨gEnc, hgEnc⟩ := hgW.exists_encoding
  refine ⟨vEnc, gEnc, ?_, fun i ↦ (hvEnc i).2, fun j ↦ hgEnc j⟩
  rw [funext fun i ↦ (hvEnc i).1]
  exact hv

/-- The actual dense Gram solve returns a direction of the stated local width. The
representation of that direction is independent of the selected Gram multiplier. -/
theorem glcpDenseProjectedGradient_has_encoding [Nonempty n] [DecidableEq n]
    [DecidableEq d] (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d)
    (ρ : ℝ) (hΔ : 0 < glcpObjective p)
    (a : m × (n ⊕ n ⊕ d) → BinaryRational) (x : n ⊕ n ⊕ d → BinaryRational)
    (ν : BinaryRational)
    (ha : ∀ i j, (a (i, j)).value = glcpPotentialConstraint A B C i j)
    (hx : ∀ j, (x j).value = glcpPotentialCoordinates p j)
    (hν : ν.value = (Fintype.card n : ℝ) + ρ) :
    let F := glcpPotentialScaledConstraint A B C p
    let r := glcpPotentialScaledGradient p ρ
    let E := glcpEncodedProjectionExponent a x ν
    ∃ (v : m → ℝ) (g : n ⊕ n ⊕ d → BinaryRational),
      (denseScaledKernelProjector F r).1 = some (v, fun j ↦ (g j).value) ∧
        ∀ j, (g j).bitSize ≤ 2 * E + 3 := by
  intro F r E
  let : DecidableEq m := Classical.decEq m
  obtain ⟨_, g, _, _, hg⟩ := glcpEncodedProjectedGradient_exists A B C p ρ hΔ a x ν ha hx hν
  obtain ⟨v, hv, _⟩ := denseScaledKernelProjector_spec F r
  refine ⟨v, g, ?_, fun i ↦ (hg i).2⟩
  have he : (fun j ↦ (g j).value) = glcpPotentialProjectedGradient A B C p ρ :=
    funext (fun j ↦ (hg j).1)
  rw [he]
  exact hv

end Ye
