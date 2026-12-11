import NumlibSurface.Ye.Chapter09.Section03.RationalEliminationArithmetic
import NumlibSurface.Ye.Chapter09.Section03.ListedRationalSolve

/-! # Width of the exact rational square solves used by the HSD run -/

open Matrix

namespace Ye

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
/-- Clear an entire rational system with a common positive denominator and
explicit polynomial magnitudes for all resulting integer entries. -/
theorem rationalSystem_commonIntegerEncoding {n : Type*} [Fintype n]
    (A : Matrix m n ℚ) (b : m → ℚ) (L : ℕ)
    (hA : ∀ i j, RatBinaryWidth L (A i j)) (hb : ∀ i, RatBinaryWidth L (b i)) :
    let M := Fintype.card m
    let N := Fintype.card n
    let W := M * (N + 1) * (2 * L + 3)
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ 2 ^ W ∧
      ∃ F : Matrix m n ℤ, ∃ g : m → ℤ,
        (∀ i j, |(F i j : ℝ)| ≤ 2 ^ W) ∧ (∀ i, |(g i : ℝ)| ≤ 2 ^ W) ∧
        F.map (Int.castRingHom ℚ) = (D : ℚ) • A ∧
        (fun i ↦ (g i : ℚ)) = (D : ℚ) • b := by
  classical
  intro M N
  let f : m × Option n → ℚ := fun ij ↦ ij.2.elim (b ij.1) (A ij.1)
  let a : m × Option n → BinaryRational := fun i ↦ ⟨(f i).num, (f i).den, (f i).den_pos⟩
  have hW (i : m × Option n) : (a i).bitSize ≤ 2 * L + 3 := by
    obtain ⟨i, k | k⟩ := i
    · exact (hb i).bitSize
    · exact (hA i k).bitSize
  intro W
  have hsum : ∑ i, (a i).bitSize ≤ W := by
    refine (Finset.sum_le_sum fun i _ ↦ hW i).trans_eq ?_
    simp [W, M, N, Fintype.card_prod, Fintype.card_option]
  let D := BinaryRational.rowDenominator a
  let F : Matrix m n ℤ := fun i j ↦ BinaryRational.clearedEntry a (i, some j)
  let g : m → ℤ := fun i ↦ BinaryRational.clearedEntry a (i, none)
  have hD : 0 < D := BinaryRational.rowDenominator_pos _
  have hv (i : m × Option n) : (a i).value = (f i : ℝ) := by
    change ((f i).num : ℝ) / (f i).den = (f i : ℝ)
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hc (i : m × Option n) : (BinaryRational.clearedEntry a i : ℚ) = (D : ℚ) * f i := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, BinaryRational.cast_clearedEntry, hv]
  have hF : F.map (Int.castRingHom ℚ) = (D : ℚ) • A := by
    funext i j
    exact hc (i, some j)
  have hg : (fun i ↦ (g i : ℚ)) = (D : ℚ) • b := funext fun i ↦ hc (i, none)
  have hw (i : m × Option n) := (BinaryRational.abs_cast_clearedEntry_le a i).trans
    (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hsum)
  exact ⟨D, hD, (BinaryRational.rowDenominator_le_pow a).trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hsum), F, g,
    fun i j ↦ hw (i, some j), fun i ↦ hw (i, none), hF, hg⟩

/-- Clear all coefficient and right-hand-side denominators together to
bound a solution of a nonsingular rational system. -/
theorem rationalSquareSolve_ratWidth (A : Matrix m m ℚ) (b x : m → ℚ) (L : ℕ)
    (hA : ∀ i j, RatBinaryWidth L (A i j)) (hb : ∀ i, RatBinaryWidth L (b i))
    (hdet : A.det ≠ 0) (hx : A *ᵥ x = b) (j : m) :
    let N := Fintype.card m
    RatBinaryWidth ((N + 1) ^ 2 * (N * (N + 1) * (2 * L + 3) + 1)) (x j) := by
  intro N
  obtain ⟨D, hD, _, F, g, hFmag, hgmag, hF, hg⟩ := rationalSystem_commonIntegerEncoding A b L hA hb
  have hs : F.map (Int.castRingHom ℚ) *ᵥ x = fun i ↦ (g i : ℚ) := by
    rw [hF, hg, smul_mulVec, hx]
  have hFdet : F.det ≠ 0 := by
    have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have hm : (F.map (Int.castRingHom ℚ)).det = (F.det : ℚ) :=
      ((Int.castRingHom ℚ).map_det F).symm
    have h : (F.det : ℚ) = (D : ℚ) ^ Fintype.card m * A.det := by
      rw [← hm, hF, det_smul]
    exact_mod_cast h.symm ▸ mul_ne_zero (pow_ne_zero _ hd) hdet
  exact integerSquareSolve_ratWidth F g hFmag hgmag hFdet hs j

/-- In the nonsingular rational case, the actual listed solver succeeds
and every coordinate of its returned solution has polynomial width. -/
theorem listedRationalSquareSolve_ratWidth (A : Matrix m m ℚ) (b : m → ℚ)
    (rows : List m) (hrows : ∀ i : m, i ∈ rows) (L : ℕ)
    (hA : ∀ i j, RatBinaryWidth L (A i j)) (hb : ∀ i, RatBinaryWidth L (b i))
    (hdet : A.det ≠ 0) :
    let N := Fintype.card m
    ∃ x, (listedRationalCompatibleSolve A b rows rows).1 = some x ∧ A *ᵥ x = b ∧
      ∀ j, RatBinaryWidth ((N + 1) ^ 2 * (N * (N + 1) * (2 * L + 3) + 1)) (x j) := by
  intro N
  have hm := listedRationalCompatibleSolve_correct A b rows rows hrows hrows
  have hA' := isUnit_iff_ne_zero.mpr hdet
  have hs : A *ᵥ (A⁻¹ *ᵥ b) = b := by rw [mulVec_mulVec, mul_nonsing_inv A hA', one_mulVec]
  obtain ⟨x, he⟩ := Option.isSome_iff_exists.mp (hm.2.mpr ⟨_, hs⟩)
  exact ⟨x, he, hm.1 x he, rationalSquareSolve_ratWidth A b x L hA hb hdet (hm.1 x he)⟩

universe u

/-- The same polynomial bound applies along any rational Gaussian pivot
trace after clearing the original input's denominators once. -/
theorem rationalEliminationTrace_ratWidth {r c r' c' : Type u}
    [Fintype r] [Fintype c]
    (A : Matrix r c ℚ) (b : r → ℚ) (L : ℕ)
    (hA : ∀ i j, RatBinaryWidth L (A i j)) (hb : ∀ i, RatBinaryWidth L (b i))
    {f : r' → r} {g : c' → c} {R : Matrix r' c' ℚ} {s : r' → ℚ} {k : ℕ}
    (trace : EliminationPivotTrace A b f g R s k) :
    let W := Fintype.card r * (Fintype.card c + 1) * (2 * L + 3)
    let E := (k + 1) ^ 2 * (W + 1) + W
    (∀ i j, RatBinaryWidth E (R i j)) ∧ ∀ i, RatBinaryWidth E (s i) := by
  obtain ⟨D, hD, hDW, F, g, hFmag, hgmag, hF, hg⟩ :=
    rationalSystem_commonIntegerEncoding A b L hA hb
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hf : A = (D : ℚ)⁻¹ • F.map (Int.castRingHom ℚ) := by
    rw [hF, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hbb : b = (D : ℚ)⁻¹ • (fun i ↦ (g i : ℚ)) := by
    rw [hg, smul_smul, inv_mul_cancel₀ hd, one_smul]
  rw [hf, hbb] at trace
  exact trace.ratWidth F g hD hDW hFmag hgmag

end Ye
