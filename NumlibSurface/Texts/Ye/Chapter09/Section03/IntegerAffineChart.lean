/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.SparseInverseBound
import NumlibSurface.Texts.Ye.Chapter09.Section03.AffineDyadicRounding

/-!
# Ye, Section 9.3.3: Integral affine charts from nonsingular minors
-/

open Matrix
open scoped Matrix

namespace Ye

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

private noncomputable def embeddingMatrix (e : k ↪ n) : Matrix n k ℤ := by
  classical
  exact fun i j ↦ if i = e j then 1 else 0

omit [Fintype n] in
private theorem embeddingMatrix_mulVec (e : k ↪ n) (v : k → ℝ) :
    (embeddingMatrix e).map (Int.castRingHom ℝ) *ᵥ v = Function.extend e v 0 := by
  classical
  funext i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [e.injective.extend_apply]
    simp [embeddingMatrix, mulVec_apply_eq_sum, e.injective.eq_iff, apply_ite, ite_mul]
  · rw [Function.extend_apply' _ _ _ hi]
    simp only [Pi.zero_apply, mulVec_apply_eq_sum, Matrix.map_apply, Int.coe_castRingHom]
    apply Finset.sum_eq_zero
    intro j _
    have hj : i ≠ e j := fun h ↦ hi ⟨j, h.symm⟩
    simp [embeddingMatrix, hj]

omit [Fintype k] in
private theorem embeddingMatrix_transpose_mulVec (e : k ↪ n) (v : n → ℝ) :
    ((embeddingMatrix e).map (Int.castRingHom ℝ))ᵀ *ᵥ v = v ∘ e := by
  classical
  funext i
  simp [embeddingMatrix, mulVec_apply_eq_sum, apply_ite, ite_mul]

private theorem integer_minor_scaled_inverse {k : Type*} [Fintype k] [DecidableEq k]
    (Z : Matrix k k ℤ) (hZ : (Z.map (Int.castRingHom ℝ)).det ≠ 0) :
    let d := Z.det.natAbs ^ 2
    0 < d ∧ (Z.det • Z.adjugate).map (Int.castRingHom ℝ) =
      (d : ℝ) • (Z.map (Int.castRingHom ℝ))⁻¹ := by
  let M := Z.map (Int.castRingHom ℝ)
  let d := Z.det.natAbs ^ 2
  have hδ : (Z.det : ℝ) = M.det := (Int.castRingHom ℝ).map_det Z
  have hz : Z.det ≠ 0 := by
    have hv := hZ
    rw [← hδ] at hv
    exact_mod_cast hv
  have hd : 0 < d := pow_pos (Int.natAbs_pos.mpr hz) _
  refine ⟨hd, ?_⟩
  have hd' : (d : ℝ) = M.det ^ 2 := by
    rw [show d = Z.det.natAbs ^ 2 from rfl, Nat.cast_pow, ← Int.cast_natCast, Int.natCast_natAbs,
      Int.cast_abs, sq_abs, hδ]
  have hU := isUnit_iff_ne_zero.mpr hZ
  rw [hd', Matrix.nonsing_inv_apply _ hU, smul_smul, Units.val_inv_eq_inv_val, hU.unit_spec]
  have he : M.det ^ 2 * M.det⁻¹ = M.det := by
    rw [pow_two, mul_assoc, mul_inv_cancel₀ hZ, mul_one]
  change _ = (M.det ^ 2 * M.det⁻¹) • M.adjugate
  rw [he]
  have ha : Z.adjugate.map (Int.castRingHom ℝ) = M.adjugate := (Int.castRingHom ℝ).map_adjugate Z
  rw [← ha]
  ext i j
  change (↑(Z.det * Z.adjugate i j) : ℝ) = M.det * (Z.adjugate i j : ℝ)
  rw [Int.cast_mul, hδ]

/-- An affine chart parametrizes exactly the solutions of the embedded
linear equations using integer numerators with one shared denominator. -/
structure IntegerAffineChart (A : Matrix m n ℤ) (b : m → ℤ) where
  /-- Common positive denominator of the chart. -/
  denominator : ℕ
  denominator_pos : 0 < denominator
  /-- Numerator of a particular solution. -/
  origin : n → ℤ
  /-- Numerators of the directions in the null space. -/
  directions : Matrix n n ℤ
  origin_eq : A.map (Int.castRingHom ℝ) *ᵥ
    ((denominator : ℝ)⁻¹ • (fun i ↦ (origin i : ℝ))) = (fun i ↦ (b i : ℝ))
  directions_eq : A.map (Int.castRingHom ℝ) * directions.map (Int.castRingHom ℝ) = 0
  represent : ∀ x : n → ℝ, A.map (Int.castRingHom ℝ) *ᵥ x = (fun i ↦ (b i : ℝ)) →
    ((denominator : ℝ)⁻¹ • (fun i ↦ (origin i : ℝ))) +
      (denominator : ℝ)⁻¹ • (directions.map (Int.castRingHom ℝ) *ᵥ x) = x

/-- The largest base-two magnitude exponent among the stored chart entries. -/
def integerAffineMagnitudeExponent (D : ℕ) (b : n → ℤ) (V : Matrix n n ℤ) : ℕ :=
  max (Nat.clog 2 D) (max (Finset.univ.sup fun i ↦ Nat.clog 2 (b i).natAbs)
    (Finset.univ.sup fun i ↦ Finset.univ.sup fun j ↦ Nat.clog 2 (V i j).natAbs))

omit [Fintype m] in
/-- The magnitude exponent of the concrete chart data. -/
def IntegerAffineChart.magnitudeExponent {A : Matrix m n ℤ} {b : m → ℤ}
    (C : IntegerAffineChart A b) : ℕ :=
  integerAffineMagnitudeExponent C.denominator C.origin C.directions

omit [Fintype m] in
/-- The computed exponent bounds the denominator, origin and directions. -/
theorem IntegerAffineChart.magnitudeExponent_spec {A : Matrix m n ℤ} {b : m → ℤ}
    (C : IntegerAffineChart A b) :
    (C.denominator : ℝ) ≤ 2 ^ C.magnitudeExponent ∧
      (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ C.magnitudeExponent) ∧
      ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ C.magnitudeExponent := by
  have hpow (a : ℕ) (h : Nat.clog 2 a ≤ C.magnitudeExponent) : (a : ℝ) ≤ 2 ^ C.magnitudeExponent :=
    by exact_mod_cast (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp h
  have horigin (i : n) : Nat.clog 2 (C.origin i).natAbs ≤
      Finset.univ.sup (fun k ↦ Nat.clog 2 (C.origin k).natAbs) :=
    Finset.le_sup (f := fun k : n ↦ Nat.clog 2 (C.origin k).natAbs) (Finset.mem_univ i)
  have hdir (i j : n) : Nat.clog 2 (C.directions i j).natAbs ≤
      Finset.univ.sup (fun i ↦ Finset.univ.sup fun j ↦ Nat.clog 2 (C.directions i j).natAbs) :=
    (Finset.le_sup (f := fun k : n ↦ Nat.clog 2 (C.directions i k).natAbs)
      (Finset.mem_univ j)).trans (Finset.le_sup
        (f := fun l : n ↦ Finset.univ.sup fun k ↦ Nat.clog 2 (C.directions l k).natAbs)
        (Finset.mem_univ i))
  refine ⟨hpow _ (le_max_left _ _), ?_, ?_⟩
  · intro i
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact hpow _ ((horigin i).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · intro i j
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact hpow _ ((hdir i j).trans ((le_max_right _ _).trans (le_max_right _ _)))

omit [Fintype m] in
/-- An a priori coefficient magnitude bound also bounds the computed exponent. -/
theorem IntegerAffineChart.magnitudeExponent_le {A : Matrix m n ℤ} {b : m → ℤ}
    (C : IntegerAffineChart A b) {L : ℕ}
    (hd : (C.denominator : ℝ) ≤ 2 ^ L) (hb : ∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L)
    (hV : ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L) :
    C.magnitudeExponent ≤ L := by
  have hpow (a : ℕ) (h : (a : ℝ) ≤ 2 ^ L) : Nat.clog 2 a ≤ L :=
    Nat.clog_le_of_le_pow (by exact_mod_cast h)
  unfold IntegerAffineChart.magnitudeExponent integerAffineMagnitudeExponent
  refine max_le (hpow _ hd) (max_le ?_ ?_)
  · apply Finset.sup_le
    intro i _
    apply hpow
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact hb i
  · apply Finset.sup_le
    intro i _
    apply Finset.sup_le
    intro j _
    apply hpow
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact hV i j

private theorem abs_integer_le_sparseWidth (z : ℤ) :
    |(z : ℝ)| ≤ 2 ^ sparseIntegerWidth z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [sparseIntegerWidth, ite_eq_right hz, ← Int.cast_abs, ← Int.natCast_natAbs,
    Int.cast_natCast, Nat.log2_eq_log_two]
  exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two z.natAbs).le

omit [Fintype m] in
private theorem integer_mulVec_entry_abs_le (A : Matrix m n ℤ) (v : n → ℤ) {P Q : ℝ}
    (hP : 0 ≤ P) (hA : ∀ i j, |(A i j : ℝ)| ≤ P) (hv : ∀ j, |(v j : ℝ)| ≤ Q)
    (i : m) : |((A *ᵥ v) i : ℝ)| ≤ (Fintype.card n : ℝ) * (P * Q) := by
  rw [mulVec_apply_eq_sum, Int.cast_sum]
  simp only [Int.cast_mul]
  calc
    _ ≤ ∑ j, |(A i j : ℝ) * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : n, P * Q := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hA i j) (hv j) (abs_nonneg _) hP
    _ = _ := by simp

/-- The affine chart can be obtained from an invertible maximal-order minor,
including when the affine system has redundant rows or rank zero. -/
theorem exists_integerAffineChart (A : Matrix m n ℤ) (b : m → ℤ) (W : ℕ)
    (hW : (∑ i, ∑ j, sparseIntegerWidth (A i j)) ≤ W)
    (hbW : ∀ i, |(b i : ℝ)| ≤ 2 ^ W)
    (hb : ∃ x : n → ℝ, A.map (Int.castRingHom ℝ) *ᵥ x = (fun i ↦ (b i : ℝ))) :
    ∃ chart : IntegerAffineChart A b,
      (chart.denominator : ℝ) ≤ 2 ^ (4 * W + Fintype.card m + 2) ∧
      (∀ i, |(chart.origin i : ℝ)| ≤ 2 ^ (4 * W + Fintype.card m + 2)) ∧
      ∀ i j, |(chart.directions i j : ℝ)| ≤ 2 ^ (4 * W + Fintype.card m + 2) := by
  classical
  let R := A.map (Int.castRingHom ℝ)
  let v : m → ℝ := fun i ↦ b i
  obtain ⟨r, c, hd⟩ := R.exists_det_submatrix_ne_zero
  let rr : Fin R.rank ↪ m := ⟨r, R.injective_of_det_submatrix_ne_zero_left hd⟩
  let cc : Fin R.rank ↪ n := ⟨c, R.injective_of_det_submatrix_ne_zero_right hd⟩
  let Z := A.submatrix rr cc
  let M := Z.map (Int.castRingHom ℝ)
  let C := R.submatrix id cc
  have hM : M.det ≠ 0 := hd
  have hC : LinearMap.range C.mulVecLin = LinearMap.range R.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [range_mulVecLin, range_mulVecLin]
      exact Submodule.span_mono (fun _ ⟨j, hj⟩ ↦ ⟨cc j, hj⟩)
    · rw [finrank_range_mulVecLin, finrank_range_mulVecLin]
      apply le_antisymm (rank_submatrix_le _ _ _)
      have h₀ : (C.submatrix rr id).det ≠ 0 := hd
      simpa only using C.card_le_rank_of_det_submatrix_ne_zero h₀
  let E := embeddingMatrix cc
  let F := embeddingMatrix rr
  let S := E.map (Int.castRingHom ℝ) * M⁻¹ * (F.map (Int.castRingHom ℝ))ᵀ
  have hS (y : m → ℝ) (hy : y ∈ LinearMap.range R.mulVecLin) : R *ᵥ (S *ᵥ y) = y := by
    rw [← hC] at hy
    obtain ⟨u, hu⟩ := hy
    have hu' : C *ᵥ u = y := hu
    have hMul : M *ᵥ u = y ∘ rr := congrArg (fun f ↦ f ∘ rr) hu'
    have huM : M⁻¹ *ᵥ (y ∘ rr) = u := by
      rw [← hMul, mulVec_mulVec, nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM), one_mulVec]
    change R *ᵥ ((E.map (Int.castRingHom ℝ) * M⁻¹ * (F.map (Int.castRingHom ℝ))ᵀ) *ᵥ y) = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, embeddingMatrix_transpose_mulVec, huM,
      embeddingMatrix_mulVec]
    rwa [submatrix_mulVec_eq_comp_mulVec_extend R id cc.injective, Function.comp_id] at hu'
  have hb' : v ∈ LinearMap.range R.mulVecLin := hb
  have hSb : R *ᵥ (S *ᵥ v) = v := hS v hb'
  have hSR : R * S * R = R := by
    apply Matrix.ext
    intro i j
    have h := hS (R.col j) ⟨Pi.single j 1, by simp [mulVec_single]⟩
    rw [mulVec_mulVec, ← col_mul_eq_mulVec_col] at h
    exact congrFun h i
  let d := Z.det.natAbs ^ 2
  let T := E * (Z.det • Z.adjugate) * Fᵀ
  obtain ⟨hd', hZ⟩ := integer_minor_scaled_inverse Z hd
  have hT : T.map (Int.castRingHom ℝ) = (d : ℝ) • S := by
    simp only [T, S, Matrix.map_mul, Matrix.transpose_map, hZ]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  let b' := T *ᵥ b
  let V := (d : ℤ) • (1 : Matrix n n ℤ) - T * A
  have hbd : (fun i ↦ (b' i : ℝ)) = (d : ℝ) • (S *ᵥ v) := by
    change (fun i ↦ ((T *ᵥ b) i : ℝ)) = _
    have he : (fun i ↦ ((T *ᵥ b) i : ℝ)) = T.map (Int.castRingHom ℝ) *ᵥ v :=
      funext (fun i ↦ (Int.castRingHom ℝ).map_mulVec T b i)
    rw [he, hT, smul_mulVec]
  have hVd : V.map (Int.castRingHom ℝ) = (d : ℝ) • (1 - S * R) := by
    have hId : ((d : ℤ) • (1 : Matrix n n ℤ)).map (Int.castRingHom ℝ) =
        (d : ℝ) • (1 : Matrix n n ℝ) := by
      ext i j
      simp only [Matrix.map_apply, Int.coe_castRingHom, Matrix.smul_apply, smul_eq_mul,
        Int.cast_mul, Int.cast_natCast]
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have he : V.map (Int.castRingHom ℝ) =
        ((d : ℤ) • (1 : Matrix n n ℤ)).map (Int.castRingHom ℝ) -
          (T * A).map (Int.castRingHom ℝ) := by
      ext i j
      exact Int.cast_sub _ _
    rw [he, hId, Matrix.map_mul, hT, Matrix.smul_mul, smul_sub]
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast hd'.ne'
  have horig : (d : ℝ)⁻¹ • (fun i ↦ (b' i : ℝ)) = S *ᵥ v := by
    rw [hbd, smul_smul, inv_mul_cancel₀ hd₀, one_smul]
  let chart : IntegerAffineChart A b := by
    refine ⟨d, hd', b', V, ?_, ?_, ?_⟩
    · rw [horig]
      exact hSb
    · change R * V.map (Int.castRingHom ℝ) = 0
      rw [hVd, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hSR,
        sub_self, smul_zero]
    · intro x hx
      change R *ᵥ x = v at hx
      have hRx : (S * R) *ᵥ x = S *ᵥ v := by rw [← mulVec_mulVec, hx]
      rw [horig, hVd, smul_mulVec, smul_smul, inv_mul_cancel₀ hd₀, one_smul, sub_mulVec,
        one_mulVec, hRx]
      abel
  let K := Fintype.card m
  have hminor : ∑ i, ∑ j, sparseIntegerWidth (Z i j) ≤ W := by
    apply le_trans _ hW
    calc
      _ ≤ ∑ i : Fin R.rank, ∑ j : n, sparseIntegerWidth (A (rr i) j) := by
        apply Finset.sum_le_sum
        intro i _
        change (∑ j : Fin R.rank, sparseIntegerWidth (A (rr i) (cc j))) ≤ _
        rw [← Finset.sum_map (f := fun j ↦ sparseIntegerWidth (A (rr i) j))]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ _ := by
        rw [← Finset.sum_map (f := fun i ↦ ∑ j, sparseIntegerWidth (A i j))]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hDpow : (d : ℝ) ≤ (2 : ℝ) ^ (2 * W) := by
    have hdet := abs_det_le_pow_sum_sparseIntegerWidth A rr cc
    change |M.det| ≤ _ at hdet
    have hdet' := hdet.trans (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hW)
    have hδ : (Z.det : ℝ) = M.det := (Int.castRingHom ℝ).map_det Z
    rw [show d = Z.det.natAbs ^ 2 from rfl, Nat.cast_pow, ← Int.cast_natCast,
      Int.natCast_natAbs, Int.cast_abs, hδ, mul_comm 2 W, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) hdet' 2
  have hMinv (i j : Fin R.rank) : |M⁻¹ i j| ≤ (2 : ℝ) ^ (W + 1) :=
    (inverse_integer_entry_le_sparseWidth Z hM i j).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hminor 1))
  have hSi (i : n) (j : m) : |S i j| ≤ (2 : ℝ) ^ (W + 1) := by
    have hcol :
        S *ᵥ (Pi.single j (1 : ℝ)) =
          Function.extend cc (M⁻¹ *ᵥ ((Pi.single j (1 : ℝ)) ∘ rr)) 0 := by
      dsimp only [S, E, F]
      rw [← mulVec_mulVec, ← mulVec_mulVec, embeddingMatrix_transpose_mulVec,
        embeddingMatrix_mulVec]
    have hcol' : S i j = Function.extend cc (M⁻¹ *ᵥ ((Pi.single j (1 : ℝ)) ∘ rr)) 0 i := by
      simpa [mulVec_single] using congrFun hcol i
    rw [hcol']
    by_cases hj : ∃ l, rr l = j
    · obtain ⟨l, rfl⟩ := hj
      have he : (Pi.single (rr l) (1 : ℝ)) ∘ rr = Pi.single l 1 := by
        funext t
        simp [Pi.single_apply, rr.injective.eq_iff]
      rw [he]
      by_cases hi : ∃ t, cc t = i
      · obtain ⟨t, rfl⟩ := hi
        rw [cc.injective.extend_apply]
        simpa [mulVec_single] using hMinv t l
      · rw [Function.extend_apply' _ _ _ hi]
        simp
    · have he : (Pi.single j (1 : ℝ)) ∘ rr = 0 := by
        funext t
        simp [show rr t ≠ j from fun h ↦ hj ⟨t, h⟩]
      rw [he, mulVec_zero]
      simp
  have hTi (i : n) (j : m) : |(T i j : ℝ)| ≤ (2 : ℝ) ^ (3 * W + 1) := by
    have he : (T i j : ℝ) = (d : ℝ) * S i j :=
      congrArg (fun X : Matrix n m ℝ ↦ X i j) hT
    rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hh := mul_le_mul hDpow (hSi i j) (abs_nonneg _) (by positivity)
    rw [← pow_add] at hh
    exact hh.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hAi (i : m) (j : n) : |(A i j : ℝ)| ≤ 2 ^ W := by
    apply (abs_integer_le_sparseWidth (A i j)).trans
    apply pow_le_pow_right₀ (by norm_num)
    refine ((Finset.single_le_sum (f := fun j ↦ sparseIntegerWidth (A i j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans ?_).trans hW
    exact Finset.single_le_sum (f := fun i ↦ ∑ j, sparseIntegerWidth (A i j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hK : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast K.lt_two_pow_self.le
  have hbpow (u : m → ℤ) (hu : ∀ i, |(u i : ℝ)| ≤ 2 ^ W) (i : n) :
      |((T *ᵥ u) i : ℝ)| ≤ (2 : ℝ) ^ (4 * W + K + 1) := by
    refine (integer_mulVec_entry_abs_le T u (by positivity) hTi hu i).trans ?_
    refine (mul_le_mul_of_nonneg_right hK (by positivity)).trans_eq ?_
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  refine ⟨chart, hDpow.trans (pow_le_pow_right₀ (by norm_num) (by omega)),
    fun i ↦ (hbpow b hbW i).trans (pow_le_pow_right₀ (by norm_num) (by omega)), ?_⟩
  intro i j
  have hEye : |(↑(((d : ℤ) • (1 : Matrix n n ℤ)) i j) : ℝ)| ≤ (2 : ℝ) ^ (2 * W) := by
    by_cases h : i = j
    · simp [Matrix.smul_apply, h, hDpow]
    · simp [Matrix.smul_apply, h]
  have hmul : |((T * A) i j : ℝ)| ≤ (2 : ℝ) ^ (4 * W + K + 1) := by
    exact hbpow (A.col j) (fun i ↦ hAi i j) i
  change |(((((d : ℤ) • (1 : Matrix n n ℤ)) - T * A) i j : ℤ) : ℝ)| ≤ _
  rw [Matrix.sub_apply, Int.cast_sub]
  have hEye' := hEye.trans (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ))
    (show 2 * W ≤ 4 * W + K + 1 by omega))
  have habs (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  calc
    _ ≤ _ := habs _ _
    _ ≤ (2 : ℝ) ^ (4 * W + K + 1) + 2 ^ (4 * W + K + 1) := add_le_add hEye' hmul
    _ = _ := by rw [← two_mul, ← pow_succ']

end Ye
