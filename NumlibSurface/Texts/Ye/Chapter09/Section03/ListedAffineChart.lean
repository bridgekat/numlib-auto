/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.IntegerAffineChart
import NumlibSurface.Texts.Ye.Chapter09.Section03.ListedRationalSolve
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalGramWidth

/-!
# Ye, Section 9.3.3: Native affine charts by minimum-norm solutions

An affine chart $\{x_0 + N u\}$ of the solution set of a rational system $Ax = b$ is computed by
minimum-norm solutions of the Gram system with an explicit pivot order. The module bounds the
binary widths of the normal matrix, the right-hand sides and the chart, as used for
Corollary 9.25 of [ye1997interior].
-/

open Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Recover the minimum-norm solution through the rational Gram system. -/
def listedRationalMinimumNormSolve (A : Matrix m n ℚ) (b : m → ℚ) (rows : List m) :
    Option (n → ℚ) :=
  (listedRationalCompatibleSolve (A * Aᵀ) b rows rows).1.map fun y ↦ Aᵀ *ᵥ y

/-- A common width of the normal matrix and every right-hand side used to
prepare the affine chart. -/
def listedIntegerAffineGramWidth (N W : ℕ) : ℕ :=
  (2 * W + 1) * N + W

omit [DecidableEq n] in
/-- Each exact chart solve has bounded pivot and back-substitution operands,
including the solves that construct all null-space projection columns. -/
theorem listedIntegerAffineChart_eliminationWidth (A : Matrix m n ℤ) (b : m → ℤ)
    (rows : List m) (hrows : ∀ i : m, i ∈ rows) (W : ℕ)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ 2 ^ W) (hb : ∀ i, |(b i : ℝ)| ≤ 2 ^ W) :
    let M := Fintype.card m
    let U := listedIntegerAffineGramWidth (Fintype.card n) W
    let R := A.map (Int.castRingHom ℚ)
    let G := R * Rᵀ
    let E := rationalEliminationOperationWidth M M U
    ListedRationalEliminationWithin E M G (fun i ↦ (b i : ℚ)) rows rows ∧
      ∀ j, ListedRationalEliminationWithin E M G (fun i ↦ R i j) rows rows := by
  intro M U R G E
  have hR (i j) : RatBinaryWidth W (R i j) := ratBinaryWidth_intCast _ (hA i j)
  have hG (i j) : RatBinaryWidth U (G i j) :=
    (ratBinaryWidth_matrix_mul R Rᵀ hR (fun i j ↦ hR j i) i j).mono (by
      change (W + W + 1) * Fintype.card n ≤ (2 * W + 1) * Fintype.card n + W
      rw [two_mul]
      exact Nat.le_add_right _ _)
  have hWU : W ≤ U := by dsimp only [U, listedIntegerAffineGramWidth]; omega
  refine ⟨listedRationalCompatibleSolve_eliminationWidth G _ rows rows hrows hrows U hG
    (fun i ↦ (ratBinaryWidth_intCast _ (hb i)).mono hWU), ?_⟩
  intro j
  exact listedRationalCompatibleSolve_eliminationWidth G _ rows rows hrows hrows U hG
    (fun i ↦ (hR i j).mono hWU)

/-- A compatible right-hand side is mapped to the unique real minimum-norm
solution by the listed exact Gram solve, including when the rows are dependent. -/
theorem listedRationalMinimumNormSolve_eq (A : Matrix m n ℚ) (b : m → ℚ)
    (rows : List m) (hrows : ∀ i : m, i ∈ rows)
    (hb : ∃ x, A.map (Rat.castHom ℝ) *ᵥ x = fun i ↦ (b i : ℝ)) :
    ∃ x, listedRationalMinimumNormSolve A b rows = some x ∧
      (fun j ↦ (x j : ℝ)) = (A.map (Rat.castHom ℝ)).pinv *ᵥ (fun i ↦ (b i : ℝ)) := by
  let f := Rat.castHom ℝ
  let R := A.map f
  let G := A * Aᵀ
  let bR := fun i ↦ (b i : ℝ)
  have hG : G.map f = R * Rᵀ := by
    change (A * Aᵀ).map f = _
    rw [Matrix.map_mul]
    rfl
  have hex := (denseCompatibleMinNormSolve_isSome_iff R bR).2 hb
  change ((denseCompatibleSolve (R * Rᵀ) bR).1.map _).isSome at hex
  simp only [Option.isSome_map] at hex
  rw [← hG, show bR = (fun i ↦ f (b i)) from rfl, denseCompatibleSolve_map] at hex
  have h : (denseCompatibleSolve G b).1.isSome := by simpa only [Option.isSome_map] using hex
  have hcompat := (denseCompatibleSolve_isSome_iff G b).1 h
  have hm := listedRationalCompatibleSolve_correct G b rows rows hrows hrows
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm.2.mpr hcompat)
  have hyG := hm.1 y hy
  refine ⟨Aᵀ *ᵥ y, ?_, ?_⟩
  · change (listedRationalCompatibleSolve G b rows rows).1.map _ = _
    rw [hy]
    rfl
  have hyR : (R * Rᵀ) *ᵥ (fun i ↦ (y i : ℝ)) = bR := by
    rw [← hG]
    exact (funext (f.map_mulVec G y)).symm.trans (congrArg (fun v i ↦ f (v i)) hyG)
  have hp : R.pinv * (R * Rᵀ) = Rᵀ := by
    have h' := congrArg Matrix.conjTranspose (Rᴴ.conjTranspose_mul_mul_pinv)
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, pinv_conjTranspose] at h'
    rw [← Matrix.mul_assoc]
    simpa only [conjTranspose_eq_transpose_of_trivial] using h'
  change (fun j ↦ f ((Aᵀ *ᵥ y) j)) = R.pinv *ᵥ bR
  rw [← hyR, mulVec_mulVec, hp]
  exact funext (f.map_mulVec Aᵀ y)

private def chartRatEncoding (q : ℚ) : BinaryRational := ⟨q.num, q.den, q.den_pos⟩

@[simp] private theorem chartRatEncoding_value (q : ℚ) :
    (chartRatEncoding q).value = (q : ℝ) := by
  change (q.num : ℝ) / q.den = (q : ℝ)
  rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]

private def chartPackedRationalData (u : n → ℚ) (P : Matrix n n ℚ) :
    n ⊕ (n × n) → BinaryRational :=
  Sum.elim (chartRatEncoding ∘ u) (fun ij ↦ chartRatEncoding (P ij.1 ij.2))

private def chartClearRationalData (u : n → ℚ) (P : Matrix n n ℚ) :
    ℕ × (n → ℤ) × Matrix n n ℤ :=
  let a := chartPackedRationalData u P
  (BinaryRational.rowDenominator a,
    fun i ↦ BinaryRational.clearedEntry a (.inl i),
    fun i j ↦ BinaryRational.clearedEntry a (.inr (i, j)))

/-- Compute a common-denominator origin and null-space projection by exact
solves on the right-hand side and each column of the integer matrix. The
optional column order stores solved vectors and cleared entries for reuse. -/
def listedIntegerAffineChartEntries (A : Matrix m n ℤ) (b : m → ℤ) (rows : List m)
    (cols : List n := []) : Option (ℕ × (n → ℤ) × Matrix n n ℤ) :=
  let R := A.map (Int.castRingHom ℚ)
  let solve := fun rhs ↦ listedRationalMinimumNormSolve R rhs rows
  (solve (fun i ↦ (b i : ℚ))).map fun u ↦
    let projections := materializeListed cols
      (fun j ↦ materializeListed cols ((solve (fun r ↦ R r j)).getD 0))
    let P : Matrix n n ℚ := fun i j ↦ (1 : Matrix n n ℚ) i j - projections j i
    let (D, o, V) := chartClearRationalData (materializeListed cols u) P
    (D, materializeListed cols o, materializeListed cols (fun i ↦ materializeListed cols (V i)))

private theorem listedIntegerAffineChartEntries_cols_eq (A : Matrix m n ℤ) (b : m → ℤ)
    (rows : List m) (cols : List n) :
    listedIntegerAffineChartEntries A b rows cols = listedIntegerAffineChartEntries A b rows := by
  simp only [listedIntegerAffineChartEntries, materializeListed_eq]

private theorem listedIntegerAffineChartEntries_data (A : Matrix m n ℤ) (b : m → ℤ)
    (rows : List m) (hrows : ∀ i : m, i ∈ rows)
    (hb : ∃ x, A.map (Int.castRingHom ℝ) *ᵥ x = fun i ↦ (b i : ℝ)) :
    let R := A.map (Int.castRingHom ℝ)
    ∃ (u : n → ℚ) (P : Matrix n n ℚ),
      (fun i ↦ (u i : ℝ)) = R.pinv *ᵥ (fun j ↦ (b j : ℝ)) ∧
      (∀ i j, (P i j : ℝ) = ((1 : Matrix n n ℝ) - R.pinv * R) i j) ∧
      listedIntegerAffineChartEntries A b rows = some (chartClearRationalData u P) := by
  intro R
  let F := A.map (Int.castRingHom ℚ)
  let bQ := fun i ↦ (b i : ℚ)
  let bR := fun i ↦ (b i : ℝ)
  let solve := fun rhs ↦ listedRationalMinimumNormSolve F rhs rows
  have hr : F.map (Rat.castHom ℝ) = R := by
    ext i j
    simp [F, R]
  have hb' : ∃ x, F.map (Rat.castHom ℝ) *ᵥ x = fun i ↦ (bQ i : ℝ) := by
    rw [hr]
    simpa only [bQ, Rat.cast_intCast] using hb
  obtain ⟨u, hu, huR⟩ := listedRationalMinimumNormSolve_eq F bQ rows hrows hb'
  rw [hr] at huR
  have huR' : (fun i ↦ (u i : ℝ)) = R.pinv *ᵥ bR := by simpa [bQ, bR] using huR
  let P : Matrix n n ℚ := fun i j ↦ (1 : Matrix n n ℚ) i j -
    ((solve (fun r ↦ F r j)).getD 0) i
  have hcol (j : n) : ∃ v, solve (fun r ↦ F r j) = some v ∧
      (fun i ↦ (v i : ℝ)) = R.pinv *ᵥ (fun r ↦ R r j) := by
    have he : (fun r ↦ (F r j : ℝ)) = fun r ↦ R r j := by
      funext r
      exact congrFun (congrFun hr r) j
    have hc : ∃ x, F.map (Rat.castHom ℝ) *ᵥ x = fun r ↦ (F r j : ℝ) := by
      refine ⟨Pi.single j 1, ?_⟩
      rw [hr, he, mulVec_single_one]
      rfl
    obtain ⟨v, hv, he'⟩ := listedRationalMinimumNormSolve_eq F (fun r ↦ F r j) rows hrows hc
    exact ⟨v, hv, by rw [he', hr, he]⟩
  have hp (i j : n) : (P i j : ℝ) = ((1 : Matrix n n ℝ) - R.pinv * R) i j := by
    obtain ⟨v, hv, hvR⟩ := hcol j
    have he := congrFun hvR i
    simp only [P, hv, Option.getD_some, Rat.cast_sub, Matrix.sub_apply, Matrix.one_apply]
    rw [he, Matrix.mul_apply, mulVec_apply_eq_sum]
    split <;> simp
  refine ⟨u, P, huR', hp, ?_⟩
  have hu' : solve bQ = some u := hu
  change (solve bQ).map _ = _
  rw [hu']
  rfl

/-- The integers returned by the native chart routine satisfy the full
chart representation on the real solution set of the original equations. -/
theorem listedIntegerAffineChartEntries_correct (A : Matrix m n ℤ) (b : m → ℤ) (rows : List m)
    (hrows : ∀ i : m, i ∈ rows)
    (hb : ∃ x, A.map (Int.castRingHom ℝ) *ᵥ x = fun i ↦ (b i : ℝ)) :
    ∃ C : IntegerAffineChart A b,
      listedIntegerAffineChartEntries A b rows = some (C.denominator, C.origin, C.directions) := by
  let R := A.map (Int.castRingHom ℝ)
  let bR := fun i ↦ (b i : ℝ)
  obtain ⟨u, P, huR', hp, hout⟩ := listedIntegerAffineChartEntries_data A b rows hrows hb
  change (fun i ↦ (u i : ℝ)) = R.pinv *ᵥ bR at huR'
  change ∀ i j, (P i j : ℝ) = ((1 : Matrix n n ℝ) - R.pinv * R) i j at hp
  let a := chartPackedRationalData u P
  let D := BinaryRational.rowDenominator a
  let o : n → ℤ := fun i ↦ BinaryRational.clearedEntry a (.inl i)
  let V : Matrix n n ℤ := fun i j ↦ BinaryRational.clearedEntry a (.inr (i, j))
  have hD : 0 < D := BinaryRational.rowDenominator_pos a
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have ho : (D : ℝ)⁻¹ • (fun i ↦ (o i : ℝ)) = fun i ↦ (u i : ℝ) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, show (o i : ℝ) = (D : ℝ) * (a (.inl i)).value from
      BinaryRational.cast_clearedEntry a _, inv_mul_cancel_left₀ hDR.ne']
    simp [a, chartPackedRationalData]
  have hV : V.map (Int.castRingHom ℝ) = (D : ℝ) • ((1 : Matrix n n ℝ) - R.pinv * R) := by
    ext i j
    change (V i j : ℝ) = (D : ℝ) * ((1 : Matrix n n ℝ) - R.pinv * R) i j
    rw [show (V i j : ℝ) = (D : ℝ) * (a (.inr (i, j))).value from
      BinaryRational.cast_clearedEntry a _]
    change (D : ℝ) * (chartRatEncoding (P i j)).value = _
    rw [chartRatEncoding_value, hp]
  have h0 : R *ᵥ ((D : ℝ)⁻¹ • (fun i ↦ (o i : ℝ))) = bR := by
    obtain ⟨x, hx⟩ := hb
    change R *ᵥ x = bR at hx
    rw [ho, huR', ← hx, mulVec_mulVec, mulVec_mulVec, R.mul_pinv_mul_self]
  have hker : R * V.map (Int.castRingHom ℝ) = 0 := by
    rw [hV, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      R.mul_pinv_mul_self, sub_self, smul_zero]
  have hrep (x : n → ℝ) (hx : R *ᵥ x = bR) :
      ((D : ℝ)⁻¹ • (fun i ↦ (o i : ℝ))) +
        (D : ℝ)⁻¹ • (V.map (Int.castRingHom ℝ) *ᵥ x) = x := by
    rw [ho, hV, smul_mulVec, smul_smul, inv_mul_cancel₀ hDR.ne', one_smul, sub_mulVec,
      one_mulVec, ← mulVec_mulVec, hx, huR']
    abel
  exact ⟨⟨D, hD, o, V, h0, hker, hrep⟩, hout⟩

private theorem ratWidth_of_commonRepresentation {ι : Type*} {x : ι → ℚ} {W : ℕ}
    (h : HasBinaryCommonRepresentation W (fun i ↦ (x i : ℝ))) (i : ι) :
    RatBinaryWidth W (x i) := by
  obtain ⟨D, hD, hDW, a, ha⟩ := h
  have he : x i = (a i : ℚ) / (D : ℚ) := Rat.cast_injective (α := ℝ) (by
    simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using (ha i).2)
  rw [he, ← Rat.intCast_natCast, ← Rat.divInt_eq_div]
  exact ratBinaryWidth_of_divInt (Int.natCast_ne_zero.mpr hD.ne') (ha i).1
    (by simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D)] using hDW)

/-- A polynomial exponent for the shared denominator and integer entries
of the affine chart returned by the native routine. -/
def listedIntegerAffineChartExponent (M N W : ℕ) : ℕ :=
  let K := 4 * W + M + 2
  let E := K + rationalGramProjectionWidth M N W K + rationalGramProjectionWidth M N W 0 + 1
  (N + N ^ 2) * (2 * E + 3)

/-- The actual native chart entry arrays have polynomial binary width,
even when the equality matrix has dependent rows. -/
theorem listedIntegerAffineChartEntries_width (A : Matrix m n ℤ) (b : m → ℤ) (rows : List m)
    (hrows : ∀ i : m, i ∈ rows) (W : ℕ)
    (hW : (∑ i, ∑ j, sparseIntegerWidth (A i j)) ≤ W)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ 2 ^ W) (hB : ∀ i, |(b i : ℝ)| ≤ 2 ^ W)
    (hb : ∃ x, A.map (Int.castRingHom ℝ) *ᵥ x = fun i ↦ (b i : ℝ)) :
    let L := listedIntegerAffineChartExponent (Fintype.card m) (Fintype.card n) W
    match listedIntegerAffineChartEntries A b rows with
    | none => False
    | some (D, o, V) => (D : ℝ) ≤ 2 ^ L ∧ (∀ i, |(o i : ℝ)| ≤ 2 ^ L) ∧
        ∀ i j, |(V i j : ℝ)| ≤ 2 ^ L := by
  intro L
  let R := A.map (Int.castRingHom ℝ)
  let M := Fintype.card m
  let N := Fintype.card n
  let K := 4 * W + M + 2
  let E₀ := rationalGramProjectionWidth M N W K
  let E₁ := rationalGramProjectionWidth M N W 0
  let E := K + E₀ + E₁ + 1
  have hproj (x : n → ℝ) : Rᵀ *ᵥ (Rᵀ.pinv *ᵥ x) = R.pinv *ᵥ (R *ᵥ x) := by
    have he : R.pinv * R = Rᵀ * Rᵀ.pinv := by
      rw [← conjTranspose_eq_transpose_of_trivial, pinv_conjTranspose,
        ← conjTranspose_mul, R.isHermitian_pinv_mul.eq]
    rw [mulVec_mulVec, mulVec_mulVec, he]
  obtain ⟨u, P, hu, hP, hout⟩ := listedIntegerAffineChartEntries_data A b rows hrows hb
  obtain ⟨C, hC, ho, _⟩ := exists_integerAffineChart A b W hW hB hb
  let rQ : n → ℚ := fun i ↦ (C.origin i : ℚ) / (C.denominator : ℚ)
  let r := (C.denominator : ℝ)⁻¹ • (fun i ↦ (C.origin i : ℝ))
  have hrcast : (fun i ↦ (rQ i : ℝ)) = r := by
    ext i
    simp [r, rQ, div_eq_inv_mul]
  have hr : HasBinaryCommonRepresentation K (fun i ↦ (rQ i : ℝ)) := by
    refine ⟨C.denominator, C.denominator_pos, hC, C.origin, fun i ↦ ⟨ho i, ?_⟩⟩
    simp only [rQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  have hFW : ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ W := by
    rw [Nat.cast_one]
    exact one_le_pow₀ (by norm_num)
  obtain ⟨_, _, _, hres⟩ := rationalGramProjection_commonRepresentation A C.origin
    1 C.denominator W K (by decide) C.denominator_pos hFW hC hA ho
  have hres' : HasBinaryCommonRepresentation E₀ (fun i ↦ ((rQ i - u i : ℚ) : ℝ)) := by
    have he : (fun i ↦ ((rQ i - u i : ℚ) : ℝ)) = r - Rᵀ *ᵥ (Rᵀ.pinv *ᵥ r) := by
      rw [hproj, show R *ᵥ r = (fun i ↦ (b i : ℝ)) from C.origin_eq, ← hu, ← hrcast]
      exact funext fun _ ↦ Rat.cast_sub _ _
    rw [he]
    simpa only [Nat.cast_one, inv_one, one_smul, R, r, E₀, M, N] using hres
  have hU (i : n) : RatBinaryWidth E (u i) := by
    have h := (ratWidth_of_commonRepresentation hr i).add_sub_with_intermediate
      (ratWidth_of_commonRepresentation hres' i)
    have hh : RatBinaryWidth (K + E₀ + 1) (u i) := by
      simpa only [sub_sub_cancel] using h.2.2.2.2.2.2
    exact hh.mono (by dsimp only [E]; omega)
  have hBwidth (j : n) : HasBinaryCommonRepresentation E₁ (fun i ↦ (P i j : ℝ)) := by
    let e : n → ℤ := Pi.single j 1
    have he (i : n) : |(e i : ℝ)| ≤ 2 ^ (0 : ℕ) := by
      by_cases h : i = j <;> simp [e, h]
    obtain ⟨_, _, _, hh⟩ := rationalGramProjection_commonRepresentation A e 1 1 W 0
      (by decide) (by decide) hFW (by norm_num) hA he
    have heR : (fun i ↦ (e i : ℝ)) = Pi.single j 1 := by
      funext i
      by_cases h : i = j <;> simp [e, h]
    have hcol : (fun i ↦ (P i j : ℝ)) =
        (fun i ↦ (e i : ℝ)) - Rᵀ *ᵥ (Rᵀ.pinv *ᵥ (fun i ↦ (e i : ℝ))) := by
      rw [hproj, heR, mulVec_mulVec]
      ext i
      rw [hP, mulVec_single_one]
      change (1 : Matrix n n ℝ) i j - (R.pinv * R) i j =
        (Pi.single j 1 : n → ℝ) i - (R.pinv * R) i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [hcol]
    simpa only [Nat.cast_one, inv_one, one_smul, R, E₁, M, N] using hh
  have hPV (i j : n) : RatBinaryWidth E (P i j) :=
    (ratWidth_of_commonRepresentation (hBwidth j) i).mono (by dsimp only [E]; omega)
  let a := chartPackedRationalData u P
  have ha (i : n ⊕ (n × n)) : (a i).bitSize ≤ 2 * E + 3 := by
    rcases i with i | ⟨i, j⟩
    · exact (hU i).bitSize
    · exact (hPV i j).bitSize
  have hW' : (∑ i, (a i).bitSize) ≤ L := by
    refine (Finset.sum_le_sum fun i _ ↦ ha i).trans_eq ?_
    simp [L, listedIntegerAffineChartExponent, Fintype.card_sum, Fintype.card_prod,
      N, M, K, E, E₀, E₁, pow_two]
  have hpow := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hW'
  rw [hout]
  exact ⟨(BinaryRational.rowDenominator_le_pow a).trans hpow,
    fun i ↦ (BinaryRational.abs_cast_clearedEntry_le a (.inl i)).trans hpow,
    fun i j ↦ (BinaryRational.abs_cast_clearedEntry_le a (.inr (i, j))).trans hpow⟩

private theorem listedIntegerAffineChartEntries_isSome (A : Matrix m n ℤ) (b : m → ℤ)
    (rows : List m) (hrows : ∀ i : m, i ∈ rows)
    (hb : ∃ x, A.map (Int.castRingHom ℝ) *ᵥ x = fun i ↦ (b i : ℝ)) (cols : List n) :
    (listedIntegerAffineChartEntries A b rows cols).isSome := by
  obtain ⟨C, hC⟩ := listedIntegerAffineChartEntries_correct A b rows hrows hb
  simp [listedIntegerAffineChartEntries_cols_eq, hC]

/-- Construct the certified affine chart by decoding the native arrays.
Compatibility and row coverage are proof arguments and erase at runtime. -/
def listedIntegerAffineChart (A : Matrix m n ℤ) (b : m → ℤ) (rows : List m)
    (hrows : ∀ i : m, i ∈ rows)
    (hb : ∃ x, A.map (Int.castRingHom ℝ) *ᵥ x = fun i ↦ (b i : ℝ))
    (cols : List n := []) : IntegerAffineChart A b := by
  let hs := listedIntegerAffineChartEntries_isSome A b rows hrows hb cols
  let t := (listedIntegerAffineChartEntries A b rows cols).get hs
  have hprops : 0 < t.1 ∧
      A.map (Int.castRingHom ℝ) *ᵥ ((t.1 : ℝ)⁻¹ • (fun i ↦ (t.2.1 i : ℝ))) =
        (fun i ↦ (b i : ℝ)) ∧
      A.map (Int.castRingHom ℝ) * t.2.2.map (Int.castRingHom ℝ) = 0 ∧
      ∀ x : n → ℝ, A.map (Int.castRingHom ℝ) *ᵥ x = (fun i ↦ (b i : ℝ)) →
        ((t.1 : ℝ)⁻¹ • (fun i ↦ (t.2.1 i : ℝ))) +
          (t.1 : ℝ)⁻¹ • (t.2.2.map (Int.castRingHom ℝ) *ᵥ x) = x := by
    obtain ⟨C, hC⟩ := listedIntegerAffineChartEntries_correct A b rows hrows hb
    have ht : t = (C.denominator, C.origin, C.directions) :=
      Option.some.inj ((Option.some_get hs).trans
        ((listedIntegerAffineChartEntries_cols_eq A b rows cols).trans hC))
    rw [ht]
    exact ⟨C.denominator_pos, C.origin_eq, C.directions_eq, C.represent⟩
  exact ⟨t.1, hprops.1, t.2.1, t.2.2, hprops.2.1, hprops.2.2.1, hprops.2.2.2⟩

/-- The certified chart contains precisely the computed integer entries. -/
theorem listedIntegerAffineChart_entries (A : Matrix m n ℤ) (b : m → ℤ) (rows : List m)
    (hrows : ∀ i : m, i ∈ rows)
    (hb : ∃ x, A.map (Int.castRingHom ℝ) *ᵥ x = fun i ↦ (b i : ℝ))
    (cols : List n := []) :
    let C := listedIntegerAffineChart A b rows hrows hb cols
    listedIntegerAffineChartEntries A b rows cols =
      some (C.denominator, C.origin, C.directions) := by
  exact (Option.some_get (listedIntegerAffineChartEntries_isSome A b rows hrows hb cols)).symm

/-- The certified native chart satisfies the explicit polynomial width bound. -/
theorem listedIntegerAffineChart_width (A : Matrix m n ℤ) (b : m → ℤ) (rows : List m)
    (hrows : ∀ i : m, i ∈ rows) (W : ℕ)
    (hW : (∑ i, ∑ j, sparseIntegerWidth (A i j)) ≤ W)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ 2 ^ W) (hB : ∀ i, |(b i : ℝ)| ≤ 2 ^ W)
    (hb : ∃ x, A.map (Int.castRingHom ℝ) *ᵥ x = fun i ↦ (b i : ℝ)) (cols : List n := []) :
    let C := listedIntegerAffineChart A b rows hrows hb cols
    let L := listedIntegerAffineChartExponent (Fintype.card m) (Fintype.card n) W
    (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L) ∧
      ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L := by
  have h := listedIntegerAffineChartEntries_width A b rows hrows W hW hA hB hb
  rw [← listedIntegerAffineChartEntries_cols_eq A b rows cols,
    listedIntegerAffineChart_entries A b rows hrows hb cols] at h
  exact h

private def listedAffineNormalSolveWork (A : Matrix m n ℚ) (b : m → ℚ)
    (rows : List m) : ℕ :=
  let D := max rows.length (max (Fintype.card m) (Fintype.card n))
  (listedRationalCompatibleSolve (A * Aᵀ) b rows rows).2 + 8 * (D + 1) ^ 3

omit [DecidableEq n] in
private theorem listedAffineNormalSolveWork_le (A : Matrix m n ℚ) (b : m → ℚ)
    (rows : List m) {D : ℕ} (hr : rows.length ≤ D)
    (hm : Fintype.card m ≤ D) (hn : Fintype.card n ≤ D) (hD : 1 ≤ D) :
    listedAffineNormalSolveWork A b rows ≤ 32 * (D + 1) ^ 3 := by
  have hmax : max rows.length (max (Fintype.card m) (Fintype.card n)) ≤ D :=
    max_le hr (max_le hm hn)
  have he := listedRationalCompatibleSolve_operations_le (A * Aᵀ) b rows rows hr hr hm hD
  have h₁ : 24 * D ^ 3 ≤ 24 * (D + 1) ^ 3 := by gcongr; omega
  have h₂ : 8 * (max rows.length (max (Fintype.card m) (Fintype.card n)) + 1) ^ 3 ≤
      8 * (D + 1) ^ 3 := by gcongr
  exact (Nat.add_le_add (he.trans h₁) h₂).trans_eq (by ring)

/-- The buffered chart needs the origin solve and one normal solve per
listed column, followed by exact common-denominator clearing. -/
def listedIntegerAffineChartEntriesWithWork (A : Matrix m n ℤ) (b : m → ℤ)
    (rows : List m) (cols : List n) : Option (ℕ × (n → ℤ) × Matrix n n ℤ) × ℕ :=
  let R := A.map (Int.castRingHom ℚ)
  let D := max (max rows.length cols.length) (max (Fintype.card m) (Fintype.card n))
  let origin := listedAffineNormalSolveWork R (fun i ↦ (b i : ℚ)) rows
  let directions := (cols.map (fun j ↦ listedAffineNormalSolveWork R (fun i ↦ R i j) rows)).sum
  (listedIntegerAffineChartEntries A b rows cols, origin + directions + 16 * (D + 1) ^ 5)

/-- Chart preparation has a polynomial arithmetic bound, including the
common-denominator clearing for every origin and projection entry. -/
theorem listedIntegerAffineChartEntriesWithWork_le (A : Matrix m n ℤ) (b : m → ℤ)
    (rows : List m) (cols : List n) {D : ℕ}
    (hr : rows.length ≤ D) (hc : cols.length ≤ D) (hm : Fintype.card m ≤ D)
    (hn : Fintype.card n ≤ D) (hD : 1 ≤ D) :
    (listedIntegerAffineChartEntriesWithWork A b rows cols).2 ≤ 48 * (D + 1) ^ 5 := by
  let R := A.map (Int.castRingHom ℚ)
  let W := 32 * (D + 1) ^ 3
  let f := fun j ↦ listedAffineNormalSolveWork R (fun i ↦ R i j) rows
  have hf (j) : f j ≤ W := listedAffineNormalSolveWork_le _ _ rows hr hm hn hD
  have hsum (xs : List n) : (xs.map f).sum ≤ xs.length * W := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add (hf j) ih).trans_eq (Nat.add_comm _ _)
  have ho : listedAffineNormalSolveWork R (fun i ↦ (b i : ℚ)) rows ≤ W :=
    listedAffineNormalSolveWork_le _ _ rows hr hm hn hD
  have hs := (hsum cols).trans (Nat.mul_le_mul_right W hc)
  have hmax : max (max rows.length cols.length) (max (Fintype.card m) (Fintype.card n)) ≤ D :=
    max_le (max_le hr hc) (max_le hm hn)
  have hclear : 16 * (max (max rows.length cols.length) (max (Fintype.card m) (Fintype.card n)) + 1)
      ^ 5 ≤ 16 * (D + 1) ^ 5 := by gcongr
  have hchart : W + D * W ≤ 32 * (D + 1) ^ 5 := by
    calc
      _ = 32 * (D + 1) ^ 4 := by dsimp [W]; ring
      _ ≤ _ := Nat.mul_le_mul_left 32
        (pow_le_pow_right (by omega : 1 ≤ D + 1) (by decide : (4 : ℕ) ≤ 5))
  change listedAffineNormalSolveWork R (fun i ↦ (b i : ℚ)) rows + (cols.map f).sum +
      16 * (max (max rows.length cols.length) (max (Fintype.card m) (Fintype.card n)) + 1) ^ 5 ≤ _
  linarith only [ho, hs, hclear, hchart]

end Ye
