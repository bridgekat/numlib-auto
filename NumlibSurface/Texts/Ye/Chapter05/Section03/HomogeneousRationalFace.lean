/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousDenseExact
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousRationalSolve

/-!
# Ye, Section 5.3.2: Rational exact face correction

The final face projection of the homogeneous algorithm of Section 5.3.2 of [ye1997interior] in exact
rational arithmetic: compare complementary coordinates, then compute the minimum-norm correction by
rational Gram elimination, also for dependent equations. The result agrees with the real projection,
has polynomial width, and costs cubic work.

## Main results

* `Ye.homogeneousRationalFaceCorrection_of_probe`: the rational correction returns the certificate
  found by the real test.
* `Ye.homogeneousListedRationalFaceCorrection_width`: the width of the result.
-/

open Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private abbrev Col (m n : Type*) := HomogeneousSupportColumn m n
private abbrev Rows (m n : Type*) := HomogeneousSupportRow m n

private def rationalPartition (q : Col m n → ℚ) : Set (n ⊕ Unit) :=
  {i | q (.inr i) < q (.inl (.inr i))}

private def rationalSupportRhs : Rows m n → ℚ :=
  Sum.elim (fun i ↦ (homogeneousIntegerAffineRhs i : ℤ)) 0

/-- Compare the complementary coordinates over the rationals, then compute the
minimum-norm face correction by rational Gram elimination. -/
noncomputable def homogeneousRationalFaceCorrection
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) : Option (Col m n → ℚ) :=
  let A := (homogeneousIntegerSupportConstraintMatrix I (rationalPartition q)).map
    (Int.castRingHom ℚ)
  let w := A *ᵥ q - rationalSupportRhs
  (denseCompatibleSolve (A * Aᵀ) w).1.map (fun y ↦ q - Aᵀ *ᵥ y)

/-- Compute the exact rational face correction using the supplied row order. -/
def homogeneousListedRationalFaceCorrection [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) (rows : List (Rows m n)) :
    Option (Col m n → ℚ) :=
  let mask (j : n ⊕ Unit) := decide (q (.inr j) < q (.inl (.inr j)))
  let A := (homogeneousIntegerSupportConstraintMatrixOfMask I mask).map (Int.castRingHom ℚ)
  let w := A *ᵥ q - rationalSupportRhs
  (listedRationalCompatibleSolve (A * Aᵀ) w rows rows).1.map (fun y ↦ q - Aᵀ *ᵥ y)

/-- The native terminal face correction with its listed solve and Gram
assembly arithmetic charge. -/
def homogeneousListedRationalFaceCorrectionWithWork [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) (rows : List (Rows m n)) :
    Option (Col m n → ℚ) × ℕ :=
  let mask (j : n ⊕ Unit) := decide (q (.inr j) < q (.inl (.inr j)))
  let A := (homogeneousIntegerSupportConstraintMatrixOfMask I mask).map (Int.castRingHom ℚ)
  let w := A *ᵥ q - rationalSupportRhs
  let out := listedRationalCompatibleSolve (A * Aᵀ) w rows rows
  let D := max (Fintype.card (Rows m n)) (Fintype.card (Col m n))
  (out.1.map (fun y ↦ q - Aᵀ *ᵥ y), out.2 + 16 * (D + 1) ^ 3)

/-- The counted face solve returns exactly the native recovery result. -/
theorem homogeneousListedRationalFaceCorrectionWithWork_result [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) (rows : List (Rows m n)) :
    (homogeneousListedRationalFaceCorrectionWithWork I q rows).1 =
      homogeneousListedRationalFaceCorrection I q rows := rfl

/-- The terminal face solve uses cubic work in the dimensions and listed
index length, even when the support equations are dependent. -/
theorem homogeneousListedRationalFaceCorrectionWithWork_operations_le
    [DecidableEq m] [DecidableEq n] (I : IntegerLinearProgram m n) (q : Col m n → ℚ)
    (rows : List (Rows m n)) {D : ℕ}
    (hr : rows.length ≤ D) (hM : Fintype.card (Rows m n) ≤ D)
    (hN : Fintype.card (Col m n) ≤ D) (hD : 1 ≤ D) :
    (homogeneousListedRationalFaceCorrectionWithWork I q rows).2 ≤ 40 * (D + 1) ^ 3 := by
  let mask (j : n ⊕ Unit) := decide (q (.inr j) < q (.inl (.inr j)))
  let A := (homogeneousIntegerSupportConstraintMatrixOfMask I mask).map (Int.castRingHom ℚ)
  let w := A *ᵥ q - rationalSupportRhs
  let M := Fintype.card (Rows m n)
  let N := Fintype.card (Col m n)
  have hc := listedRationalCompatibleSolve_operations_le (A * Aᵀ) w rows rows hr hr hM hD
  have ha : 16 * (max M N + 1) ^ 3 ≤ 16 * (D + 1) ^ 3 := by
    have h := max_le hM hN
    gcongr
  have hmono : 24 * D ^ 3 ≤ 24 * (D + 1) ^ 3 := by gcongr; omega
  change (listedRationalCompatibleSolve (A * Aᵀ) w rows rows).2 + 16 * (max M N + 1) ^ 3 ≤ _
  linarith only [hc, ha, hmono]

/-- Both exact rational solves return the same corrected point. The Gram
multiplier can be nonunique, but its image under the transpose is unique. -/
theorem homogeneousListedRationalFaceCorrection_eq [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) (rows : List (Rows m n))
    (hrows : ∀ i : Rows m n, i ∈ rows) :
    homogeneousListedRationalFaceCorrection I q rows = homogeneousRationalFaceCorrection I q := by
  let mask (j : n ⊕ Unit) := decide (q (.inr j) < q (.inl (.inr j)))
  have hB : {i | mask i = true} = rationalPartition q := by
    ext i
    simp [mask, rationalPartition]
  unfold homogeneousListedRationalFaceCorrection homogeneousRationalFaceCorrection
  dsimp only
  rw [homogeneousIntegerSupportConstraintMatrixOfMask_eq, show
    {i | decide (q (.inr i) < q (.inl (.inr i))) = true} = rationalPartition q from hB]
  let A := (homogeneousIntegerSupportConstraintMatrix I (rationalPartition q)).map
    (Int.castRingHom ℚ)
  let w := A *ᵥ q - rationalSupportRhs
  let G := A * Aᵀ
  let lst := (listedRationalCompatibleSolve G w rows rows).1
  let den := (denseCompatibleSolve G w).1
  change lst.map (fun y ↦ q - Aᵀ *ᵥ y) = den.map (fun y ↦ q - Aᵀ *ᵥ y)
  have hl := listedRationalCompatibleSolve_correct G w rows rows hrows hrows
  by_cases h : ∃ x, G *ᵥ x = w
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hl.2.mpr h)
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((denseCompatibleSolve_isSome_iff G w).2 h)
    have hyEq := hl.1 y hy
    have hzEq := denseCompatibleSolve_correct hz
    have hk : y - z ∈ LinearMap.ker G.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, hyEq, hzEq, sub_self]
    have hker := ker_mulVecLin_transpose_mul_self Aᵀ
    rw [transpose_transpose] at hker
    change LinearMap.ker G.mulVecLin = LinearMap.ker Aᵀ.mulVecLin at hker
    rw [hker] at hk
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub] at hk
    have he := sub_eq_zero.mp hk
    rw [show lst = some y from hy, show den = some z from hz]
    simp only [Option.map_some, he]
  · have hnoneL : lst = none := by
      cases he : lst with
      | none => rfl
      | some y => exact (h ⟨y, hl.1 y he⟩).elim
    have hnoneD : den = none := by
      cases he : den with
      | none => rfl
      | some y => exact (h ⟨y, denseCompatibleSolve_correct he⟩).elim
    rw [hnoneL, hnoneD]

/-- A uniform exponent for both the rational Gram matrix and its residual. -/
def homogeneousRationalFaceGramWidth (I : IntegerLinearProgram m n) (Q : ℕ) : ℕ :=
  let W := homogeneousIntegerAffineInputWidth I
  (2 * W + Q + 1) * Fintype.card (Col m n) + W + 1

/-- Width of the packed termination point after the exact face solve. -/
def homogeneousRationalFaceRecoveryWidth (I : IntegerLinearProgram m n) (Q : ℕ) : ℕ :=
  let M := Fintype.card (Rows m n)
  let U := homogeneousRationalFaceGramWidth I Q
  let E := (2 * U + 1) * M
  let S := (M + 1) ^ 2 * (M * (M + 1) * (2 * E + 3) + 1)
  Q + (homogeneousIntegerAffineInputWidth I + S + 1) * M + 1

/-- The native face correction has polynomial-width Gram elimination operands
and output coordinates, including for dependent support equations. -/
theorem homogeneousListedRationalFaceCorrection_eliminationWidth [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) (Q : ℕ)
    (hq : ∀ j, RatBinaryWidth Q (q j)) (rows : List (Rows m n))
    (hrows : ∀ i : Rows m n, i ∈ rows) :
    let mask (j : n ⊕ Unit) := decide (q (.inr j) < q (.inl (.inr j)))
    let A := (homogeneousIntegerSupportConstraintMatrixOfMask I mask).map (Int.castRingHom ℚ)
    let w := A *ᵥ q - rationalSupportRhs
    let M := Fintype.card (Rows m n)
    let U := homogeneousRationalFaceGramWidth I Q
    ListedRationalEliminationWithin (rationalEliminationOperationWidth M M U) M
      (A * Aᵀ) w rows rows ∧
    ∀ z, homogeneousListedRationalFaceCorrection I q rows = some z →
      ∀ j, RatBinaryWidth (homogeneousRationalFaceRecoveryWidth I Q) (z j) := by
  intro mask A w M U
  let W := homogeneousIntegerAffineInputWidth I
  let N := Fintype.card (Col m n)
  let E := (2 * U + 1) * M
  let S := (M + 1) ^ 2 * (M * (M + 1) * (2 * E + 3) + 1)
  have hA (i j) : RatBinaryWidth W (A i j) := by
    apply ratBinaryWidth_intCast
    rw [homogeneousIntegerSupportConstraintMatrixOfMask_eq]
    exact (homogeneousIntegerSupportConstraintMatrix_magnitude_le I _ i j).trans
      (pow_le_pow_right₀ (by norm_num) (by dsimp [W, homogeneousIntegerAffineInputWidth]; omega))
  have hAT (i j) : RatBinaryWidth W (Aᵀ i j) := hA j i
  have hrhs (i : Rows m n) : RatBinaryWidth W (rationalSupportRhs i) := by
    cases i with
    | inl i =>
      exact ratBinaryWidth_intCast _
        ((homogeneousIntegerAffineInputWidth_bounds I).2.2 i)
    | inr i =>
      change RatBinaryWidth _ 0
      norm_num [RatBinaryWidth, one_le_pow₀]
  have hGram (i j) : RatBinaryWidth U ((A * Aᵀ) i j) := by
    apply (ratBinaryWidth_matrix_mul A Aᵀ hA hAT i j).mono
    change (W + W + 1) * N ≤ (2 * W + Q + 1) * N + W + 1
    have hw : W + W + 1 ≤ 2 * W + Q + 1 := by omega
    exact (Nat.mul_le_mul_right N hw).trans (by omega)
  have hw (i) : RatBinaryWidth U (w i) := by
    have hmul := ratBinaryWidth_matrix_mulVec A q hA hq i
    have hsub := (hmul.add_sub_with_intermediate (hrhs i)).2.2.2.2.2.2
    apply hsub.mono
    change (W + Q + 1) * N + W + 1 ≤ (2 * W + Q + 1) * N + W + 1
    gcongr
    omega
  refine ⟨listedRationalCompatibleSolve_eliminationWidth _ w rows rows hrows hrows U hGram hw, ?_⟩
  intro z hz
  change ((listedRationalCompatibleSolve (A * Aᵀ) w rows rows).1.map _) = some z at hz
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hz
  have hyW : ∀ j, RatBinaryWidth S (y j) :=
    listedRationalCompatibleSolve_ratWidth _ w rows rows hrows hrows U hGram hw hy
  intro j
  exact ((hq j).add_sub_with_intermediate
    (ratBinaryWidth_matrix_mulVec Aᵀ y hAT hyW j)).2.2.2.2.2.2

/-- A native exact face correction returns polynomial-width coordinates. -/
theorem homogeneousListedRationalFaceCorrection_width [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) (Q : ℕ)
    (hq : ∀ j, RatBinaryWidth Q (q j)) (rows : List (Rows m n))
    (hrows : ∀ i : Rows m n, i ∈ rows)
    {z : Col m n → ℚ} (hz : homogeneousListedRationalFaceCorrection I q rows = some z) :
    ∀ j, RatBinaryWidth (homogeneousRationalFaceRecoveryWidth I Q) (z j) :=
  (homogeneousListedRationalFaceCorrection_eliminationWidth I q Q hq rows hrows).2 z hz

omit [Fintype m] [Fintype n] in
private theorem rationalPartition_eq (q : Col m n → ℚ) :
    rationalPartition q = homogeneousTerminationPartition (homogeneousDecodeRationalPoint q) := by
  ext i
  change (q (.inr i) < q (.inl (.inr i))) ↔
    homogeneousSelfDualSkewSlack (homogeneousDecodeRationalPoint q) i <
      homogeneousTerminationPrimal (homogeneousDecodeRationalPoint q) i
  rcases i with (i | i) <;>
    change _ ↔ ((q _ : ℚ) : ℝ) < ((q _ : ℚ) : ℝ) <;>
    exact Rat.cast_lt.symm

private theorem supportRhs_cast (I : IntegerLinearProgram m n) :
    (fun i : Rows m n ↦ (rationalSupportRhs i : ℝ)) =
      homogeneousSupportConstraintRhs (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) := by
  change _ = Sum.elim (homogeneousSelfDualSkewRhs
    (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1)) 0
  rw [homogeneousSelfDualOffsets_unitStart]
  ext i
  rcases i with (((i | i) | i) | i) <;>
    simp [homogeneousSelfDualSkewRhs, rationalSupportRhs, homogeneousIntegerAffineRhs,
      Fintype.card_sum]

omit [Fintype m] [Fintype n] in
private theorem supportEncode_cast (q : Col m n → ℚ) :
    homogeneousSupportEncode (homogeneousDecodeRationalPoint q) = fun i ↦ (q i : ℝ) :=
  homogeneousSupportEncode_decode (fun i ↦ (q i : ℝ))

private theorem denseSupportCorrection_eq_gramMap (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (B : Set (n ⊕ Unit)) (q : HomogeneousSelfDualPoint m n) :
    let A := homogeneousSupportConstraintMatrix P o B
    let w := A *ᵥ homogeneousSupportEncode q - homogeneousSupportConstraintRhs o
    (homogeneousDenseSupportCorrection P o B q).1 =
      (denseCompatibleSolve (A * Aᵀ) w).1.map (fun y ↦
        homogeneousSupportDecode (homogeneousSupportEncode q - Aᵀ *ᵥ y)) := by
  simp only [homogeneousDenseSupportCorrection, denseCompatibleMinNormSolve,
    homogeneousSupportConstraintMatrix, LinearMap.toMatrix'_mulVec, homogeneousSupportEncode,
    homogeneousSupportDecode, homogeneousSupportConstraintRhs, Option.map_map, Function.comp_def]

/-- All rational comparisons, Gram elimination, and coordinate recovery commute
with casting to the real dense support correction. -/
theorem homogeneousRationalFaceCorrection_map
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) :
    let P := I.toLinearProgram
    let o := homogeneousSelfDualOffsets P 1 0 1
    let p := homogeneousDecodeRationalPoint q
    (homogeneousRationalFaceCorrection I q).map homogeneousDecodeRationalPoint =
      (homogeneousDenseSupportCorrection P o (homogeneousTerminationPartition p) p).1 := by
  intro P o p
  let B := rationalPartition q
  let A := (homogeneousIntegerSupportConstraintMatrix I B).map (Int.castRingHom ℚ)
  let R := homogeneousSupportConstraintMatrix P o B
  let w := A *ᵥ q - rationalSupportRhs
  let wR := R *ᵥ homogeneousSupportEncode p - homogeneousSupportConstraintRhs o
  let f := Rat.castHom ℝ
  have hA : A.map f = R := by
    rw [show R = _ from (homogeneousIntegerSupportConstraintMatrix_map_eq I B).symm]
    ext i j
    simp only [A, f, Matrix.map_apply, Rat.coe_castHom, Int.coe_castRingHom, Rat.cast_intCast]
  have hG : (A * Aᵀ).map f = R * Rᵀ := by
    rw [Matrix.map_mul, Matrix.transpose_map, hA]
  have hw : (fun i ↦ f (w i)) = wR := by
    funext i
    simp only [w, wR, Pi.sub_apply, map_sub, f.map_mulVec A q, hA]
    rw [show (f ∘ q) = homogeneousSupportEncode p from (supportEncode_cast q).symm]
    exact congrArg (fun a : ℝ ↦ (R *ᵥ homogeneousSupportEncode p) i - a)
      (congrFun (supportRhs_cast I) i)
  rw [← rationalPartition_eq q, denseSupportCorrection_eq_gramMap]
  change ((denseCompatibleSolve (A * Aᵀ) w).1.map (fun y ↦ q - Aᵀ *ᵥ y)).map
      homogeneousDecodeRationalPoint =
    (denseCompatibleSolve (R * Rᵀ) wR).1.map
      (fun y ↦ homogeneousSupportDecode (homogeneousSupportEncode p - Rᵀ *ᵥ y))
  rw [← hG, ← hw, denseCompatibleSolve_map]
  simp only [Option.map_map, Function.comp_def]
  congr 1
  funext y
  change homogeneousSupportDecode (fun i ↦ f ((q - Aᵀ *ᵥ y) i)) = _
  congr 1
  funext i
  simp only [Pi.sub_apply, map_sub, f.map_mulVec Aᵀ y]
  rw [Matrix.transpose_map, hA, show homogeneousSupportEncode p = f ∘ q from supportEncode_cast q]
  rfl

/-- If the real exact probe accepts, rational face correction returns a coordinate
vector decoding to the same strictly self-complementary certificate. -/
theorem homogeneousRationalFaceCorrection_of_probe (I : IntegerLinearProgram m n)
    (q : Col m n → ℚ) {z : HomogeneousSelfDualPoint m n}
    (hz : (homogeneousDenseExactProbe I.toLinearProgram (homogeneousDecodeRationalPoint q)).1 =
      some z) :
    ∃ w, homogeneousRationalFaceCorrection I q = some w ∧ homogeneousDecodeRationalPoint w = z ∧
      IsHomogeneousTerminationSolution I.toLinearProgram (homogeneousDecodeRationalPoint w) := by
  classical
  have hsol := homogeneousDenseExactProbe_sound hz
  unfold homogeneousDenseExactProbe at hz
  have h := (Option.filter_eq_some_iff.1 hz).1
  rw [← homogeneousRationalFaceCorrection_map] at h
  obtain ⟨w, hw, hdecode⟩ := Option.map_eq_some_iff.1 h
  exact ⟨w, hw, hdecode, hdecode.symm ▸ hsol⟩

end Ye
