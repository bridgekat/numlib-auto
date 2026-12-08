import NumlibSurface.Ye.Chapter05.Section03.HomogeneousIntegerCondition
import NumlibSurface.Ye.Chapter05.Section03.HomogeneousRoundingPrecision
import NumlibSurface.Ye.Chapter09.Section03.IntegerAffineChart
import NumlibSurface.Ye.Chapter09.Section03.AffineDyadicRounding

/-!
# Ye, §5.3.2. A dyadic affine rounder for the integer homogeneous embedding
-/

open Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private abbrev Free (m : Type*) := m ⊕ Unit
private abbrev Positive (n : Type*) := n ⊕ Unit
private abbrev Row (m n : Type*) := Free m ⊕ Positive n
private abbrev Col (m n : Type*) := HomogeneousSupportColumn m n

/-- The integral affine rows of the all-ones homogeneous embedding. -/
noncomputable def homogeneousIntegerAffineMatrix (I : IntegerLinearProgram m n) :
    Matrix (Row m n) (Col m n) ℤ :=
  (homogeneousIntegerSupportConstraintMatrix I ∅).submatrix Sum.inl id

omit [Fintype m] in
/-- The integer unit-start right-hand side is supported on the normalization row. -/
def homogeneousIntegerAffineRhs : Row m n → ℤ :=
  Sum.elim (Sum.elim 0 (fun _ ↦ -(Fintype.card (n ⊕ Unit) : ℤ))) 0

omit [Fintype m] [Fintype n] in
/-- Pack both the skew coordinates and the augmented slack of a homogeneous point. -/
def homogeneousAffineCoordinates (q : HomogeneousSelfDualPoint m n) : Col m n → ℝ :=
  Sum.elim (homogeneousSelfDualSkewPrimal q) (homogeneousSelfDualSkewSlack q)

omit [Fintype m] [Fintype n] in
private theorem affineCoordinates_decode (v : Col m n → ℝ) :
    homogeneousAffineCoordinates
      (homogeneousSelfDualOfSkewCoordinates (v ∘ Sum.inl) (v ∘ Sum.inr)) = v := by
  funext i
  cases i <;> simp [homogeneousAffineCoordinates]

private theorem affineMatrix_mulVec (I : IntegerLinearProgram m n)
    (q : HomogeneousSelfDualPoint m n) :
    let P := I.toLinearProgram
    let o := homogeneousSelfDualOffsets P 1 0 1
    (homogeneousIntegerAffineMatrix I).map (Int.castRingHom ℝ) *ᵥ homogeneousAffineCoordinates q =
      homogeneousSelfDualSkewMatrix P o *ᵥ homogeneousSelfDualSkewPrimal q -
        Sum.elim (0 : Free m → ℝ) (homogeneousSelfDualSkewSlack q) := by
  classical
  intro P o
  funext i
  change (((homogeneousIntegerSupportConstraintMatrix I ∅).map (Int.castRingHom ℝ)).submatrix
      Sum.inl id *ᵥ homogeneousAffineCoordinates q) i = _
  rw [homogeneousIntegerSupportConstraintMatrix_map_eq]
  simp only [mulVec_apply_eq_sum, submatrix_apply, homogeneousSupportConstraintMatrix_apply,
    id_eq, Pi.sub_apply]
  rw [Fintype.sum_sum_type]
  simp only [homogeneousAffineCoordinates, Sum.elim_inl, Sum.elim_inr]
  have he (j : Row m n) : homogeneousSupportMatrixEntry I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) ∅ (.inl i) (.inl j) =
        homogeneousSelfDualSkewMatrix P o i j := rfl
  simp_rw [he]
  rw [sub_eq_add_neg]
  congr 1
  rcases i with (i | i)
  · simp [homogeneousSupportMatrixEntry]
  · simp only [homogeneousSupportMatrixEntry, Sum.elim_inr, ite_mul, neg_mul, one_mul, zero_mul]
    simp

/-- The integral system is precisely the normalized homogeneous affine feasibility
system. Interior positivity can be imposed independently of these equations. -/
theorem homogeneousIntegerAffine_feasible_iff (I : IntegerLinearProgram m n)
    (q : HomogeneousSelfDualPoint m n) :
    ((homogeneousIntegerAffineMatrix I).map (Int.castRingHom ℝ) *ᵥ homogeneousAffineCoordinates q =
      (fun i ↦ (homogeneousIntegerAffineRhs i : ℝ))) ↔
      let P := I.toLinearProgram
      let o := homogeneousSelfDualOffsets P 1 0 1
      homogeneousSelfDualAffine P o q (-o.gap) := by
  let P := I.toLinearProgram
  let o := homogeneousSelfDualOffsets P 1 0 1
  rw [affineMatrix_mulVec]
  rw [← homogeneousSelfDualSkewMatrix_feasible P o q]
  have hRhs : (fun i : Row m n ↦ (homogeneousIntegerAffineRhs i : ℝ)) =
      homogeneousSelfDualSkewRhs o := by
    dsimp only [o]
    rw [homogeneousSelfDualOffsets_unitStart]
    funext i
    rcases i with ((i | i) | i) <;>
      simp [homogeneousIntegerAffineRhs, homogeneousSelfDualSkewRhs, Fintype.card_sum]
  rw [hRhs, sub_eq_iff_eq_add]

private def chartInputWidth (I : IntegerLinearProgram m n) : ℕ :=
  10 * I.bitSize + 5 + Fintype.card (Positive n)

/-- An exponent bounding the denominator and the integer numerators of the chart. -/
def homogeneousIntegerAffineChartWidth (I : IntegerLinearProgram m n) : ℕ :=
  4 * chartInputWidth I + Fintype.card (Row m n) + 2

/-- The integer HSD affine system has a chart with polynomial-width coefficients. -/
theorem exists_homogeneousIntegerAffineChart (I : IntegerLinearProgram m n) :
    ∃ C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) (homogeneousIntegerAffineRhs),
      let L := homogeneousIntegerAffineChartWidth I
      (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L) ∧
        ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L := by
  classical
  let A := homogeneousIntegerSupportConstraintMatrix I (∅ : Set (Positive n))
  let N := Fintype.card (Positive n)
  have hW : (∑ i, ∑ j, sparseIntegerWidth (homogeneousIntegerAffineMatrix I i j)) ≤
      chartInputWidth I := by
    have he : (∑ i, ∑ j, sparseIntegerWidth (homogeneousIntegerAffineMatrix I i j)) =
        ∑ i : Row m n, ∑ j : Col m n, sparseIntegerWidth (A (.inl i) j) := rfl
    rw [he]
    have hh := homogeneousIntegerSupportConstraintMatrix_sparseWidth_le I (∅ : Set (Positive n))
    change (∑ i, ∑ j, sparseIntegerWidth (A i j)) ≤ _ at hh
    rw [Fintype.sum_sum_type] at hh
    exact (Nat.le_add_right _ _).trans (hh.trans (Nat.le_add_right _ _))
  have hb (i : Row m n) : |(homogeneousIntegerAffineRhs i : ℝ)| ≤ 2 ^ chartInputWidth I := by
    have hN : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast N.lt_two_pow_self.le
    have hh := hN.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show N ≤ chartInputWidth I by dsimp [chartInputWidth, N]; omega))
    rcases i with ((i | i) | i)
    · simp [homogeneousIntegerAffineRhs]
    · simpa only [homogeneousIntegerAffineRhs, Sum.elim_inl, Sum.elim_inr, Int.cast_neg,
        Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ)
          (Fintype.card (Positive n)))] using hh
    · simp [homogeneousIntegerAffineRhs]
  have hq := (homogeneousSelfDualUnitStart_mem I.toLinearProgram (1 / 4)).1.1
  exact exists_integerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs
    (chartInputWidth I) hW hb ⟨_, (homogeneousIntegerAffine_feasible_iff I _).2 hq⟩

/-- Round the packed homogeneous coordinates inside the affine chart. -/
noncomputable def homogeneousAffineDyadicRound (I : IntegerLinearProgram m n)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (p : ℕ) (q : HomogeneousSelfDualPoint m n) : Col m n → BinaryRational :=
  affineDyadicRound C.denominator C.denominator_pos C.origin C.directions p
    (homogeneousAffineCoordinates q)

/-- Dyadic affine rounding preserves the normalized homogeneous equations and bounds
the coordinate displacement and encoding widths in terms of the chart and input size. -/
theorem homogeneousAffineDyadicRound_spec (I : IntegerLinearProgram m n)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix I) homogeneousIntegerAffineRhs)
    (q : HomogeneousSelfDualPoint m n) (p R : ℕ)
    (hq : let P := I.toLinearProgram
      let o := homogeneousSelfDualOffsets P 1 0 1
      homogeneousSelfDualAffine P o q (-o.gap))
    (hC : let L := homogeneousIntegerAffineChartWidth I
      (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L) ∧
        ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L)
    (hR : ∀ i, |homogeneousAffineCoordinates q i| ≤ 2 ^ R) :
    let P := I.toLinearProgram
    let o := homogeneousSelfDualOffsets P 1 0 1
    let L := homogeneousIntegerAffineChartWidth I
    let z := homogeneousAffineDyadicRound I C p q
    let v := homogeneousSelfDualOfSkewCoordinates
      (fun i ↦ (z (.inl i)).value) (fun j ↦ (z (.inr j)).value)
    homogeneousSelfDualAffine P o v (-o.gap) ∧
      (∀ i, |(z i).value - homogeneousAffineCoordinates q i| ≤
        (C.denominator : ℝ)⁻¹ * ((Fintype.card (Col m n) : ℝ) * 2 ^ L * ((2 : ℝ) ^ p)⁻¹)) ∧
      (∀ i, (z i).bitSize ≤ 2 * (L + p + R + Fintype.card (Col m n) + 2) + 3) := by
  intro P o L z v
  refine ⟨(homogeneousIntegerAffine_feasible_iff I v).1 ?_, ?_, ?_⟩
  · rw [show homogeneousAffineCoordinates v = fun i ↦ (z i).value by
      exact affineCoordinates_decode (fun i ↦ (z i).value)]
    exact affineDyadicRound_preserves C.denominator_pos C.origin C.directions _ _
      C.origin_eq C.directions_eq p (homogeneousAffineCoordinates q)
  · intro i
    have href := C.represent _ ((homogeneousIntegerAffine_feasible_iff I q).2 hq)
    have h := affineDyadicRound_error C.denominator_pos C.origin C.directions p
      (homogeneousAffineCoordinates q) (by positivity : 0 ≤ (2 : ℝ) ^ L) hC.2.2 i
    rwa [href] at h
  · intro i
    exact affineDyadicRound_bitSize_le C.denominator_pos C.origin C.directions p L R
      (homogeneousAffineCoordinates q) hC.1 hC.2.1 hC.2.2 hR i

end Ye
