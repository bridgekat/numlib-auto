/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpRoundedEncodedRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.IntegerPhaseIQueries
import NumlibSurface.Texts.Ye.Chapter09.Section03.SumCapStationarity

/-!
# Ye, Section 9.3.3: Rounded stationarity for the encoded sum-cap system
-/

open Matrix

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

private def integerRational (z : ℤ) : BinaryRational := ⟨z, 1, Nat.one_pos⟩

@[simp] private theorem integerRational_value (z : ℤ) : (integerRational z).value = z := by
  simp [integerRational, BinaryRational.value]

/-- Encode the added sum-cap row and slack using unit coefficients. -/
def encodedGlcpSumCap (a : m × (n ⊕ n ⊕ d) → BinaryRational)
    (b : m → BinaryRational) (R : BinaryRational) :
    EncodedLinearProgram (m ⊕ Unit) (n ⊕ n ⊕ (d ⊕ Unit)) :=
  ⟨(fun
    | .inl i, .inl j => a (i, .inl j)
    | .inl i, .inr (.inl j) => a (i, .inr (.inl j))
    | .inl i, .inr (.inr (.inl j)) => a (i, .inr (.inr j))
    | .inl _, .inr (.inr (.inr _)) => integerRational 0
    | .inr _, _ => integerRational 1),
    Sum.elim b (fun _ ↦ R), fun _ ↦ integerRational 0⟩

/-- Adding the cap row and slack only introduces coefficients of width three
and the new right-hand-side entry for the cap. -/
theorem encodedGlcpSumCap_bitSize_le (a : m × (n ⊕ n ⊕ d) → BinaryRational)
    (b : m → BinaryRational) (R : BinaryRational) {W : ℕ} (hW : 3 ≤ W)
    (ha : ∀ ij, (a ij).bitSize ≤ W) (hb : ∀ i, (b i).bitSize ≤ W) (hR : R.bitSize ≤ W) :
    let M := Fintype.card (m ⊕ Unit)
    let N := Fintype.card (n ⊕ n ⊕ (d ⊕ Unit))
    (encodedGlcpSumCap a b R).bitSize ≤ (M * N + M + N) * W := by
  intro M N
  let D := encodedGlcpSumCap a b R
  have hA (i j) : (D.A i j).bitSize ≤ W := by
    rcases i with i | i <;> rcases j with j | j | (j | j)
    all_goals first | exact ha _ | exact hW
  have hB (i) : (D.b i).bitSize ≤ W := by
    cases i
    · exact hb _
    · exact hR
  calc
    D.bitSize ≤ (∑ _i : m ⊕ Unit, ∑ _j : n ⊕ n ⊕ (d ⊕ Unit), W) +
        (∑ _i : m ⊕ Unit, W) + ∑ _j : n ⊕ n ⊕ (d ⊕ Unit), W :=
      Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ hA i j) (Finset.sum_le_sum fun i _ ↦ hB i))
        (Finset.sum_le_sum fun _ _ ↦ hW)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, M, N]; ring

omit [Fintype m] [Fintype n] [Fintype d] in
/-- Decoding the capped matrix gives the capped GLCP affine equations. -/
theorem encodedGlcpSumCap_A {A B : Matrix m n ℝ} {C : Matrix m d ℝ}
    (a : m × (n ⊕ n ⊕ d) → BinaryRational) (b : m → BinaryRational) (R : BinaryRational)
    (ha : ∀ i j, (a (i, j)).value = glcpPotentialConstraint A B C i j) :
    (encodedGlcpSumCap a b R).toLinearProgram.A =
      glcpPotentialConstraint (glcpSumCapBlock A) (glcpSumCapBlock B) (glcpSumCapFreeBlock C) := by
  ext i j
  rcases i with (i | i) <;> rcases j with (j | j | (j | j)) <;>
    simp [EncodedLinearProgram.toLinearProgram, encodedGlcpSumCap, ha, glcpPotentialConstraint,
      glcpSumCapBlock, glcpSumCapFreeBlock, Matrix.fromRows] <;> rfl

omit [Fintype m] [Fintype n] [Fintype d] in
/-- The encoded cap appears as the new right-hand side component. -/
theorem encodedGlcpSumCap_b (a : m × (n ⊕ n ⊕ d) → BinaryRational)
    (b : m → BinaryRational) (R : BinaryRational) :
    (encodedGlcpSumCap a b R).toLinearProgram.b = glcpSumCapRhs (fun i ↦ (b i).value) R.value := by
  funext i
  cases i <;> rfl

/-- The total sparse coefficient width is bounded by the dense integer input length. -/
theorem integerData_sparseWidth_le (I : IntegerLinearProgram m n) :
    (∑ i, ∑ j, sparseIntegerWidth (I.A i j)) ≤ I.bitSize := by
  change _ ≤ (∑ j, ∑ i, ((I.A i j).natAbs.log2 + 1)) +
    (∑ i, ((I.b i).natAbs.log2 + 1)) + ∑ j, ((I.c j).natAbs.log2 + 1)
  rw [Finset.sum_comm]
  have h : (∑ j, ∑ i, sparseIntegerWidth (I.A i j)) ≤
      ∑ j, ∑ i, ((I.A i j).natAbs.log2 + 1) := by
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro i _
    unfold sparseIntegerWidth
    split <;> omega
  omega

private theorem integerData_rhs_le_pow (I : IntegerLinearProgram m n) (i : m) :
    |(I.b i : ℝ)| ≤ 2 ^ I.bitSize := by
  have h : (I.b i).natAbs.log2 + 1 ≤ I.bitSize := by
    have he := Finset.single_le_sum (f := fun i ↦ (I.b i).natAbs.log2 + 1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    change _ ≤ (∑ j, ∑ i, ((I.A i j).natAbs.log2 + 1)) +
      (∑ i, ((I.b i).natAbs.log2 + 1)) + ∑ j, ((I.c j).natAbs.log2 + 1)
    omega
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hu : ((I.b i).natAbs : ℝ) ≤ 2 ^ ((I.b i).natAbs.log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two (I.b i).natAbs).le
  exact hu.trans (pow_le_pow_right₀ (by norm_num) h)

omit [Fintype m] in
/-- Every positive coordinate in the capped system is bounded by the cap. -/
theorem cappedGlcpCoordinate_le {A B : Matrix m n ℝ} {C : Matrix m d ℝ}
    {q : m → ℝ} {R : ℝ} {p : GlcpPotentialPoint n (d ⊕ Unit)}
    (hp : glcpInteriorStart (glcpSumCapBlock A) (glcpSumCapBlock B)
      (glcpSumCapFreeBlock C) (glcpSumCapRhs q R) p) (i : n ⊕ n ⊕ (d ⊕ Unit)) :
    |glcpPotentialCoordinates p i| ≤ R := by
  have hpos := (glcpPotentialCoordinates_pos_iff p).2 hp.2
  have hsum := ((glcpSumCap_feasible_iff A B C q R p).mp hp.1).2.2
  have he : (∑ i, glcpPotentialCoordinates p i) = R := by
    simpa [glcpPotentialCoordinates, glcpSumCapTotal, glcpSumCapDrop, Fintype.sum_sum_type,
      add_assoc] using hsum
  rw [abs_of_pos (hpos i), ← he]
  exact Finset.single_le_sum (fun j _ ↦ (hpos j).le) (Finset.mem_univ i)

variable [DecidableEq m] [DecidableEq n] [DecidableEq d] [Nonempty n]

/-- On an encoded capped problem with an encoded strict start, the rounded
algorithm reaches a stationarity or small-gap certificate. The width
budget is explicit in the integerized input and in the stopping index. -/
theorem corollary_9_25_rounded_sum_cap {A B : Matrix m n ℝ} {C : Matrix m d ℝ}
    (a : m × (n ⊕ n ⊕ d) → BinaryRational) (b : m → BinaryRational) (R : BinaryRational)
    (ha : ∀ i j, (a (i, j)).value = glcpPotentialConstraint A B C i j)
    (p₀ : GlcpPotentialPoint n (d ⊕ Unit))
    (hp₀ : glcpInteriorStart (glcpSumCapBlock A) (glcpSumCapBlock B) (glcpSumCapFreeBlock C)
      (glcpSumCapRhs (fun i ↦ (b i).value) R.value) p₀)
    (w₀ : n ⊕ n ⊕ (d ⊕ Unit) → BinaryRational)
    (hw₀ : ∀ i, (w₀ i).value = glcpPotentialCoordinates p₀ i)
    {ε : ℝ} (hε : 0 < ε) {ν : ℚ} (hν₀ : 0 ≤ ν) (v : BinaryRational) (hv : v.value = (ν : ℝ))
    (hparam : let N : ℝ := 2 * Fintype.card n + Fintype.card (d ⊕ Unit)
      N + Real.sqrt N ≤ (ν : ℝ) * ε)
    (hρ : (Fintype.card n : ℝ) < ν) :
    let ρ := (ν : ℝ) - Fintype.card n
    let D := encodedGlcpSumCap a b R
    let L := 4 * D.toIntegerLinearProgram.bitSize + Fintype.card (m ⊕ Unit) + 2
    let N := Fintype.card (n ⊕ n ⊕ (d ⊕ Unit))
    let H := ∑ i, (w₀ i).bitSize
    let J := 2 * v.bitSize + (2 * Fintype.card n + Fintype.card (d ⊕ Unit)) + 7
    ∃ k ≤ glcpRoundedPotentialIterationBound p₀ ρ R.value ε ν,
      ∃ p : GlcpPotentialPoint n (d ⊕ Unit), ∃ w : n ⊕ n ⊕ (d ⊕ Unit) → BinaryRational,
        glcpInteriorStart (glcpSumCapBlock A) (glcpSumCapBlock B) (glcpSumCapFreeBlock C)
          (glcpSumCapRhs (fun i ↦ (b i).value) R.value) p ∧
        (glcpObjective p < ε ∨ IsApproxGlcpKKTPoint (glcpSumCapBlock A)
          (glcpSumCapBlock B) (glcpSumCapFreeBlock C)
          (glcpSumCapRhs (fun i ↦ (b i).value) R.value) p
          (glcpPotentialMultiplier (glcpSumCapBlock A) (glcpSumCapBlock B)
            (glcpSumCapFreeBlock C) p ρ) ε) ∧
        ∀ i, (w i).value = glcpPotentialCoordinates p i ∧
          ((2 : ℝ) ^ (H + 2 * k))⁻¹ ≤ glcpPotentialCoordinates p i ∧
          (w i).bitSize ≤ glcpRoundedEntryWidth H L N H J R.bitSize k := by
  intro ρ D L N H J
  let I := D.toIntegerLinearProgram
  have hD : (D.commonDenominator : ℝ) ≠ 0 := by exact_mod_cast D.commonDenominator_pos.ne'
  have hA : I.A.map (Int.castRingHom ℝ) =
      (D.commonDenominator : ℝ) • glcpPotentialConstraint
        (glcpSumCapBlock A) (glcpSumCapBlock B) (glcpSumCapFreeBlock C) := by
    rw [← encodedGlcpSumCap_A a b R ha]
    exact D.toIntegerLinearProgram_A
  have hB : (fun i ↦ (I.b i : ℝ)) = (D.commonDenominator : ℝ) •
      glcpSumCapRhs (fun i ↦ (b i).value) R.value := by
    rw [← encodedGlcpSumCap_b a b R]
    exact D.toIntegerLinearProgram_b
  let a' : (m ⊕ Unit) × (n ⊕ n ⊕ (d ⊕ Unit)) → BinaryRational := fun ij ↦ D.A ij.1 ij.2
  have ha' (i) (j) : (a' (i, j)).value = glcpPotentialConstraint
      (glcpSumCapBlock A) (glcpSumCapBlock B) (glcpSumCapFreeBlock C) i j :=
    congrFun (congrFun (encodedGlcpSumCap_A a b R ha) i) j
  have hRabs : R.value ≤ 2 ^ R.bitSize := (le_abs_self _).trans R.abs_value_le_pow
  have hcap (u) (hu : glcpInteriorStart (glcpSumCapBlock A) (glcpSumCapBlock B)
      (glcpSumCapFreeBlock C) (glcpSumCapRhs (fun i ↦ (b i).value) R.value) u) (i) :=
    (cappedGlcpCoordinate_le hu i).trans hRabs
  have hbound := glcpSumCap_freeBlockBound A B C (fun i ↦ (b i).value) R.value
  exact corollary_9_25_rounded_encoded_face hD I.A I.b hA hB (sub_pos.mpr hρ) hε
    (by change (ν : ℝ) = Fintype.card n + ((ν : ℝ) - Fintype.card n); ring)
    hν₀ hparam v hv a' ha' p₀ hp₀ w₀ hw₀ I.bitSize R.bitSize
    (integerData_sparseWidth_le I) (integerData_rhs_le_pow I) hcap hbound

private theorem roundedAccuracy_numerator_pos {ε : BinaryRational} (hε : 0 < ε.value) :
    (0 : ℝ) < ε.numerator := by
  have hd : (0 : ℝ) < ε.denominator := by exact_mod_cast ε.denominator_pos
  have h := (lt_div_iff₀ hd).mp (show 0 < (ε.numerator : ℝ) / (ε.denominator : ℝ) from hε)
  simpa only [zero_mul] using h

/-- The rational log weight 2N/ε avoids square roots in the rounded GLCP
normalization and still dominates the required stopping scale. -/
def glcpEncodedRoundingWeight (N : ℕ) (ε : BinaryRational) (hε : 0 < ε.value) :
    BinaryRational :=
  ⟨(2 * (N : ℤ)) * (ε.denominator : ℤ), ε.numerator.natAbs, by
    have hn := roundedAccuracy_numerator_pos hε
    exact Int.natAbs_pos.mpr (ne_of_gt (by exact_mod_cast hn : 0 < ε.numerator))⟩

/-- The numerator of the encoded potential weight multiplies the accuracy's
denominator by $2N$. Its denominator is the accuracy numerator magnitude. -/
theorem glcpEncodedRoundingWeight_bitSize_le (N : ℕ) (ε : BinaryRational) (hε : 0 < ε.value) :
    (glcpEncodedRoundingWeight N ε hε).bitSize ≤ 2 * (2 * N + ε.bitSize) + 3 := by
  apply BinaryRational.bitSize_le_of_magnitudes
  · rw [show (glcpEncodedRoundingWeight N ε hε).numerator.natAbs = 2 * N * ε.denominator by
      simp [glcpEncodedRoundingWeight, Int.natAbs_mul]]
    push_cast
    rw [pow_add]
    refine mul_le_mul ?_ (ε.magnitude_le_pow.2) (Nat.cast_nonneg _) (by positivity)
    norm_cast
    exact (2 * N).lt_two_pow_self.le
  · exact ε.magnitude_le_pow.1.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))

/-- The encoded log weight has the exact proposed value. -/
theorem glcpEncodedRoundingWeight_value (N : ℕ) (ε : BinaryRational) (hε : 0 < ε.value) :
    (glcpEncodedRoundingWeight N ε hε).value = 2 * (N : ℝ) / ε.value := by
  have hd : (0 : ℝ) < ε.denominator := by exact_mod_cast ε.denominator_pos
  have hn := roundedAccuracy_numerator_pos hε
  have he : ((ε.numerator.natAbs : ℕ) : ℝ) = ε.numerator := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by exact_mod_cast hn.le)]
  simp only [glcpEncodedRoundingWeight, BinaryRational.value, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, he]
  field_simp [hd.ne', hn.ne']

/-- A convenient admissible rational parameter for the rounded capped
scheme. Its value is bounded by twice the packed dimension times the
inverse required accuracy. -/
theorem glcpEncodedRoundingWeight_spec (k l : ℕ) (hk : 0 < k)
    (ε : BinaryRational) (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1) :
    let N := 2 * k + l
    let v := glcpEncodedRoundingWeight N ε hε
    let ν : ℚ := v.numerator / (v.denominator : ℚ)
    v.value = (ν : ℝ) ∧ 0 ≤ ν ∧ (k : ℝ) < ν ∧
      (2 * (k : ℝ) + l + Real.sqrt (2 * (k : ℝ) + l)) ≤ (ν : ℝ) * ε.value ∧
      (ν : ℝ) = 2 * (2 * (k : ℝ) + l) / ε.value := by
  intro N v ν
  have hv : v.value = (ν : ℝ) := by
    simp only [ν, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, BinaryRational.value]
  have hval : (ν : ℝ) = 2 * (2 * (k : ℝ) + l) / ε.value := by
    rw [← hv]
    simpa only [N, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      glcpEncodedRoundingWeight_value N ε hε
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (1 : ℝ) ≤ 2 * (k : ℝ) + l := by linarith only [hk', Nat.cast_nonneg (α := ℝ) l]
  have hV : (0 : ℝ) ≤ ν := by rw [hval]; positivity
  refine ⟨hv, by exact_mod_cast hV, ?_, ?_, hval⟩
  · rw [hval]
    apply (lt_div_iff₀ hε).2
    have h := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) k) hε₁
    linarith only [h, hk', Nat.cast_nonneg (α := ℝ) l]
  · rw [hval, div_mul_cancel₀ _ hε.ne']
    have hs : Real.sqrt (2 * (k : ℝ) + l) ≤ 2 * (k : ℝ) + l := by
      rw [Real.sqrt_le_left (by linarith)]
      exact le_self_pow₀ hN (by norm_num)
    linarith only [hs]

end Ye
