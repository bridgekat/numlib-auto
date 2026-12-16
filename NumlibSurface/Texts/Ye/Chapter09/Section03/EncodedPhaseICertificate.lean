/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedPhaseI

/-!
# Ye, Section 9.3.3: Encoded infeasibility certificates

The opposite Phase I outcome has a bounded-width rational Farkas
certificate, normalized to have unit pairing with the right-hand side.
-/

open Matrix Set

namespace Ye

namespace EncodedLinearProgram

variable {m n : Type*} [Fintype m] [Fintype n]

private def integerEntry (a : ℤ) : BinaryRational := ⟨a, 1, Nat.one_pos⟩
private def signedEntry (a : BinaryRational) : BinaryRational :=
  ⟨-a.numerator, a.denominator, a.denominator_pos⟩

@[simp] private theorem integerEntry_value (a : ℤ) : (integerEntry a).value = (a : ℝ) := by
  simp [integerEntry, BinaryRational.value]

@[simp] private theorem signedEntry_value (a : BinaryRational) :
    (signedEntry a).value = -a.value := by
  simp [signedEntry, BinaryRational.value, neg_div]

@[simp] private theorem signedEntry_bitSize (a : BinaryRational) :
    (signedEntry a).bitSize = a.bitSize := by simp [signedEntry, BinaryRational.bitSize]

/-- Standard-form LP for a normalized Farkas witness. The first two blocks
encode the positive and negative parts of the multiplier. The third block
is the nonnegative slack of the dual inequalities. -/
def phaseICertificateProgram [DecidableEq n] (D : EncodedLinearProgram m n) :
    EncodedLinearProgram (n ⊕ Unit) (m ⊕ m ⊕ n) :=
  ⟨fun i j ↦ match i, j with
    | .inl i, .inl j => D.A j i
    | .inl i, .inr (.inl j) => signedEntry (D.A j i)
    | .inl i, .inr (.inr j) => integerEntry (if i = j then 1 else 0)
    | .inr _, .inl j => D.b j
    | .inr _, .inr (.inl j) => signedEntry (D.b j)
    | .inr _, .inr (.inr _) => integerEntry 0,
    fun i ↦ integerEntry (i.elim (fun _ ↦ 0) (fun _ ↦ 1)),
    fun _ ↦ integerEntry 0⟩

/-- Read the multiplier as the difference of the two nonnegative blocks. -/
def phaseICertificateMultiplier (v : m ⊕ m ⊕ n → ℝ) : m → ℝ :=
  fun i ↦ v (Sum.inl i) - v (Sum.inr (Sum.inl i))

private theorem phaseICertificateProgram_mulVec [DecidableEq n] (D : EncodedLinearProgram m n)
    (v : m ⊕ m ⊕ n → ℝ) :
    D.phaseICertificateProgram.toLinearProgram.A *ᵥ v =
      Sum.elim (D.toLinearProgram.Aᵀ *ᵥ phaseICertificateMultiplier v +
        fun i ↦ v (Sum.inr (Sum.inr i)))
        (fun _ ↦ D.toLinearProgram.b ⬝ᵥ phaseICertificateMultiplier v) := by
  ext i
  rcases i with i | ⟨⟩
  · simp [phaseICertificateProgram, toLinearProgram, phaseICertificateMultiplier,
      mulVec, dotProduct, Fintype.sum_sum_type, neg_mul, ite_mul, Matrix.transpose,
      sub_eq_add_neg, mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib,
      add_comm, add_left_comm]
  · simp [phaseICertificateProgram, toLinearProgram, phaseICertificateMultiplier,
      mulVec, dotProduct, Fintype.sum_sum_type, neg_mul, sub_eq_add_neg, mul_add,
      Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]

omit [Fintype m] [Fintype n] in
private theorem phaseICertificateProgram_rhs [DecidableEq n] (D : EncodedLinearProgram m n) :
    D.phaseICertificateProgram.toLinearProgram.b = Sum.elim (0 : n → ℝ) (fun _ ↦ 1) := by
  ext i
  rcases i with i | ⟨⟩ <;> simp [phaseICertificateProgram, toLinearProgram]

/-- A feasible point of the certificate program represents a multiplier
with (A^T y le 0) and (b^T y=1). -/
theorem phaseICertificateProgram_sound [DecidableEq n] (D : EncodedLinearProgram m n)
    {v : m ⊕ m ⊕ n → ℝ} (hv : v ∈ D.phaseICertificateProgram.toLinearProgram.primalFeasible) :
    let y := fun i ↦ v (Sum.inl i) - v (Sum.inr (Sum.inl i))
    D.toLinearProgram.Aᵀ *ᵥ y ≤ 0 ∧ D.toLinearProgram.b ⬝ᵥ y = 1 := by
  have he := hv.1
  rw [phaseICertificateProgram_mulVec, phaseICertificateProgram_rhs] at he
  constructor
  · intro i
    have h := congrFun he (Sum.inl i)
    change (D.toLinearProgram.Aᵀ *ᵥ phaseICertificateMultiplier v) i +
      v (Sum.inr (Sum.inr i)) = 0 at h
    have hs : 0 ≤ v (Sum.inr (Sum.inr i)) := hv.2 (Sum.inr (Sum.inr i))
    change (D.toLinearProgram.Aᵀ *ᵥ phaseICertificateMultiplier v) i ≤ 0
    linarith only [h, hs]
  · exact congrFun he (Sum.inr ())

/-- Split a multiplier into nonnegative parts and append the transpose
inequality slack. -/
noncomputable def phaseICertificateLift (D : EncodedLinearProgram m n) (y : m → ℝ) :
    m ⊕ m ⊕ n → ℝ :=
  let p : m → ℝ := fun i ↦ max (y i) 0
  let q : m → ℝ := fun i ↦ max (-(y i)) 0
  let s := -(D.toLinearProgram.Aᵀ *ᵥ y)
  Sum.elim p (Sum.elim q s)

/-- A normalized Farkas multiplier lifts to a feasible point of the
standard-form certificate program. -/
theorem phaseICertificateLift_feasible [DecidableEq n] (D : EncodedLinearProgram m n)
    {y : m → ℝ} (hy : D.toLinearProgram.Aᵀ *ᵥ y ≤ 0)
    (hb : D.toLinearProgram.b ⬝ᵥ y = 1) :
    D.phaseICertificateLift y ∈ D.phaseICertificateProgram.toLinearProgram.primalFeasible := by
  let v := D.phaseICertificateLift y
  have hv : phaseICertificateMultiplier v = y := by
    ext i
    change max (y i) 0 - max (-(y i)) 0 = y i
    by_cases h : 0 ≤ y i
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · have h' := le_of_not_ge h
      rw [max_eq_right h', max_eq_left (neg_nonneg.mpr h'), zero_sub, neg_neg]
  refine ⟨?_, ?_⟩
  · change D.phaseICertificateProgram.toLinearProgram.A *ᵥ v = _
    rw [phaseICertificateProgram_mulVec, phaseICertificateProgram_rhs, hv]
    ext i
    rcases i with i | ⟨⟩
    · change (D.toLinearProgram.Aᵀ *ᵥ y) i + -(D.toLinearProgram.Aᵀ *ᵥ y) i = 0
      exact add_neg_cancel _
    · exact hb
  · rintro (i | (i | i))
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact neg_nonneg.mpr (hy i)

/-- The slack block and a nonzero right-hand side entry give full row rank
in the certificate program. -/
theorem phaseICertificateProgram_surjective [DecidableEq n]
    (D : EncodedLinearProgram m n) {j : m} (hj : D.toLinearProgram.b j ≠ 0) :
    Function.Surjective D.phaseICertificateProgram.toLinearProgram.A.mulVecLin := by
  classical
  intro b
  let y : m → ℝ := Pi.single j (b (Sum.inr ()) / D.toLinearProgram.b j)
  let s := (b ∘ Sum.inl) - D.toLinearProgram.Aᵀ *ᵥ y
  let v := Sum.elim y (Sum.elim (0 : m → ℝ) s)
  refine ⟨v, ?_⟩
  change D.phaseICertificateProgram.toLinearProgram.A *ᵥ v = _
  have hv : phaseICertificateMultiplier v = y := by ext i; exact sub_zero _
  rw [phaseICertificateProgram_mulVec, hv]
  ext i
  rcases i with i | ⟨⟩
  · change (D.toLinearProgram.Aᵀ *ᵥ y) i + (b (Sum.inl i) -
      (D.toLinearProgram.Aᵀ *ᵥ y) i) = b (Sum.inl i)
    ring
  · change D.toLinearProgram.b ⬝ᵥ y = _
    dsimp [y]
    rw [dotProduct_single, mul_div_cancel₀ _ hj]

/-- A dense size bound for the normalized certificate program. -/
theorem phaseICertificateProgram_bitSize_le [DecidableEq n] (D : EncodedLinearProgram m n) :
    D.phaseICertificateProgram.bitSize ≤
      ((Fintype.card n + 1) * (2 * Fintype.card m + Fintype.card n) +
        (Fintype.card n + 1) + (2 * Fintype.card m + Fintype.card n)) * (D.bitSize + 3) := by
  classical
  let K := D.bitSize + 3
  let Q := D.phaseICertificateProgram
  have hA (i : m) (j : n) : (D.A i j).bitSize ≤ D.bitSize := by
    have hi : (∑ j, (D.A i j).bitSize) ≤ ∑ k, ∑ j, (D.A k j).bitSize :=
      Finset.single_le_sum (f := fun k ↦ ∑ j, (D.A k j).bitSize)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hj : (D.A i j).bitSize ≤ ∑ j, (D.A i j).bitSize :=
      Finset.single_le_sum (f := fun k ↦ (D.A i k).bitSize)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    unfold bitSize
    omega
  have hB (i : m) : (D.b i).bitSize ≤ D.bitSize := by
    have hi : (D.b i).bitSize ≤ ∑ k, (D.b k).bitSize :=
      Finset.single_le_sum (f := fun k ↦ (D.b k).bitSize)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    unfold bitSize
    omega
  have h0 : (integerEntry 0).bitSize ≤ K := by change 3 ≤ D.bitSize + 3; omega
  have h1 : (integerEntry 1).bitSize ≤ K := h0
  have hQA : ∀ i j, (Q.A i j).bitSize ≤ K := by
    rintro (i | ⟨⟩) (j | (j | j))
    · exact (hA j i).trans (Nat.le_add_right _ _)
    · simpa [Q, phaseICertificateProgram] using (hA j i).trans (Nat.le_add_right _ _)
    · change (integerEntry (if i = j then 1 else 0)).bitSize ≤ K
      by_cases he : i = j <;> simp [he, h0, h1]
    · exact (hB j).trans (Nat.le_add_right _ _)
    · simpa [Q, phaseICertificateProgram] using (hB j).trans (Nat.le_add_right _ _)
    · exact h0
  have hQb : ∀ i, (Q.b i).bitSize ≤ K := by
    rintro (i | ⟨⟩)
    · exact h0
    · exact h1
  have hQc : ∀ j, (Q.c j).bitSize ≤ K := fun _ ↦ h0
  have h₁ : (∑ i, ∑ j, (Q.A i j).bitSize) ≤ ∑ _i : n ⊕ Unit, ∑ _j : m ⊕ m ⊕ n, K :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hQA i j
  have h₂ : (∑ i, (Q.b i).bitSize) ≤ ∑ _i : n ⊕ Unit, K :=
    Finset.sum_le_sum fun i _ ↦ hQb i
  have h₃ : (∑ j, (Q.c j).bitSize) ≤ ∑ _j : m ⊕ m ⊕ n, K :=
    Finset.sum_le_sum fun j _ ↦ hQc j
  have h := Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_unit,
    Nat.nsmul_eq_mul] at h
  rw [← Nat.mul_assoc, ← Nat.add_mul, ← Nat.add_mul] at h
  rw [show Fintype.card m + (Fintype.card m + Fintype.card n) =
    2 * Fintype.card m + Fintype.card n by omega] at h
  exact h

/-- Every basic feasible certificate point decodes to a normalized rational
multiplier with an explicit polynomial coordinate width. -/
theorem phaseICertificateProgram_encodeBasic [DecidableEq n] (D : EncodedLinearProgram m n)
    {B : Set (m ⊕ m ⊕ n)} {v : m ⊕ m ⊕ n → ℝ}
    (hv : D.phaseICertificateProgram.toLinearProgram.IsBasicFeasible B v) :
    ∃ a : m → BinaryRational,
      (fun i ↦ (a i).value) = phaseICertificateMultiplier v ∧
      ∀ i, (a i).bitSize ≤ 2 * ((Fintype.card n + 1) ^ 2 +
        ((Fintype.card n + 1) * (2 * Fintype.card m + Fintype.card n) +
          (Fintype.card n + 1) + (2 * Fintype.card m + Fintype.card n)) *
            (D.bitSize + 3) + 1) + 3 := by
  classical
  let Q := D.phaseICertificateProgram
  let E := Fintype.card (n ⊕ Unit) ^ 2 + Q.bitSize
  obtain ⟨den, hden, hdenB, num, hnum⟩ := BinaryRational.exists_positive_commonDenominator
    (Q.basicPrimal_commonDenominator ⟨hv.1, hv.2.1.1, hv.2.2⟩)
  let a (i : m) : BinaryRational := ⟨num (Sum.inl i) - num (Sum.inr (Sum.inl i)), den, hden⟩
  have ha : (fun i ↦ (a i).value) = phaseICertificateMultiplier v := by
    ext i
    change ((num (Sum.inl i) - num (Sum.inr (Sum.inl i)) : ℤ) : ℝ) / (den : ℝ) = _
    rw [Int.cast_sub, sub_div, ← (hnum (Sum.inl i)).2, ← (hnum (Sum.inr (Sum.inl i))).2]
    rfl
  refine ⟨a, ha, fun i ↦ ?_⟩
  have hbound : (a i).bitSize ≤ 2 * (E + 1) + 3 := by
    apply BinaryRational.bitSize_le_of_magnitudes (L := E + 1)
    · let Z := num (Sum.inl i) - num (Sum.inr (Sum.inl i))
      change (Z.natAbs : ℝ) ≤ _
      have hz : (Z.natAbs : ℝ) = |(Z : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [hz, show Z = _ from rfl, Int.cast_sub, pow_succ]
      exact (abs_sub _ _).trans (by linarith only
        [(hnum (Sum.inl i)).1, (hnum (Sum.inr (Sum.inl i))).1])
    · exact hdenB.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  have hcap := D.phaseICertificateProgram_bitSize_le
  refine hbound.trans ?_
  dsimp [E, Q]
  rw [Fintype.card_sum, Fintype.card_unit]
  omega

/-- A normalized rational Farkas witness of explicit polynomial width exists
whenever the encoded standard-form system is infeasible. -/
theorem exists_encodedPhaseIInfeasibilityCertificate
    (D : EncodedLinearProgram m n) (h : ¬ D.toLinearProgram.primalFeasible.Nonempty) :
    ∃ a : m → BinaryRational,
      let y := fun i ↦ (a i).value
      D.toLinearProgram.Aᵀ *ᵥ y ≤ 0 ∧ D.toLinearProgram.b ⬝ᵥ y = 1 ∧
      ∀ i, (a i).bitSize ≤ 2 * ((Fintype.card n + 1) ^ 2 +
        ((Fintype.card n + 1) * (2 * Fintype.card m + Fintype.card n) +
          (Fintype.card n + 1) + (2 * Fintype.card m + Fintype.card n)) *
            (D.bitSize + 3) + 1) + 3 := by
  classical
  have hnf : ¬∃ x, D.toLinearProgram.A *ᵥ x = D.toLinearProgram.b ∧ 0 ≤ x := h
  have hne := mt (farkas_nonnegative_theorem_1_9 D.toLinearProgram.A D.toLinearProgram.b).2 hnf
  push Not at hne
  obtain ⟨y, hy, hb⟩ := hne
  let Y := (D.toLinearProgram.b ⬝ᵥ y)⁻¹ • y
  have hY : D.toLinearProgram.Aᵀ *ᵥ Y ≤ 0 := by
    rw [show Y = (D.toLinearProgram.b ⬝ᵥ y)⁻¹ • y from rfl, mulVec_smul]
    exact fun i ↦ mul_nonpos_of_nonneg_of_nonpos (by positivity) (hy i)
  have hB : D.toLinearProgram.b ⬝ᵥ Y = 1 := by
    rw [show Y = (D.toLinearProgram.b ⬝ᵥ y)⁻¹ • y from rfl, dotProduct_smul]
    exact inv_mul_cancel₀ hb.ne'
  obtain ⟨j, hj⟩ : ∃ j, D.toLinearProgram.b j ≠ 0 := by
    by_contra! hzero
    have hz : D.toLinearProgram.b = 0 := funext hzero
    simp [hz] at hB
  let Q := D.phaseICertificateProgram
  obtain ⟨B, v, hv⟩ := (Q.toLinearProgram.fundamental_theorem_1_15
    (D.phaseICertificateProgram_surjective hj)).1 ⟨_, D.phaseICertificateLift_feasible hY hB⟩
  have hyv := D.phaseICertificateProgram_sound hv.2.1
  obtain ⟨a, ha, hsize⟩ := D.phaseICertificateProgram_encodeBasic hv
  exact ⟨a, ha.symm ▸ hyv.1, ha.symm ▸ hyv.2, hsize⟩

end EncodedLinearProgram

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Infeasible affine LCP constraints admit a rational positive-side Farkas
certificate: `y ≥ 0`, `Mᵀy ≤ 0`, and `qᵀy = −1`. -/
theorem exists_encodedLcpPhaseIInfeasibilityCertificate (M : n → n → BinaryRational)
    (q : n → BinaryRational)
    (hinf : ¬∃ x s, LinearComplementarityFeasible (Matrix.of fun i j ↦ (M i j).value)
      (fun i ↦ (q i).value) x s) :
    ∃ a : n → BinaryRational,
      let y := fun i ↦ (a i).value
      let N := Fintype.card n
      0 ≤ y ∧ (Matrix.of fun i j ↦ (M i j).value)ᵀ *ᵥ y ≤ 0 ∧
      (fun i ↦ (q i).value) ⬝ᵥ y = -1 ∧
      ∀ i, (a i).bitSize ≤ 2 * ((N + N + 1) ^ 2 +
        ((N + N + 1) * (2 * N + (N + N)) + (N + N + 1) + (2 * N + (N + N))) *
          ((encodedLcpPhaseIProgram M q).bitSize + 3) + 1) + 3 := by
  let D := encodedLcpPhaseIProgram M q
  have hD : ¬ D.toLinearProgram.primalFeasible.Nonempty := by
    rintro ⟨v, hv⟩
    exact hinf ⟨_, _, (mem_encodedLcpPhaseIProgram_iff M q v).1 hv⟩
  obtain ⟨a, hy, hb, hsize⟩ := D.exists_encodedPhaseIInfeasibilityCertificate hD
  rw [show D.toLinearProgram.A = fromCols (Matrix.of fun i j ↦ (M i j).value) (-1)
    from (encodedLcpPhaseIProgram_eq M q).1, transpose_fromCols, fromRows_mulVec] at hy
  rw [show D.toLinearProgram.b = -(fun i ↦ (q i).value) from
    (encodedLcpPhaseIProgram_eq M q).2, neg_dotProduct, neg_eq_iff_eq_neg] at hb
  refine ⟨a, ?_, fun i ↦ hy (Sum.inl i), hb, ?_⟩
  · intro i
    have h := hy (Sum.inr i)
    change ((-1 : Matrix n n ℝ)ᵀ *ᵥ fun j ↦ (a j).value) i ≤ 0 at h
    rw [transpose_neg, transpose_one, neg_mulVec, one_mulVec] at h
    exact neg_nonpos.mp h
  · simpa only [Fintype.card_sum] using hsize

end Ye
