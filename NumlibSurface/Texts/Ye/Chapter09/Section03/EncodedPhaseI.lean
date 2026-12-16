/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedSumCap

/-!
# Ye, Section 9.3.3: Encoded maximal-support starts

A binary sum cap preserves precisely the attainable support. Coordinate
maximizers over the resulting compact standard-form polyhedron can be chosen
basic, and their average has a bounded-width rational encoding.
-/

open Matrix Set

namespace Ye

private def phaseIInt (a : ℤ) : BinaryRational := ⟨a, 1, Nat.one_pos⟩

@[simp] private theorem phaseIInt_value (a : ℤ) : (phaseIInt a).value = (a : ℝ) := by
  simp [BinaryRational.value, phaseIInt]

/-- Binary width is bounded by a common binary exponent for the numerator
magnitude and denominator. -/
theorem BinaryRational.bitSize_le_of_magnitudes {a : BinaryRational} {L : ℕ}
    (hn : (a.numerator.natAbs : ℝ) ≤ 2 ^ L) (hd : (a.denominator : ℝ) ≤ 2 ^ L) :
    a.bitSize ≤ 2 * L + 3 := by
  have h (x : ℕ) (hx : (x : ℝ) ≤ 2 ^ L) : x.log2 ≤ L := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right (by exact_mod_cast hx : x ≤ 2 ^ L)).trans
      (by rw [Nat.log_pow Nat.one_lt_two])
  have hnum := h _ hn
  have hden := h _ hd
  unfold BinaryRational.bitSize
  omega

/-- A bounded signed common denominator can be made positive without changing
the encoded values or increasing the magnitude bounds. -/
theorem BinaryRational.exists_positive_commonDenominator {ι : Type*} {v : ι → ℝ} {E : ℕ}
    (h : ∃ den : ℤ, den ≠ 0 ∧ |(den : ℝ)| ≤ 2 ^ E ∧
      ∃ num : ι → ℤ, ∀ j, |(num j : ℝ)| ≤ 2 ^ E ∧ v j = (num j : ℝ) / (den : ℝ)) :
    ∃ den : ℕ, 0 < den ∧ (den : ℝ) ≤ 2 ^ E ∧
      ∃ num : ι → ℤ, ∀ j, |(num j : ℝ)| ≤ 2 ^ E ∧ v j = (num j : ℝ) / (den : ℝ) := by
  obtain ⟨den, hden, hsize, num, hnum⟩ := h
  have hcast : ((den.natAbs : ℕ) : ℝ) = |(den : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  refine ⟨den.natAbs, Int.natAbs_pos.mpr hden, hcast ▸ hsize, ?_⟩
  rcases lt_or_gt_of_ne hden with hd | hd
  · refine ⟨fun j ↦ -(num j), fun j ↦ ?_⟩
    have hd' : (den : ℝ) < 0 := by exact_mod_cast hd
    simpa [hcast, abs_of_neg hd', neg_div_neg_eq] using hnum j
  · refine ⟨num, fun j ↦ ?_⟩
    have hd' : (0 : ℝ) < den := by exact_mod_cast hd
    simpa [hcast, abs_of_pos hd'] using hnum j

/-- The uniform average of finitely many rational vectors with bounded
coordinate numerators and one bounded positive denominator per vector has an
explicit bounded-width encoding. -/
theorem exists_encodedAverage {ι κ : Type*} [Fintype ι] [Nonempty ι]
    {v : ι → κ → ℝ} {E : ℕ}
    (h : ∀ i, ∃ den : ℕ, 0 < den ∧ (den : ℝ) ≤ 2 ^ E ∧
      ∃ num : κ → ℤ, ∀ j, |(num j : ℝ)| ≤ 2 ^ E ∧ v i j = (num j : ℝ) / (den : ℝ)) :
    ∃ a : κ → BinaryRational, ∀ j,
      (a j).value = ((Fintype.card ι : ℝ)⁻¹) * ∑ i, v i j ∧
      (a j).bitSize ≤ 2 * (Fintype.card ι * (E + 1)) + 3 := by
  classical
  choose den hden hdenB num hnum using h
  let L := Fintype.card ι
  let D := ∏ i, den i
  let D' := L * D
  let N (j : κ) := ∑ i, num i j * ((∏ p ∈ Finset.univ.erase i, den p : ℕ) : ℤ)
  have hL : 0 < L := Fintype.card_pos
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ hden i
  have hD' : 0 < D' := Nat.mul_pos hL hD
  let a (j : κ) : BinaryRational := ⟨N j, D', hD'⟩
  have hD'B : (D' : ℝ) ≤ 2 ^ (L * (E + 1)) := by
    have hcount : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast L.lt_two_pow_self.le
    have hh : (D : ℝ) ≤ 2 ^ (L * E) := by
      change ((∏ i, den i : ℕ) : ℝ) ≤ _
      rw [Nat.cast_prod]
      calc
        _ ≤ ∏ _i : ι, (2 : ℝ)^E :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hdenB i
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm]
    change (↑(L * D) : ℝ) ≤ _
    rw [Nat.cast_mul, Nat.mul_add, Nat.mul_one, pow_add, mul_comm ((2 : ℝ)^(L * E))]
    exact mul_le_mul hcount hh (by positivity) (by positivity)
  refine ⟨a, fun j ↦ ⟨?_, ?_⟩⟩
  · have hN : (N j : ℝ) = (D : ℝ) * ∑ i, v i j := by
      simp only [N, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have he : D = den i * ∏ p ∈ Finset.univ.erase i, den p :=
        (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)).symm
      rw [(hnum i j).2, he, Nat.cast_mul]
      have hdi : (den i : ℝ) ≠ 0 := by exact_mod_cast (hden i).ne'
      field_simp
    change (N j : ℝ) / (D' : ℝ) = (L : ℝ)⁻¹ * ∑ i, v i j
    rw [hN, show D' = L * D from rfl, Nat.cast_mul]
    have hD₀ : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have hL₀ : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  · apply BinaryRational.bitSize_le_of_magnitudes (a := a j) (L := L * (E + 1)) _ hD'B
    change ((N j).natAbs : ℝ) ≤ _
    rw [show ((N j).natAbs : ℝ) = |(N j : ℝ)| by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]]
    have hsum (i : ι) : |(num i j : ℝ)| *
        ((∏ p ∈ Finset.univ.erase i, den p : ℕ) : ℝ) ≤ 2 ^ (L * E) := by
      rw [Nat.cast_prod]
      calc
        _ ≤ 2 ^ E * ∏ _p ∈ Finset.univ.erase i, (2 : ℝ)^E :=
          mul_le_mul (hnum i j).1
            (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ hdenB p)
            (by positivity) (by positivity)
        _ = _ := by
          rw [Finset.mul_prod_erase Finset.univ (fun _ ↦ (2 : ℝ)^E) (Finset.mem_univ i),
            Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm]
    have hcount : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast L.lt_two_pow_self.le
    calc
      _ ≤ ∑ i, |((num i j * ((∏ p ∈ Finset.univ.erase i, den p : ℕ) : ℤ) : ℤ) : ℝ)| := by
        simpa only [N, Int.cast_sum] using Finset.abs_sum_le_sum_abs
          (f := fun i ↦ ((num i j * ((∏ p ∈ Finset.univ.erase i, den p : ℕ) : ℤ) : ℤ) : ℝ))
          Finset.univ
      _ ≤ ∑ _i : ι, (2 : ℝ)^(L * E) := by
        apply Finset.sum_le_sum
        intro i _
        have hz : (0 : ℝ) ≤ (∏ p ∈ Finset.univ.erase i, den p : ℕ) := Nat.cast_nonneg _
        rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg hz]
        exact hsum i
      _ = (L : ℝ) * 2 ^ (L * E) := by simp [L]
      _ ≤ _ := by
        rw [Nat.mul_add, Nat.mul_one, pow_add, mul_comm ((2 : ℝ)^(L * E))]
        exact mul_le_mul_of_nonneg_right hcount (by positivity)

namespace EncodedLinearProgram

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The cap used in Phase I has one unit of slack beyond the bound on the
sums of all basic solutions. -/
noncomputable def phaseICap (D : EncodedLinearProgram m n) : ℝ :=
  (2 : ℝ) ^ D.sumCapExponent + 1

/-- The capped Phase I system appends an equality for the sum and its
nonnegative slack. The objective is set to zero. -/
def phaseICapped (D : EncodedLinearProgram m n) : EncodedLinearProgram (m ⊕ Unit) (n ⊕ Unit) :=
  ⟨fun i j ↦ match i, j with
    | .inl i, .inl j => D.A i j
    | .inl _, .inr _ => phaseIInt 0
    | .inr _, _ => phaseIInt 1,
   fun i ↦ match i with
    | .inl i => D.b i
    | .inr _ => phaseIInt ((2 ^ D.sumCapExponent + 1 : ℕ) : ℤ),
   fun _ ↦ phaseIInt 0⟩

private theorem phaseICapped_mulVec (D : EncodedLinearProgram m n) (v : n ⊕ Unit → ℝ) :
    D.phaseICapped.toLinearProgram.A *ᵥ v =
      Sum.elim (D.toLinearProgram.A *ᵥ (v ∘ Sum.inl)) (fun _ ↦ ∑ i, v i) := by
  ext i
  rcases i with i | ⟨⟩ <;>
    simp [phaseICapped, toLinearProgram, mulVec, dotProduct, Fintype.sum_sum_type]

/-- A point is feasible for the capped Phase I system exactly when its
original coordinates are feasible and its final coordinate is the
nonnegative residual of the sum cap. -/
theorem mem_phaseICapped_iff (D : EncodedLinearProgram m n) (v : n ⊕ Unit → ℝ) :
    v ∈ D.phaseICapped.toLinearProgram.primalFeasible ↔
      (v ∘ Sum.inl) ∈ D.toLinearProgram.primalFeasible ∧
      0 ≤ v (Sum.inr ()) ∧ (∑ i : n, v (Sum.inl i)) + v (Sum.inr ()) = D.phaseICap := by
  rw [LinearProgram.mem_primalFeasible, phaseICapped_mulVec, LinearProgram.mem_primalFeasible]
  simp only [Pi.le_def, Pi.zero_apply]
  constructor
  · rintro ⟨hv, hn⟩
    have hi : (∑ i : n, v (Sum.inl i)) + v (Sum.inr ()) = D.phaseICap := by
      simpa [phaseICapped, toLinearProgram, Fintype.sum_sum_type, phaseICap]
        using congrFun hv (Sum.inr ())
    exact ⟨⟨funext fun i ↦ congrFun hv (Sum.inl i), fun i ↦ hn (Sum.inl i)⟩,
      hn (Sum.inr ()), hi⟩
  · rintro ⟨⟨hv, hn⟩, hs, he⟩
    refine ⟨?_, ?_⟩
    · ext i
      rcases i with i | ⟨⟩
      · exact congrFun hv i
      · simpa [phaseICapped, toLinearProgram, phaseICap, Fintype.sum_sum_type] using he
    · rintro (i | ⟨⟩)
      · exact hn i
      · exact hs

/-- The sum-cap row and its slack column preserve surjectivity of the equality system. -/
theorem phaseICapped_surjective (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin) :
    Function.Surjective D.phaseICapped.toLinearProgram.A.mulVecLin := by
  intro b
  obtain ⟨x, hx⟩ := hA (b ∘ Sum.inl)
  let v := Sum.elim x (fun _ : Unit ↦ b (Sum.inr ()) - ∑ i, x i)
  refine ⟨v, ?_⟩
  change D.phaseICapped.toLinearProgram.A *ᵥ v = _
  rw [phaseICapped_mulVec]
  ext i
  rcases i with i | ⟨⟩
  · exact congrFun hx i
  · simp [v, Fintype.sum_sum_type]

/-- Appending the sum cap and its slack incurs only polynomial dense encoding
size overhead. -/
theorem phaseICapped_bitSize_le (D : EncodedLinearProgram m n) :
    D.phaseICapped.bitSize ≤ D.bitSize + 3 * Fintype.card m + 7 * Fintype.card n +
      2 * D.sumCapExponent + 15 := by
  have hc : (phaseIInt ((2 ^ D.sumCapExponent + 1 : ℕ) : ℤ)).bitSize ≤
      2 * (D.sumCapExponent + 1) + 3 := by
    apply BinaryRational.bitSize_le_of_magnitudes (L := D.sumCapExponent + 1)
    · have h : (1 : ℝ) ≤ 2 ^ D.sumCapExponent := one_le_pow₀ (by norm_num)
      change ((2 ^ D.sumCapExponent + 1 : ℕ) : ℝ) ≤ _
      push_cast
      rw [pow_succ]
      linarith
    · simp only [phaseIInt, Nat.cast_one]
      exact one_le_pow₀ (by norm_num)
  have hzero : (phaseIInt 0).bitSize = 3 := by decide
  have hone : (phaseIInt 1).bitSize = 3 := by decide
  unfold bitSize
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, phaseICapped, hzero, hone,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    Fintype.card_unit, Fintype.card_sum, one_mul]
  omega

private theorem phaseICapped_isCompact (D : EncodedLinearProgram m n) :
    IsCompact D.phaseICapped.toLinearProgram.primalFeasible := by
  apply (isCompact_Icc (a := (0 : n ⊕ Unit → ℝ)) (b := fun _ ↦ D.phaseICap)).of_isClosed_subset
    D.phaseICapped.toLinearProgram.polyhedral_primalFeasible.isClosed
  intro v hv
  have hnon := (D.phaseICapped.toLinearProgram.mem_primalFeasible.mp hv).2
  have he := (D.mem_phaseICapped_iff v).mp hv
  have hsum : ∑ i, v i = D.phaseICap := by simpa [Fintype.sum_sum_type] using he.2.2
  refine ⟨hnon, fun i ↦ ?_⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun j _ ↦ hnon j) (Finset.mem_univ i)

private theorem phaseICapped_lift_of_sum_le (D : EncodedLinearProgram m n)
    {v : n → ℝ} (hv : v ∈ D.toLinearProgram.primalFeasible)
    (hs : (∑ j, v j) ≤ D.phaseICap) :
    let w := Sum.elim v (fun _ : Unit ↦ D.phaseICap - ∑ j, v j)
    w ∈ D.phaseICapped.toLinearProgram.primalFeasible := by
  dsimp only
  exact (D.mem_phaseICapped_iff _).2 ⟨hv, sub_nonneg.mpr hs, by simp⟩

/-- A feasible full-row-rank system has a capped point with positive cap slack. -/
theorem phaseICapped_has_positiveSlack (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hfeas : D.toLinearProgram.primalFeasible.Nonempty) :
    ∃ v ∈ D.phaseICapped.toLinearProgram.primalFeasible, 0 < v (Sum.inr ()) := by
  obtain ⟨B, x, hx⟩ := (D.toLinearProgram.fundamental_theorem_1_15 hA).1 hfeas
  have hsum : (∑ j, x j) < D.phaseICap :=
    (D.basicFeasible_sum_le_sumCap hx).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  exact ⟨_, D.phaseICapped_lift_of_sum_le hx.2.1 hsum.le, sub_pos.mpr hsum⟩

/-- The binary cap preserves all attainable positive coordinates of the
original feasible set, even when the set is unbounded. -/
theorem phaseICapped_exists_pos_of_feasible_pos (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin) {u : n → ℝ}
    (hu : u ∈ D.toLinearProgram.primalFeasible) {i : n} (hi : 0 < u i) :
    ∃ v ∈ D.phaseICapped.toLinearProgram.primalFeasible, 0 < v (Sum.inl i) := by
  obtain ⟨B, x, hx⟩ := (D.toLinearProgram.fundamental_theorem_1_15 hA).1 ⟨u, hu⟩
  have hsumx := D.basicFeasible_sum_le_sumCap hx
  let T := ∑ j, u j
  have hT : 0 ≤ T := Finset.sum_nonneg fun j _ ↦ hu.2 j
  let t := (T + 2)⁻¹
  have ht : 0 < t := inv_pos.mpr (by positivity)
  have ht₁ : t ≤ 1 := by
    simpa [t] using (inv_anti₀ (by norm_num : (0 : ℝ) < 1) (show 1 ≤ T + 2 by linarith))
  have htT : t * T < 1 := by
    rw [show t = (T + 2)⁻¹ from rfl, inv_mul_eq_div]
    exact (div_lt_one (by positivity)).2 (by linarith)
  let z := (1 - t) • x + t • u
  have hz : z ∈ D.toLinearProgram.primalFeasible :=
    D.toLinearProgram.polyhedral_primalFeasible.convex hx.2.1 hu (sub_nonneg.mpr ht₁) ht.le
      (sub_add_cancel _ _)
  have hsumz : (∑ j, z j) ≤ D.phaseICap := by
    change (∑ j, ((1 - t) * x j + t * u j)) ≤ _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hl : (1 - t) * (∑ j, x j) ≤ (2 : ℝ) ^ D.sumCapExponent := by
      exact (mul_le_mul_of_nonneg_left hsumx (sub_nonneg.mpr ht₁)).trans
        (mul_le_of_le_one_left (by positivity) (by linarith))
    dsimp [phaseICap]
    exact (add_le_add hl htT.le)
  refine ⟨_, D.phaseICapped_lift_of_sum_le hz hsumz, ?_⟩
  change 0 < (1 - t) * x i + t * u i
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht₁) (hx.2.1.2 i)) (mul_pos ht hi)

/-- A single linear optimization over the capped Phase I polyhedron suffices
to find a basic feasible maximizer of a chosen coordinate. -/
theorem phaseICapped_exists_basic_coordinateMax (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hfeas : D.toLinearProgram.primalFeasible.Nonempty) (i : n ⊕ Unit) :
    ∃ B v, D.phaseICapped.toLinearProgram.IsBasicFeasible B v ∧
      ∀ w ∈ D.phaseICapped.toLinearProgram.primalFeasible, w i ≤ v i := by
  classical
  let C := D.phaseICapped.toLinearProgram
  let P : LinearProgram (m ⊕ Unit) (n ⊕ Unit) := ⟨C.A, C.b, fun j ↦ if j = i then -1 else 0⟩
  have hval (v : n ⊕ Unit → ℝ) : P.primalObjective v = -v i := by
    simp [LinearProgram.primalObjective, P, dotProduct,
      ite_mul, Finset.sum_ite_eq']
  obtain ⟨z, hz, _⟩ := D.phaseICapped_has_positiveSlack hA hfeas
  obtain ⟨v, hv, hmax⟩ :=
    (D.phaseICapped_isCompact).exists_isMaxOn ⟨z, hz⟩ (continuous_apply i).continuousOn
  have hopt : v ∈ P.primalOptimal := by
    refine ⟨hv, ?_⟩
    intro w hw
    change P.primalObjective v ≤ P.primalObjective w
    rw [hval, hval, neg_le_neg_iff]
    exact hmax hw
  have hsurj : Function.Surjective P.A.mulVecLin := D.phaseICapped_surjective hA
  obtain ⟨B, x, hBx⟩ := (P.fundamental_theorem_1_15 hsurj).2 ⟨v, hopt⟩
  have hxOpt := hBx.mem_primalOptimal
  refine ⟨B, x, hBx.1, fun w hw ↦ ?_⟩
  have hb : P.primalObjective x ≤ P.primalObjective w := hxOpt.2 hw
  rw [hval, hval, neg_le_neg_iff] at hb
  exact hb

/-- The explicit coordinate width of the averaged Phase I start. -/
def phaseIStartWidth (D : EncodedLinearProgram m n) : ℕ :=
  2 * ((Fintype.card n + 1) *
    ((Fintype.card m + 1) ^ 2 + D.bitSize + 3 * Fintype.card m + 7 * Fintype.card n +
      2 * D.sumCapExponent + 16)) + 3

/-- Averaging the capped coordinate maximizers gives a rational maximum-support
start of polynomial width with positive cap slack. Each maximizer is a basic
feasible point in the same capped polyhedron. -/
theorem exists_encodedPhaseIStart (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hfeas : D.toLinearProgram.primalFeasible.Nonempty) :
    ∃ a : n ⊕ Unit → BinaryRational,
      let v := fun i ↦ (a i).value
      v ∈ D.phaseICapped.toLinearProgram.primalFeasible ∧
      0 < v (Sum.inr ()) ∧
      (∀ i : n, v (Sum.inl i) = 0 ↔ ∀ u ∈ D.toLinearProgram.primalFeasible, u i = 0) ∧
      ∀ i, (a i).bitSize ≤ D.phaseIStartWidth := by
  classical
  choose B w hw hwmax using D.phaseICapped_exists_basic_coordinateMax hA hfeas
  let L := Fintype.card (n ⊕ Unit)
  have hL : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L from Fintype.card_pos)
  have hrep (i : n ⊕ Unit) := BinaryRational.exists_positive_commonDenominator
    (D.phaseICapped.basicPrimal_commonDenominator ⟨(hw i).1, (hw i).2.1.1, (hw i).2.2⟩)
  obtain ⟨a, ha⟩ := exists_encodedAverage hrep
  let v := fun i ↦ (a i).value
  have hv : v ∈ D.phaseICapped.toLinearProgram.primalFeasible := by
    have hsum : ∑ _i : n ⊕ Unit, (L : ℝ)⁻¹ = 1 := by
      simp [show (L : ℝ) ≠ 0 from hL.ne', ← show L = Fintype.card (n ⊕ Unit) from rfl]
    have he : v = ∑ i : n ⊕ Unit, (L : ℝ)⁻¹ • w i := by
      ext j
      simpa only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        using (ha j).1
    rw [he]
    exact D.phaseICapped.toLinearProgram.polyhedral_primalFeasible.convex.sum_mem
      (fun _ _ ↦ inv_nonneg.mpr hL.le) hsum (fun i _ ↦ (hw i).2.1)
  have hpos (i : n ⊕ Unit) (z : n ⊕ Unit → ℝ)
      (hz : z ∈ D.phaseICapped.toLinearProgram.primalFeasible) (hi : 0 < z i) :
      0 < v i := by
    change 0 < (a i).value
    rw [(ha i).1]
    exact mul_pos (inv_pos.mpr hL) (Finset.sum_pos'
      (fun j _ ↦ (hw j).2.1.2 i) ⟨i, Finset.mem_univ _, hi.trans_le (hwmax i z hz)⟩)
  obtain ⟨z, hz, hs⟩ := D.phaseICapped_has_positiveSlack hA hfeas
  refine ⟨a, hv, hpos _ z hz hs, ?_, ?_⟩
  · intro i
    constructor
    · intro hi u hu
      by_contra h
      have hpos' := lt_of_le_of_ne (hu.2 i) (Ne.symm h)
      obtain ⟨z', hz', hz'i⟩ := D.phaseICapped_exists_pos_of_feasible_pos hA hu hpos'
      exact (hpos (Sum.inl i) z' hz' hz'i).ne' hi
    · intro hi
      exact hi _ ((D.mem_phaseICapped_iff v).1 hv).1
  · intro i
    refine (ha i).2.trans ?_
    have hb := D.phaseICapped_bitSize_le
    unfold phaseIStartWidth
    simp only [Fintype.card_sum, Fintype.card_unit]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left
      (Fintype.card n + 1) (by omega))) 3

end EncodedLinearProgram

variable {n : Type*} [Fintype n]

/-- The encoded LCP Phase I program is `[M,−I](x,s) = −q` with both
blocks nonnegative. -/
def encodedLcpPhaseIProgram [DecidableEq n] (M : n → n → BinaryRational)
    (q : n → BinaryRational) : EncodedLinearProgram n (n ⊕ n) :=
  ⟨fun i j ↦ j.elim (M i) (fun j ↦ phaseIInt (if i = j then -1 else 0)),
    fun i ↦ ⟨-(q i).numerator, (q i).denominator, (q i).denominator_pos⟩,
    fun _ ↦ phaseIInt 0⟩

omit [Fintype n] in
/-- The represented Phase I coefficient matrix and right-hand side are the
LCP slack equations in standard form. -/
theorem encodedLcpPhaseIProgram_eq [DecidableEq n] (M : n → n → BinaryRational)
    (q : n → BinaryRational) :
    let D := encodedLcpPhaseIProgram M q
    D.toLinearProgram.A = fromCols (Matrix.of fun i j ↦ (M i j).value) (-1) ∧
      D.toLinearProgram.b = fun i ↦ -(q i).value := by
  constructor
  · ext i j
    rcases j with j | j
    · rfl
    · by_cases h : i = j <;> simp [encodedLcpPhaseIProgram, EncodedLinearProgram.toLinearProgram,
        fromCols, h]
  · ext i
    simp [encodedLcpPhaseIProgram, EncodedLinearProgram.toLinearProgram, BinaryRational.value,
      neg_div]

/-- Packing the primal and slack vectors identifies standard-form feasibility
with the encoded affine LCP constraints. -/
theorem mem_encodedLcpPhaseIProgram_iff [DecidableEq n] (M : n → n → BinaryRational)
    (q : n → BinaryRational) (v : n ⊕ n → ℝ) :
    v ∈ (encodedLcpPhaseIProgram M q).toLinearProgram.primalFeasible ↔
      LinearComplementarityFeasible (fun i j ↦ (M i j).value) (fun i ↦ (q i).value)
        (v ∘ Sum.inl) (v ∘ Sum.inr) := by
  rw [LinearProgram.mem_primalFeasible, (encodedLcpPhaseIProgram_eq M q).1,
    (encodedLcpPhaseIProgram_eq M q).2]
  conv_lhs => congr; lhs; rw [← Sum.elim_comp_inl_inr v, fromCols_mulVec_sumElim,
    neg_mulVec, one_mulVec]
  change (((Matrix.of fun i j ↦ (M i j).value) *ᵥ (v ∘ Sum.inl)) + -(v ∘ Sum.inr) =
    -(fun i ↦ (q i).value) ∧ _) ↔ _
  have hs : ((Matrix.of fun i j ↦ (M i j).value) *ᵥ (v ∘ Sum.inl)) + -(v ∘ Sum.inr) =
      -(fun i ↦ (q i).value) ↔
      (v ∘ Sum.inr) =
        ((Matrix.of fun i j ↦ (M i j).value) *ᵥ (v ∘ Sum.inl)) + fun i ↦ (q i).value := by
    change ((Matrix.of fun i j ↦ (M i j).value) *ᵥ (v ∘ Sum.inl)) - (v ∘ Sum.inr) =
      -(fun i ↦ (q i).value) ↔ _
    rw [sub_eq_iff_eq_add]
    constructor
    · intro h
      rw [h]
      abel
    · intro h
      rw [h]
      abel
  rw [hs]
  constructor
  · rintro ⟨he, hv⟩
    exact ⟨he, fun i ↦ hv (Sum.inl i), fun i ↦ hv (Sum.inr i)⟩
  · rintro ⟨he, hx, hs⟩
    exact ⟨he, fun i ↦ Sum.rec (fun j ↦ hx j) (fun j ↦ hs j) i⟩

/-- The slack block of the encoded LCP makes the Phase I equalities
surjective without any rank assumption on the LCP matrix. -/
theorem encodedLcpPhaseIProgram_surjective [DecidableEq n] (M : n → n → BinaryRational)
    (q : n → BinaryRational) :
    Function.Surjective (encodedLcpPhaseIProgram M q).toLinearProgram.A.mulVecLin := by
  intro b
  refine ⟨Sum.elim 0 (-b), ?_⟩
  change (encodedLcpPhaseIProgram M q).toLinearProgram.A *ᵥ _ = _
  rw [(encodedLcpPhaseIProgram_eq M q).1, fromCols_mulVec_sumElim, mulVec_zero,
    neg_mulVec, one_mulVec, neg_neg, zero_add]

/-- The encoded LCP admits a maximum-support feasible point with explicit
polynomial-width coordinates and a positive binary-cap slack. -/
theorem exists_encodedLcpPhaseIStart [DecidableEq n] (M : n → n → BinaryRational)
    (q : n → BinaryRational)
    (hf : ∃ x s, LinearComplementarityFeasible (fun i j ↦ (M i j).value) (fun i ↦ (q i).value)
      x s) :
    ∃ a : (n ⊕ n) ⊕ Unit → BinaryRational,
      let D := encodedLcpPhaseIProgram M q
      let x : n → ℝ := fun i ↦ (a (Sum.inl (Sum.inl i))).value
      let s : n → ℝ := fun i ↦ (a (Sum.inl (Sum.inr i))).value
      LinearComplementarityFeasible (fun i j ↦ (M i j).value) (fun i ↦ (q i).value) x s ∧
      0 < (a (Sum.inr ())).value ∧
      (∑ i, x i) + (∑ i, s i) + (a (Sum.inr ())).value = D.phaseICap ∧
      (∀ i, x i = 0 →
        ∀ x' s', LinearComplementarityFeasible (fun i j ↦ (M i j).value) (fun i ↦ (q i).value)
          x' s' → x' i = 0) ∧
      (∀ i, s i = 0 →
        ∀ x' s', LinearComplementarityFeasible (fun i j ↦ (M i j).value) (fun i ↦ (q i).value)
          x' s' → s' i = 0) ∧
      ∀ i, (a i).bitSize ≤ D.phaseIStartWidth := by
  let D := encodedLcpPhaseIProgram M q
  obtain ⟨x, s, hs⟩ := hf
  have hfeas : D.toLinearProgram.primalFeasible.Nonempty :=
    ⟨Sum.elim x s, (mem_encodedLcpPhaseIProgram_iff M q _).2 hs⟩
  obtain ⟨a, ha, hslack, hmax, hwidth⟩ :=
    D.exists_encodedPhaseIStart (encodedLcpPhaseIProgram_surjective M q) hfeas
  rcases (D.mem_phaseICapped_iff _).1 ha with ⟨hfeas, _, he⟩
  refine ⟨a, (mem_encodedLcpPhaseIProgram_iff M q _).1 hfeas, hslack, ?_, ?_, ?_, hwidth⟩
  · simpa [Fintype.sum_sum_type] using he
  · intro i hi x' s' h
    exact (hmax (Sum.inl i)).mp hi (Sum.elim x' s') ((mem_encodedLcpPhaseIProgram_iff M q _).2 h)
  · intro i hi x' s' h
    exact (hmax (Sum.inr i)).mp hi (Sum.elim x' s') ((mem_encodedLcpPhaseIProgram_iff M q _).2 h)

end Ye
