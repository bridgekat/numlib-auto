/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.SparseIntegerMargin
import NumlibSurface.Texts.Ye.Chapter05.Section04.IntegerRadius
import NumlibSurface.Texts.Ye.Chapter06.Section03.Threshold

/-!
# Ye, Section 5.3.2: An integer bound on the strict margin of (HSDP)

Exercise 5.8 of [ye1997interior] asks for the bound $c(A, b, c) \le 2^L$ for integral data. This
module writes the optimal face of (HSDP) at the all-ones start as an integral standard-form system
and bounds its strict complementarity margin below by an inverse power of two linear in the input
width, using one Cramer witness for each complementary pair.

## Main results

* Theorem 5.10 and Exercise 5.8, `Ye.exists_integer_homogeneousTerminationSize_ge`: the integer
  strict margin.
-/

open Matrix Set
open scoped BigOperators

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

local notation "R" => m ⊕ ((n ⊕ Unit) ⊕ Unit)
local notation "V" => (m ⊕ m) ⊕ ((n ⊕ Unit) ⊕ (n ⊕ Unit))

/-- Integer standard-form matrix for the homogeneous optimal face at the
all-ones start. The multiplier is split into two nonnegative vectors. -/
noncomputable def homogeneousIntegerStandardMatrix (I : IntegerLinearProgram m n) :
    Matrix R V ℤ := by
  classical
  exact fun
    | .inl _, .inl _ => 0
    | .inl i, .inr (.inl (.inl j)) => I.A i j
    | .inl i, .inr (.inl (.inr _)) => -I.b i
    | .inl _, .inr (.inr _) => 0
    | .inr (.inl (.inl j)), .inl (.inl i) => -I.A i j
    | .inr (.inl (.inl j)), .inl (.inr i) => I.A i j
    | .inr (.inl (.inl _)), .inr (.inl (.inl _)) => 0
    | .inr (.inl (.inl j)), .inr (.inl (.inr _)) => I.c j
    | .inr (.inl (.inl j)), .inr (.inr (.inl l)) => if j = l then -1 else 0
    | .inr (.inl (.inl _)), .inr (.inr (.inr _)) => 0
    | .inr (.inl (.inr _)), .inl (.inl i) => I.b i
    | .inr (.inl (.inr _)), .inl (.inr i) => -I.b i
    | .inr (.inl (.inr _)), .inr (.inl (.inl j)) => -I.c j
    | .inr (.inl (.inr _)), .inr (.inl (.inr _)) => 0
    | .inr (.inl (.inr _)), .inr (.inr (.inl _)) => 0
    | .inr (.inl (.inr _)), .inr (.inr (.inr _)) => -1
    | .inr (.inr _), .inl _ => 0
    | .inr (.inr _), .inr _ => 1

/-- Only the normalization row has a nonzero right-hand side. -/
def homogeneousIntegerStandardRhs : R → ℤ :=
  Sum.elim 0 (Sum.elim 0 (fun _ ↦ (Fintype.card n : ℤ) + 1))

/-- Recover a homogeneous point with zero artificial coordinate from
standard-form variables. -/
def homogeneousIntegerStandardPoint (w : V → ℝ) : HomogeneousSelfDualPoint m n :=
  ⟨(fun i ↦ w (.inl (.inl i)) - w (.inl (.inr i))),
    (fun j ↦ w (.inr (.inl (.inl j)))), w (.inr (.inl (.inr ()))), 0,
    (fun j ↦ w (.inr (.inr (.inl j)))), w (.inr (.inr (.inr ())))⟩

omit [Fintype m] [Fintype n] in
/-- The augmented primal and slack coordinates are the unchanged
nonnegative blocks of standard form. -/
theorem homogeneousIntegerStandardPoint_blocks (w : V → ℝ) (j : n ⊕ Unit) :
    homogeneousTerminationPrimal (homogeneousIntegerStandardPoint w) j =
      w (.inr (.inl j)) ∧
    homogeneousSelfDualSkewSlack (homogeneousIntegerStandardPoint w) j =
      w (.inr (.inr j)) := by
  rcases j with (j | ⟨⟩) <;> exact ⟨rfl, rfl⟩

private theorem homogeneousIntegerStandardMatrix_mulVec (I : IntegerLinearProgram m n)
    (w : V → ℝ) :
    let P := I.toLinearProgram
    let q := homogeneousIntegerStandardPoint w
    (homogeneousIntegerStandardMatrix I).map (Int.castRingHom ℝ) *ᵥ w =
      Sum.elim (P.A *ᵥ q.x - q.tau • P.b)
        (Sum.elim
          (Sum.elim (-(P.Aᵀ *ᵥ q.y) + q.tau • P.c - q.s)
            (fun _ ↦ P.b ⬝ᵥ q.y - P.c ⬝ᵥ q.x - q.kappa))
          (fun _ ↦
            (1 : n → ℝ) ⬝ᵥ q.x + (1 : n → ℝ) ⬝ᵥ q.s + q.tau + q.kappa)) := by
  classical
  intro P q
  ext i
  rcases i with (i | ((j | ⟨⟩) | ⟨⟩)) <;>
    simp [P, q, IntegerLinearProgram.toLinearProgram, homogeneousIntegerStandardMatrix,
      homogeneousIntegerStandardPoint, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      mul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib, neg_mul, apply_ite] <;>
    ring

private theorem unitStart_finalRow_of_normalization (P : LinearProgram m n)
    (q : HomogeneousSelfDualPoint m n)
    (hS : -(P.Aᵀ *ᵥ q.y) + q.tau • P.c = q.s)
    (hK : P.b ⬝ᵥ q.y - P.c ⬝ᵥ q.x = q.kappa)
    (hN : (1 : n → ℝ) ⬝ᵥ q.x + (1 : n → ℝ) ⬝ᵥ q.s + q.tau + q.kappa =
      (Fintype.card n : ℝ) + 1) :
    -((P.b - P.A *ᵥ 1) ⬝ᵥ q.y) + (P.c - 1) ⬝ᵥ q.x -
      (P.c ⬝ᵥ 1 + 1) * q.tau = -((Fintype.card n : ℝ) + 1) := by
  have h := congrArg (fun s : n → ℝ ↦ (1 : n → ℝ) ⬝ᵥ s) hS
  rw [dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul,
    dotProduct_transpose_mulVec] at h
  rw [sub_dotProduct, sub_dotProduct, dotProduct_comm (P.A *ᵥ 1), dotProduct_comm P.c 1]
  linear_combination -h - hK - hN

/-- The integer equations express the primal, dual, and gap equations
at zero artificial coordinate, together with the normalization. -/
theorem homogeneousIntegerStandard_feasible_iff (I : IntegerLinearProgram m n) (w : V → ℝ) :
    ((homogeneousIntegerStandardMatrix I).map (Int.castRingHom ℝ) *ᵥ w =
        (fun i ↦ (homogeneousIntegerStandardRhs i : ℝ))) ↔
      let P := I.toLinearProgram
      let q := homogeneousIntegerStandardPoint w
      P.A *ᵥ q.x - q.tau • P.b = 0 ∧
      -(P.Aᵀ *ᵥ q.y) + q.tau • P.c = q.s ∧
      P.b ⬝ᵥ q.y - P.c ⬝ᵥ q.x = q.kappa ∧
      (1 : n → ℝ) ⬝ᵥ q.x + (1 : n → ℝ) ⬝ᵥ q.s + q.tau + q.kappa =
        (Fintype.card n : ℝ) + 1 := by
  let P := I.toLinearProgram
  let q := homogeneousIntegerStandardPoint w
  rw [homogeneousIntegerStandardMatrix_mulVec]
  constructor
  · intro h
    have hA (i : m) := congrFun h (Sum.inl i)
    have hS (j : n) := congrFun h (Sum.inr (Sum.inl (Sum.inl j)))
    have hK := congrFun h (Sum.inr (Sum.inl (Sum.inr ())))
    have hN := congrFun h (Sum.inr (Sum.inr ()))
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_, ?_, ?_⟩
    · simpa [homogeneousIntegerStandardRhs] using hA i
    · apply sub_eq_zero.mp
      simpa only [Sum.elim_inr, Sum.elim_inl, homogeneousIntegerStandardRhs, Pi.zero_apply,
        Int.cast_zero, Pi.sub_apply] using hS j
    · apply sub_eq_zero.mp
      simpa [homogeneousIntegerStandardRhs] using hK
    · simpa [homogeneousIntegerStandardRhs] using hN
  · rintro ⟨hA, hS, hK, hN⟩
    funext i
    rcases i with (i | ((j | ⟨⟩) | ⟨⟩))
    · simpa [homogeneousIntegerStandardRhs] using congrFun hA i
    · have h := congrFun hS j
      change (-(P.Aᵀ *ᵥ q.y) + q.tau • P.c) j = q.s j at h
      simp only [Sum.elim_inr, Sum.elim_inl, homogeneousIntegerStandardRhs,
        Pi.zero_apply, Int.cast_zero]
      change (-(P.Aᵀ *ᵥ q.y) + q.tau • P.c - q.s) j = 0
      rw [Pi.sub_apply, h, sub_self]
    · simp only [Sum.elim_inr, Sum.elim_inl, homogeneousIntegerStandardRhs,
        Pi.zero_apply, Int.cast_zero]
      change P.b ⬝ᵥ q.y - P.c ⬝ᵥ q.x - q.kappa = 0
      exact sub_eq_zero.mpr hK
    · simpa [homogeneousIntegerStandardRhs] using hN

/-- An integral standard-form feasible vector decodes to a zero-artificial
feasible point for the homogeneous embedding. -/
theorem homogeneousIntegerStandard_point_feasible (I : IntegerLinearProgram m n) {w : V → ℝ}
    (hw : (homogeneousIntegerStandardMatrix I).map (Int.castRingHom ℝ) *ᵥ w =
      (fun i ↦ (homogeneousIntegerStandardRhs i : ℝ))) (hw₀ : 0 ≤ w) :
    let P := I.toLinearProgram
    let q := homogeneousIntegerStandardPoint w
    q ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P 1 0 1) := by
  let P := I.toLinearProgram
  let q := homogeneousIntegerStandardPoint w
  obtain ⟨hA, hS, hK, hN⟩ := (homogeneousIntegerStandard_feasible_iff I w).mp hw
  refine ⟨?_, (fun i ↦ hw₀ _), hw₀ _, (fun i ↦ hw₀ _), hw₀ _⟩
  rw [homogeneousSelfDualAffine, homogeneousSelfDualOffsets_unitStart]
  change P.A *ᵥ q.x - q.tau • P.b + (0 : ℝ) • _ = 0 ∧
    -(P.Aᵀ *ᵥ q.y) + q.tau • P.c - (0 : ℝ) • _ = q.s ∧
    P.b ⬝ᵥ q.y - P.c ⬝ᵥ q.x + _ * 0 = q.kappa ∧ _
  rw [zero_smul, add_zero, zero_smul, sub_zero, mul_zero, add_zero]
  exact ⟨hA, hS, hK, unitStart_finalRow_of_normalization P q hS hK hN⟩

/-- A homogeneous feasible point with zero artificial coordinate has a
nonnegative lift to the integer standard form. -/
theorem homogeneousIntegerStandard_lift (I : IntegerLinearProgram m n)
    {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualLP I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1)) (hθ : q.theta = 0) :
    ∃ w : V → ℝ, 0 ≤ w ∧ homogeneousIntegerStandardPoint w = q ∧
      (homogeneousIntegerStandardMatrix I).map (Int.castRingHom ℝ) *ᵥ w =
        (fun i ↦ (homogeneousIntegerStandardRhs i : ℝ)) := by
  let w : V → ℝ := Sum.elim (Sum.elim (fun i ↦ max (q.y i) 0) (fun i ↦ max (-q.y i) 0))
    (Sum.elim (homogeneousTerminationPrimal q) (homogeneousSelfDualSkewSlack q))
  have hwq : homogeneousIntegerStandardPoint w = q := by
    have hy : (homogeneousIntegerStandardPoint w).y = q.y := by
      funext i
      change max (q.y i) 0 - max (-q.y i) 0 = q.y i
      rcases le_total 0 (q.y i) with hp | hn
      · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), sub_zero]
      · rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_sub, neg_neg]
    rcases q with ⟨y, x, τ, θ, s, κ⟩
    change θ = 0 at hθ
    subst θ
    change (homogeneousIntegerStandardPoint w).y = y at hy
    change HomogeneousSelfDualPoint.mk (homogeneousIntegerStandardPoint w).y x τ 0 s κ = _
    rw [hy]
  have hw : 0 ≤ w := by
    rintro ((i | i) | ((i | i) | (i | i)))
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact hq.2.1 i
    · exact hq.2.2.1
    · exact hq.2.2.2.1 i
    · exact hq.2.2.2.2
  refine ⟨w, hw, hwq, (homogeneousIntegerStandard_feasible_iff I w).mpr ?_⟩
  dsimp only
  rw [hwq]
  have h := hq.1
  unfold homogeneousSelfDualAffine at h
  rw [hθ, zero_smul, add_zero, zero_smul, sub_zero, mul_zero, add_zero] at h
  have he := homogeneousSelfDual_normalization hq
  rw [homogeneousSelfDualOffsets_unitStart, hθ, mul_zero, sub_zero] at he
  exact ⟨h.1, h.2.1, h.2.2.1, he⟩


private theorem sparseWidth_le_dense (z : ℤ) : sparseIntegerWidth z ≤ z.natAbs.log2 + 1 := by
  by_cases h : z = 0 <;> simp [sparseIntegerWidth, h]

/-- The input width counts at least one bit per entry of the right-hand side and objective. -/
theorem integerBitSize_card_add_le (I : IntegerLinearProgram m n) :
    Fintype.card m + Fintype.card n ≤ I.bitSize := by
  change _ ≤ (∑ j, ∑ i, ((I.A i j).natAbs.log2 + 1)) +
    (∑ i, ((I.b i).natAbs.log2 + 1)) + ∑ j, ((I.c j).natAbs.log2 + 1)
  have hb : Fintype.card m ≤ ∑ i, ((I.b i).natAbs.log2 + 1) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      Nat.le_add_left 1 (I.b i).natAbs.log2)
  have hc : Fintype.card n ≤ ∑ j, ((I.c j).natAbs.log2 + 1) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
      Nat.le_add_left 1 (I.c j).natAbs.log2)
  omega

/-- The standard form uses at most three copies of each original
coefficient, plus three unit entries per augmented complementary pair. -/
theorem homogeneousIntegerStandard_sparseWidth (I : IntegerLinearProgram m n) :
    (∑ i, ∑ j, sparseIntegerWidth (homogeneousIntegerStandardMatrix I i j)) ≤
      3 * I.bitSize + 3 * (Fintype.card n + 1) := by
  classical
  let A := ∑ j, ∑ i, sparseIntegerWidth (I.A i j)
  let b := ∑ i, sparseIntegerWidth (I.b i)
  let c := ∑ j, sparseIntegerWidth (I.c j)
  have he :
      (∑ i, ∑ j, sparseIntegerWidth (homogeneousIntegerStandardMatrix I i j)) =
        3 * A + 3 * b + 2 * c + 3 * (Fintype.card n + 1) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, homogeneousIntegerStandardMatrix,
      sparseIntegerWidth_zero, sparseIntegerWidth_one, sparseIntegerWidth_neg,
      Finset.sum_const_zero,
      zero_add, add_zero, apply_ite, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
      Nat.nsmul_eq_mul, mul_one, one_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset m)) (t := (Finset.univ : Finset n))]
    dsimp only [A, b, c]
    omega
  have hb : A + b + c ≤ I.bitSize := by
    change _ ≤ (∑ j, ∑ i, ((I.A i j).natAbs.log2 + 1)) +
      (∑ i, ((I.b i).natAbs.log2 + 1)) + ∑ j, ((I.c j).natAbs.log2 + 1)
    exact add_le_add (add_le_add (Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun i _ ↦ sparseWidth_le_dense (I.A i j))
      (Finset.sum_le_sum fun i _ ↦ sparseWidth_le_dense (I.b i)))
      (Finset.sum_le_sum fun j _ ↦ sparseWidth_le_dense (I.c j))
  omega

/-- The exponent for the coordinate witnesses is linear in the original
dense integer bit length, including the identity columns for the face argument. -/
theorem homogeneousIntegerStandard_witnessExponent_le (I : IntegerLinearProgram m n) :
    (∑ i, ∑ j, sparseIntegerWidth (homogeneousIntegerStandardMatrix I i j)) + Fintype.card R ≤
      7 * I.bitSize + 5 := by
  have h := homogeneousIntegerStandard_sparseWidth I
  have hL := integerBitSize_card_add_le I
  simp only [Fintype.card_sum, Fintype.card_unit]
  omega


/-- **Theorem 5.10** and **Exercise 5.8** of [ye1997interior], the integer
strict-complementarity margin. One bounded-coordinate Cramer witness
for each augmented pair suffices. Their average has the stated margin. -/
theorem exists_integer_homogeneousTerminationSize_ge (I : IntegerLinearProgram m n) :
    ∃ q, IsHomogeneousTerminationSolution I.toLinearProgram q ∧
      ((2 : ℝ) ^ (8 * I.bitSize + 5))⁻¹ ≤ homogeneousTerminationSize q := by
  classical
  let P := I.toLinearProgram
  let M := (homogeneousIntegerStandardMatrix I).map (Int.castRingHom ℝ)
  let b (i : R) : ℝ := homogeneousIntegerStandardRhs i
  let N : ℝ := Fintype.card (n ⊕ Unit)
  let H := (∑ i, ∑ j, sparseIntegerWidth (homogeneousIntegerStandardMatrix I i j)) +
    Fintype.card R
  let d := ((2 : ℝ) ^ H)⁻¹
  have hN : 0 < N := by dsimp [N]; positivity
  have hN' : N = (Fintype.card n : ℝ) + 1 := by simp [N, Fintype.card_sum]
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨q₀, hq₀, hθ₀, hx, ht⟩ :=
    exists_homogeneousSelfDual_strictlySelfComplementary P 1 0 1 (by simp) (by simp)
  obtain ⟨w₀, hw₀, hwq₀, hEq₀⟩ := homogeneousIntegerStandard_lift I hq₀ hθ₀
  have hpos (j : n ⊕ Unit) : 0 < w₀ (.inr (.inl j)) + w₀ (.inr (.inr j)) := by
    rw [← (homogeneousIntegerStandardPoint_blocks w₀ j).1,
      ← (homogeneousIntegerStandardPoint_blocks w₀ j).2, hwq₀]
    rcases j with (j | ⟨⟩)
    · exact hx j
    · exact ht
  have hsum (w : V → ℝ) (hw : M *ᵥ w = b) :
      (∑ j : n ⊕ Unit, (w (.inr (.inl j)) + w (.inr (.inr j)))) = N := by
    have h := ((homogeneousIntegerStandard_feasible_iff I w).mp hw).2.2.2
    rw [hN']
    simp only [homogeneousIntegerStandardPoint, dotProduct, Pi.one_apply, one_mul] at h
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Finset.sum_add_distrib]
    linarith only [h]
  have hb (w : V → ℝ) (hw : M *ᵥ w = b) (hw₀ : 0 ≤ w) (j : n ⊕ Unit) :
      w (.inr (.inl j)) + w (.inr (.inr j)) ≤ N := by
    rw [← hsum w hw]
    exact Finset.single_le_sum (fun i _ ↦ add_nonneg (hw₀ (.inr (.inl i)))
      (hw₀ (.inr (.inr i)))) (Finset.mem_univ j)
  have hex (j : n ⊕ Unit) :
      ∃ w : V → ℝ, M *ᵥ w = b ∧ 0 ≤ w ∧
        d ≤ w (.inr (.inl j)) + w (.inr (.inr j)) := by
    by_cases hl : 0 < w₀ (.inr (.inl j))
    · obtain ⟨w, hw, hw₀, hwj⟩ := exists_integer_standardForm_coordinate_ge
        (homogeneousIntegerStandardMatrix I) homogeneousIntegerStandardRhs (Sum.inr (Sum.inl j))
        hEq₀ hw₀ hl
        ⟨N, fun v hv hv₀ ↦ (le_add_of_nonneg_right (hv₀ _)).trans (hb v hv hv₀ j)⟩
      exact ⟨w, hw, hw₀, hwj.trans (le_add_of_nonneg_right (hw₀ _))⟩
    · have hr : 0 < w₀ (.inr (.inr j)) := by linarith only [hpos j, not_lt.mp hl]
      obtain ⟨w, hw, hw₀, hwj⟩ := exists_integer_standardForm_coordinate_ge
        (homogeneousIntegerStandardMatrix I) homogeneousIntegerStandardRhs (Sum.inr (Sum.inr j))
        hEq₀ hw₀ hr
        ⟨N, fun v hv hv₀ ↦ (le_add_of_nonneg_left (hv₀ _)).trans (hb v hv hv₀ j)⟩
      exact ⟨w, hw, hw₀, hwj.trans (le_add_of_nonneg_left (hw₀ _))⟩
  choose w hw using hex
  let u : V → ℝ := N⁻¹ • ∑ j, w j
  have hu : M *ᵥ u = b := by
    unfold u
    rw [mulVec_smul, mulVec_sum, Finset.sum_congr rfl (fun j _ ↦ (hw j).1),
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    change N⁻¹ • (N • b) = b
    exact inv_smul_smul₀ hN.ne' b
  have hu₀ : 0 ≤ u := by
    intro i
    change 0 ≤ N⁻¹ * (∑ j, w j) i
    rw [Finset.sum_apply]
    exact mul_nonneg (inv_nonneg.mpr hN.le) (Finset.sum_nonneg fun j _ ↦ (hw j).2.1 i)
  let q := homogeneousIntegerStandardPoint u
  have hlow (j : n ⊕ Unit) : N⁻¹ * d ≤
      homogeneousTerminationPrimal q j + homogeneousSelfDualSkewSlack q j := by
    rw [(homogeneousIntegerStandardPoint_blocks u j).1,
      (homogeneousIntegerStandardPoint_blocks u j).2]
    change _ ≤ N⁻¹ * (∑ k, w k) (.inr (.inl j)) + N⁻¹ * (∑ k, w k) (.inr (.inr j))
    rw [← mul_add, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ((hw j).2.2.trans ?_) (inv_nonneg.mpr hN.le)
    exact Finset.single_le_sum
      (fun k _ ↦ add_nonneg ((hw k).2.1 _) ((hw k).2.1 _)) (Finset.mem_univ j)
  have hNpow : N ≤ (2 : ℝ) ^ I.bitSize := by
    have hn := integerBitSize_card_add_le I
    have h : Fintype.card n + 1 ≤ 2 ^ I.bitSize :=
      (show Fintype.card n + 1 ≤ I.bitSize + 1 by omega).trans
        (Nat.succ_le_of_lt I.bitSize.lt_two_pow_self)
    have he : N = (Fintype.card n + 1 : ℕ) := by simp [hN']
    rw [he]
    exact_mod_cast h
  have hD : ((2 : ℝ) ^ (8 * I.bitSize + 5))⁻¹ ≤ N⁻¹ * d := by
    unfold d
    rw [← mul_inv]
    apply inv_anti₀ (by positivity)
    calc
      _ ≤ (2 : ℝ) ^ I.bitSize * (2 : ℝ) ^ (7 * I.bitSize + 5) :=
        mul_le_mul hNpow (pow_le_pow_right₀ (by norm_num)
          (homogeneousIntegerStandard_witnessExponent_le I)) (by positivity) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  refine ⟨q, ⟨homogeneousIntegerStandard_point_feasible I hu hu₀, rfl, fun j ↦ ?_⟩, ?_⟩
  · exact (mul_pos (inv_pos.mpr hN) hd).trans_le (hlow j)
  · exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ hD.trans (hlow j)

end Ye
