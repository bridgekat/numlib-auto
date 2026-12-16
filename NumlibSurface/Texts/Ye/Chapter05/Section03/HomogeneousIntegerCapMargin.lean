/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerCapCondition
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerMargin

/-!
# Ye, Section 5.3.2: The strict margin of the capped program

For integer data, the capped split form of (HSDP) keeps a strict complementarity size, in the sense
of Equation (5.3) of [ye1997interior], at least an inverse power of two linear in the input width.

## Main results

* `Ye.homogeneousCappedStandard_strictComplementaritySize_ge_binary`: the bound on the strict
  complementarity size of the capped program.
-/

open Matrix Set
open scoped Matrix BigOperators

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

local notation "F" => m ⊕ Unit
local notation "K" => n ⊕ Unit
local notation "R" => (m ⊕ Unit) ⊕ (n ⊕ Unit)
local notation "V" => (m ⊕ Unit) ⊕ ((m ⊕ Unit) ⊕ ((n ⊕ Unit) ⊕ (n ⊕ Unit)))

private theorem split_transpose_mulVec (P : LinearProgram m n) (y : R → ℝ) :
    let H := homogeneousSelfDualSkewMatrix P (homogeneousSelfDualOffsets P 1 0 1)
    let v := Hᵀ *ᵥ y
    (homogeneousSplitStandard P).Aᵀ *ᵥ y =
      Sum.elim (v ∘ Sum.inl) (Sum.elim (-(v ∘ Sum.inl))
        (Sum.elim (v ∘ Sum.inr) (-(y ∘ Sum.inr)))) := by
  classical
  intro H v
  funext j
  change (∑ i, (homogeneousSplitStandard P).A i j * y i) = _
  rcases j with (j | j | j | j)
  · rfl
  · change (∑ i, -(H i (.inl j)) * y i) = -∑ i, H i (.inl j) * y i
    simp only [neg_mul, Finset.sum_neg_distrib]
  · rfl
  · rw [Fintype.sum_sum_type]
    simp [homogeneousSplitStandard, eq_comm]

/-- Self-duality gives a split dual feasible point by swapping the two
nonnegative blocks. All split free-coordinate slacks vanish. -/
theorem homogeneousSplit_dual_feasible (P : LinearProgram m n)
    {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P 1 0 1)) :
    (homogeneousSelfDualSkewPrimal q,
     Sum.elim (0 : F → ℝ) (Sum.elim (0 : F → ℝ)
        (Sum.elim (homogeneousSelfDualSkewSlack q) (homogeneousTerminationPrimal q)))) ∈
      (homogeneousSplitStandard P).dualFeasible := by
  classical
  let o := homogeneousSelfDualOffsets P 1 0 1
  let y := homogeneousSelfDualSkewPrimal q
  let A := homogeneousSelfDualSkewMatrix P o
  let z := homogeneousSelfDualSkewSlack q
  let u := homogeneousTerminationPrimal q
  let w : V → ℝ := Sum.elim 0 (Sum.elim 0 (Sum.elim z u))
  have h := (homogeneousSelfDualSkewMatrix_feasible P o q).mpr hq.1
  have he : Aᵀ *ᵥ y = -(homogeneousSelfDualSkewRhs o + Sum.elim (0 : F → ℝ) z) := by
    rw [homogeneousSelfDualSkewMatrix_transpose, neg_mulVec]
    exact congrArg Neg.neg h
  change (y, w) ∈ (homogeneousSplitStandard P).dualFeasible
  rw [LinearProgram.mem_dualFeasible]
  constructor
  · change (homogeneousSplitStandard P).Aᵀ *ᵥ y + w = _
    rw [split_transpose_mulVec]
    change Sum.elim ((Aᵀ *ᵥ y) ∘ Sum.inl) (Sum.elim (-((Aᵀ *ᵥ y) ∘ Sum.inl))
      (Sum.elim ((Aᵀ *ᵥ y) ∘ Sum.inr) (-(y ∘ Sum.inr)))) + w = _
    rw [he]
    funext i
    rcases i with ((i | ⟨⟩) | (i | ⟨⟩) | i | (i | ⟨⟩)) <;>
      simp [w, z, u, y, o, homogeneousSplitStandard, homogeneousSelfDualSkewRhs,
        homogeneousSelfDualSkewPrimal, homogeneousTerminationPrimal, Function.comp_def]
  · rintro (i | i | (j | ⟨⟩) | (j | ⟨⟩))
    · exact le_rfl
    · exact le_rfl
    · exact hq.2.2.2.1 j
    · exact hq.2.2.2.2
    · exact hq.2.1 j
    · exact hq.2.2.1

private def splitFreeOnes : V → ℝ := Sum.elim 1 (Sum.elim 1 0)

omit [Fintype m] [Fintype n] in
private theorem homogeneousSplitPoint_boost (q : HomogeneousSelfDualPoint m n) (δ : ℝ) :
    homogeneousSplitPoint (homogeneousSplitLift q + δ • splitFreeOnes) = q := by
  calc
    _ = homogeneousSplitPoint (homogeneousSplitLift q) := by
      unfold homogeneousSplitPoint splitFreeOnes
      simp only [Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, Pi.one_apply,
        Pi.zero_apply, smul_eq_mul, mul_one, mul_zero, add_zero, add_sub_add_right_eq_sub]
    _ = q := homogeneousSplitPoint_lift q

private theorem boosted_centralCap_room (I : IntegerLinearProgram m n) {r : ℝ} (hr : 1 ≤ r)
    {q : HomogeneousSelfDualPoint m n}
    (hq : IsHomogeneousTerminationSolution I.toLinearProgram q) (hqr : (∑ i, |q.y i|) ≤ r) :
    let P := I.toLinearProgram
    let Q := homogeneousSplitStandard P
    let u := homogeneousSplitStart (m := m) (n := n) r
    let w := lpCentralCapWeights Q u (homogeneousCentralCapMean n)
    let δ := 1 / (8 * ((Fintype.card m : ℝ) + 1))
    w ⬝ᵥ u + 1 - (w ⬝ᵥ (homogeneousSplitLift q + δ • splitFreeOnes)) ≥ 1 := by
  classical
  intro P Q u w δ
  let N := (Fintype.card n : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 ≤ (Fintype.card m : ℝ) := Nat.cast_nonneg _
  have hδ : 0 < δ := by unfold δ; positivity
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hqsum := hq.augmented_properties.1
  have hn : (∑ j, q.x j) + q.tau + ((∑ j, q.s j) + q.kappa) = N := by
    simp only [homogeneousTerminationPrimal, homogeneousSelfDualSkewSlack,
      Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_add_distrib] at hqsum
    change _ = (Fintype.card n : ℝ) + 1
    linarith only [hqsum]
  have hobj : Q.primalObjective (homogeneousSplitLift q) = 0 := by
    unfold Q
    rw [homogeneousSplitStandard_primalObjective, homogeneousSplitPoint_lift]
    simp [homogeneousSelfDualObjective, hq.2.1]
  have hobj₀ : Q.primalObjective u = N := by
    unfold Q u
    rw [homogeneousSplitStandard_primalObjective, homogeneousSplitPoint_start,
      homogeneousSelfDualObjective, homogeneousSelfDualOffsets_unitStart, mul_one]
  have hrel : (∑ i, homogeneousSplitLift q i / u i) = (∑ i, |q.y i|) / r + N := by
    simp only [u, Fintype.sum_sum_type, Fintype.sum_unique, homogeneousSplitLift,
      homogeneousSplitStart, homogeneousSelfDualSkewPrimal, homogeneousSelfDualSkewSlack,
      Sum.elim_inl, Sum.elim_inr, div_one, hq.2.1, max_self, neg_zero, zero_div, add_zero]
    rw [← Finset.sum_div, ← Finset.sum_div, ← add_assoc, ← add_div, ← Finset.sum_add_distrib]
    have hs : (∑ i, (max (q.y i) 0 + max (-q.y i) 0)) = ∑ i, |q.y i| := by
      apply Finset.sum_congr rfl
      intro i _
      rcases le_total 0 (q.y i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), add_zero, abs_of_nonneg hi]
      · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_add, abs_of_nonpos hi]
    rw [hs, hn]
  have hcount : (Fintype.card V : ℝ) = 2 * (Fintype.card m : ℝ) + 2 * N + 2 := by
    simp [Fintype.card_sum, N]
    ring
  have hone : (∑ i : V, u i / u i) = (Fintype.card V : ℝ) := by
    have hu (i : V) : 0 < u i := (homogeneousSplitStart_mem_primalInterior P hr').2 i
    calc
      _ = ∑ _i : V, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ div_self (hu i).ne'
      _ = _ := by simp
  have hcap : w ⬝ᵥ u = 2 * (Fintype.card m : ℝ) + 2 * N + 2 - 1 / 4 := by
    dsimp only [w]
    rw [lpCentralCapWeights_dotProduct, hone, hcount, hobj₀]
    change _ - N / (4 * N) = _
    rw [show N / (4 * N) = 1 / 4 by field_simp [hN.ne']]
  have hbase : w ⬝ᵥ homogeneousSplitLift q ≤ N + 1 := by
    dsimp only [w]
    rw [lpCentralCapWeights_dotProduct, hobj, zero_div, sub_zero, hrel, add_comm]
    have hdiv : (∑ i, |q.y i|) / r ≤ 1 := (div_le_iff₀ hr').mpr (by rwa [one_mul])
    exact add_le_add_right hdiv N
  have hf : w ⬝ᵥ (splitFreeOnes : V → ℝ) ≤ 4 * ((Fintype.card m : ℝ) + 1) := by
    unfold dotProduct
    rw [Fintype.sum_sum_type (α₁ := F), Fintype.sum_sum_type (α₁ := F)]
    simp only [splitFreeOnes, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.zero_apply,
      mul_zero, mul_one, Finset.sum_const_zero, add_zero]
    have hw (i : V) : w i ≤ 2 :=
      (le_abs_self _).trans (homogeneousCappedStandard_weight_abs_le_two I hr i)
    have ha : (∑ i : F, w (.inl i)) ≤ ∑ _i : F, (2 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hw (.inl i)
    have hb : (∑ i : F, w (.inr (.inl i))) ≤ ∑ _i : F, (2 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hw (.inr (.inl i))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_sum,
      Fintype.card_unit, Nat.cast_add, Nat.cast_one] at ha hb
    linarith only [ha, hb]
  have hδ' : δ * (w ⬝ᵥ splitFreeOnes) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hf hδ.le).trans_eq ?_
    unfold δ
    field_simp
    norm_num
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hcap]
  linarith only [hbase, hδ', hM, hN.le]

omit [Fintype n] in
private theorem lpOneRowCap_dualLift {P : LinearProgram m n} (w : n → ℝ) (b : ℝ)
    {ys : (m → ℝ) × (n → ℝ)} (h : ys ∈ P.dualFeasible) :
    (Sum.elim ys.1 0, Sum.elim ys.2 0) ∈ (lpOneRowCap P w b).dualFeasible := by
  rw [LinearProgram.mem_dualFeasible] at h ⊢
  refine ⟨?_, ?_⟩
  · funext i
    change (∑ j, (lpOneRowCap P w b).A j i * Sum.elim ys.1 0 j) + Sum.elim ys.2 0 i = _
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    rcases i with (i | ⟨⟩)
    · change (∑ j, P.A j i * ys.1 j) + w i * 0 + ys.2 i = P.c i
      rw [mul_zero, add_zero]
      exact congrFun h.1 i
    · simp [lpOneRowCap]
  · rintro (i | ⟨⟩)
    · exact h.2 i
    · exact le_rfl

/-- The normalized HSD margin also bounds a strictly complementary pair
of the capped split LP, up to the cost of filling both free-coordinate halves. -/
theorem homogeneousCappedStandard_exists_margin
    (I : IntegerLinearProgram m n) {r : ℝ} (hr : 1 ≤ r)
    {q : HomogeneousSelfDualPoint m n}
    (hq : IsHomogeneousTerminationSolution I.toLinearProgram q)
    (hy : (∑ i, |q.y i|) ≤ r) :
    ∃ x ys, (homogeneousCappedStandard I.toLinearProgram r).strictlyComplementary x ys ∧
      ∀ j, min (homogeneousTerminationSize q) (1 / (8 * ((Fintype.card m : ℝ) + 1))) ≤
        x j + ys.2 j := by
  classical
  let P := I.toLinearProgram
  let Q := homogeneousSplitStandard P
  let u := homogeneousSplitStart (m := m) (n := n) r
  let w := lpCentralCapWeights Q u (homogeneousCentralCapMean n)
  let b := w ⬝ᵥ u + 1
  let δ : ℝ := 1 / (8 * ((Fintype.card m : ℝ) + 1))
  let x₀ := homogeneousSplitLift q
  let v := x₀ + δ • splitFreeOnes
  let x := Sum.elim v (fun _ : Unit ↦ b - w ⬝ᵥ v)
  let z := homogeneousSelfDualSkewSlack q
  let p := homogeneousTerminationPrimal q
  let s : V → ℝ := Sum.elim 0 (Sum.elim 0 (Sum.elim z p))
  let y := homogeneousSelfDualSkewPrimal q
  let ys : ((R ⊕ Unit) → ℝ) × ((V ⊕ Unit) → ℝ) := (Sum.elim y 0, Sum.elim s 0)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hroom : 1 ≤ b - w ⬝ᵥ v := boosted_centralCap_room I hr hq hy
  have hx₀ : x₀ ∈ Q.primalFeasible := (homogeneousSplitLift_optimal P hq.1 hq.2.1).1
  have hv : v ∈ Q.primalFeasible := by
    rw [LinearProgram.mem_primalFeasible]
    refine ⟨(homogeneousSplitStandard_affine_iff P _).mpr ?_, ?_⟩
    · rw [homogeneousSplitPoint_boost]
      exact hq.1.1
    · intro i
      change 0 ≤ x₀ i + δ * splitFreeOnes i
      apply add_nonneg (hx₀.2 i)
      refine mul_nonneg hδ.le ?_
      rcases i with (i | i | i | i) <;> simp [splitFreeOnes]
  have hx : x ∈ (lpOneRowCap Q w b).primalFeasible := by
    refine (lpOneRowCap_primalFeasible_iff Q w b x).mpr ⟨hv, zero_le_one.trans hroom, ?_⟩
    change w ⬝ᵥ v + (b - w ⬝ᵥ v) = b
    ring
  have hys : ys ∈ (lpOneRowCap Q w b).dualFeasible :=
    lpOneRowCap_dualLift w b (homogeneousSplit_dual_feasible P hq.1)
  have hc (j : K) : p j * z j = 0 := hq.augmented_properties.2 j
  have hcomp (j : V ⊕ Unit) : x j * ys.2 j = 0 := by
    rcases j with ((j | j | j | j) | ⟨⟩)
    · exact mul_zero _
    · exact mul_zero _
    · change (p j + δ * 0) * z j = 0
      simpa only [mul_zero, add_zero] using hc j
    · change (z j + δ * 0) * p j = 0
      simpa only [mul_zero, add_zero, mul_comm (z j)] using hc j
    · exact mul_zero _
  have hb (j : V ⊕ Unit) :
      min (homogeneousTerminationSize q) δ ≤ x j + ys.2 j := by
    rcases j with ((j | j | j | j) | ⟨⟩)
    · change min _ δ ≤ x₀ (.inl j) + δ * 1 + 0
      simpa only [mul_one, add_zero] using
        (min_le_right _ δ).trans (le_add_of_nonneg_left (hx₀.2 (.inl j)))
    · change min _ δ ≤ x₀ (.inr (.inl j)) + δ * 1 + 0
      simpa only [mul_one, add_zero] using
        (min_le_right _ δ).trans (le_add_of_nonneg_left (hx₀.2 (.inr (.inl j))))
    · change min _ δ ≤ p j + δ * 0 + z j
      simpa only [mul_zero, add_zero] using
        (min_le_left _ δ).trans (hq.size_bounds.2.2 j)
    · change min _ δ ≤ z j + δ * 0 + p j
      rw [mul_zero, add_zero, add_comm (z j)]
      exact
        (min_le_left _ δ).trans (hq.size_bounds.2.2 j)
    · change min _ δ ≤ b - w ⬝ᵥ v + 0
      rw [add_zero]
      exact (min_le_left _ δ).trans (hq.size_bounds.2.1.trans hroom)
  have hl : 0 < min (homogeneousTerminationSize q) δ := lt_min hq.size_bounds.1 hδ
  exact ⟨x, ys, ⟨hx, hys, hcomp, fun j ↦ hl.trans_le (hb j)⟩, hb⟩

/-- A quantitative strictly complementary pair bounds the minimum of the
optimal coordinate maxima in Equation (5.3) of [ye1997interior]. -/
theorem strictComplementaritySize_ge_of_pair_margin {P : LinearProgram m n} [Nonempty n]
    (q : PrimalDualPotentialState P) (hA : Function.Injective P.Aᵀ.mulVec)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    {d : ℝ} (hd : ∀ j, d ≤ x j + ys.2 j) : d ≤ strictComplementaritySize P := by
  classical
  have he := (P.objective_eq_iff_complementary h.1 h.2.1).mpr h.2.2.1
  have hx : x ∈ P.primalOptimal :=
    ⟨h.1, fun _ hz ↦ he.le.trans (P.weak_duality_theorem_1_11 hz h.2.1)⟩
  have hy : ys ∈ P.dualOptimal :=
    ⟨h.2.1, fun _ hz ↦ (P.weak_duality_theorem_1_11 h.1 hz).trans he.le⟩
  unfold strictComplementaritySize
  refine (Finset.le_inf'_iff _ _).mpr fun j _ ↦ (hd j).trans ?_
  obtain ⟨⟨u, _, hu, hmax⟩, ⟨us, _, hus, hmaxs⟩⟩ := exists_lpOptimalCoordinateMax q hA j
  rcases mul_eq_zero.mp (h.2.2.1 j) with hj | hj
  · rw [hj, zero_add, ← hus]
    exact (hmaxs _ hy).trans (le_max_right _ _)
  · rw [hj, add_zero, ← hu]
    exact (hmax _ hx).trans (le_max_left _ _)

/-- The capped LP retains a strict-complementarity margin exponential in the
original input width, without encoding the expanded coefficient matrix. -/
theorem homogeneousCappedStandard_strictComplementaritySize_ge_binary
    (I : IntegerLinearProgram m n) (hA : LinearIndependent ℝ I.toLinearProgram.A) :
    let R₀ := (2 : ℝ) ^ (6 * I.bitSize + 3)
    ((2 : ℝ) ^ (8 * I.bitSize + 5))⁻¹ ≤
      strictComplementaritySize (homogeneousCappedStandard I.toLinearProgram R₀) := by
  classical
  intro R₀
  have hR : 1 ≤ R₀ := one_le_pow₀ (by norm_num)
  obtain ⟨q, hq, hsize⟩ := exists_integer_homogeneousTerminationSize_ge I
  have hqr := homogeneousSplitCapRadius_binary_bounds I hA hq
  obtain ⟨x, ys, hxy, hm⟩ := homogeneousCappedStandard_exists_margin I hR hq hqr
  have hwidth := integerLinearProgram_card_sum_le_bitSize I
  have hmL : (Fintype.card m : ℝ) + 1 ≤ 2 ^ I.bitSize := by
    have hm : Fintype.card m + 1 ≤ 2 ^ I.bitSize := by
      have hp := I.bitSize.lt_two_pow_self
      omega
    exact_mod_cast hm
  have hδ : ((2 : ℝ) ^ (8 * I.bitSize + 5))⁻¹ ≤
      1 / (8 * ((Fintype.card m : ℝ) + 1)) := by
    rw [one_div]
    apply inv_anti₀ (by positivity)
    calc
      _ ≤ 8 * 2 ^ I.bitSize := mul_le_mul_of_nonneg_left hmL (by norm_num)
      _ = (2 : ℝ) ^ (3 + I.bitSize) := by rw [pow_add]; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hl (j : V ⊕ Unit) := (le_min hsize hδ).trans (hm j)
  let q₀ := homogeneousCappedStart I.toLinearProgram (zero_lt_one.trans_le hR)
  have hcap := homogeneousCappedStandard_linearIndependent I.toLinearProgram hA R₀
  have hi : Function.Injective (homogeneousCappedStandard I.toLinearProgram R₀).Aᵀ.mulVec := by
    change Function.Injective (fun v : R ⊕ Unit → ℝ ↦
      (homogeneousCappedStandard I.toLinearProgram R₀).Aᵀ *ᵥ v)
    simpa only [mulVec_transpose] using Matrix.vecMul_injective_of_linearIndependent hcap
  exact strictComplementaritySize_ge_of_pair_margin q₀ hi hxy hl

end Ye
