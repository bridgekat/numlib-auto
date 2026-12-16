/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalLcpPhaseI

/-!
# Ye, Section 9.3.3: Recovering an exact rational optimal dual multiplier

At the final point of the rounded LCP run, the linearized dual linear program of §9.3 of
[ye1997interior] is solved exactly with the homogeneous rational method. When the homogenizing
coordinate is positive, the solution yields an optimal dual multiplier for the original
equations, with a counted binary charge.
-/

open Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

local notation "Row" => (m ⊕ Unit) ⊕ (n ⊕ Unit)
local notation "Col" => HomogeneousSupportColumn m n

/-- The homogeneous solve gives both optimal vectors when the homogenizing
coordinate is positive. The row multiplier uses the original equations
because all three input arrays were multiplied by a common factor. -/
def encodedRationalOptimalPairWithListedChart (D : EncodedLinearProgram m n)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) : Option ((n → ℚ) × (m → ℚ)) := do
  let z ← homogeneousEncodedSolveWithListedChart D.toIntegerLinearProgram rows hrows
  let τ := z (.inl (.inr (.inr ())))
  if 0 < τ then
    some (fun j ↦ z (.inl (.inr (.inl j))) / τ, fun i ↦ z (.inl (.inl (.inl i))) / τ)
  else none

/-- Charge the listed homogeneous solve, clearing the input coefficients
and dividing the primal and dual coordinates by the homogenizing coordinate. -/
def encodedRationalOptimalPairWithWork (D : EncodedLinearProgram m n)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) :
    Option ((n → ℚ) × (m → ℚ)) × ℕ :=
  let run := homogeneousEncodedSolveWithListedChartWithWork D.toIntegerLinearProgram rows hrows
  let out := run.1.bind fun z ↦
    let τ := z (.inl (.inr (.inr ())))
    if 0 < τ then
      some (fun j ↦ z (.inl (.inr (.inl j))) / τ, fun i ↦ z (.inl (.inl (.inl i))) / τ)
    else none
  (out, (run.2 + 1) * rationalPhaseIQueryScalingBudget (Fintype.card m) (Fintype.card n))

/-- The work-counting optimal-pair query preserves the original rational
primal and dual outputs. -/
theorem encodedRationalOptimalPairWithWork_result (D : EncodedLinearProgram m n)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) :
    (encodedRationalOptimalPairWithWork D rows hrows).1 =
      encodedRationalOptimalPairWithListedChart D rows hrows := by
  unfold encodedRationalOptimalPairWithWork encodedRationalOptimalPairWithListedChart
  dsimp only
  rw [homogeneousEncodedSolveWithListedChartWithWork_result]
  rfl

/-- The optimal-pair query has the same arithmetic charge as the Phase I
query on its linear program. -/
theorem encodedRationalOptimalPairWithWork_operations_le (D : EncodedLinearProgram m n)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) {L B : ℕ}
    (hr : rows.length ≤ L) (hB : D.bitSize ≤ B) :
    (encodedRationalOptimalPairWithWork D rows hrows).2 ≤
      rationalPhaseIQueryWorkBudget (Fintype.card m) (Fintype.card n) L B :=
  encodedRationalPhaseIQueryWithWork_operations_le D rows hrows hr hB

/-- On a feasible full-row-rank query with no improving ray, the executable
answer certifies both primal optimality and the original dual value. -/
theorem encodedRationalOptimalPairWithListedChart_correct [Nonempty n]
    (D : EncodedLinearProgram m n) (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hf : D.toLinearProgram.primalFeasible.Nonempty)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows)
    (hray : ∀ d, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ d = 0 → 0 ≤ d →
      0 ≤ D.toIntegerLinearProgram.toLinearProgram.c ⬝ᵥ d) :
    ∃ (x : n → ℚ) (y : m → ℚ),
      encodedRationalOptimalPairWithListedChart D rows hrows = some (x, y) ∧
      (fun j ↦ (x j : ℝ)) ∈ D.toLinearProgram.primalOptimal ∧
      D.toLinearProgram.Aᵀ *ᵥ (fun i ↦ (y i : ℝ)) ≤ D.toLinearProgram.c ∧
      D.toLinearProgram.c ⬝ᵥ (fun j ↦ (x j : ℝ)) = D.toLinearProgram.b ⬝ᵥ (fun i ↦ (y i : ℝ)) ∧
      (∀ j, RatBinaryWidth
        (2 * homogeneousEncodedSolveOutputWidth D.toIntegerLinearProgram) (x j)) ∧
      ∀ i, RatBinaryWidth
        (2 * homogeneousEncodedSolveOutputWidth D.toIntegerLinearProgram) (y i) := by
  let I := D.toIntegerLinearProgram
  let P := I.toLinearProgram
  let Q := homogeneousEncodedSolveOutputWidth I
  have hAI := D.toIntegerLinearProgram_rowIndependent hA
  obtain ⟨z, hz, hcert⟩ := homogeneousEncodedSolveWithListedChart_spec I hAI rows hrows
  let p := homogeneousDecodeRationalPoint z
  let τ := z (.inl (.inr (.inr ())))
  have hτ : 0 < τ := by
    by_contra! hn
    have h := homogeneousRationalPhaseIOutput_sound I z hcert hray
    have hn' : ¬ 0 < τ := not_lt.mpr hn
    simp only [homogeneousRationalPhaseIOutput, show ¬ 0 < z (.inl (.inr (.inr ()))) from hn',
      ite_false] at h
    obtain ⟨v, hv⟩ := hf
    have hvI : v ∈ P.primalFeasible := by
      change v ∈ D.toIntegerLinearProgram.toLinearProgram.primalFeasible
      rwa [D.toIntegerLinearProgram_primalFeasible]
    let y₀ : m → ℝ := fun i ↦
      ((z (.inl (.inl (.inl i))) /
        ((fun i ↦ (I.b i : ℚ)) ⬝ᵥ fun i ↦ z (.inl (.inl (.inl i)))) : ℚ) : ℝ)
    have ha : P.Aᵀ *ᵥ y₀ ≤ 0 := h.1
    have hb : P.b ⬝ᵥ y₀ = 1 := h.2
    have ho : v ⬝ᵥ (P.Aᵀ *ᵥ y₀) ≤ 0 := by
      apply Finset.sum_nonpos
      exact fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hvI.2 j) (ha j)
    rw [dotProduct_transpose_mulVec, hvI.1, dotProduct_comm, hb] at ho
    exact one_pos.not_ge ho
  have hpτ : 0 < p.tau := Rat.cast_pos.mpr hτ
  obtain ⟨hxp, hyp⟩ := homogeneousSelfDual_recover hcert.1 hcert.2.1 hpτ
  let x : n → ℚ := fun j ↦ z (.inl (.inr (.inl j))) / τ
  let y : m → ℚ := fun i ↦ z (.inl (.inl (.inl i))) / τ
  have hx : (fun j ↦ (x j : ℝ)) = p.tau⁻¹ • p.x := by
    funext j
    change ((z (.inl (.inr (.inl j))) / τ : ℚ) : ℝ) =
      (τ : ℝ)⁻¹ * (z (.inl (.inr (.inl j))) : ℝ)
    rw [Rat.cast_div, div_eq_inv_mul]
  have hy : (fun i ↦ (y i : ℝ)) = p.tau⁻¹ • p.y := by
    funext i
    change ((z (.inl (.inl (.inl i))) / τ : ℚ) : ℝ) =
      (τ : ℝ)⁻¹ * (z (.inl (.inl (.inl i))) : ℝ)
    rw [Rat.cast_div, div_eq_inv_mul]
  let ys := (p.tau⁻¹ • p.y, p.tau⁻¹ • p.s)
  have hys : ys ∈ P.dualOptimal := hyp
  have hfeas : P.Aᵀ *ᵥ (p.tau⁻¹ • p.y) ≤ P.c := by
    have heq : P.Aᵀ *ᵥ (p.tau⁻¹ • p.y) + p.tau⁻¹ • p.s = P.c := hys.1.1
    rw [← heq]
    exact le_add_of_nonneg_right hys.1.2
  obtain ⟨_, ys', hy', hval'⟩ :=
    (LinearProgram.strong_duality_theorem_1_12 (P := P) _).mp hxp
  have hval : P.primalObjective (p.tau⁻¹ • p.x) = P.dualObjective ys := by
    apply le_antisymm _ (LinearProgram.weak_duality_theorem_1_11 hxp.1 hys.1)
    rw [hval']
    exact (isMaxOn_iff.mp hys.2) ys' hy'
  let a : ℝ := D.commonDenominator
  have ha : 0 < a := by
    change (0 : ℝ) < D.commonDenominator
    exact_mod_cast D.commonDenominator_pos
  refine ⟨x, y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold encodedRationalOptimalPairWithListedChart
    rw [show homogeneousEncodedSolveWithListedChart D.toIntegerLinearProgram rows hrows =
      some z from hz]
    exact ite_eq_left hτ
  · rw [hx, ← D.toIntegerLinearProgram_primalOptimal]
    exact hxp
  · rw [hy]
    change D.toIntegerLinearProgram.toLinearProgram.Aᵀ *ᵥ (p.tau⁻¹ • p.y) ≤ _ at hfeas
    rw [D.toIntegerLinearProgram_A, D.toIntegerLinearProgram_c, Matrix.transpose_smul,
      Matrix.smul_mulVec] at hfeas
    exact fun i ↦ (mul_le_mul_iff_right₀ ha).mp (hfeas i)
  · rw [hx, hy]
    change D.toIntegerLinearProgram.toLinearProgram.primalObjective (p.tau⁻¹ • p.x) =
      D.toIntegerLinearProgram.toLinearProgram.b ⬝ᵥ (p.tau⁻¹ • p.y) at hval
    rw [D.toIntegerLinearProgram_primalObjective, D.toIntegerLinearProgram_b,
      smul_dotProduct, smul_eq_mul] at hval
    exact mul_left_cancel₀ ha.ne' hval
  · have hW := homogeneousEncodedSolveWithListedChart_outputWidth I hAI rows hrows hz
    intro j
    simpa only [Q, two_mul] using
      ((hW (.inl (.inr (.inl j)))).div_with_intermediate (hW _) hτ.ne').2.2
  · have hW := homogeneousEncodedSolveWithListedChart_outputWidth I hAI rows hrows hz
    intro i
    simpa only [Q, two_mul] using
      ((hW (.inl (.inl (.inl i)))).div_with_intermediate (hW _) hτ.ne').2.2

section Lcp

/-- The standard-form linearization of the complementarity gap at the
encoded feasible pair. -/
def encodedLcpLinearizedProgram (M : n → n → BinaryRational) (q : n → BinaryRational)
    (v : n ⊕ n → BinaryRational) : EncodedLinearProgram n (n ⊕ n) :=
  { encodedLcpPhaseIProgram M q with c := Sum.elim (v ∘ Sum.inr) (v ∘ Sum.inl) }

/-- Recover the original row multiplier by solving the encoded linearized
LP at the rounded candidate. -/
def encodedLcpLinearizedMultiplier (M : n → n → BinaryRational)
    (q : n → BinaryRational) (v : n ⊕ n → BinaryRational)
    (rows : List ((n ⊕ Unit) ⊕ ((n ⊕ n) ⊕ Unit))) (hrows : ∀ i, i ∈ rows) :
    Option (n → ℚ) :=
  (encodedRationalOptimalPairWithListedChart (encodedLcpLinearizedProgram M q v)
    rows hrows).map Prod.snd

/-- The original LCP multiplier together with the arithmetic charge of its
linearized optimal-pair query. -/
def encodedLcpLinearizedMultiplierWithWork (M : n → n → BinaryRational)
    (q : n → BinaryRational) (v : n ⊕ n → BinaryRational)
    (rows : List ((n ⊕ Unit) ⊕ ((n ⊕ n) ⊕ Unit))) (hrows : ∀ i, i ∈ rows) :
    Option (n → ℚ) × ℕ :=
  let run := encodedRationalOptimalPairWithWork (encodedLcpLinearizedProgram M q v) rows hrows
  (run.1.map Prod.snd, run.2)

/-- The counted linearized query returns the original multiplier. -/
theorem encodedLcpLinearizedMultiplierWithWork_result (M : n → n → BinaryRational)
    (q : n → BinaryRational) (v : n ⊕ n → BinaryRational)
    (rows : List ((n ⊕ Unit) ⊕ ((n ⊕ n) ⊕ Unit))) (hrows : ∀ i, i ∈ rows) :
    (encodedLcpLinearizedMultiplierWithWork M q v rows hrows).1 =
      encodedLcpLinearizedMultiplier M q v rows hrows := by
  unfold encodedLcpLinearizedMultiplierWithWork encodedLcpLinearizedMultiplier
  dsimp only
  rw [encodedRationalOptimalPairWithWork_result]

/-- The linearized objective has at most the total width of the rounded
primal and slack coordinates in addition to the original input width. -/
theorem encodedLcpLinearizedProgram_bitSize_le (M : n → n → BinaryRational)
    (q : n → BinaryRational) (v : n ⊕ n → BinaryRational)
    {W : ℕ} (hW : ∀ i, (v i).bitSize ≤ W) :
    (encodedLcpLinearizedProgram M q v).bitSize ≤
      (encodedLcpPhaseIProgram M q).bitSize + 2 * Fintype.card n * W := by
  unfold encodedLcpLinearizedProgram EncodedLinearProgram.bitSize
  simp only
  have hC : (∑ i : n ⊕ n, ((Sum.elim (v ∘ Sum.inr) (v ∘ Sum.inl) i)).bitSize) ≤
      2 * Fintype.card n * W := by
    calc
      _ ≤ ∑ _i : n ⊕ n, W := Finset.sum_le_sum fun i _ ↦ by cases i <;> exact hW _
      _ = _ := by simp [two_mul, Fintype.card_sum]
  omega

/-- The linearized lower bound at the rounded point is certified by the
actual rational multiplier for the original, uncapped LCP equations. -/
theorem encodedLcpLinearizedMultiplier_correct [Nonempty n] (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational) (v : n ⊕ n → BinaryRational)
    (rows : List ((n ⊕ Unit) ⊕ ((n ⊕ n) ⊕ Unit))) (hrows : ∀ i, i ∈ rows)
    (ε : ℝ) :
    let M := Matrix.of fun i j ↦ (M₀ i j).value
    let q := fun i ↦ (q₀ i).value
    let C : Matrix n PEmpty.{1} ℝ := 0
    let p := lcpPotentialPoint ((fun i ↦ (v (Sum.inl i)).value), fun i ↦ (v (Sum.inr i)).value)
    p ∈ glcpFeasible M (-1) C (-q) → 0 < glcpObjective p →
    (∀ z ∈ glcpFeasible M (-1) C (-q),
      glcpLinearizedObjective p p - ε * glcpObjective p ≤ glcpLinearizedObjective p z) →
    ∃ π, encodedLcpLinearizedMultiplier M₀ q₀ v rows hrows = some π ∧
      IsApproxGlcpKKTPoint M (-1) C (-q) p (fun i ↦ (π i : ℝ)) ε ∧
      ∀ i, RatBinaryWidth
        (2 * homogeneousEncodedSolveOutputWidth
          (encodedLcpLinearizedProgram M₀ q₀ v).toIntegerLinearProgram) (π i) := by
  intro M q C p hp hgap hlin
  let D := encodedLcpLinearizedProgram M₀ q₀ v
  let u : n ⊕ n → ℝ := fun i ↦ (v i).value
  have hf : D.toLinearProgram.primalFeasible.Nonempty := by
    refine ⟨u, ?_⟩
    exact (mem_encodedLcpPhaseIProgram_iff M₀ q₀ u).2 (lcp_of_glcpFeasible hp)
  have hcost : 0 ≤ D.toLinearProgram.c := by
    rintro (i | i)
    · exact hp.2.2.1 i
    · exact hp.2.1 i
  have hray (d : n ⊕ n → ℝ) (_ : D.toIntegerLinearProgram.toLinearProgram.A *ᵥ d = 0)
      (hd : 0 ≤ d) : 0 ≤ D.toIntegerLinearProgram.toLinearProgram.c ⬝ᵥ d := by
    apply dotProduct_nonneg_of_nonneg _ hd
    rw [D.toIntegerLinearProgram_c]
    exact smul_nonneg (Nat.cast_nonneg _) hcost
  obtain ⟨x, π, hret, hx, hπ, hval, _, hwidth⟩ :=
    encodedRationalOptimalPairWithListedChart_correct D
      (encodedLcpPhaseIProgram_surjective M₀ q₀) hf rows hrows hray
  let y : n → ℝ := fun i ↦ (π i : ℝ)
  let w := lcpPotentialPoint (fun i ↦ (x (.inl i) : ℝ), fun i ↦ (x (.inr i) : ℝ))
  have hw : w ∈ glcpFeasible M (-1) C (-q) :=
    glcpFeasible_of_lcp ((mem_encodedLcpPhaseIProgram_iff M₀ q₀ _).1 hx.1)
  have ht : glcpLinearizedObjective p w = (-q) ⬝ᵥ y := by
    have hobj : glcpLinearizedObjective p w = D.toLinearProgram.c ⬝ᵥ (fun j ↦ (x j : ℝ)) := by
      simp [glcpLinearizedObjective, p, w, D, encodedLcpLinearizedProgram,
        EncodedLinearProgram.toLinearProgram, lcpPotentialPoint, dotProduct, Fintype.sum_sum_type]
    rw [hobj, hval]
    exact congrArg (fun r : n → ℝ ↦ r ⬝ᵥ y) (encodedLcpPhaseIProgram_eq M₀ q₀).2
  change D.toLinearProgram.Aᵀ *ᵥ y ≤ D.toLinearProgram.c at hπ
  rw [show D.toLinearProgram.A = fromCols M (-1) from (encodedLcpPhaseIProgram_eq M₀ q₀).1,
    transpose_fromCols, fromRows_mulVec] at hπ
  have hs₁ (i : n) : 0 ≤ p.2.1 i - (Mᵀ *ᵥ y) i := sub_nonneg.mpr (hπ (.inl i))
  have hs₂ (i : n) : 0 ≤ p.1 i - ((-1 : Matrix n n ℝ)ᵀ *ᵥ y) i :=
    sub_nonneg.mpr (hπ (.inr i))
  refine ⟨π, ?_, ⟨hp, hs₁, hs₂, fun i ↦ PEmpty.elim i, hgap, ?_⟩, hwidth⟩
  · simp [encodedLcpLinearizedMultiplier, D, hret]
  · apply (div_le_iff₀ hgap).2
    rw [glcpLinearizedGap_eq hp]
    have h := hlin w hw
    rw [ht, glcpLinearizedObjective_self] at h
    linarith only [h]

end Lcp

end Ye
