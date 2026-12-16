/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpWithListedChart
import NumlibSurface.Texts.Ye.Chapter09.Section03.RationalProjectionOperationsWidth
import NumlibSurface.Texts.Ye.Chapter09.Section03.RoundedLcpBudget

/-!
# Ye, Section 9.3.3: Executable rounded trajectories for encoded capped complementarity

For an encoded GLCP with an additional capped block, the affine chart is prepared from the
integer equations and the rounded rational trajectory of the potential-reduction algorithm of
§9.3 of [ye1997interior] is executed. The binary charge covers clearing the coefficients,
building the chart and every rounded step.
-/

open Matrix

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
  [DecidableEq m] [DecidableEq n] [DecidableEq d]

local notation "Rows" => m ⊕ Unit
local notation "Cols" => n ⊕ n ⊕ (d ⊕ Unit)

/-- The buffered trajectory on an encoded capped system, using its computed
chart and rational projected Newton directions. -/
def glcpNativeCappedRun (D : EncodedLinearProgram Rows Cols)
    (rows : List Rows) (hrows : ∀ i : Rows, i ∈ rows) (cols : List Cols)
    (hcompat : ∃ x, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ x =
      D.toIntegerLinearProgram.toLinearProgram.b)
    (w₀ : Cols → BinaryRational) (v : BinaryRational) (ε : ℚ) (k : ℕ) :
    Cols → BinaryRational :=
  let P := D.toIntegerLinearProgram
  let chart := listedIntegerAffineChart P.A P.b rows hrows hcompat cols
  let L := integerAffineMagnitudeExponent chart.denominator chart.origin chart.directions
  let H := ∑ i, (w₀ i).bitSize
  let J := 2 * v.bitSize + (2 * Fintype.card n + Fintype.card (d ⊕ Unit)) + 7
  glcpListedRoundedSolve rows cols (fun ij ↦ D.A ij.1 ij.2) v chart L H J ε w₀ k

/-- Prepare the affine chart and execute the buffered capped run, charging
for coefficient clearing, chart construction, and the rounded steps. -/
def glcpNativeCappedRunWithWork (D : EncodedLinearProgram Rows Cols)
    (rows : List Rows) (hrows : ∀ i : Rows, i ∈ rows) (cols : List Cols)
    (hcompat : ∃ x, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ x =
      D.toIntegerLinearProgram.toLinearProgram.b)
    (w₀ : Cols → BinaryRational) (v : BinaryRational) (ε : ℚ) (k : ℕ) :
    (Cols → BinaryRational) × ℕ :=
  let P := D.toIntegerLinearProgram
  let chart := listedIntegerAffineChart P.A P.b rows hrows hcompat cols
  let prep := listedIntegerAffineChartEntriesWithWork P.A P.b rows cols
  let L := integerAffineMagnitudeExponent chart.denominator chart.origin chart.directions
  let H := ∑ i, (w₀ i).bitSize
  let J := 2 * v.bitSize + (2 * Fintype.card n + Fintype.card (d ⊕ Unit)) + 7
  let run := glcpListedRoundedSolveWithWork rows cols (fun ij ↦ D.A ij.1 ij.2)
    v chart L H J ε w₀ k
  let S := Fintype.card Rows * Fintype.card Cols + Fintype.card Rows + Fintype.card Cols
  (run.1, (prep.2 + 1) * (16 * (S + 1) ^ 2) + run.2)

/-- Accounting for the affine chart and the active iterations preserves the
rational point selected by the capped run. -/
theorem glcpNativeCappedRunWithWork_result (D : EncodedLinearProgram Rows Cols)
    (rows : List Rows) (hrows : ∀ i : Rows, i ∈ rows) (cols : List Cols)
    (hcompat : ∃ x, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ x =
      D.toIntegerLinearProgram.toLinearProgram.b)
    (w₀ : Cols → BinaryRational) (v : BinaryRational) (ε : ℚ) (k : ℕ) :
    (glcpNativeCappedRunWithWork D rows hrows cols hcompat w₀ v ε k).1 =
      glcpNativeCappedRun D rows hrows cols hcompat w₀ v ε k := by
  unfold glcpNativeCappedRunWithWork glcpNativeCappedRun
  dsimp only
  exact glcpListedRoundedSolveWithWork_result _ _ _ _ _ _ _ _ _ _ _

/-- A uniform capped arithmetic budget using the dimension bound $D$ and
the natural stopping horizon $k$. -/
def glcpNativeCappedWorkBudget (D k : ℕ) : ℕ :=
  (48 * (D + 1) ^ 5 + 1) * (16 * (D ^ 2 + 2 * D + 1) ^ 2) +
    k * (47 * D ^ 3 + 256 * (D + 1) ^ 5)

/-- Both the listed chart work and the early-stopping loop have a uniform
polynomial charge in an upper bound on the dimensions and the horizon. -/
theorem glcpNativeCappedRunWithWork_operations_le (D : EncodedLinearProgram Rows Cols)
    (rows : List Rows) (hrows : ∀ i : Rows, i ∈ rows) (cols : List Cols)
    (hcompat : ∃ x, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ x =
      D.toIntegerLinearProgram.toLinearProgram.b)
    (w₀ : Cols → BinaryRational) (v : BinaryRational) (ε : ℚ) (k : ℕ)
    {B : ℕ} (hB : 1 ≤ B) (hr : rows.length ≤ B) (hc : cols.length ≤ B)
    (hRows : Fintype.card Rows ≤ B) (hCols : Fintype.card Cols ≤ B) :
    (glcpNativeCappedRunWithWork D rows hrows cols hcompat w₀ v ε k).2 ≤
      glcpNativeCappedWorkBudget B k := by
  let P := D.toIntegerLinearProgram
  let chart := listedIntegerAffineChart P.A P.b rows hrows hcompat cols
  let L := integerAffineMagnitudeExponent chart.denominator chart.origin chart.directions
  let H := ∑ i, (w₀ i).bitSize
  let J := 2 * v.bitSize + (2 * Fintype.card n + Fintype.card (d ⊕ Unit)) + 7
  have hp := listedIntegerAffineChartEntriesWithWork_le P.A P.b rows cols hr hc hRows hCols hB
  have hm : Fintype.card Rows ≤ rows.length := by
    classical
    have hFull : rows.toFinset = Finset.univ :=
      Finset.eq_univ_of_forall fun i ↦ List.mem_toFinset.mpr (hrows i)
    simpa only [hFull, Finset.card_univ] using (List.toFinset_card_le rows)
  have hd : 1 ≤ max rows.length (Fintype.card Cols) :=
    (Fintype.card_pos (α := Rows)).trans_le (hm.trans (Nat.le_max_left _ _))
  have hstep := glcpListedRoundedSolveWithWork_operations_le rows cols
    (fun ij ↦ D.A ij.1 ij.2) v chart L H J ε w₀ k hm hd
  have hmax : max rows.length (Fintype.card Cols) ≤ B := max_le hr hCols
  have hS : Fintype.card Rows * Fintype.card Cols + Fintype.card Rows + Fintype.card Cols + 1 ≤
      B ^ 2 + 2 * B + 1 := by
    rw [pow_two, two_mul]
    have hProd := Nat.mul_le_mul hRows hCols
    omega
  dsimp only [glcpNativeCappedRunWithWork, glcpNativeCappedWorkBudget]
  refine Nat.add_le_add (by gcongr) (hstep.trans ?_)
  gcongr

/-- Bounds on every operand needed for the chart's polynomial-size estimate. -/
private theorem glcpNativeChartWidth (D : EncodedLinearProgram Rows Cols)
    (rows : List Rows) (hrows : ∀ i : Rows, i ∈ rows) (cols : List Cols)
    (hcompat : ∃ x, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ x =
      D.toIntegerLinearProgram.toLinearProgram.b) :
    let P := D.toIntegerLinearProgram
    let chart := listedIntegerAffineChart P.A P.b rows hrows hcompat cols
    let W := P.bitSize + D.bitSize
    chart.magnitudeExponent ≤ listedIntegerAffineChartExponent
      (Fintype.card Rows) (Fintype.card Cols) W := by
  intro P chart W
  have hSparse : (∑ i, ∑ j, sparseIntegerWidth (P.A i j)) ≤ W :=
    (integerData_sparseWidth_le P).trans (Nat.le_add_right _ _)
  have hA (i j) : |(P.A i j : ℝ)| ≤ 2 ^ W :=
    (D.toIntegerLinearProgram_A_abs_le i j).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  have hb (i) : |(P.b i : ℝ)| ≤ 2 ^ W :=
    (D.toIntegerLinearProgram_b_abs_le i).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  obtain ⟨hD, ho, hV⟩ :=
    listedIntegerAffineChart_width P.A P.b rows hrows W hSparse hA hb hcompat cols
  exact chart.magnitudeExponent_le hD ho hV

/-- The native capped run reaches a certified point and retains it at every
horizon beyond the rounded potential bound. -/
theorem glcpNativeCappedRun_correct [Nonempty n]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ}
    (a : m × (n ⊕ n ⊕ d) → BinaryRational) (b : m → BinaryRational) (R : BinaryRational)
    (ha : ∀ i j, (a (i, j)).value = glcpPotentialConstraint A B C i j)
    (rows : List Rows) (hrows : ∀ i : Rows, i ∈ rows) (cols : List Cols)
    (w₀ : Cols → BinaryRational)
    (hp₀ : glcpInteriorStart (glcpSumCapBlock A) (glcpSumCapBlock B) (glcpSumCapFreeBlock C)
      (glcpSumCapRhs (fun i ↦ (b i).value) R.value) (glcpEncodedPoint w₀))
    (ε : ℚ) (hε : 0 < (ε : ℝ)) (v : BinaryRational)
    (hρ : (Fintype.card n : ℝ) < v.value)
    (hparam : let N : ℝ := 2 * Fintype.card n + Fintype.card (d ⊕ Unit)
      N + Real.sqrt N ≤ v.value * (ε : ℝ))
    (k : ℕ)
    (hk : glcpRoundedPotentialIterationBound (glcpEncodedPoint w₀)
      (v.value - Fintype.card n) R.value ε v.toRat ≤ k)
    (hcompat : ∃ x, (encodedGlcpSumCap a b R).toIntegerLinearProgram.toLinearProgram.A *ᵥ x =
      (encodedGlcpSumCap a b R).toIntegerLinearProgram.toLinearProgram.b) :
    let D := encodedGlcpSumCap a b R
    let P := D.toIntegerLinearProgram
    let w := glcpNativeCappedRun D rows hrows cols hcompat w₀ v ε k
    let p := glcpEncodedPoint w
    let gradient := glcpListedEncodedGradient rows (fun ij ↦ D.A ij.1 ij.2) v
    let L := listedIntegerAffineChartExponent (Fintype.card Rows) (Fintype.card Cols)
      (P.bitSize + D.bitSize)
    let H := ∑ i, (w₀ i).bitSize
    let J := 2 * v.bitSize + (2 * Fintype.card n + Fintype.card (d ⊕ Unit)) + 7
    glcpInteriorStart (glcpSumCapBlock A) (glcpSumCapBlock B) (glcpSumCapFreeBlock C)
      (glcpSumCapRhs (fun i ↦ (b i).value) R.value) p ∧
    glcpChartContinue ε w (gradient w) = false ∧
    (glcpObjective p < ε ∨
      ∃ (z : Rows → BinaryRational) (g : Cols → BinaryRational),
        (glcpListedEncodedProjection rows (fun ij ↦ D.A ij.1 ij.2) w v).1 = some (z, g) ∧
        IsApproxGlcpKKTPoint (glcpSumCapBlock A) (glcpSumCapBlock B) (glcpSumCapFreeBlock C)
          (glcpSumCapRhs (fun i ↦ (b i).value) R.value) p
          (fun i ↦ (glcpScaledEncodedMultiplier v w z i : ℝ)) ε) ∧
    (∀ i, (w i).bitSize ≤ glcpRoundedEntryWidth H L (Fintype.card Cols) H J R.bitSize k) ∧
    ∀ j ≤ k, ∀ i, (glcpNativeCappedRun D rows hrows cols hcompat w₀ v ε j i).bitSize ≤
      glcpRoundedEntryWidth H L (Fintype.card Cols) H J R.bitSize k := by
  intro D P w p gradient L H J
  let chart := listedIntegerAffineChart P.A P.b rows hrows hcompat cols
  let Ld := chart.magnitudeExponent
  let A₀ : Rows × Cols → BinaryRational := fun ij ↦ D.A ij.1 ij.2
  let ρ := v.value - Fintype.card n
  have hD : (D.commonDenominator : ℝ) ≠ 0 := by exact_mod_cast D.commonDenominator_pos.ne'
  have hA : P.A.map (Int.castRingHom ℝ) = (D.commonDenominator : ℝ) •
      glcpPotentialConstraint (glcpSumCapBlock A) (glcpSumCapBlock B) (glcpSumCapFreeBlock C) := by
    rw [← encodedGlcpSumCap_A a b R ha]
    exact D.toIntegerLinearProgram_A
  have hB : (fun i ↦ (P.b i : ℝ)) = (D.commonDenominator : ℝ) •
      glcpSumCapRhs (fun i ↦ (b i).value) R.value := by
    rw [← encodedGlcpSumCap_b a b R]
    exact D.toIntegerLinearProgram_b
  have hA₀ (i j) :
      (A₀ (i, j)).value = glcpPotentialConstraint
        (glcpSumCapBlock A) (glcpSumCapBlock B) (glcpSumCapFreeBlock C) i j :=
    congrFun (congrFun (encodedGlcpSumCap_A a b R ha) i) j
  have hpc (u) (hu : glcpInteriorStart (glcpSumCapBlock A) (glcpSumCapBlock B)
      (glcpSumCapFreeBlock C) (glcpSumCapRhs (fun i ↦ (b i).value) R.value) u) (i) :=
    (cappedGlcpCoordinate_le hu i).trans ((le_abs_self _).trans R.abs_value_le_pow)
  have hH (i) : (w₀ i).bitSize ≤ H :=
    Finset.single_le_sum (f := fun j ↦ (w₀ j).bitSize) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hFloor (i) : ((2 : ℝ) ^ H)⁻¹ ≤ (w₀ i).value := by
    have hpos : 0 < (w₀ i).value := by
      rw [← glcpEncodedPoint_coordinates]
      exact (glcpPotentialCoordinates_pos_iff _).2 hp₀.2 i
    exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hH i))).trans
      ((w₀ i).inv_pow_bitSize_le_value hpos)
  have hν : v.value = (Fintype.card n : ℝ) + ρ := by dsimp [ρ]; ring
  have hν₀ : 0 ≤ v.toRat := Rat.cast_nonneg.mp
    ((BinaryRational.toRat_cast v).symm ▸ (Nat.cast_nonneg _).trans hρ.le)
  have hJ : ((2 : ℝ) ^ J)⁻¹ ≤
      (glcpRelativeRoundingTolerance v.toRat (Fintype.card n) (Fintype.card (d ⊕ Unit)) : ℝ) :=
    glcpRelativeRoundingTolerance_ge_binary Fintype.card_pos hν₀ v
      (BinaryRational.toRat_cast v).symm
  obtain ⟨hDen, hOrigin, hDir⟩ := chart.magnitudeExponent_spec
  have hbound := glcpSumCap_freeBlockBound A B C (fun i ↦ (b i).value) R.value
  obtain ⟨j, hj, hstop, _, hfeas, hc, hsize, htrace⟩ :=
    glcpListedRoundedRun_stops rows hrows hD hA hB chart A₀ hA₀ (sub_pos.mpr hρ) ε hε v hν
      hparam w₀ hp₀ Ld H R.bitSize J H hDen hOrigin hDir hFloor hH hpc hJ hbound
  have hw : w = glcpListedRoundedRun rows A₀ v chart Ld H J ε w₀ j := by
    change glcpListedRoundedSolve rows cols A₀ v chart Ld H J ε w₀ k = _
    rw [glcpListedRoundedSolve_eq]
    exact glcpListedRoundedRun_stays_at_stop rows A₀ v chart Ld H J ε w₀ j k (hj.trans hk) hstop
  have hL : Ld ≤ L := glcpNativeChartWidth D rows hrows cols hcompat
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [p, hw] using hfeas
  · simpa only [hw] using hstop
  · simpa only [p, hw] using hc
  · intro i
    rw [hw]
    exact (hsize i).trans (by unfold glcpRoundedEntryWidth; gcongr; exact hj.trans hk)
  · intro t ht i
    change (glcpListedRoundedSolve rows cols A₀ v chart Ld H J ε w₀ t i).bitSize ≤ _
    rw [glcpListedRoundedSolve_eq]
    exact (htrace t i).trans (by unfold glcpRoundedEntryWidth; gcongr)

omit [DecidableEq n] [DecidableEq d] in
/-- The computable integer horizon bounds the potential budget for the
capped run with its standard rational choice of the potential weight. -/
theorem glcpNativeCappedBudget_ge [Nonempty n] (w₀ : Cols → BinaryRational)
    (hpos : ∀ i, 0 < (w₀ i).value) (R ε : BinaryRational) (hR : 1 ≤ R.value)
    (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1) :
    let N := 2 * Fintype.card n + Fintype.card (d ⊕ Unit)
    let H := ∑ i, (w₀ i).bitSize
    let v := glcpEncodedRoundingWeight N ε hε
    glcpRoundedPotentialIterationBound (glcpEncodedPoint w₀)
      (v.value - Fintype.card n) R.value ε.value v.toRat ≤
      encodedRoundedLcpBudget N H R.bitSize ε := by
  intro N H v
  let p := glcpEncodedPoint w₀
  let ν := v.toRat
  let V : ℝ := 2 * (N : ℝ) / ε.value
  let ρ := v.value - Fintype.card n
  let σ := V * ((N : ℝ) + 2 * H) + H
  have hνV : (ν : ℝ) = V := by
    rw [BinaryRational.toRat_cast]
    exact glcpEncodedRoundingWeight_value N ε hε
  have hv : v.value = V := (BinaryRational.toRat_cast v).symm.trans hνV
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hν : 0 ≤ ν := Rat.cast_nonneg.mp (hνV.symm ▸ hV)
  have hvρ : 0 ≤ ρ := by
    obtain ⟨_, _, h, _, _⟩ := glcpEncodedRoundingWeight_spec
      (Fintype.card n) (Fintype.card (d ⊕ Unit)) Fintype.card_pos ε hε hε₁
    change (Fintype.card n : ℝ) < ν at h
    change 0 ≤ v.value - (Fintype.card n : ℝ)
    rw [← BinaryRational.toRat_cast]
    exact sub_nonneg.mpr h.le
  have hρV : ρ ≤ V := by dsimp [ρ]; rw [hv]; exact sub_le_self _ (by positivity)
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  have hN (k : ℕ) (hk : k ≤ N) : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hnN : (Fintype.card n : ℝ) ≤ N := hN _ (by dsimp [N]; omega)
  have hdN : (Fintype.card (d ⊕ Unit) : ℝ) ≤ N := hN _ (by dsimp [N]; omega)
  have hVρ : (Fintype.card n : ℝ) + ρ = V := by dsimp [ρ]; rw [hv]; ring
  have hpot := glcpPotential_le_encoded_width w₀ (glcpEncodedPoint_coordinates w₀)
    (fun i ↦ by rw [glcpEncodedPoint_coordinates]; exact hpos i)
    (ρ := ρ) (hVρ.symm ▸ hV)
  have hstart : glcpPotential ρ p ≤ (Fintype.card n : ℝ) * Real.log (Fintype.card n) + σ := by
    change glcpPotential ρ p ≤ ((Fintype.card n : ℝ) + ρ) *
      ((Fintype.card n : ℝ) + 2 * (H : ℝ)) + H at hpot
    rw [hVρ] at hpot
    have hbar : V * ((Fintype.card n : ℝ) + 2 * (H : ℝ)) ≤ V * ((N : ℝ) + 2 * (H : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hnN]) hV
    have hlog : 0 ≤ Real.log (Fintype.card n : ℝ) := Real.log_nonneg (by
      exact_mod_cast (Nat.one_le_of_lt (Fintype.card_pos (α := n))))
    dsimp [σ]
    linarith only [hpot, hbar, mul_nonneg (Nat.cast_nonneg (Fintype.card n)) hlog]
  have hReal := glcpRoundedPotentialIterationBound_le hvρ hR hε hε₁ hσ hν hstart
  have hlogR : 0 ≤ Real.log R.value := Real.log_nonneg hR
  have hlogR' : Real.log R.value ≤ (R.bitSize : ℝ) := by
    have h := Real.log_le_log (zero_lt_one.trans_le hR)
      ((le_abs_self _).trans R.abs_value_le_pow)
    rw [Real.log_pow] at h
    have h2 : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg R.bitSize))
  have hlogε : 0 ≤ Real.log (1 / ε.value) := Real.log_nonneg ((one_le_div hε).2 hε₁)
  have hlogε' : Real.log (1 / ε.value) ≤ 1 / ε.value :=
    (Real.log_le_sub_one_of_pos (one_div_pos.mpr hε)).trans (sub_le_self _ zero_le_one)
  have h₁ := mul_le_mul hdN hlogR' hlogR (Nat.cast_nonneg N)
  have h₂ := mul_le_mul hρV hlogε' hlogε hV
  have hinner : σ + (Fintype.card (d ⊕ Unit) : ℝ) * Real.log R.value +
      ρ * Real.log (1 / ε.value) ≤ σ + (N : ℝ) * R.bitSize + V / ε.value := by
    rw [mul_one_div] at h₂
    linarith only [h₁, h₂]
  rw [hνV] at hReal
  have houter := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 8 * (V + 2) by positivity)
  exact Nat.cast_le.mp ((hReal.trans (add_le_add_right houter 2)).trans
    (encodedRoundedLcpBudget_ge N H R.bitSize hε))

/-- Run the capped solver with rational potential weight and integer fuel
computed directly from the encoded start, cap, and accuracy. -/
def glcpNativeCappedSolve (D : EncodedLinearProgram Rows Cols)
    (rows : List Rows) (hrows : ∀ i : Rows, i ∈ rows) (cols : List Cols)
    (hcompat : ∃ x, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ x =
      D.toIntegerLinearProgram.toLinearProgram.b)
    (w₀ : Cols → BinaryRational) (R ε : BinaryRational) (hε : 0 < ε.value) :
    Cols → BinaryRational :=
  let N := 2 * Fintype.card n + Fintype.card (d ⊕ Unit)
  let H := ∑ i, (w₀ i).bitSize
  let v := glcpEncodedRoundingWeight N ε hε
  glcpNativeCappedRun D rows hrows cols hcompat w₀ v ε.toRat
    (encodedRoundedLcpBudget N H R.bitSize ε)

/-- The capped solve with a natural horizon and a charge for constructing
the weight and the horizon from the encoded start and accuracy. -/
def glcpNativeCappedSolveWithWork (D : EncodedLinearProgram Rows Cols)
    (rows : List Rows) (hrows : ∀ i : Rows, i ∈ rows) (cols : List Cols)
    (hcompat : ∃ x, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ x =
      D.toIntegerLinearProgram.toLinearProgram.b)
    (w₀ : Cols → BinaryRational) (R ε : BinaryRational) (hε : 0 < ε.value) :
    (Cols → BinaryRational) × ℕ :=
  let N := 2 * Fintype.card n + Fintype.card (d ⊕ Unit)
  let H := ∑ i, (w₀ i).bitSize
  let v := glcpEncodedRoundingWeight N ε hε
  let solve := glcpNativeCappedRunWithWork D rows hrows cols hcompat w₀ v ε.toRat
    (encodedRoundedLcpBudget N H R.bitSize ε)
  (solve.1, solve.2 + 16 * (N + 1))

/-- The arithmetic charge preserves the point returned at the natural horizon. -/
theorem glcpNativeCappedSolveWithWork_result (D : EncodedLinearProgram Rows Cols)
    (rows : List Rows) (hrows : ∀ i : Rows, i ∈ rows) (cols : List Cols)
    (hcompat : ∃ x, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ x =
      D.toIntegerLinearProgram.toLinearProgram.b)
    (w₀ : Cols → BinaryRational) (R ε : BinaryRational) (hε : 0 < ε.value) :
    (glcpNativeCappedSolveWithWork D rows hrows cols hcompat w₀ R ε hε).1 =
      glcpNativeCappedSolve D rows hrows cols hcompat w₀ R ε hε :=
  glcpNativeCappedRunWithWork_result _ _ _ _ _ _ _ _ _

/-- The natural-horizon solver charges its chart and visited rounded iterates,
with the supplied upper bound on the number of steps. -/
theorem glcpNativeCappedSolveWithWork_operations_le (D : EncodedLinearProgram Rows Cols)
    (rows : List Rows) (hrows : ∀ i : Rows, i ∈ rows) (cols : List Cols)
    (hcompat : ∃ x, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ x =
      D.toIntegerLinearProgram.toLinearProgram.b)
    (w₀ : Cols → BinaryRational) (R ε : BinaryRational) (hε : 0 < ε.value)
    {W K : ℕ} (hW : 1 ≤ W) (hr : rows.length ≤ W) (hc : cols.length ≤ W)
    (hRows : Fintype.card Rows ≤ W) (hCols : Fintype.card Cols ≤ W)
    (hK : encodedRoundedLcpBudget (Fintype.card Cols) (∑ i, (w₀ i).bitSize) R.bitSize ε ≤ K) :
    (glcpNativeCappedSolveWithWork D rows hrows cols hcompat w₀ R ε hε).2 ≤
      glcpNativeCappedWorkBudget W K + 16 * (W + 1) := by
  have hN : 2 * Fintype.card n + Fintype.card (d ⊕ Unit) = Fintype.card Cols := by
    simp only [Fintype.card_sum]
    omega
  unfold glcpNativeCappedSolveWithWork
  dsimp only
  rw [hN]
  refine Nat.add_le_add ((glcpNativeCappedRunWithWork_operations_le D rows hrows cols hcompat
    w₀ _ _ _ hW hr hc hRows hCols).trans ?_) (by gcongr)
  unfold glcpNativeCappedWorkBudget
  gcongr

/-- Bound the encoded output width using an a priori coefficient width for
the capped problem and the start width, weight width, and horizon. -/
def glcpNativeCappedOutputWidth (M N B H J R K : ℕ) : ℕ :=
  let Z := (M * N + M + N) * (B + 1) + B
  let L := listedIntegerAffineChartExponent M N Z
  glcpRoundedEntryWidth H L N H J R K

/-- Independent dimension, input, and horizon bounds can be substituted
into the native capped output estimate. -/
theorem glcpNativeCappedOutputWidth_mono {M N B H J R K M' N' B' H' J' R' K' : ℕ}
    (hM : M ≤ M') (hN : N ≤ N') (hB : B ≤ B') (hH : H ≤ H') (hJ : J ≤ J')
    (hR : R ≤ R') (hK : K ≤ K') :
    glcpNativeCappedOutputWidth M N B H J R K ≤
      glcpNativeCappedOutputWidth M' N' B' H' J' R' K' := by
  dsimp only [glcpNativeCappedOutputWidth, glcpRoundedEntryWidth, listedIntegerAffineChartExponent,
    rationalGramProjectionWidth]
  gcongr

/-- A common exponent for the exact chart and the projection, norm, trial,
and reconstruction operands through the specified capped horizon. -/
def glcpNativeCappedOperandBudget (D B H V R K : ℕ) : ℕ :=
  let W := (D ^ 2 + 2 * D) * (B + 1) + B
  let L := listedIntegerAffineChartExponent D D W
  let J := 2 * V + D + 7
  let X := glcpRoundedEntryWidth H L D H J R K
  let G := 2 * glcpListedProjectedGradientWidth D D D B X V + 3
  let Y := 2 * glcpEncodedTrialWidth D X G V + 3
  let p := D + L + (H + 2 * K + 1) + J
  let U := listedProjectionGramWidth D (B + X) (glcpListedScaledGradientWidth D X V)
  let E := rationalEliminationOperationWidth D D (U + listedIntegerAffineGramWidth D W)
  B + W + L + J + X + G + V + R + K + Y + p + D + E

set_option maxHeartbeats 650000 in
-- The nested Gram and normalization bounds expand into one monotonicity proof.
/-- Independent upper bounds on the capped widths and horizon
can be substituted in the operand estimate. -/
theorem glcpNativeCappedOperandBudget_mono {D B H V R K B' H' V' R' K' : ℕ}
    (hB : B ≤ B') (hH : H ≤ H') (hV : V ≤ V') (hR : R ≤ R') (hK : K ≤ K') :
    glcpNativeCappedOperandBudget D B H V R K ≤ glcpNativeCappedOperandBudget D B' H' V' R' K' := by
  dsimp only [glcpNativeCappedOperandBudget, listedIntegerAffineChartExponent,
    rationalGramProjectionWidth, glcpRoundedEntryWidth, glcpListedProjectedGradientWidth,
    glcpListedScaledGradientWidth, listedProjectionGramWidth, rationalEliminationSolutionWidth,
    glcpEncodedTrialWidth, listedIntegerAffineGramWidth, rationalEliminationOperationWidth,
    rationalEliminationStageWidth]
  gcongr

/-- The Gram solve and dyadic reconstruction on any capped iterate up to
the horizon fit the native capped operand budget. -/
theorem glcpNativeCappedOperandBudget_covers {D M N P B H V R K : ℕ}
    (hM : M ≤ D) (hN : N ≤ D) (hP : P ≤ D) :
    let W := (M * N + M + N) * (B + 1) + B
    let L := listedIntegerAffineChartExponent M N W
    let J := 2 * V + N + 7
    let X := glcpNativeCappedOutputWidth M N B H J R K
    let G := 2 * glcpListedProjectedGradientWidth M N P B X V + 3
    let Y := 2 * glcpEncodedTrialWidth N X G V + 3
    let p := N + L + (H + 2 * K + 1) + J
    let U := listedProjectionGramWidth N (B + X) (glcpListedScaledGradientWidth P X V)
    let A := rationalEliminationOperationWidth M M (listedIntegerAffineGramWidth N W)
    let E := rationalEliminationOperationWidth M M U
    max A (max E (L + Y + p + N)) ≤ glcpNativeCappedOperandBudget D B H V R K := by
  intro W L J X G Y p U A E
  let W' := (D ^ 2 + 2 * D) * (B + 1) + B
  let L' := listedIntegerAffineChartExponent D D W'
  let J' := 2 * V + D + 7
  let X' := glcpRoundedEntryWidth H L' D H J' R K
  let G' := 2 * glcpListedProjectedGradientWidth D D D B X' V + 3
  let Y' := 2 * glcpEncodedTrialWidth D X' G' V + 3
  let p' := D + L' + (H + 2 * K + 1) + J'
  let U' := listedProjectionGramWidth D (B + X') (glcpListedScaledGradientWidth D X' V)
  let E' := rationalEliminationOperationWidth D D (U' + listedIntegerAffineGramWidth D W')
  have hW : W ≤ W' := by
    have hs : M * N + M + N ≤ D ^ 2 + 2 * D := by
      rw [pow_two, two_mul]
      have hp := Nat.mul_le_mul hM hN
      omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_right (B + 1) hs) B
  have hL : L ≤ L' := by
    dsimp only [L, L', listedIntegerAffineChartExponent, rationalGramProjectionWidth]
    gcongr
  have hJ : J ≤ J' := by dsimp only [J, J']; omega
  have hX : X ≤ X' := by
    change glcpRoundedEntryWidth H L N H J R K ≤ _
    dsimp only [X', glcpRoundedEntryWidth]
    gcongr
  have hG : G ≤ G' := by
    dsimp only [G, G', glcpListedProjectedGradientWidth, glcpListedScaledGradientWidth,
      listedProjectionGramWidth, rationalEliminationSolutionWidth]
    gcongr
  have hY : Y ≤ Y' := by dsimp only [Y, Y', glcpEncodedTrialWidth]; gcongr
  have hp : p ≤ p' := by dsimp only [p, p']; omega
  have hU : U ≤ U' := by
    dsimp only [U, U', listedProjectionGramWidth, glcpListedScaledGradientWidth]
    gcongr
  have hA : A ≤ E' := by
    have h : listedIntegerAffineGramWidth N W ≤ U' + listedIntegerAffineGramWidth D W' := by
      refine le_trans ?_ (Nat.le_add_left _ _)
      dsimp only [listedIntegerAffineGramWidth]
      gcongr
    dsimp only [A, E', rationalEliminationOperationWidth, rationalEliminationStageWidth,
      rationalEliminationSolutionWidth]
    gcongr
  have hE : E ≤ E' := by
    have h := hU.trans (Nat.le_add_right U' (listedIntegerAffineGramWidth D W'))
    dsimp only [E, E', rationalEliminationOperationWidth, rationalEliminationStageWidth,
      rationalEliminationSolutionWidth]
    gcongr
  have hBudget : E' ≤ glcpNativeCappedOperandBudget D B H V R K := by
    change E' ≤ B + W' + L' + J' + X' + G' + V + R + K + Y' + p' + D + E'
    omega
  have hGrid : L + Y + p + N ≤ glcpNativeCappedOperandBudget D B H V R K := by
    change _ ≤ B + W' + L' + J' + X' + G' + V + R + K + Y' + p' + D + E'
    omega
  exact max_le (hA.trans hBudget) (max_le (hE.trans hBudget) hGrid)

/-- The computable horizon supplies a feasible rounded point and either
a small gap or the actual capped rational KKT multiplier. The returned
coordinates have polynomial binary width. -/
theorem glcpNativeCappedSolve_correct [Nonempty n] {A B : Matrix m n ℝ} {C : Matrix m d ℝ}
    (a : m × (n ⊕ n ⊕ d) → BinaryRational) (b : m → BinaryRational) (R : BinaryRational)
    (ha : ∀ i j, (a (i, j)).value = glcpPotentialConstraint A B C i j)
    (rows : List Rows) (hrows : ∀ i : Rows, i ∈ rows) (cols : List Cols)
    (w₀ : Cols → BinaryRational)
    (hp₀ : glcpInteriorStart (glcpSumCapBlock A) (glcpSumCapBlock B) (glcpSumCapFreeBlock C)
      (glcpSumCapRhs (fun i ↦ (b i).value) R.value) (glcpEncodedPoint w₀))
    (Rone : 1 ≤ R.value) (ε : BinaryRational) (hε : 0 < ε.value) (hε₁ : ε.value ≤ 1)
    (hcompat : ∃ x, (encodedGlcpSumCap a b R).toIntegerLinearProgram.toLinearProgram.A *ᵥ x =
      (encodedGlcpSumCap a b R).toIntegerLinearProgram.toLinearProgram.b) :
    let D := encodedGlcpSumCap a b R
    let w := glcpNativeCappedSolve D rows hrows cols hcompat w₀ R ε hε
    let p := glcpEncodedPoint w
    let N := 2 * Fintype.card n + Fintype.card (d ⊕ Unit)
    let H := ∑ i, (w₀ i).bitSize
    let J := 2 * (glcpEncodedRoundingWeight N ε hε).bitSize + N + 7
    let K := encodedRoundedLcpBudget N H R.bitSize ε
    glcpInteriorStart (glcpSumCapBlock A) (glcpSumCapBlock B) (glcpSumCapFreeBlock C)
      (glcpSumCapRhs (fun i ↦ (b i).value) R.value) p ∧
    (glcpObjective p < ε.value ∨ ∃ π : Rows → ℚ,
      IsApproxGlcpKKTPoint (glcpSumCapBlock A) (glcpSumCapBlock B) (glcpSumCapFreeBlock C)
        (glcpSumCapRhs (fun i ↦ (b i).value) R.value) p (fun i ↦ (π i : ℝ)) ε.value) ∧
    ∀ i, (w i).bitSize ≤ glcpNativeCappedOutputWidth (Fintype.card Rows) (Fintype.card Cols)
      D.bitSize H J R.bitSize K := by
  intro D w p N H J k
  let v := glcpEncodedRoundingWeight N ε hε
  obtain ⟨_, _, hρ, hparam, _⟩ := glcpEncodedRoundingWeight_spec (Fintype.card n)
    (Fintype.card (d ⊕ Unit)) Fintype.card_pos ε hε hε₁
  have hρ' : (Fintype.card n : ℝ) < v.value := by
    change (Fintype.card n : ℝ) < (v.toRat : ℝ) at hρ
    rwa [BinaryRational.toRat_cast] at hρ
  have hparam' : let N : ℝ := 2 * Fintype.card n + Fintype.card (d ⊕ Unit)
      N + Real.sqrt N ≤ v.value * (ε.toRat : ℝ) := by
    rw [BinaryRational.toRat_cast]
    change (2 * (Fintype.card n : ℝ) + Fintype.card (d ⊕ Unit)) +
      Real.sqrt (2 * (Fintype.card n : ℝ) + Fintype.card (d ⊕ Unit)) ≤
        (v.toRat : ℝ) * ε.value at hparam
    rwa [BinaryRational.toRat_cast] at hparam
  have hk := glcpNativeCappedBudget_ge w₀ (fun i ↦ by
    rw [← glcpEncodedPoint_coordinates]
    exact (glcpPotentialCoordinates_pos_iff _).2 hp₀.2 i)
    R ε Rone hε hε₁
  have hk' : glcpRoundedPotentialIterationBound (glcpEncodedPoint w₀)
      (v.value - Fintype.card n) R.value (ε.toRat : ℝ) v.toRat ≤ k := by
    rw [BinaryRational.toRat_cast]
    exact hk
  have he : 0 < (ε.toRat : ℝ) := by simpa only [BinaryRational.toRat_cast] using hε
  obtain ⟨hf, _, hs, hw, _⟩ := glcpNativeCappedRun_correct a b R ha rows hrows cols w₀ hp₀
    ε.toRat he v hρ' hparam' k hk' hcompat
  refine ⟨hf, hs.imp ?_ ?_, ?_⟩
  · intro hg
    simpa only [p, w, glcpNativeCappedSolve, BinaryRational.toRat_cast] using hg
  · rintro ⟨z, _, _, hπ⟩
    exact ⟨_, by simpa only [p, w, glcpNativeCappedSolve, BinaryRational.toRat_cast] using hπ⟩
  · intro i
    have hZ := D.toIntegerLinearProgram_bitSize_le
    refine (hw i).trans ?_
    dsimp only [glcpNativeCappedOutputWidth, glcpRoundedEntryWidth, H, J, v, N, D,
      listedIntegerAffineChartExponent, rationalGramProjectionWidth] at hZ ⊢
    gcongr

end Ye
