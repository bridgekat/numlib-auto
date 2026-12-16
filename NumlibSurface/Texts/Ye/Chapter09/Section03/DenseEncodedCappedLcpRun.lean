/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseEncodedPhaseI
import NumlibSurface.Texts.Ye.Chapter09.Section03.DenseGlcpRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedPhaseIFaceStart
import NumlibSurface.Texts.Ye.Chapter09.Section03.RowSufficient

/-!
# Ye, Section 9.3.3: End-to-end real-arithmetic LCP approximation

The algorithm computes its Phase I start or separating multiplier. In the
feasible case, it runs the counted projected method on the capped face
and returns the lifted point. A natural upper bound on the reciprocal
accuracy determines the fuel from the data widths.

The operation bound is in exact real arithmetic after encoded input
preparation. The lifted point has an absolute gap or a relative
stationarity guarantee. The original multiplier in the relative branch
has an existence guarantee from the stationarity transfer.
-/

open Matrix

namespace Ye

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The probe budget for the capped face, in terms of the allocated
coordinate, start-width, log-cap, and reciprocal-tolerance bounds. -/
def encodedCappedLcpProbeBudget (N S L t : ℕ) : ℕ :=
  let V := 2 * N * t
  3 + 4 * V ^ 2 * t + 4 * V * (V * (N + 2 * S) + S + N * L)

private theorem encodedCappedLcpProbeBudget_sufficient
    {i j : Type*} [Fintype i] [Fintype j] [Nonempty i] {z : GlcpPotentialPoint i j}
    (a : i ⊕ i ⊕ j → BinaryRational) (ha : ∀ k, glcpPotentialCoordinates z k = (a k).value)
    (hpos : ∀ k, 0 < glcpPotentialCoordinates z k) {R ε : ℝ} (hR : 1 ≤ R)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) {N S L t : ℕ}
    (hN : 2 * Fintype.card i + Fintype.card j ≤ N)
    (hS : (∑ k, (a k).bitSize) ≤ S) (hL : Real.log R ≤ (L : ℝ)) (ht : 1 / ε ≤ (t : ℝ)) :
    let K : ℝ := 2 * Fintype.card i + Fintype.card j
    let ρ := (K + Real.sqrt K) / ε - Fintype.card i
    glcpPotentialIterationBound z ρ R ε < encodedCappedLcpProbeBudget N S L t := by
  let K : ℝ := 2 * Fintype.card i + Fintype.card j
  let ρ := (K + Real.sqrt K) / ε - Fintype.card i
  let V := 2 * (N : ℝ) * (1 / ε)
  let W := 2 * (N : ℝ) * (t : ℝ)
  have hV : V ≤ W := mul_le_mul_of_nonneg_left ht (by positivity)
  have hV₀ : 0 ≤ V := by dsimp [V]; positivity
  have hW₀ : 0 ≤ W := hV₀.trans hV
  have hbudget := glcpPotentialIterationBound_le_of_encodedCappedStart a ha hpos hR hε hε₁ hN hS hL
  have hterm₁ : 4 * V ^ 2 * (1 / ε) ≤ 4 * W ^ 2 * (t : ℝ) := by gcongr
  have hterm₂ : 4 * V * (V * ((N : ℝ) + 2 * S) + S + N * L) ≤
      4 * W * (W * ((N : ℝ) + 2 * S) + S + N * L) := by gcongr
  have hb : (glcpPotentialIterationBound z ρ R ε : ℝ) <
      (encodedCappedLcpProbeBudget N S L t : ℝ) := by
    dsimp only [encodedCappedLcpProbeBudget]
    push_cast
    change _ < 3 + 4 * W ^ 2 * (t : ℝ) + 4 * W * (W * ((N : ℝ) + 2 * S) + S + N * L)
    change (glcpPotentialIterationBound z ρ R ε : ℝ) ≤
      2 + 4 * V ^ 2 * (1 / ε) + 4 * V * (V * ((N : ℝ) + 2 * S) + S + N * L) at hbudget
    linarith only [hterm₁, hterm₂, hbudget]
  change glcpPotentialIterationBound z ρ R ε < encodedCappedLcpProbeBudget N S L t
  exact_mod_cast hb

private noncomputable def pointOfCappedLcp (v : (n ⊕ n) ⊕ Unit → ℝ) :
    GlcpPotentialPoint n PEmpty.{1} :=
  lcpPotentialPoint ((fun i ↦ v (Sum.inl (Sum.inl i))), fun i ↦ v (Sum.inl (Sum.inr i)))

open Classical in
private noncomputable def encodedDenseCappedLcpFace (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational) (ε : ℝ) (t : ℕ) (v : (n ⊕ n) ⊕ Unit → ℝ) :
    Option (GlcpPotentialPoint n PEmpty.{1}) × ℕ :=
  let p := pointOfCappedLcp v
  let N := 2 * Fintype.card n + 1
  let prep := 20 * N
  if Fintype.card (GlcpPhaseIPaired p) = 0 then (some p, prep)
  else
    let M := Matrix.of fun i j ↦ (M₀ i j).value
    let C : Matrix n PEmpty.{1} ℝ := 0
    let D := encodedLcpPhaseIProgram M₀ q₀
    let R := D.phaseICap
    let fuel := encodedCappedLcpProbeBudget N (N * D.phaseIStartWidth) (D.sumCapExponent + 1) t
    let A' := glcpPhaseIPairedMatrix p M
    let B' := glcpPhaseIPairedMatrix p (-1 : Matrix n n ℝ)
    let C' := glcpPhaseIFreeMatrix p M (-1) C
    let z := glcpSumCapLift R (glcpPhaseIFaceRestrict p p)
    let K : ℝ := 2 * Fintype.card (GlcpPhaseIPaired p) + Fintype.card (GlcpPhaseIFree p ⊕ Unit)
    let ρ := (K + Real.sqrt K) / ε - Fintype.card (GlcpPhaseIPaired p)
    let run := glcpDenseStationarityRun (glcpSumCapBlock A') (glcpSumCapBlock B')
      (glcpSumCapFreeBlock C') ρ ε fuel z
    (run.1.map fun u ↦ glcpPhaseIFaceRecover p (glcpSumCapDrop u), prep + run.2)

/-- The counted encoded LCP run either returns a lifted point after Phase I
and capped-face optimization, or returns the original Farkas multiplier. -/
noncomputable def encodedDenseCappedLcpRun (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational) (ε : ℝ) (t : ℕ) :
    Option (GlcpPotentialPoint n PEmpty.{1} ⊕ (n → ℝ)) × ℕ :=
  let phaseI := encodedDenseLcpPhaseI M₀ q₀
  match phaseI.1 with
  | none => (none, phaseI.2)
  | some (.inr y) => (some (.inr y), phaseI.2)
  | some (.inl v) =>
    let phaseII := encodedDenseCappedLcpFace M₀ q₀ ε t v
    (phaseII.1.map Sum.inl, phaseI.2 + phaseII.2)

open Classical in
private theorem encodedDenseCappedLcpFace_correct (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational) (a : (n ⊕ n) ⊕ Unit → BinaryRational) {ε : ℝ} {t : ℕ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (ht : 1 / ε ≤ (t : ℝ))
    (ha : LinearComplementarityFeasible (Matrix.of fun i j ↦ (M₀ i j).value)
      (fun i ↦ (q₀ i).value) (fun i ↦ (a (Sum.inl (Sum.inl i))).value)
      (fun i ↦ (a (Sum.inl (Sum.inr i))).value))
    (hs : 0 < (a (Sum.inr ())).value)
    (he : (∑ i, (a (Sum.inl (Sum.inl i))).value) + (∑ i, (a (Sum.inl (Sum.inr i))).value) +
      (a (Sum.inr ())).value = (encodedLcpPhaseIProgram M₀ q₀).phaseICap)
    (hxM : ∀ i, (a (Sum.inl (Sum.inl i))).value = 0 →
      ∀ x s, LinearComplementarityFeasible (Matrix.of fun i j ↦ (M₀ i j).value)
        (fun i ↦ (q₀ i).value) x s → x i = 0)
    (hsM : ∀ i, (a (Sum.inl (Sum.inr i))).value = 0 →
      ∀ x s, LinearComplementarityFeasible (Matrix.of fun i j ↦ (M₀ i j).value)
        (fun i ↦ (q₀ i).value) x s → s i = 0)
    (hwidth : ∀ i, (a i).bitSize ≤ (encodedLcpPhaseIProgram M₀ q₀).phaseIStartWidth) :
    let v := fun i ↦ (a i).value
    let M := Matrix.of fun i j ↦ (M₀ i j).value
    let q := fun i ↦ (q₀ i).value
    let C : Matrix n PEmpty.{1} ℝ := 0
    let D := encodedLcpPhaseIProgram M₀ q₀
    let N := 2 * Fintype.card n + 1
    let fuel := encodedCappedLcpProbeBudget N (N * D.phaseIStartWidth) (D.sumCapExponent + 1) t
    ∃ u, (encodedDenseCappedLcpFace M₀ q₀ ε t v).1 = some u ∧
      u ∈ glcpFeasible M (-1) C (-q) ∧
      (glcpObjective u < ε ∨ ∃ π, IsApproxGlcpKKTPoint M (-1) C (-q) u π ε) ∧
      (encodedDenseCappedLcpFace M₀ q₀ ε t v).2 ≤ 20 * N + fuel * (60 * N ^ 3) := by
  let v := fun i ↦ (a i).value
  let p := pointOfCappedLcp v
  let M := Matrix.of fun i j ↦ (M₀ i j).value
  let q := fun i ↦ (q₀ i).value
  let C : Matrix n PEmpty.{1} ℝ := 0
  let D := encodedLcpPhaseIProgram M₀ q₀
  let N := 2 * Fintype.card n + 1
  let L := D.sumCapExponent + 1
  let R := D.phaseICap
  let fuel := encodedCappedLcpProbeBudget N (N * D.phaseIStartWidth) L t
  obtain ⟨hp, hmax, hdom, hstart, g, hg, hsize⟩ :=
    encodedLcpPhaseIFaceStart_of_encodedPoint M₀ q₀ a ha hs he hxM hsM hwidth
  have hp' : p ∈ glcpFeasible M (-1) C (-q) := hp
  have hmax' : ∀ i, glcpPotentialCoordinates p i = 0 →
      ∀ w ∈ glcpFeasible M (-1) C (-q), glcpPotentialCoordinates w i = 0 := hmax
  by_cases hpair : Fintype.card (GlcpPhaseIPaired p) = 0
  · have : IsEmpty (GlcpPhaseIPaired p) := Fintype.card_eq_zero_iff.1 hpair
    have heq := glcpPhaseIFace_objective p (glcpPhaseIFaceRestrict p p)
    rw [glcpPhaseIFaceRecover_restrict hp' hmax' hp'] at heq
    have hzero : glcpObjective p = 0 := by simpa [glcpObjective, dotProduct] using heq
    have hout : encodedDenseCappedLcpFace M₀ q₀ ε t v = (some p, 20 * N) := by
      unfold encodedDenseCappedLcpFace
      dsimp only
      rw [ite_eq_left hpair]
    refine ⟨p, congrArg Prod.fst hout, hp', Or.inl (by rwa [hzero]), ?_⟩
    rw [hout]
    exact Nat.le_add_right _ _
  · have : Nonempty (GlcpPhaseIPaired p) := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hpair)
    let A' := glcpPhaseIPairedMatrix p M
    let B' := glcpPhaseIPairedMatrix p (-1 : Matrix n n ℝ)
    let C' := glcpPhaseIFreeMatrix p M (-1) C
    let z := glcpSumCapLift R (glcpPhaseIFaceRestrict p p)
    let K : ℝ := 2 * Fintype.card (GlcpPhaseIPaired p) + Fintype.card (GlcpPhaseIFree p ⊕ Unit)
    let ρ := (K + Real.sqrt K) / ε - Fintype.card (GlcpPhaseIPaired p)
    let U := glcpSumCapBlock A'
    let W := glcpSumCapBlock B'
    let T := glcpSumCapFreeBlock C'
    let run := glcpDenseStationarityRun U W T ρ ε fuel z
    have hparam : (Fintype.card (GlcpPhaseIPaired p) : ℝ) + ρ = (K + Real.sqrt K) / ε := by
      dsimp [ρ]; ring
    have hR : 1 ≤ R := by
      dsimp [R, EncodedLinearProgram.phaseICap]
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ D.sumCapExponent by positivity]
    have hRlog : Real.log R ≤ (L : ℝ) := by
      have hr : R ≤ (2 : ℝ) ^ L := by
        dsimp [L, R, EncodedLinearProgram.phaseICap]
        rw [pow_succ]
        linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ D.sumCapExponent from one_le_pow₀ (by norm_num)]
      have hh := Real.log_le_log (zero_lt_one.trans_le hR) hr
      rw [Real.log_pow] at hh
      have h2 : Real.log (2 : ℝ) ≤ 1 := by
        have hh₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith only [hh₂]
      exact hh.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h2)
    have hI : glcpInteriorStart U W T (glcpSumCapRhs (-q) R) z := hstart
    have hB := glcpSumCap_freeBlockBound A' B' C' (-q) R
    have hcard := encodedLcpPhaseIFace_card_le p
    have hfuel : glcpPotentialIterationBound z ρ R ε < fuel :=
      encodedCappedLcpProbeBudget_sufficient (i := GlcpPhaseIPaired p)
        g hg ((glcpPotentialCoordinates_pos_iff _).2 hI.2) hR hε hε₁ hcard hsize hRlog ht
    obtain ⟨k, _, hk, hfeas, hstop, _⟩ := glcpDenseStationarityRun_stops hI hB hε hε₁ hparam hfuel
    let w := glcpPotentialIterate U W T z ρ k
    let u := glcpPhaseIFaceRecover p (glcpSumCapDrop w)
    have hw : glcpSumCapDrop w ∈ glcpFeasible A' B' C' (-q) :=
      (glcpSumCap_feasible_iff A' B' C' (-q) R w).1 hfeas.1 |>.1
    have hout : encodedDenseCappedLcpFace M₀ q₀ ε t v = (some u, 20 * N + run.2) := by
      unfold encodedDenseCappedLcpFace
      dsimp only
      rw [ite_eq_right hpair]
      change (run.1.map _, _) = _
      rw [show run.1 = some w from hk, Option.map_some]
    refine ⟨u, congrArg Prod.fst hout, (glcpPhaseIFace_feasible_iff p M (-1) C (-q) _).1 hw, ?_, ?_⟩
    · rcases hstop with hgap | hcert
      · exact Or.inl ((glcpPhaseIFace_objective p (glcpSumCapDrop w)).symm ▸ hgap)
      · obtain ⟨π, hπ⟩ := glcpSumCap_drop_approxKKT hdom hcert
        exact Or.inr (glcpPhaseIFace_recover_approxKKT hp' hmax' hπ)
    · rw [hout]
      let D' := max (Fintype.card (n ⊕ Unit))
        (Fintype.card (GlcpPhaseIPaired p ⊕ GlcpPhaseIPaired p ⊕ (GlcpPhaseIFree p ⊕ Unit)))
      have hD'₀ : 1 ≤ D' := (show 1 ≤ Fintype.card (n ⊕ Unit) by simp).trans (le_max_left _ _)
      have hD' : D' ≤ N := by
        apply max_le
        · simp only [N, Fintype.card_sum, Fintype.card_unit]
          omega
        · simp only [Fintype.card_sum, Fintype.card_unit] at hcard ⊢
          dsimp [N]
          omega
      have hcost := glcpDenseStationarityRun_operations_le U W T ρ ε fuel z hD'₀
      apply Nat.add_le_add_left
      refine hcost.trans ?_
      change fuel * (60 * D' ^ 3) ≤ fuel * (60 * N ^ 3)
      gcongr

/-- **Corollary 9.25** of [ye1997interior], real-arithmetic approximation.
The actual encoded LCP run returns a feasible point satisfying either the
absolute gap test or the relative stationarity guarantee. The count is
polynomial in the encoded data widths and the reciprocal accuracy bound.
For row-sufficient matrices, exact stationarity gives an LCP solution. -/
theorem corollary_9_25_encoded_arithmetic (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational) {ε : ℝ} {t : ℕ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (ht : 1 / ε ≤ (t : ℝ))
    (hf : ∃ x s, LinearComplementarityFeasible (Matrix.of fun i j ↦ (M₀ i j).value)
      (fun i ↦ (q₀ i).value) x s) :
    let M := Matrix.of fun i j ↦ (M₀ i j).value
    let q := fun i ↦ (q₀ i).value
    let C : Matrix n PEmpty.{1} ℝ := 0
    let D := encodedLcpPhaseIProgram M₀ q₀
    let N := 2 * Fintype.card n + 1
    let fuel := encodedCappedLcpProbeBudget N (N * D.phaseIStartWidth) (D.sumCapExponent + 1) t
    let out := encodedDenseCappedLcpRun M₀ q₀ ε t
    ∃ u, out.1 = some (Sum.inl u) ∧ u ∈ glcpFeasible M (-1) C (-q) ∧
      (glcpObjective u < ε ∨ ∃ π, IsApproxGlcpKKTPoint M (-1) C (-q) u π ε) ∧
      (out.2 ≤ N * D.densePhaseIProbeOperationsBound + (N ^ 2 + N + 1) + 20 * N +
        fuel * (60 * N ^ 3)) ∧
      (IsRowSufficient M → ∀ π, IsGlcpKKTPoint M (-1) C (-q) u π →
        LinearComplementaritySolution M q u.1 u.2.1) := by
  obtain ⟨a, hret, hfeas, hs, he, hxM, hsM, hwidth, hcount⟩ :=
    encodedDenseLcpPhaseI_feasible M₀ q₀ hf
  obtain ⟨u, hu, huF, huK, huCount⟩ :=
    encodedDenseCappedLcpFace_correct M₀ q₀ a hε hε₁ ht hfeas hs he hxM hsM hwidth
  let v := fun i ↦ (a i).value
  have hout : encodedDenseCappedLcpRun M₀ q₀ ε t =
      (some (Sum.inl u),
        (encodedDenseLcpPhaseI M₀ q₀).2 + (encodedDenseCappedLcpFace M₀ q₀ ε t v).2) := by
    unfold encodedDenseCappedLcpRun
    dsimp only
    rw [hret]
    change ((encodedDenseCappedLcpFace M₀ q₀ ε t v).1.map Sum.inl, _) = _
    rw [hu, Option.map_some]
  refine ⟨u, congrArg Prod.fst hout, huF, huK, ?_, fun hM _ hK ↦ corollary_9_25_exact hM hK⟩
  rw [hout]
  simp only [Fintype.card_sum, Fintype.card_unit] at hcount
  rw [← two_mul] at hcount
  exact (Nat.add_le_add hcount huCount).trans_eq (Nat.add_assoc _ _ _).symm

/-- Infeasible affine input terminates in Phase I with the original
normalized LCP separator and the two-query work bound. -/
theorem encodedDenseCappedLcpRun_infeasible (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational) (ε : ℝ) (t : ℕ)
    (hinf : ¬∃ x s, LinearComplementarityFeasible (Matrix.of fun i j ↦ (M₀ i j).value)
      (fun i ↦ (q₀ i).value) x s) :
    let D := encodedLcpPhaseIProgram M₀ q₀
    let N := Fintype.card n
    ∃ y : n → ℝ,
      (encodedDenseCappedLcpRun M₀ q₀ ε t).1 = some (Sum.inr y) ∧
      0 ≤ y ∧ (Matrix.of fun i j ↦ (M₀ i j).value)ᵀ *ᵥ y ≤ 0 ∧
      (fun i ↦ (q₀ i).value) ⬝ᵥ y = -1 ∧
      (encodedDenseCappedLcpRun M₀ q₀ ε t).2 ≤ D.densePhaseIProbeOperationsBound +
        denseOptimalBasicQueryOperationsBound N (N + N) D.bitSize := by
  obtain ⟨y, hy, hy0, hMy, hqy, hcost, _⟩ := encodedDenseLcpPhaseI_infeasible M₀ q₀ hinf
  have hout : encodedDenseCappedLcpRun M₀ q₀ ε t =
      (some (Sum.inr y), (encodedDenseLcpPhaseI M₀ q₀).2) := by
    simp [encodedDenseCappedLcpRun, hy]
  exact ⟨y, congrArg Prod.fst hout, hy0, hMy, hqy, by rwa [hout]⟩

/-- The original rational coefficients and right-hand side supply the
input width; adjoining the slack block and the zero objective adds only
constant-width entries. -/
theorem encodedLcpPhaseIProgram_bitSize (M₀ : n → n → BinaryRational)
    (q₀ : n → BinaryRational) :
    (encodedLcpPhaseIProgram M₀ q₀).bitSize =
      (∑ i, ∑ j, (M₀ i j).bitSize) + (∑ i, (q₀ i).bitSize) +
        3 * Fintype.card n ^ 2 + 6 * Fintype.card n := by
  let D := encodedLcpPhaseIProgram M₀ q₀
  have hA (i j : n) : (D.A i (Sum.inl j)).bitSize = (M₀ i j).bitSize := rfl
  have hA' (i j : n) : (D.A i (Sum.inr j)).bitSize = 3 := by
    by_cases h : i = j <;> simp [D, encodedLcpPhaseIProgram, h] <;> rfl
  have hb (i : n) : (D.b i).bitSize = (q₀ i).bitSize := by
    change ((-(q₀ i).numerator).natAbs.log2 + 1) + ((q₀ i).denominator.log2 + 1) + 1 = _
    rw [Int.natAbs_neg]
    rfl
  have hc (i : n ⊕ n) : (D.c i).bitSize = 3 := rfl
  change D.bitSize = _
  unfold EncodedLinearProgram.bitSize
  simp only [Fintype.sum_sum_type, hA, hA', hb, hc, Finset.sum_const, Finset.card_univ,
    Nat.nsmul_eq_mul, Finset.sum_add_distrib, Fintype.card_sum]
  ring

end Ye
