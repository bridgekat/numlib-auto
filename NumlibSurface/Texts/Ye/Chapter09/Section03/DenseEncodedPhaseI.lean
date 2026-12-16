/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedPhaseIOracle
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedPhaseICertificate
import NumlibSurface.Texts.Ye.Chapter09.Section03.IntegerOptimalPhaseIQuery

/-!
# Ye, Section 9.3.3: Counted Phase I on encoded affine constraints

The dense LP run performs the capped coordinate optimizations and recovers
an original normalized Farkas multiplier on the infeasible branch. The
real-arithmetic count covers the LP runs, basis recovery, and averaging.
-/

open Matrix Set

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private theorem encodedDenseOptimalBasicQuery_infeasible [Nonempty n]
    (D : EncodedLinearProgram m n) (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hfeas : ¬ D.toLinearProgram.primalFeasible.Nonempty) :
    (encodedDenseOptimalBasicQuery D).1 = none ∧
    (encodedDenseOptimalBasicQuery D).2 ≤
      denseOptimalBasicQueryOperationsBound (Fintype.card m) (Fintype.card n) D.bitSize := by
  let I := D.toIntegerLinearProgram
  let P := I.toLinearProgram
  let k := homogeneousIntegerIterationBudget I
  obtain ⟨q, hq, hstrict, hcost⟩ := theorem_5_10_integer_dense I
    (D.toIntegerLinearProgram_rowIndependent hA)
  have ht : ¬ 0 < q.tau := fun ht ↦ hfeas ⟨_, D.toIntegerLinearProgram_primalOptimal ▸
    (homogeneousSelfDual_recover hstrict.1 hstrict.2.1 ht).1 |>.1⟩
  have hout : encodedDenseOptimalBasicQuery D =
      (none, (homogeneousDenseExactRun P k).operations + 1) := by
    unfold encodedDenseOptimalBasicQuery
    change (match (homogeneousDenseExactRun P k).solution with | none => _ | some _ => _) = _
    rw [hq]
    simp only [ite_eq_right ht, P, k, I]
  rw [hout]
  refine ⟨rfl, ?_⟩
  dsimp only [denseOptimalBasicQueryOperationsBound]
  have hK := D.homogeneousIntegerIterationBudget_le
  have hn : 1 ≤ (Fintype.card n + 1)^3 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 17250 * (Fintype.card n + 1)^3 * (k + 1) + 1 := Nat.add_le_add_right hcost 1
    _ ≤ (17250 + 8) * (Fintype.card n + 1)^3 * (k + 1) := by
      rw [Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add_left
        (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 8) (by omega)) (Nat.succ_pos k)) _
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.add_le_add_right hK 1)).trans (Nat.le_add_right _ _)

/-- Run the integerized LP and normalize its multiplier using the original
right-hand side whenever the pairing is positive. -/
noncomputable def encodedDensePrimalFarkasQuery (D : EncodedLinearProgram m n) :
    Option (m → ℝ) × ℕ :=
  let I := D.toIntegerLinearProgram
  let run := homogeneousDenseExactRun I.toLinearProgram (homogeneousIntegerIterationBudget I)
  match run.solution with
  | none => (none, run.operations)
  | some q =>
    let β := D.toLinearProgram.b ⬝ᵥ q.y
    if 0 < β then (some (β⁻¹ • q.y), run.operations + (3 * Fintype.card m + 2))
    else (none, run.operations + (2 * Fintype.card m + 1))

/-- In an infeasible system with no improving recession direction, the actual
integerized run returns a normalized real Farkas certificate. -/
theorem encodedDensePrimalFarkasQuery_infeasible [Nonempty n]
    (D : EncodedLinearProgram m n) (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hinf : ¬ D.toLinearProgram.primalFeasible.Nonempty)
    (hray : ∀ d, D.toLinearProgram.A *ᵥ d = 0 → 0 ≤ d →
      0 ≤ D.toLinearProgram.c ⬝ᵥ d) :
    ∃ y : m → ℝ,
      (encodedDensePrimalFarkasQuery D).1 = some y ∧
      D.toLinearProgram.Aᵀ *ᵥ y ≤ 0 ∧ D.toLinearProgram.b ⬝ᵥ y = 1 ∧
      (encodedDensePrimalFarkasQuery D).2 ≤
        denseOptimalBasicQueryOperationsBound (Fintype.card m) (Fintype.card n) D.bitSize := by
  let I := D.toIntegerLinearProgram
  let P := I.toLinearProgram
  let k := homogeneousIntegerIterationBudget I
  have hrow := D.toIntegerLinearProgram_rowIndependent hA
  obtain ⟨q, hq, hcost, hout⟩ := corollary_5_11_integer_dense I hrow
  let γ := (D.commonDenominator : ℝ)
  have hγ : 0 < γ := by
    change 0 < (D.commonDenominator : ℝ)
    exact_mod_cast D.commonDenominator_pos
  obtain ⟨hyA, hyb⟩ : P.Aᵀ *ᵥ q.y ≤ 0 ∧ 0 < P.b ⬝ᵥ q.y := by
    rcases hout with ⟨_, hx, _⟩ | hy | ⟨hdA, hd₀, hdC⟩
    · exact (hinf ⟨_, D.toIntegerLinearProgram_primalFeasible ▸ hx.1⟩).elim
    · exact hy
    · have heq : γ • (D.toLinearProgram.A *ᵥ q.x) = 0 := by
        change D.toIntegerLinearProgram.toLinearProgram.A *ᵥ q.x = 0 at hdA
        rwa [D.toIntegerLinearProgram_A, smul_mulVec] at hdA
      have hd : D.toLinearProgram.A *ᵥ q.x = 0 := (smul_eq_zero.1 heq).resolve_left hγ.ne'
      change D.toIntegerLinearProgram.toLinearProgram.c ⬝ᵥ q.x < 0 at hdC
      rw [D.toIntegerLinearProgram_c, smul_dotProduct, smul_eq_mul] at hdC
      exact (hdC.not_ge (mul_nonneg hγ.le (hray _ hd hd₀))).elim
  have hAq : D.toLinearProgram.Aᵀ *ᵥ q.y ≤ 0 := by
    change D.toIntegerLinearProgram.toLinearProgram.Aᵀ *ᵥ q.y ≤ 0 at hyA
    rw [D.toIntegerLinearProgram_A, transpose_smul, smul_mulVec] at hyA
    intro j
    exact nonpos_of_mul_nonpos_right (hyA j) hγ
  have hbq : 0 < D.toLinearProgram.b ⬝ᵥ q.y := by
    change 0 < D.toIntegerLinearProgram.toLinearProgram.b ⬝ᵥ q.y at hyb
    rw [D.toIntegerLinearProgram_b, smul_dotProduct, smul_eq_mul] at hyb
    exact pos_of_mul_pos_right hyb hγ.le
  let y := (D.toLinearProgram.b ⬝ᵥ q.y)⁻¹ • q.y
  have hy : encodedDensePrimalFarkasQuery D =
      (some y, (homogeneousDenseExactRun P k).operations + (3 * Fintype.card m + 2)) := by
    unfold encodedDensePrimalFarkasQuery
    change (match (homogeneousDenseExactRun P k).solution with | none => _ | some _ => _) = _
    rw [hq]
    simp only [ite_eq_left hbq, y, P, k, I]
  refine ⟨y, congrArg Prod.fst hy, ?_, ?_, ?_⟩
  · dsimp only [y]
    rw [mulVec_smul]
    exact fun j ↦ mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hbq.le) (hAq j)
  · dsimp only [y]
    rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hbq.ne']
  · rw [hy]
    have hm : Fintype.card m ≤ Fintype.card n := by
      simpa [Module.finrank_pi_fintype] using hrow.fintype_card_le_finrank
    have hk := D.homogeneousIntegerIterationBudget_le
    dsimp only [denseOptimalBasicQueryOperationsBound]
    calc
      _ ≤ (homogeneousDenseExactRun P k).operations + 8 * (Fintype.card n + 1) := by omega
      _ ≤ 17258 * (Fintype.card n + 1)^3 * (k + 1) := hcost
      _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.add_le_add_right hk 1)).trans (Nat.le_add_right _ _)

private noncomputable def encodedDensePhaseIProbe (D : EncodedLinearProgram m n) (i : n ⊕ Unit) :
    Option (Finset (n ⊕ Unit) × (n ⊕ Unit → ℝ)) × ℕ :=
  encodedDenseOptimalBasicQuery (D.phaseICoordinateQuery i)

/-- Phase I probes first maximize the cap slack. A successful first probe is
reused in the average of the optimal basic points for all capped coordinates.
An unsuccessful first probe requests a Farkas multiplier for the original system. -/
noncomputable def encodedDensePhaseI (D : EncodedLinearProgram m n) :
    Option ((n ⊕ Unit → ℝ) ⊕ (m → ℝ)) × ℕ :=
  let first := encodedDensePhaseIProbe D (Sum.inr ())
  match first.1 with
  | none =>
    let q := encodedDensePrimalFarkasQuery D
    (q.1.map Sum.inr, first.2 + q.2)
  | some _ =>
    let N := Fintype.card (n ⊕ Unit)
    let e := Fintype.equivFin (n ⊕ Unit)
    let table := List.Vector.ofFn fun j ↦
      if e.symm j = Sum.inr () then first else encodedDensePhaseIProbe D (e.symm j)
    let lookup := fun j ↦ table.get (e j)
    let avg := fun i ↦ ((N : ℝ)⁻¹) * ∑ j, (((lookup j).1.map Prod.snd).getD 0) i
    (some (Sum.inl avg), (∑ j, (lookup j).2) + (N ^ 2 + N + 1))

/-- Uniform polynomial charge for one capped coordinate probe. -/
def EncodedLinearProgram.densePhaseIProbeOperationsBound (D : EncodedLinearProgram m n) : ℕ :=
  denseOptimalBasicQueryOperationsBound (Fintype.card m + 1) (Fintype.card n + 1)
    (D.bitSize + 3 * Fintype.card m + 7 * Fintype.card n + 2 * D.sumCapExponent + 15)

private theorem encodedDensePhaseIProbe_operations_of_width (D : EncodedLinearProgram m n)
    (i : n ⊕ Unit) (h : (encodedDensePhaseIProbe D i).2 ≤
      denseOptimalBasicQueryOperationsBound (Fintype.card (m ⊕ Unit)) (Fintype.card (n ⊕ Unit))
        (D.phaseICoordinateQuery i).bitSize) :
    (encodedDensePhaseIProbe D i).2 ≤ D.densePhaseIProbeOperationsBound := by
  apply h.trans
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, D.phaseICoordinateQuery_bitSize]
  exact denseOptimalBasicQueryOperationsBound_mono _ _ D.phaseICapped_bitSize_le

private theorem encodedDensePhaseIProbe_feasible (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hfeas : D.toLinearProgram.primalFeasible.Nonempty) (i : n ⊕ Unit) :
    ∃ B : Finset (n ⊕ Unit), ∃ x : n ⊕ Unit → ℝ,
      (encodedDensePhaseIProbe D i).1 = some (B, x) ∧
      D.phaseICapped.toLinearProgram.IsBasicFeasible (B : Set (n ⊕ Unit)) x ∧
      (∀ w ∈ D.phaseICapped.toLinearProgram.primalFeasible, w i ≤ x i) ∧
      (encodedDensePhaseIProbe D i).2 ≤ D.densePhaseIProbeOperationsBound := by
  let P := D.phaseICoordinateQuery i
  obtain ⟨B, x, hx, hmax⟩ := D.phaseICapped_exists_basic_coordinateMax hA hfeas i
  have hopt : x ∈ P.toLinearProgram.primalOptimal := by
    refine ⟨hx.2.1, ?_⟩
    intro w hw
    change P.toLinearProgram.primalObjective x ≤ P.toLinearProgram.primalObjective w
    rw [D.phaseICoordinateQuery_objective, D.phaseICoordinateQuery_objective, neg_le_neg_iff]
    exact hmax w hw
  obtain ⟨B', y, he, hy, hyOpt, _, hcost⟩ := encodedDenseOptimalBasicQuery_correct P
    (D.phaseICapped_surjective hA) ⟨x, hopt⟩
  refine ⟨B', y, he, hy, fun w hw ↦ ?_, encodedDensePhaseIProbe_operations_of_width D i hcost⟩
  have hh : P.toLinearProgram.primalObjective y ≤ P.toLinearProgram.primalObjective w :=
    hyOpt.2 hw
  rw [D.phaseICoordinateQuery_objective, D.phaseICoordinateQuery_objective, neg_le_neg_iff] at hh
  exact hh

/-- The feasible Phase I branch produces a maximum-support capped point with
positive cap slack and polynomial-width rational coordinates. The arithmetic
bound charges the actual coordinate queries and their averaging. -/
theorem encodedDensePhaseI_feasible (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hfeas : D.toLinearProgram.primalFeasible.Nonempty) :
    ∃ a : n ⊕ Unit → BinaryRational,
      let v := fun i ↦ (a i).value
      let N := Fintype.card (n ⊕ Unit)
      (encodedDensePhaseI D).1 = some (Sum.inl v) ∧
      v ∈ D.phaseICapped.toLinearProgram.primalFeasible ∧
      0 < v (Sum.inr ()) ∧
      (∀ i : n, v (Sum.inl i) = 0 ↔ ∀ u ∈ D.toLinearProgram.primalFeasible, u i = 0) ∧
      (∀ i, (a i).bitSize ≤ D.phaseIStartWidth) ∧
      (encodedDensePhaseI D).2 ≤ N * D.densePhaseIProbeOperationsBound + (N ^ 2 + N + 1) := by
  let N := Fintype.card (n ⊕ Unit)
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from Fintype.card_pos)
  choose B x hx hb hmax hwork using encodedDensePhaseIProbe_feasible D hA hfeas
  have hrep (i : n ⊕ Unit) := BinaryRational.exists_positive_commonDenominator
    (D.phaseICapped.basicPrimal_commonDenominator ⟨(hb i).1, (hb i).2.1.1, (hb i).2.2⟩)
  obtain ⟨a, ha⟩ := exists_encodedAverage hrep
  let v := fun i ↦ (a i).value
  have hsum : ∑ _i : n ⊕ Unit, (N : ℝ)⁻¹ = 1 := by
    simp [show (N : ℝ) ≠ 0 from hN.ne', ← show N = Fintype.card (n ⊕ Unit) from rfl]
  have hmean : v = ∑ i : n ⊕ Unit, (N : ℝ)⁻¹ • x i := by
    ext j
    simpa only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      using (ha j).1
  have hv : v ∈ D.phaseICapped.toLinearProgram.primalFeasible := by
    rw [hmean]
    exact D.phaseICapped.toLinearProgram.polyhedral_primalFeasible.convex.sum_mem
      (fun _ _ ↦ inv_nonneg.mpr hN.le) hsum (fun i _ ↦ (hb i).2.1)
  have hpos (i : n ⊕ Unit) {w : n ⊕ Unit → ℝ}
      (hw : w ∈ D.phaseICapped.toLinearProgram.primalFeasible) (hi : 0 < w i) : 0 < v i := by
    change 0 < (a i).value
    rw [(ha i).1]
    exact mul_pos (inv_pos.mpr hN) (Finset.sum_pos'
      (fun j _ ↦ (hb j).2.1.2 i) ⟨i, Finset.mem_univ _, hi.trans_le (hmax i w hw)⟩)
  obtain ⟨w, hw, hws⟩ := D.phaseICapped_has_positiveSlack hA hfeas
  let runs := encodedDensePhaseIProbe D
  have hbatch (i : n ⊕ Unit) :
      (if i = Sum.inr () then runs (Sum.inr ()) else runs i) = runs i := by
    split
    · rename_i h
      rw [h]
    · rfl
  have hout : encodedDensePhaseI D =
      (some (Sum.inl v), (∑ i, (runs i).2) + (N ^ 2 + N + 1)) := by
    change (match (runs (Sum.inr ())).1 with | none => _ | some _ => _) = _
    rw [hx]
    simp only [List.Vector.get_ofFn, Equiv.symm_apply_apply]
    change (some (Sum.inl (fun i ↦ ((N : ℝ)⁻¹) *
        ∑ j, (((if j = Sum.inr () then runs (Sum.inr ()) else runs j).1.map Prod.snd).getD 0) i)),
        (∑ j, (if j = Sum.inr () then runs (Sum.inr ()) else runs j).2) + (N ^ 2 + N + 1)) = _
    simp only [hbatch, Prod.mk.injEq, Option.some.injEq, Sum.inl.injEq, and_true]
    funext j
    have hrun : ∀ i, (runs i).1 = some (B i, x i) := hx
    simp_rw [hrun, Option.map_some, Option.getD_some]
    exact (ha j).1.symm
  refine ⟨a, congrArg Prod.fst hout, hv, hpos _ hw hws, ?_, fun i ↦ ?_, ?_⟩
  · intro i
    constructor
    · intro hi u hu
      by_contra hn
      obtain ⟨z, hz, hzi⟩ := D.phaseICapped_exists_pos_of_feasible_pos hA hu
        (lt_of_le_of_ne (hu.2 i) (Ne.symm hn))
      exact (hpos (Sum.inl i) hz hzi).ne' hi
    · intro hh
      exact hh _ ((D.mem_phaseICapped_iff v).1 hv).1
  · refine (ha i).2.trans ?_
    have hsize := D.phaseICapped_bitSize_le
    unfold EncodedLinearProgram.phaseIStartWidth
    simp only [Fintype.card_sum, Fintype.card_unit]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left
      (Fintype.card n + 1) (by omega))) 3
  · rw [hout]
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _i : n ⊕ Unit, D.densePhaseIProbeOperationsBound :=
        Finset.sum_le_sum fun i _ ↦ hwork i
      _ = _ := by simp

/-- The infeasible Phase I branch computes an original normalized Farkas
multiplier. The charge covers only the first capped query and the original query. -/
theorem encodedDensePhaseI_infeasible [Nonempty n] (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hfeas : ¬ D.toLinearProgram.primalFeasible.Nonempty)
    (hray : ∀ d, D.toLinearProgram.A *ᵥ d = 0 → 0 ≤ d →
      0 ≤ D.toLinearProgram.c ⬝ᵥ d) :
    ∃ y : m → ℝ,
      (encodedDensePhaseI D).1 = some (Sum.inr y) ∧
      D.toLinearProgram.Aᵀ *ᵥ y ≤ 0 ∧ D.toLinearProgram.b ⬝ᵥ y = 1 ∧
      (encodedDensePhaseI D).2 ≤ D.densePhaseIProbeOperationsBound +
        denseOptimalBasicQueryOperationsBound (Fintype.card m) (Fintype.card n) D.bitSize := by
  let P := D.phaseICoordinateQuery (Sum.inr ())
  have hp : ¬ P.toLinearProgram.primalFeasible.Nonempty := by
    rintro ⟨w, hw⟩
    exact hfeas ⟨_, ((D.mem_phaseICapped_iff w).1 hw).1⟩
  obtain ⟨hprobe, hcost⟩ := encodedDenseOptimalBasicQuery_infeasible P
    (D.phaseICapped_surjective hA) hp
  obtain ⟨y, hy, hyA, hyb, hyCost⟩ := encodedDensePrimalFarkasQuery_infeasible D hA hfeas hray
  let first := encodedDensePhaseIProbe D (Sum.inr ())
  have hout : encodedDensePhaseI D =
      (some (Sum.inr y), first.2 + (encodedDensePrimalFarkasQuery D).2) := by
    change (match first.1 with | none => _ | some _ => _) = _
    rw [show first.1 = none from hprobe]
    change ((encodedDensePrimalFarkasQuery D).1.map Sum.inr, _) = _
    rw [hy, Option.map_some]
  exact ⟨y, congrArg Prod.fst hout, hyA, hyb, by
    rw [hout]
    exact Nat.add_le_add (encodedDensePhaseIProbe_operations_of_width D _ hcost) hyCost⟩

/-- The counted Phase I procedure for encoded affine LCP feasibility. -/
noncomputable def encodedDenseLcpPhaseI (M : n → n → BinaryRational)
    (q : n → BinaryRational) : Option (((n ⊕ n) ⊕ Unit → ℝ) ⊕ (n → ℝ)) × ℕ :=
  encodedDensePhaseI (encodedLcpPhaseIProgram M q)

/-- On feasible affine LCP constraints, the actual Phase I output is an
encoded capped maximum-support point with positive cap slack. Its positive
coordinates are exactly those attained as positive by any feasible pair. -/
theorem encodedDenseLcpPhaseI_feasible (M : n → n → BinaryRational) (q : n → BinaryRational)
    (hf : ∃ x s,
      LinearComplementarityFeasible (fun i j ↦ (M i j).value) (fun i ↦ (q i).value) x s) :
    let D := encodedLcpPhaseIProgram M q
    let N := Fintype.card ((n ⊕ n) ⊕ Unit)
    ∃ a : (n ⊕ n) ⊕ Unit → BinaryRational,
      let v := fun i ↦ (a i).value
      let x : n → ℝ := fun i ↦ v (Sum.inl (Sum.inl i))
      let s : n → ℝ := fun i ↦ v (Sum.inl (Sum.inr i))
      (encodedDenseLcpPhaseI M q).1 = some (Sum.inl v) ∧
      LinearComplementarityFeasible (fun i j ↦ (M i j).value) (fun i ↦ (q i).value) x s ∧
      0 < v (Sum.inr ()) ∧ (∑ i, x i) + (∑ i, s i) + v (Sum.inr ()) = D.phaseICap ∧
      (∀ i, x i = 0 →
        ∀ x' s', LinearComplementarityFeasible (fun i j ↦ (M i j).value) (fun i ↦ (q i).value)
          x' s' → x' i = 0) ∧
      (∀ i, s i = 0 →
        ∀ x' s', LinearComplementarityFeasible (fun i j ↦ (M i j).value) (fun i ↦ (q i).value)
          x' s' → s' i = 0) ∧
      (∀ i, (a i).bitSize ≤ D.phaseIStartWidth) ∧
      (encodedDenseLcpPhaseI M q).2 ≤
        N * D.densePhaseIProbeOperationsBound + (N ^ 2 + N + 1) := by
  let D := encodedLcpPhaseIProgram M q
  obtain ⟨x, s, hxs⟩ := hf
  have hfeas : D.toLinearProgram.primalFeasible.Nonempty :=
    ⟨Sum.elim x s, (mem_encodedLcpPhaseIProgram_iff M q _).2 hxs⟩
  obtain ⟨a, ha, hv, hs, hsupport, hsize, hcost⟩ :=
    encodedDensePhaseI_feasible D (encodedLcpPhaseIProgram_surjective M q) hfeas
  have hc := (D.mem_phaseICapped_iff _).1 hv
  refine ⟨a, ha, (mem_encodedLcpPhaseIProgram_iff M q _).1 hc.1, hs, ?_, ?_, ?_, hsize, hcost⟩
  · simpa only [Fintype.sum_sum_type, Function.comp_apply] using hc.2.2
  · intro i hi x' s' h
    exact (hsupport (Sum.inl i)).1 hi (Sum.elim x' s')
      ((mem_encodedLcpPhaseIProgram_iff M q _).2 h)
  · intro i hi x' s' h
    exact (hsupport (Sum.inr i)).1 hi (Sum.elim x' s')
      ((mem_encodedLcpPhaseIProgram_iff M q _).2 h)

/-- On infeasible affine LCP constraints, Phase I returns a real normalized
LCP separator. A normalized rational separator also exists with an explicit
polynomial-width bound. -/
theorem encodedDenseLcpPhaseI_infeasible (M : n → n → BinaryRational)
    (q : n → BinaryRational)
    (hinf : ¬∃ x s, LinearComplementarityFeasible (Matrix.of fun i j ↦ (M i j).value)
      (fun i ↦ (q i).value) x s) :
    let D := encodedLcpPhaseIProgram M q
    let N := Fintype.card n
    ∃ y : n → ℝ,
      (encodedDenseLcpPhaseI M q).1 = some (Sum.inr y) ∧
      0 ≤ y ∧ (Matrix.of fun i j ↦ (M i j).value)ᵀ *ᵥ y ≤ 0 ∧
      (fun i ↦ (q i).value) ⬝ᵥ y = -1 ∧
      (encodedDenseLcpPhaseI M q).2 ≤ D.densePhaseIProbeOperationsBound +
        denseOptimalBasicQueryOperationsBound N (N + N) D.bitSize ∧
      ∃ a : n → BinaryRational,
        let z := fun i ↦ (a i).value
        0 ≤ z ∧ (Matrix.of fun i j ↦ (M i j).value)ᵀ *ᵥ z ≤ 0 ∧
        (fun i ↦ (q i).value) ⬝ᵥ z = -1 ∧
        ∀ i, (a i).bitSize ≤ 2 * ((N + N + 1) ^ 2 +
          ((N + N + 1) * (2 * N + (N + N)) + (N + N + 1) + (2 * N + (N + N))) *
            (D.bitSize + 3) + 1) + 3 := by
  let D := encodedLcpPhaseIProgram M q
  have hD : ¬ D.toLinearProgram.primalFeasible.Nonempty := by
    rintro ⟨v, hv⟩
    exact hinf ⟨_, _, (mem_encodedLcpPhaseIProgram_iff M q v).1 hv⟩
  have hn : Nonempty n := by
    rcases isEmpty_or_nonempty n with h | h
    · exact (hinf ⟨0, 0, funext fun i ↦ (h.false i).elim, le_rfl, le_rfl⟩).elim
    · exact h
  have hc : D.toLinearProgram.c = 0 := by
    ext j
    simp only [D, encodedLcpPhaseIProgram, EncodedLinearProgram.toLinearProgram,
      BinaryRational.value, Pi.zero_apply]
    change ((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 0
    norm_num
  obtain ⟨y, hret, hy, hb, hcost⟩ := encodedDensePhaseI_infeasible D
    (encodedLcpPhaseIProgram_surjective M q) hD (fun d _ _ ↦ by simp [hc])
  rw [show D.toLinearProgram.A = fromCols (Matrix.of fun i j ↦ (M i j).value) (-1)
    from (encodedLcpPhaseIProgram_eq M q).1, transpose_fromCols, fromRows_mulVec] at hy
  rw [show D.toLinearProgram.b = -(fun i ↦ (q i).value) from
    (encodedLcpPhaseIProgram_eq M q).2, neg_dotProduct, neg_eq_iff_eq_neg] at hb
  refine ⟨y, hret, ?_, fun i ↦ hy (Sum.inl i), hb, ?_,
    exists_encodedLcpPhaseIInfeasibilityCertificate M q hinf⟩
  · intro i
    have h := hy (Sum.inr i)
    change ((-1 : Matrix n n ℝ)ᵀ *ᵥ y) i ≤ 0 at h
    rw [transpose_neg, transpose_one, neg_mulVec, one_mulVec] at h
    exact neg_nonpos.mp h
  · simpa only [encodedDenseLcpPhaseI, Fintype.card_sum] using hcost

end Ye
