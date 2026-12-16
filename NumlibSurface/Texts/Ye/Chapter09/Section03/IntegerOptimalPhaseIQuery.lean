/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.BasicOptimalPurification

/-!
# Ye, Section 9.3.3: An exact basic optimizer for encoded LP queries

On an encoded LP with a primal optimum and independent constraint rows,
integer exact termination followed by support purification gives a basic
optimum with a counted real-arithmetic budget.
-/

open Matrix Set

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The stopping budget for the integerized query is bounded in terms
of the original rational input width. -/
theorem EncodedLinearProgram.homogeneousIntegerIterationBudget_le (D : EncodedLinearProgram m n) :
    homogeneousIntegerIterationBudget D.toIntegerLinearProgram ≤
      60 * (Fintype.card n + 1) *
        ((Fintype.card m * Fintype.card n + Fintype.card m + Fintype.card n) *
          (D.bitSize + 1) + 1) := by
  let N := Fintype.card n + 1
  let L := (Fintype.card m * Fintype.card n + Fintype.card m + Fintype.card n) * (D.bitSize + 1)
  have hn : (1 : ℝ) ≤ N := by
    dsimp [N]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card n)]
  have hL : (D.toIntegerLinearProgram.bitSize : ℝ) ≤ L := by
    exact_mod_cast D.toIntegerLinearProgram_bitSize_le
  have hs : Real.sqrt (N : ℝ) ≤ N :=
    (Real.sqrt_le_iff).2 ⟨by linarith, le_self_pow₀ hn (by norm_num)⟩
  dsimp only [homogeneousIntegerIterationBudget]
  have he : 60 * Real.sqrt ((Fintype.card n : ℝ) + 1) * ((D.toIntegerLinearProgram.bitSize : ℝ)+1) ≤
      ((60 * N * (L + 1) : ℕ) : ℝ) := by
    rw [show ((Fintype.card n : ℝ) + 1) = (N : ℝ) by simp [N]]
    push_cast
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) (by linarith) (by positivity)
      (by positivity)
  exact (Nat.ceil_mono he).trans_eq (Nat.ceil_natCast _)

/-- A surjective encoded equality system has independent rows after
clearing denominators. -/
theorem EncodedLinearProgram.toIntegerLinearProgram_rowIndependent (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin) :
    LinearIndependent ℝ D.toIntegerLinearProgram.toLinearProgram.A := by
  have hsurj := D.toIntegerLinearProgram_surjective_iff.2 hA
  have hr := Matrix.mulVec_surjective_iff_rank_eq_card.1
    (show Function.Surjective D.toIntegerLinearProgram.toLinearProgram.A.mulVec from hsurj)
  rw [Matrix.rank_eq_finrank_span_row] at hr
  exact linearIndependent_iff_card_eq_finrank_span.2 hr.symm

/-- An actual integer exact LP run followed by counted support purification.
The result is returned when the homogeneous output has positive primal scale. -/
noncomputable def encodedDenseOptimalBasicQuery (D : EncodedLinearProgram m n) :
    Option (Finset n × (n → ℝ)) × ℕ :=
  let I := D.toIntegerLinearProgram
  let run := homogeneousDenseExactRun I.toLinearProgram (homogeneousIntegerIterationBudget I)
  match run.solution with
  | none => (none, run.operations)
  | some q =>
    if 0 < q.tau then
      let x := q.tau⁻¹ • q.x
      let out := densePurifyOptimalBasic D.toLinearProgram x
      (some out.1, run.operations + (Fintype.card n + 2) + out.2)
    else (none, run.operations + 1)

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
private theorem no_negative_primal_ray_of_optimal {P : LinearProgram m n} {x : n → ℝ}
    (hx : x ∈ P.primalOptimal) {w : n → ℝ}
    (hw : P.A *ᵥ w = 0) (hw₀ : 0 ≤ w) (hc : P.c ⬝ᵥ w < 0) : False := by
  have hz : x + w ∈ P.primalFeasible :=
    ⟨by rw [mulVec_add, hx.1.1, hw, add_zero], add_nonneg hx.1.2 hw₀⟩
  have h := hx.2 hz
  change P.c ⬝ᵥ x ≤ P.c ⬝ᵥ (x + w) at h
  rw [dotProduct_add] at h
  linarith only [h, hc]

/-- Polynomial real-arithmetic bound for the dense integer LP run and
basic-optimum recovery in terms of the rational input dimensions and width. -/
def denseOptimalBasicQueryOperationsBound (M N L : ℕ) : ℕ :=
  let K := (M * N + M + N) * (L + 1)
  let T := 24 * (N + 1)^3
  17258 * (N + 1)^3 * (60 * (N + 1) * (K + 1) + 1) +
    (N * (N * T + (8 * N + 2)) + N * T)

/-- At fixed dimensions, the query bound grows with the input width. -/
theorem denseOptimalBasicQueryOperationsBound_mono (M N : ℕ) :
    Monotone (denseOptimalBasicQueryOperationsBound M N) := by
  intro L L' h
  dsimp only [denseOptimalBasicQueryOperationsBound]
  gcongr

/-- Full row rank and existence of an optimum suffice for exact basic-optimal
recovery from the integerized LP run. The stated bound charges the query and
purification in real arithmetic after the explicit integer input conversion. -/
theorem encodedDenseOptimalBasicQuery_correct [Nonempty n]
    (D : EncodedLinearProgram m n) (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hopt : D.toLinearProgram.primalOptimal.Nonempty) :
    ∃ B : Finset n, ∃ x : n → ℝ,
      (encodedDenseOptimalBasicQuery D).1 = some (B, x) ∧
      D.toLinearProgram.IsBasicFeasible (B : Set n) x ∧ x ∈ D.toLinearProgram.primalOptimal ∧
      (∃ a : n → BinaryRational, ∀ j, (a j).value = x j ∧
        (a j).bitSize ≤ 2 * (Fintype.card m ^ 2 + D.bitSize) + 3) ∧
      (encodedDenseOptimalBasicQuery D).2 ≤
        denseOptimalBasicQueryOperationsBound (Fintype.card m) (Fintype.card n) D.bitSize := by
  let I := D.toIntegerLinearProgram
  let P := I.toLinearProgram
  let k := homogeneousIntegerIterationBudget I
  have hrow : LinearIndependent ℝ P.A := D.toIntegerLinearProgram_rowIndependent hA
  have hncard : Fintype.card m ≤ Fintype.card n := by
    simpa [Module.finrank_pi_fintype] using hrow.fintype_card_le_finrank
  obtain ⟨q, hq, hcost, hresult⟩ := corollary_5_11_integer_dense I hrow
  obtain ⟨x₀, hx₀⟩ := hopt
  have hPx₀ : x₀ ∈ P.primalOptimal := D.toIntegerLinearProgram_primalOptimal.symm ▸ hx₀
  have hqOpt : 0 < q.tau ∧ q.tau⁻¹ • q.x ∈ P.primalOptimal := by
    rcases hresult with ⟨ht, h, _⟩ | ⟨hya, hyb⟩ | ⟨hdA, hd₀, hdc⟩
    · exact ⟨ht, h⟩
    · have hv := (farkas_nonnegative_theorem_1_9 P.A P.b).1 ⟨x₀, hPx₀.1.1, hPx₀.1.2⟩ q.y hya
      exact (hyb.not_ge hv).elim
    · exact (no_negative_primal_ray_of_optimal hPx₀ hdA hd₀ hdc).elim
  let x := q.tau⁻¹ • q.x
  let o := densePurifyOptimalBasic D.toLinearProgram x
  obtain ⟨hb, ho, _, henc⟩ := densePurifyIntegerizedOptimal_encoded D x hA hqOpt.2
  have hquery : encodedDenseOptimalBasicQuery D =
      (some o.1, (homogeneousDenseExactRun P k).operations + (Fintype.card n + 2) + o.2) := by
    unfold encodedDenseOptimalBasicQuery
    change (match (homogeneousDenseExactRun P k).solution with | none => _ | some _ => _) = _
    rw [hq]
    simp only [ite_eq_left hqOpt.1, x, o, I, k, P]
  refine ⟨o.1.1, o.1.2, congrArg Prod.fst hquery, hb, ho, henc, ?_⟩
  rw [hquery]
  dsimp only [denseOptimalBasicQueryOperationsBound]
  refine Nat.add_le_add ?_ (densePurifyOptimalBasic_operations_le D.toLinearProgram x
    (hncard.trans (Nat.le_succ _)) (Nat.le_succ _) (Nat.succ_pos _))
  calc
    _ ≤ (homogeneousDenseExactRun P k).operations + 8 * (Fintype.card n + 1) := by
      omega
    _ ≤ 17258 * (Fintype.card n + 1)^3 * (k+1) := hcost
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right D.homogeneousIntegerIterationBudget_le 1)

end Ye
