/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedPhaseI

/-!
# Ye, Section 9.3.3: Counted reduction to exact linear programs

The reduction uses one optimal-basis query for each capped coordinate in
the feasible case. If the first capped query detects infeasibility, one
additional query on the original system supplies a certificate. Arithmetic
charges cover the oracle queries and averaging. The encoding cost of the
oracle itself remains a hypothesis.
-/

open Matrix Set

namespace Ye

namespace EncodedLinearProgram

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Minimize the negative of one coordinate on the common capped Phase I set. -/
def phaseICoordinateQuery [DecidableEq n] (D : EncodedLinearProgram m n) (i : n ⊕ Unit) :
    EncodedLinearProgram (m ⊕ Unit) (n ⊕ Unit) :=
  { D.phaseICapped with c := fun j ↦ ⟨if i = j then -1 else 0, 1, Nat.one_pos⟩ }

/-- The objective of the capped coordinate query is the negative probed coordinate. -/
theorem phaseICoordinateQuery_objective [DecidableEq n]
    (D : EncodedLinearProgram m n) (i : n ⊕ Unit) (v : n ⊕ Unit → ℝ) :
    (D.phaseICoordinateQuery i).toLinearProgram.primalObjective v = -v i := by
  simp [phaseICoordinateQuery, toLinearProgram, LinearProgram.primalObjective, BinaryRational.value,
    dotProduct, ite_mul, Finset.sum_ite_eq]

/-- Changing the objective leaves the total dense width of a capped query
unchanged. -/
theorem phaseICoordinateQuery_bitSize [DecidableEq n]
    (D : EncodedLinearProgram m n) (i : n ⊕ Unit) :
    (D.phaseICoordinateQuery i).bitSize = D.phaseICapped.bitSize := by
  unfold bitSize
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (⟨if i = j then -1 else 0, 1, Nat.one_pos⟩ : BinaryRational).bitSize =
    (⟨0, 1, Nat.one_pos⟩ : BinaryRational).bitSize
  by_cases h : i = j <;> simp [h, BinaryRational.bitSize]

end EncodedLinearProgram

/-- An exact standard-form LP query returns an optimal basis, a normalized
infeasibility certificate, or neither when the feasible problem has no
optimum. -/
inductive EncodedPhaseILpAnswer (m n : Type*) where
  | optimal (basis : Set n) (point : n → ℝ)
  | infeasible (certificate : m → BinaryRational)
  | noOptimum

namespace EncodedPhaseILpAnswer

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The mathematical contract of an exact LP query. -/
def Valid (D : EncodedLinearProgram m n) : EncodedPhaseILpAnswer m n → Prop
  | .optimal B x => D.toLinearProgram.IsBasicFeasible B x ∧ x ∈ D.toLinearProgram.primalOptimal
  | .infeasible a =>
      let y := fun i ↦ (a i).value
      D.toLinearProgram.Aᵀ *ᵥ y ≤ 0 ∧ D.toLinearProgram.b ⬝ᵥ y = 1
  | .noOptimum => D.toLinearProgram.primalFeasible.Nonempty ∧
      ¬ D.toLinearProgram.primalOptimal.Nonempty

private def pointOrZero : EncodedPhaseILpAnswer m n → n → ℝ
  | .optimal _ x => x
  | _ => 0

private def certificate? : EncodedPhaseILpAnswer m n → Option (m → BinaryRational)
  | .infeasible a => some a
  | _ => none

private theorem Valid.exists_optimal_of_nonempty {D : EncodedLinearProgram m n}
    {ans : EncodedPhaseILpAnswer m n} (h : ans.Valid D)
    (hne : D.toLinearProgram.primalOptimal.Nonempty) :
    ∃ B x, ans = .optimal B x ∧ D.toLinearProgram.IsBasicFeasible B x ∧
      x ∈ D.toLinearProgram.primalOptimal := by
  cases ans with
  | optimal B x => exact ⟨B, x, rfl, h⟩
  | noOptimum => exact (h.2 hne).elim
  | infeasible a =>
    obtain ⟨x, hx⟩ := hne
    have hv :=
      (farkas_nonnegative_theorem_1_9 D.toLinearProgram.A D.toLinearProgram.b).1
      ⟨x, hx.1.1, hx.1.2⟩ _ h.1
    linarith only [h.2, hv]

private theorem Valid.exists_infeasible_of_not_nonempty {D : EncodedLinearProgram m n}
    {ans : EncodedPhaseILpAnswer m n} (h : ans.Valid D)
    (hne : ¬ D.toLinearProgram.primalFeasible.Nonempty) :
    ∃ a, ans = .infeasible a ∧
      let y := fun i ↦ (a i).value
      D.toLinearProgram.Aᵀ *ᵥ y ≤ 0 ∧ D.toLinearProgram.b ⬝ᵥ y = 1 := by
  cases ans with
  | optimal B x => exact (hne ⟨x, h.1.2.1⟩).elim
  | noOptimum => exact (hne h.1).elim
  | infeasible a => exact ⟨a, rfl, h⟩

end EncodedPhaseILpAnswer

/-- A parameterized exact LP solver records its arithmetic charge and
satisfies the optimality or infeasibility contract of each query. -/
structure EncodedPhaseILpOracle (m n : Type*) [Fintype m] [Fintype n] where
  solve : EncodedLinearProgram m n → EncodedPhaseILpAnswer m n × ℕ
  valid : ∀ D, (solve D).1.Valid D

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private def capPhaseIProbe (D : EncodedLinearProgram m n)
    (O : EncodedPhaseILpOracle (m ⊕ Unit) (n ⊕ Unit)) (i : n ⊕ Unit) :
    EncodedPhaseILpAnswer (m ⊕ Unit) (n ⊕ Unit) × ℕ :=
  O.solve (D.phaseICoordinateQuery i)

private def phaseIProbeBatch (D : EncodedLinearProgram m n)
    (O : EncodedPhaseILpOracle (m ⊕ Unit) (n ⊕ Unit))
    (first : EncodedPhaseILpAnswer (m ⊕ Unit) (n ⊕ Unit) × ℕ) (i : n ⊕ Unit) :
    EncodedPhaseILpAnswer (m ⊕ Unit) (n ⊕ Unit) × ℕ :=
  if i = Sum.inr () then first else capPhaseIProbe D O i

/-- The real-arithmetic Phase I reduction. The first capped query is
reused in the successful batch. Its charge includes the coordinate sums,
one reciprocal, and one scaling per averaged coordinate. -/
noncomputable def encodedPhaseIWithOracle (D : EncodedLinearProgram m n)
    (Ocap : EncodedPhaseILpOracle (m ⊕ Unit) (n ⊕ Unit)) (Oorig : EncodedPhaseILpOracle m n) :
    Option ((n ⊕ Unit → ℝ) ⊕ (m → BinaryRational)) × ℕ :=
  let first := capPhaseIProbe D Ocap (Sum.inr ())
  match first.1 with
  | .optimal _ _ =>
    let N := Fintype.card (n ⊕ Unit)
    let e := Fintype.equivFin (n ⊕ Unit)
    let table := List.Vector.ofFn fun j ↦ phaseIProbeBatch D Ocap first (e.symm j)
    let lookup := fun j ↦ table.get (e j)
    let avg := fun i ↦ ((N : ℝ)⁻¹) * ∑ j, (lookup j).1.pointOrZero i
    (some (Sum.inl avg), (∑ j, (lookup j).2) + (N ^ 2 + N + 1))
  | _ =>
    let second := Oorig.solve D
    (second.1.certificate?.map Sum.inr, first.2 + second.2)

/-- With bounded exact LP query charges, the feasible branch uses one
query per capped coordinate. Its actual returned average is a maximum-support
point, has positive slack, and has a polynomial-width rational encoding. -/
theorem encodedPhaseIWithOracle_feasible (D : EncodedLinearProgram m n)
    (Ocap : EncodedPhaseILpOracle (m ⊕ Unit) (n ⊕ Unit)) (Oorig : EncodedPhaseILpOracle m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hfeas : D.toLinearProgram.primalFeasible.Nonempty) {T : ℕ}
    (hwork : ∀ i, (Ocap.solve (D.phaseICoordinateQuery i)).2 ≤ T) :
    ∃ a : n ⊕ Unit → BinaryRational,
      let v := fun i ↦ (a i).value
      let N := Fintype.card (n ⊕ Unit)
      (encodedPhaseIWithOracle D Ocap Oorig).1 = some (Sum.inl v) ∧
      v ∈ D.phaseICapped.toLinearProgram.primalFeasible ∧
      0 < v (Sum.inr ()) ∧
      (∀ i : n, v (Sum.inl i) = 0 ↔ ∀ u ∈ D.toLinearProgram.primalFeasible, u i = 0) ∧
      (∀ i, (a i).bitSize ≤
        2 * (N * (Fintype.card (m ⊕ Unit) ^ 2 + D.phaseICapped.bitSize + 1)) + 3) ∧
      (encodedPhaseIWithOracle D Ocap Oorig).2 ≤ N * T + (N ^ 2 + N + 1) := by
  classical
  let N := Fintype.card (n ⊕ Unit)
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from Fintype.card_pos)
  let runs := capPhaseIProbe D Ocap
  have hr (i : n ⊕ Unit) :
      ∃ B x, (runs i).1 = .optimal B x ∧ D.phaseICapped.toLinearProgram.IsBasicFeasible B x ∧
        ∀ w ∈ D.phaseICapped.toLinearProgram.primalFeasible, w i ≤ x i := by
    let P := D.phaseICoordinateQuery i
    obtain ⟨B, x, hx, hmax⟩ := D.phaseICapped_exists_basic_coordinateMax hA hfeas i
    have hopt : x ∈ P.toLinearProgram.primalOptimal := by
      refine ⟨hx.2.1, ?_⟩
      intro w hw
      change P.toLinearProgram.primalObjective x ≤ P.toLinearProgram.primalObjective w
      rw [D.phaseICoordinateQuery_objective, D.phaseICoordinateQuery_objective, neg_le_neg_iff]
      exact hmax w hw
    obtain ⟨B', y, he, hy, hyOpt⟩ :=
      (Ocap.valid P).exists_optimal_of_nonempty ⟨x, hopt⟩
    refine ⟨B', y, he, hy, fun w hw ↦ ?_⟩
    have hh : P.toLinearProgram.primalObjective y ≤ P.toLinearProgram.primalObjective w :=
      hyOpt.2 hw
    rw [D.phaseICoordinateQuery_objective, D.phaseICoordinateQuery_objective, neg_le_neg_iff] at hh
    exact hh
  choose B x hx hb hmax using hr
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
  have hslack : 0 < v (Sum.inr ()) := by
    obtain ⟨B, w, hw⟩ := (D.toLinearProgram.fundamental_theorem_1_15 hA).1 hfeas
    let s : ℝ := D.phaseICap - ∑ i, w i
    have hs : 0 < s := sub_pos.mpr ((D.basicFeasible_sum_le_sumCap hw).trans_lt
      (lt_add_of_pos_right _ zero_lt_one))
    have hw' : Sum.elim w (fun _ : Unit ↦ s) ∈ D.phaseICapped.toLinearProgram.primalFeasible :=
      (D.mem_phaseICapped_iff _).2 ⟨hw.2.1, hs.le, by dsimp [s]; ring⟩
    exact hpos (Sum.inr ()) hw' hs
  have hbatch (i : n ⊕ Unit) : phaseIProbeBatch D Ocap (runs (Sum.inr ())) i = runs i := by
    simp only [phaseIProbeBatch]
    split
    · rename_i h
      rw [h]
    · rfl
  have hout : encodedPhaseIWithOracle D Ocap Oorig =
      (some (Sum.inl v), (∑ i, (runs i).2) + (N ^ 2 + N + 1)) := by
    change (match (runs (Sum.inr ())).1 with
      | .optimal _ _ => _
      | _ => _) = _
    rw [hx]
    simp only [List.Vector.get_ofFn, Equiv.symm_apply_apply]
    change (some (Sum.inl (fun i ↦ ((N : ℝ)⁻¹) *
        ∑ j, (phaseIProbeBatch D Ocap (runs (Sum.inr ())) j).1.pointOrZero i)),
        (∑ j, (phaseIProbeBatch D Ocap (runs (Sum.inr ())) j).2) + (N ^ 2 + N + 1)) = _
    simp only [hbatch, Prod.mk.injEq, Option.some.injEq, Sum.inl.injEq, and_true]
    funext j
    simp_rw [hx, EncodedPhaseILpAnswer.pointOrZero]
    exact (ha j).1.symm
  refine ⟨a, congrArg Prod.fst hout, hv, hslack, ?_, fun i ↦ (ha i).2, ?_⟩
  · intro i
    constructor
    · intro hi u hu
      by_contra hn
      obtain ⟨w, hw, hwi⟩ := D.phaseICapped_exists_pos_of_feasible_pos hA hu
        (lt_of_le_of_ne (hu.2 i) (Ne.symm hn))
      exact (hpos (Sum.inl i) hw hwi).ne' hi
    · intro hh
      exact hh _ ((D.mem_phaseICapped_iff v).1 hv).1
  · rw [hout]
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _i : n ⊕ Unit, T := Finset.sum_le_sum fun i _ ↦ hwork i
      _ = _ := by simp

/-- The infeasible branch uses the initial capped query and one query on
the original encoded system. The latter returns the original Farkas witness.
Its encoding width is determined by that oracle. -/
theorem encodedPhaseIWithOracle_infeasible (D : EncodedLinearProgram m n)
    (Ocap : EncodedPhaseILpOracle (m ⊕ Unit) (n ⊕ Unit)) (Oorig : EncodedPhaseILpOracle m n)
    (hfeas : ¬ D.toLinearProgram.primalFeasible.Nonempty) :
    ∃ a : m → BinaryRational,
      let y := fun i ↦ (a i).value
      (encodedPhaseIWithOracle D Ocap Oorig).1 = some (Sum.inr a) ∧
      D.toLinearProgram.Aᵀ *ᵥ y ≤ 0 ∧ D.toLinearProgram.b ⬝ᵥ y = 1 ∧
      (encodedPhaseIWithOracle D Ocap Oorig).2 =
        (Ocap.solve (D.phaseICoordinateQuery (Sum.inr ()))).2 + (Oorig.solve D).2 := by
  have hcap : ¬ (D.phaseICoordinateQuery (Sum.inr ())).toLinearProgram.primalFeasible.Nonempty := by
    rintro ⟨w, hw⟩
    exact hfeas ⟨_, ((D.mem_phaseICapped_iff w).1 hw).1⟩
  obtain ⟨c, hc, _⟩ := (Ocap.valid _).exists_infeasible_of_not_nonempty hcap
  obtain ⟨a, ha, hleft, hright⟩ := (Oorig.valid _).exists_infeasible_of_not_nonempty hfeas
  have hout : encodedPhaseIWithOracle D Ocap Oorig =
      (some (Sum.inr a),
        (Ocap.solve (D.phaseICoordinateQuery (Sum.inr ()))).2 + (Oorig.solve D).2) := by
    simp [encodedPhaseIWithOracle, capPhaseIProbe, hc, ha, EncodedPhaseILpAnswer.certificate?]
  exact ⟨a, congrArg Prod.fst hout, hleft, hright, congrArg Prod.snd hout⟩

/-- Under width-dependent LP query bounds, the Phase I reduction has
polynomial overhead in the dense input. The separate bounds on the LP
oracles are hypotheses of this arithmetic estimate. -/
theorem encodedPhaseIWithOracle_operations_le (D : EncodedLinearProgram m n)
    (Ocap : EncodedPhaseILpOracle (m ⊕ Unit) (n ⊕ Unit)) (Oorig : EncodedPhaseILpOracle m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin) (f g : ℕ → ℕ) (hf : Monotone f)
    (hcap : ∀ P, (Ocap.solve P).2 ≤ f P.bitSize)
    (horig : (Oorig.solve D).2 ≤ g D.bitSize) :
    let N := Fintype.card n + 1
    let L := D.bitSize + 3 * Fintype.card m + 7 * Fintype.card n + 2 * D.sumCapExponent + 15
    (encodedPhaseIWithOracle D Ocap Oorig).2 ≤ N * f L + (N ^ 2 + N + 1) + g D.bitSize := by
  let N := Fintype.card n + 1
  let L := D.bitSize + 3 * Fintype.card m + 7 * Fintype.card n + 2 * D.sumCapExponent + 15
  have hwork (i : n ⊕ Unit) : (Ocap.solve (D.phaseICoordinateQuery i)).2 ≤ f L :=
    (hcap _).trans (hf (by rw [D.phaseICoordinateQuery_bitSize]; exact D.phaseICapped_bitSize_le))
  by_cases hfeas : D.toLinearProgram.primalFeasible.Nonempty
  · obtain ⟨_, _, _, _, _, _, hb⟩ := encodedPhaseIWithOracle_feasible D Ocap Oorig hA hfeas hwork
    simp only [Fintype.card_sum, Fintype.card_unit] at hb
    exact hb.trans (Nat.le_add_right _ _)
  · obtain ⟨_, _, _, _, he⟩ := encodedPhaseIWithOracle_infeasible D Ocap Oorig hfeas
    rw [he]
    have hn : 1 ≤ N := by dsimp [N]; omega
    have hfirst :
        (Ocap.solve (D.phaseICoordinateQuery (Sum.inr ()))).2 ≤ N * f L :=
      (hwork _).trans (by simpa only [one_mul] using Nat.mul_le_mul_right (f L) hn)
    exact (Nat.add_le_add hfirst horig).trans
      (Nat.add_le_add_right (Nat.le_add_right _ _) _)

end Ye
