/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section02.CheckpointTermination
import NumlibSurface.Texts.Ye.Chapter05.Section02.DenseProjection

/-!
# Ye, Section 5.2.2: Work of the exact tests through the first acceptance

A counted implementation of the termination test of Section 5.2.2 of [ye1997interior]: estimate the
support, compute the counted projection, and check the certificate coordinate by coordinate. Each
test costs at most $60n^3$ operations, even when it rejects, and the tests on the checkpoints of the
predictor–corrector run are charged in full.

## Main results

* Theorem 5.4, `Ye.theorem_5_4_checkpointed_dense_projection_work`: the total work of all tests
  through the first acceptance.
-/

open Matrix WithLp
open scoped Matrix

namespace Ye

variable {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

private def lpDenseProjectionAccepts {P : LinearProgram (Fin m) n}
    (q : PrimalDualPotentialState P) {I : Finset n} (d : LPOptimalFaceDisplacement (m := Fin m) I) :
    Prop :=
  let x := d.primalPoint q
  let s := (d.dualPoint q).2
  (∀ i, (P.A *ᵥ x) i = P.b i) ∧ (∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ s j) ∧
    (∀ j, x j * s j = 0) ∧ (∀ j, 0 < x j + s j)

private theorem lpDenseProjectionAccepts_iff {P : LinearProgram (Fin m) n}
    (q : PrimalDualPotentialState P) {I : Finset n} (d : LPOptimalFaceDisplacement (m := Fin m) I) :
    lpDenseProjectionAccepts q d ↔ P.strictlyComplementary (d.primalPoint q) (d.dualPoint q) := by
  have he : P.Aᵀ *ᵥ (d.dualPoint q).1 + (d.dualPoint q).2 = P.c := by
    change P.Aᵀ *ᵥ (q.ys.1 + d.multiplier) + (P.c - P.Aᵀ *ᵥ (q.ys.1 + d.multiplier)) = P.c
    abel
  simp only [lpDenseProjectionAccepts, LinearProgram.strictlyComplementary, P.mem_primalFeasible,
    P.mem_dualFeasible, he, true_and, funext_iff, Pi.le_def, Pi.zero_apply, and_assoc]

/-- Estimate the support, compute the counted projection, and check the exact certificate
coordinate by coordinate. The reconstructed slack satisfies the dual affine equations. -/
noncomputable def lpDenseTryExactTermination {P : LinearProgram (Fin m) n}
    (q : PrimalDualPotentialState P) : Option ((n → ℝ) × ((Fin m → ℝ) × (n → ℝ))) × ℕ :=
  open Classical in
  let I := lpDominantPrimalSupport q.x q.ys.2
  let out := lpDenseOptimalFaceProjection q I
  let result := out.1.bind fun d ↦
    if lpDenseProjectionAccepts q d then some (d.primalPoint q, d.dualPoint q) else none
  let N := Fintype.card n
  (result, out.2 + 4 * m * N + 12 * N + 2 * m)

private theorem lpTryExactTermination_support {P : LinearProgram (Fin m) n}
    (q : PrimalDualPotentialState P) {p : (n → ℝ) × ((Fin m → ℝ) × (n → ℝ))}
    (hp : lpTryExactTermination q = some p) :
    (↑(lpDominantPrimalSupport q.x q.ys.2) : Set n) = {j | 0 < p.1 j} := by
  classical
  let I := lpDominantPrimalSupport q.x q.ys.2
  change (↑I : Set n) = _
  unfold lpTryExactTermination at hp
  change (projectOntoOptimalFace q I).bind _ = some p at hp
  cases hproj : projectOntoOptimalFace q I with
  | none => simp [hproj] at hp
  | some d =>
    have hd : IsLPOptimalFaceProjection q I d := by
      unfold projectOntoOptimalFace at hproj
      split at hproj
      next hc => exact Option.some.inj hproj ▸ Classical.choose_spec hc
      next => simp at hproj
    simp only [hproj, Option.bind_some] at hp
    split at hp
    next h =>
      obtain rfl := Option.some.inj hp
      have he : (lpColumnBlock P.A I)ᵀ *ᵥ d.multiplier = fun j : I ↦ q.ys.2 j := by
        let : DecidableEq (Fin m) := Classical.decEq (Fin m)
        have hf := congrArg (fun u : EuclideanSpace ℝ I ↦ u.ofLp) hd.2.feasible
        exact hf
      rw [lpColumnBlock_transpose_mulVec] at he
      ext j
      constructor
      · intro hj
        have hc := congrFun he (⟨j, hj⟩ : I)
        have hq := congrFun q.dualInterior.1.1 j
        have hs : (d.dualPoint q).2 j = 0 := by
          simp only [LPOptimalFaceDisplacement.dualPoint, mulVec_add, Pi.sub_apply, Pi.add_apply]
          change (P.Aᵀ *ᵥ d.multiplier) j = q.ys.2 j at hc
          change (P.Aᵀ *ᵥ q.ys.1) j + q.ys.2 j = P.c j at hq
          linarith only [hc, hq]
        change 0 < d.primalPoint q j
        simpa only [hs, add_zero] using h.2.2.2 j
      · intro hj
        by_contra hn
        change j ∉ I at hn
        change 0 < d.primalPoint q j at hj
        rw [LPOptimalFaceDisplacement.primalPoint, dite_eq_right hn] at hj
        exact (lt_irrefl (0 : ℝ)) hj
    next => simp at hp

/-- When the true primal support has full row rank, the counted test agrees with the
reference test on every guess. Singular guesses cannot accept a certificate on that support. -/
theorem lpDenseTryExactTermination_eq {P : LinearProgram (Fin m) n}
    (q : PrimalDualPotentialState P) {x : n → ℝ} {ys : (Fin m → ℝ) × (n → ℝ)}
    (h : P.strictlyComplementary x ys) (I : Finset n) (hI : (↑I : Set n) = {j | 0 < x j})
    (hBI : LinearIndependent ℝ (lpColumnBlock P.A I)) :
    (lpDenseTryExactTermination q).1 = lpTryExactTermination q := by
  classical
  let J := lpDominantPrimalSupport q.x q.ys.2
  by_cases hJ : LinearIndependent ℝ (lpColumnBlock P.A J)
  · unfold lpDenseTryExactTermination lpTryExactTermination
    dsimp only
    rw [lpDenseOptimalFaceProjection_eq_of_fullRowRank q J hJ]
    simp only [lpDenseProjectionAccepts_iff]
    rfl
  · have he : (lpDenseTryExactTermination q).1 = none := by
      unfold lpDenseTryExactTermination
      dsimp only
      rw [lpDenseOptimalFaceProjection_eq_none_of_not_fullRowRank q J hJ]
      rfl
    rw [he]
    cases hp : lpTryExactTermination q with
    | none => rfl
    | some p =>
      have hctr := lpTryExactTermination_sound hp
      have hsup := (P.strict_complementarity_theorem_1_14 ⟨x, h.1⟩ ⟨ys, h.2.1⟩).2 h hctr
      have heIJ : I = J := Finset.coe_injective (hI.trans (hsup.1.trans
        (lpTryExactTermination_support q hp).symm))
      exact (hJ (heIJ ▸ hBI)).elim

/-- The complete exact test, including preparation, both solves and all verification
comparisons, uses at most sixty cubic units, even when it rejects. -/
theorem lpDenseTryExactTermination_operations_le {P : LinearProgram (Fin m) n}
    (q : PrimalDualPotentialState P) (hm : m ≤ Fintype.card n)
    (hn : 1 ≤ Fintype.card n) : (lpDenseTryExactTermination q).2 ≤ 60 * (Fintype.card n) ^ 3 := by
  let N := Fintype.card n
  let I := lpDominantPrimalSupport q.x q.ys.2
  have h := lpDenseOptimalFaceProjection_operations_le q I hm hn
  have hmN : m * N ≤ N ^ 2 := by rw [pow_two]; gcongr
  have h₁ : N ≤ N ^ 2 := by simpa only [pow_two, mul_one] using Nat.mul_le_mul_left N hn
  have h₂ : N ^ 2 ≤ N ^ 3 := by
    simpa only [pow_succ _ 2, mul_one] using Nat.mul_le_mul_left (N ^ 2) hn
  change (lpDenseOptimalFaceProjection q I).2 + 4 * m * N + 12 * N + 2 * m ≤ 60 * N ^ 3
  linarith only [h, hm, hmN, h₁, h₂]

variable [Nonempty n]

/-- **Theorem 5.4** of [ye1997interior], dense projection work. Testing at
square-root-spaced checkpoints charges every failed test and the first exact acceptance. -/
theorem theorem_5_4_checkpointed_dense_projection_work
    (P : LinearProgram (Fin m) n) (hA : LinearIndependent ℝ P.A)
    (hm : m ≤ Fintype.card n) (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4))
    {x : n → ℝ} {ys : (Fin m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    (I : Finset n) (hI : (↑I : Set n) = {j | 0 < x j})
    (hBI : LinearIndependent ℝ (lpColumnBlock P.A I)) :
    let N : ℝ := Fintype.card n
    let b := lpProjectionCheckpointPeriod (Fintype.card n)
    let ε := lpProjectionTolerance P I (3 / (4 * N))
    let L := Real.log (q₀.gap / ε)
    let K := ⌈2 * Real.sqrt N * L⌉₊
    ∃ hε : 0 < ε,
      let q := predictorCorrectorRun P hA hε q₀ hq₀
      ∃ j, j * b ≤ K + b ∧
        (∑ i ∈ Finset.range (j + 1), ((lpDenseTryExactTermination (q (i * b))).2 : ℝ)) ≤
          60 * N ^ 3 * (4 * max L 0 + 3) ∧
        ∃ p, (lpDenseTryExactTermination (q (j * b))).1 = some p ∧
          P.strictlyComplementary p.1 p.2 ∧ (↑I : Set n) = {i | 0 < p.1 i} ∧
          ∀ i < j, (lpDenseTryExactTermination (q (i * b))).1 = none := by
  intro N b ε L K
  obtain ⟨hε, j, hj, htests, p, hp, hc, hs, hfail⟩ :=
    theorem_5_4_checkpointed_predictorCorrector P hA q₀ hq₀ h I hI
  let q := predictorCorrectorRun P hA hε q₀ hq₀
  have he (k : ℕ) := lpDenseTryExactTermination_eq (q k) h I hI hBI
  refine ⟨hε, j, hj, ?_, p, (he _).trans hp, hc, hs, fun i hi ↦ (he _).trans (hfail i hi)⟩
  have hn : 1 ≤ Fintype.card n := Fintype.card_pos
  have hcount (i : ℕ) : ((lpDenseTryExactTermination (q i)).2 : ℝ) ≤ 60 * N ^ 3 := by
    change _ ≤ 60 * (Fintype.card n : ℝ) ^ 3
    exact_mod_cast lpDenseTryExactTermination_operations_le (q i) hm hn
  calc
    _ ≤ ∑ _i ∈ Finset.range (j + 1), (60 * N ^ 3) := Finset.sum_le_sum fun i _ ↦ hcount (i * b)
    _ = 60 * N ^ 3 * (j + 1) := by simp [mul_comm, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left htests (by positivity)

end Ye
