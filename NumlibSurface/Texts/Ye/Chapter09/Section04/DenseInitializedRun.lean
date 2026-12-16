/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.DenseCertifiedIteration

/-!
# Ye, Section 9.4: The initialized counted potential-reduction run

The trace retains the actual dense solve data of each executed step.
The primal gap guard or the computed KKT guard ends the run, and the
counted arithmetic is bounded by Theorem 9.28.
-/

open Matrix Set

namespace Ye

/-- **§9.4** of [ye1997interior]. The states and recorded dense solve
data of an initialized potential-reduction run. A present equality
multiplier is the KKT exit of the corresponding step. -/
structure IndefiniteQpDenseRunData (m n : ℕ) where
  points : ℕ → Fin n → ℝ
  columns : ℕ → Matrix (Fin (n - m)) (Fin (n - m + 1)) ℝ
  index : ℕ → Fin (n - m)
  residual : ℕ → Fin n → ℝ
  result : ℕ → Option (Fin m → ℝ)

private def IndefiniteQpDenseRunData.extend {m n : ℕ} (run : IndefiniteQpDenseRunData m n) (k : ℕ)
    (X : Matrix (Fin (n - m)) (Fin (n - m + 1)) ℝ) (i : Fin (n - m)) (w next : Fin n → ℝ)
    (out : Option (Fin m → ℝ)) : IndefiniteQpDenseRunData m n where
  points := Function.update run.points (k + 1) next
  columns := Function.update run.columns k X
  index := Function.update run.index k i
  residual := Function.update run.residual k w
  result := Function.update run.result k out

/-- **§9.4.3** of [ye1997interior]. The arithmetic of a run sums
the counted work of its executed dense steps. -/
noncomputable def indefiniteQpDenseRecordedRunCost {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin n → ℝ) (ε z : ℝ) (run : IndefiniteQpDenseRunData m n) (k : ℕ) : ℕ :=
  ∑ j : Fin k,
    indefiniteQpDenseIterationCost Q A c (run.points j) (run.residual j)
      (quadraticProgramObjective Q c (run.points j) - z) (indefiniteQpWeight (Fin n) ε) ε
      (fun i ↦ run.columns j i 0) (fun i ↦ run.columns j i (run.index j).succ) (run.columns j)

private theorem denseApprox_of_primalGuard {m n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c x₀ x : Fin n → ℝ} {ε z : ℝ}
    (hbd : Bornology.IsBounded (quadraticProgramFeasible A b))
    (hx₀ : x₀ ∈ quadraticProgramFeasible A b) (hx : x ∈ quadraticProgramFeasible A b)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hz : z ≤ quadraticProgramMinValue Q A b c)
    (hrange : quadraticProgramMinValue Q A b c < quadraticProgramMaxValue Q A b c)
    (hΔ₀ : 0 < quadraticProgramObjective Q c x₀ - z)
    (hsmall : indefiniteQpObjectiveRatio Q c x₀ x z ≤ ε) :
    IsApproxQuadraticMinimizer Q A b c x ε := by
  have h := (div_le_iff₀ hΔ₀).mp hsmall
  obtain ⟨_, _, _, hmax, hval⟩ := quadraticProgram_min_and_max ⟨x₀, hx₀⟩ hbd Q c
  have hmax₀ : quadraticProgramObjective Q c x₀ ≤ quadraticProgramMaxValue Q A b c :=
    hval ▸ isMaxOn_iff.mp hmax x₀ hx₀
  refine ⟨hx, hrange, (div_le_iff₀ (sub_pos.mpr hrange)).mpr ?_⟩
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hε') (sub_nonneg.mpr hz),
    mul_nonneg hε (sub_nonneg.mpr hmax₀)]

private theorem densePrimalGuard_of_budget {m n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c x₀ x : Fin n → ℝ} {ε z ν : ℝ} (hε : 0 < ε) (hν : 0 < ν)
    (hx : x ∈ indefiniteQpCoordinateEllipsoid A b x₀ n)
    (hp₀ : ∀ j, 0 < x₀ j) (hp : ∀ j, 0 < x j)
    (hΔ₀ : 0 < quadraticProgramObjective Q c x₀ - z)
    (hΔ : 0 < quadraticProgramObjective Q c x - z)
    (hpot : indefiniteQpPotential Q c x ν z - indefiniteQpPotential Q c x₀ ν z ≤
      ν * Real.log ε - (n : ℝ) * Real.log ((n : ℝ) + 1)) :
    indefiniteQpObjectiveRatio Q c x₀ x z ≤ ε := by
  have hb := indefiniteQpBarrier_lower hp₀ hp (by
    simpa only [Fintype.card_fin] using (indefiniteQpCoordinateEllipsoid_coord_le hp₀ hx))
  simp only [Fintype.card_fin] at hb
  simp_rw [Real.log_div (hp₀ _).ne' (hp _).ne'] at hb
  rw [Finset.sum_sub_distrib] at hb
  unfold indefiniteQpPotential at hpot
  have hlog : Real.log (quadraticProgramObjective Q c x - z) -
      Real.log (quadraticProgramObjective Q c x₀ - z) ≤ Real.log ε := by
    by_contra! he
    nlinarith only [hb, hpot, mul_pos hν (sub_pos.mpr he)]
  rw [← Real.log_div hΔ.ne' hΔ₀.ne'] at hlog
  exact (Real.log_le_log_iff (div_pos hΔ hΔ₀) hε).mp hlog

/-- **Algorithm 9.3** and **Theorem 9.28** of [ye1997interior]. From
the supplied analytic center and its inner-ball estimate, the actual
counted dense steps generate a relative primal minimizer or KKT point.
The trace ends on the first accepted primal or KKT test and its recorded
arithmetic satisfies the theorem's bound. Equality is admitted in
the primal tolerance test, as in relative primal minimization. -/
theorem indefiniteQpDenseInitializedRun_certified {m n : ℕ} (hm : m < n) (hn : 2 ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Surjective A.mulVec)
    {b : Fin m → ℝ} {c x₀ xhat u : Fin n → ℝ} {y₀ : Fin m → ℝ}
    (hx₀ : x₀ ∈ quadraticProgramFeasible A b) (hp₀ : ∀ j, 0 < x₀ j)
    (hc : Aᵀ *ᵥ y₀ = fun j ↦ (x₀ j)⁻¹)
    (hhat : xhat ∈ indefiniteQpCoordinateEllipsoid A b x₀ 1)
    (hinner : IsMinOn (quadraticProgramObjective Q c)
      (indefiniteQpCoordinateEllipsoid A b x₀ 1) xhat)
    (hu : A *ᵥ u = 0) (huneg : u ⬝ᵥ (Q *ᵥ u) < 0)
    (hbd : Bornology.IsBounded (quadraticProgramFeasible A b))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    let ν := indefiniteQpWeight (Fin n) ε
    let z := indefiniteQpLowerEstimate Q c x₀ xhat
    let K := indefiniteQpApproximateIterationBound (Fin n) ν ε
    ∃ (k : ℕ) (run : IndefiniteQpDenseRunData m n), k ≤ K ∧
      run.points 0 = x₀ ∧
      (∀ j < k, run.points j ∈ quadraticProgramFeasible A b ∧
        (∀ i, 0 < run.points j i) ∧ ε < indefiniteQpObjectiveRatio Q c x₀ (run.points j) z ∧
        indefiniteQpDenseRecordedStep Q A c (run.points j) ε z
          (run.columns j) (run.index j) (run.residual j) (run.points (j + 1)) (run.result j)) ∧
      (∀ j, j + 1 < k → run.result j = none) ∧
      (((∀ j < k, run.result j = none) ∧ indefiniteQpObjectiveRatio Q c x₀ (run.points k) z ≤ ε ∧
        IsApproxQuadraticMinimizer Q A b c (run.points k) ε) ∨
       (∃ j y, j + 1 = k ∧ run.result j = some y ∧
        IsApproxQuadraticKKTPoint Q A b c (run.points k) y
          (Q *ᵥ run.points k + c - Aᵀ *ᵥ y) ε)) ∧
      (indefiniteQpDenseRecordedRunCost Q A c ε z run k : ℝ) ≤
        630000 * ((n : ℝ) ^ 6 / ε * Real.log (1 / ε) + (n : ℝ) ^ 4 * Real.log n) *
          (Real.log (1 / ε) + Real.log n) := by
  dsimp only
  let ν := indefiniteQpWeight (Fin n) ε
  let z := indefiniteQpLowerEstimate Q c x₀ xhat
  let K := indefiniteQpApproximateIterationBound (Fin n) ν ε
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hout := quadraticProgramFeasible_subset_coordinateEllipsoid hx₀ hp₀ hc
  have hz : z ≤ quadraticProgramMinValue Q A b c :=
    indefiniteQpLowerEstimate_le_minValue hQ hx₀ hp₀ hbd hout hinner
  have hgap x (hx : x ∈ quadraticProgramFeasible A b) (hp : ∀ j, 0 < x j) :=
    indefiniteQp_gap_pos_of_negative_curvature hQ hbd hx hp hu huneg hz
  obtain ⟨⟨_, _, hmin, hminVal⟩, _, _, hmax, hmaxVal⟩ :=
    quadraticProgram_min_and_max ⟨x₀, hx₀⟩ hbd Q c
  have hqtop x (hx : x ∈ quadraticProgramFeasible A b) :
      quadraticProgramObjective Q c x ≤ quadraticProgramMaxValue Q A b c :=
    hmaxVal ▸ isMaxOn_iff.mp hmax x hx
  have hqbot x (hx : x ∈ quadraticProgramFeasible A b) :
      quadraticProgramMinValue Q A b c ≤ quadraticProgramObjective Q c x :=
    hminVal ▸ isMinOn_iff.mp hmin x hx
  have hrange : quadraticProgramMinValue Q A b c < quadraticProgramMaxValue Q A b c := by
    obtain ⟨x, hx, _, hlt⟩ := indefiniteQp_exists_lower_interiorTrial hQ (c := c) hx₀ hp₀ hu huneg
    exact (hqbot x hx).trans_lt (hlt.trans_le (hqtop x₀ hx₀))
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hN₂ : 0 ≤ (n : ℝ) ^ 2 - 1 := by nlinarith
  have hgapBound x (hx : x ∈ quadraticProgramFeasible A b) :
      quadraticProgramObjective Q c x - z ≤
        (n : ℝ) ^ 2 * (quadraticProgramMaxValue Q A b c - quadraticProgramMinValue Q A b c) := by
    simp only [z, indefiniteQpLowerEstimate, Fintype.card_fin]
    nlinarith only [hqtop x hx, mul_nonneg hN₂ (sub_nonneg.mpr (hqtop x₀ hx₀)),
      mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr (hqbot xhat hhat.1))]
  have hν : 0 < ν := by dsimp [ν, indefiniteQpWeight]; positivity
  let Φ x := indefiniteQpPotential Q c x ν z
  let yes (run : IndefiniteQpDenseRunData m n) (k : ℕ) :=
    (∀ j < k, run.result j = none) ∧ indefiniteQpObjectiveRatio Q c x₀ (run.points k) z ≤ ε ∧
      IsApproxQuadraticMinimizer Q A b c (run.points k) ε
  let kkt (run : IndefiniteQpDenseRunData m n) (k : ℕ) :=
    ∃ j y, j + 1 = k ∧ run.result j = some y ∧
      IsApproxQuadraticKKTPoint Q A b c (run.points k) y
        (Q *ᵥ run.points k + c - Aᵀ *ᵥ y) ε
  let history (run : IndefiniteQpDenseRunData m n) (k : ℕ) :=
    run.points 0 = x₀ ∧ ∀ j < k, run.points j ∈ quadraticProgramFeasible A b ∧
      (∀ i, 0 < run.points j i) ∧ ε < indefiniteQpObjectiveRatio Q c x₀ (run.points j) z ∧
      indefiniteQpDenseRecordedStep Q A c (run.points j) ε z
        (run.columns j) (run.index j) (run.residual j) (run.points (j + 1)) (run.result j)
  let halted (run : IndefiniteQpDenseRunData m n) (k : ℕ) :=
    history run k ∧ (∀ j, j + 1 < k → run.result j = none) ∧ (yes run k ∨ kkt run k)
  let live (run : IndefiniteQpDenseRunData m n) (k : ℕ) :=
    history run k ∧ (∀ j < k, run.result j = none) ∧ run.points k ∈ quadraticProgramFeasible A b ∧
      (∀ i, 0 < run.points k i) ∧ Φ (run.points k) - Φ x₀ ≤ -(k : ℝ) * (2 / 96)
  have hprimal (run : IndefiniteQpDenseRunData m n) (k : ℕ) (hl : live run k)
      (hguard : indefiniteQpObjectiveRatio Q c x₀ (run.points k) z ≤ ε) : halted run k := by
    obtain ⟨hpre, hnone, hx, _, _⟩ := hl
    refine ⟨hpre, fun j hj ↦ hnone j (Nat.lt_of_succ_lt hj), Or.inl ⟨hnone, hguard, ?_⟩⟩
    exact denseApprox_of_primalGuard hbd hx₀ hx hε.le hε' hz hrange (hgap x₀ hx₀ hp₀) hguard
  have hrun (t : ℕ) : (∃ k ≤ t, ∃ run, halted run k) ∨ ∃ run, live run t := by
    induction t with
    | zero =>
      let r₀ : IndefiniteQpDenseRunData m n :=
        ⟨fun _ ↦ x₀, 0, fun _ ↦ ⟨0, Nat.sub_pos_of_lt hm⟩, 0, fun _ ↦ none⟩
      exact Or.inr ⟨r₀, ⟨rfl, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩,
        (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim), hx₀, hp₀, by simp [r₀]⟩
    | succ t ih =>
      rcases ih with ⟨k, hkt, run, hrun⟩ | ⟨run, hl⟩
      · exact Or.inl ⟨k, hkt.trans (Nat.le_succ _), run, hrun⟩
      · by_cases hg : indefiniteQpObjectiveRatio Q c x₀ (run.points t) z ≤ ε
        · exact Or.inl ⟨t, Nat.le_succ _, run, hprimal run t hl hg⟩
        · obtain ⟨⟨hzero, hpre⟩, hnone, hx, hp, hdecr⟩ := hl
          obtain ⟨X, i, residual, next, out, hrecord, houtcome⟩ :=
            indefiniteQpDenseIteration_certified hm hQ hA hx hp hu huneg hbd hε hz hrange
              (hgapBound (run.points t) hx)
          let nextRun := run.extend t X i residual next out
          have hprefix : history nextRun (t + 1) := by
            refine ⟨?_, fun j hj ↦ ?_⟩
            · simpa [nextRun, IndefiniteQpDenseRunData.extend] using hzero
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
              · have hjt : j ≠ t := hlt.ne
                have hjt' : j ≠ t + 1 := (hlt.trans (Nat.lt_succ_self _)).ne
                have hjs : j + 1 ≠ t + 1 := (Nat.succ_lt_succ hlt).ne
                simpa only [nextRun, IndefiniteQpDenseRunData.extend, Function.update_of_ne hjt,
                  Function.update_of_ne hjt', Function.update_of_ne hjs] using hpre j hlt
              · subst j
                simpa only [nextRun, IndefiniteQpDenseRunData.extend, Function.update_self,
                  Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self t))] using
                    (show run.points t ∈ quadraticProgramFeasible A b ∧
                      (∀ j, 0 < run.points t j) ∧
                      ε < indefiniteQpObjectiveRatio Q c x₀ (run.points t) z ∧
                      indefiniteQpDenseRecordedStep Q A c (run.points t) ε z
                        X i residual next out from ⟨hx, hp, lt_of_not_ge hg, hrecord⟩)
          have hprev (j : ℕ) (hj : j < t) : nextRun.result j = none := by
            simpa only [nextRun, IndefiniteQpDenseRunData.extend, Function.update_of_ne hj.ne]
              using hnone j hj
          have hpoint : nextRun.points (t + 1) = next := by
            simp [nextRun, IndefiniteQpDenseRunData.extend]
          have hout : nextRun.result t = out := by simp [nextRun, IndefiniteQpDenseRunData.extend]
          rcases out with _ | y
          · obtain ⟨hf, hpos, hdrop⟩ := houtcome
            refine Or.inr ⟨nextRun, hprefix, ?_, (by simpa only [hpoint] using hf),
              (by simpa only [hpoint] using hpos), ?_⟩
            · intro j hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hh | rfl
              · exact hprev j hh
              · exact hout
            · rw [hpoint]
              change Φ next - Φ (run.points t) ≤ -(2 / 96) at hdrop
              push_cast
              linarith only [hdecr, hdrop]
          · refine Or.inl ⟨t + 1, le_rfl, nextRun, hprefix,
              (fun j hj ↦ hprev j (Nat.lt_of_succ_lt_succ hj)),
              Or.inr ⟨t, y, rfl, hout, ?_⟩⟩
            rw [hpoint]
            exact houtcome
  obtain ⟨k, hk, run, hd⟩ : ∃ k ≤ K, ∃ run, halted run k := by
    rcases hrun K with h | ⟨run, hl⟩
    · exact h
    · have hl' := hl
      obtain ⟨_, _, hf, hp, hdrop⟩ := hl
      have hc := Nat.le_ceil ((ν * (-Real.log ε) + (n : ℝ) * Real.log ((n : ℝ) + 1)) / (2 / 96))
      have hc' : (ν * (-Real.log ε) + (n : ℝ) * Real.log ((n : ℝ) + 1)) / (2 / 96) ≤ (K : ℝ) := by
        simpa only [K, indefiniteQpApproximateIterationBound, Fintype.card_fin] using hc
      have hbudget := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2 / 96)).mp hc'
      have hpot : Φ (run.points K) - Φ x₀ ≤ ν * Real.log ε - (n : ℝ) * Real.log ((n : ℝ) + 1) := by
        linarith only [hbudget, hdrop]
      have houter : run.points K ∈ indefiniteQpCoordinateEllipsoid A b x₀ n := by
        simpa only [Fintype.card_fin] using hout hf
      have hstop := densePrimalGuard_of_budget hε hν houter hp₀ hp (hgap x₀ hx₀ hp₀)
        (hgap (run.points K) hf hp) hpot
      exact ⟨K, le_rfl, run, hprimal run K hl' hstop⟩
  obtain ⟨⟨hzero, hpre⟩, hprevious, hresult⟩ := hd
  have hcost := theorem_9_28 hn hm hε hε' hk Q A c
    (fun j ↦ quadraticProgramObjective Q c (run.points j) - z)
    (fun j ↦ hgap (run.points j) (hpre j j.isLt).1 (hpre j j.isLt).2.1)
    (fun j ↦ run.points j) (fun j ↦ run.residual j)
    (fun j i ↦ run.columns j i 0) (fun j i ↦ run.columns j i (run.index j).succ)
    (fun j ↦ run.columns j)
  exact ⟨k, run, hk, hzero, hpre, hprevious, hresult, by
    simpa only [indefiniteQpDenseRecordedRunCost, Nat.cast_sum] using hcost⟩

end Ye
