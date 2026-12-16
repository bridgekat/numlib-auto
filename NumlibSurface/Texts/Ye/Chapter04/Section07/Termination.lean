/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section07.Algorithm

/-!
# Ye, Section 4.7: Mixed complementarity and quadratic-program complexity

The symmetric potential decreases by at least $1/6$ until the tolerance is met.
The lower bound on the potential yields the iteration bound from Theorem 4.13
for mixed monotone complementarity and convex quadratic programming [ye1997interior].

## Main results

* `Ye.monotonePotentialComplexity` includes the initial barrier excess.
* `Ye.monotonePotentialComplexity_centralStart` gives the displayed order at a central start.
* `Ye.quadraticProgram_monotonePotentialComplexity` applies the bound to convex
  quadratic primal and dual objectives.

## Deviations from the source

* **§4.7, complexity** (reading). The bound for an arbitrary start retains the initial barrier
  excess, which vanishes at a central start. See `Ye.monotonePotentialComplexity`.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {n m : Type*} [Fintype n] [Fintype m] [Nonempty n]
variable {M : Matrix (n ⊕ m) (n ⊕ m) ℝ} {b : (n ⊕ m) → ℝ}

/-- **Section 4.7** of [ye1997interior]. Mixed monotone potential reduction
reaches the tolerance in at most $\lceil 6(\sqrt n\log(g_0/\epsilon)+E_0)\rceil_+$
iterations, with the initial analytic barrier excess $E_0$ retained.

**Reading.** The source states the complexity bound of Theorem 4.13 for the extension. As in
`Ye.theorem_4_13`, the bound for an arbitrary start is read with the initial excess $E_0$,
which vanishes at a central start (`Ye.monotonePotentialComplexity_centralStart`). -/
theorem monotonePotentialComplexity (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {ε : ℝ} (hε : 0 < ε) (p₀ : MonotonePotentialState M b) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    let B := ρ * Real.log (p₀.gap / ε) + p₀.barrierExcess
    ∃ k ≤ ⌈6 * B⌉₊, (monotonePotentialRun hM hε p₀ k).gap ≤ ε := by
  intro ρ B
  let N : ℝ := Fintype.card n
  let p := monotonePotentialRun hM hε p₀
  let K : ℕ := ⌈6 * B⌉₊
  have hρ : 0 < ρ := by positivity
  have hbudget : p₀.potential = N * Real.log N + ρ * Real.log ε + B := by
    rw [p₀.potential_eq]
    change N * Real.log N + p₀.barrierExcess + ρ * Real.log p₀.gap =
      N * Real.log N + ρ * Real.log ε + (ρ * Real.log (p₀.gap / ε) + p₀.barrierExcess)
    rw [Real.log_div p₀.gap_pos.ne' hε.ne']
    ring
  have hK : B ≤ (K : ℝ) * (1 / 6) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 6)).mp
    rw [show B / (1 / 6) = 6 * B by ring]
    exact Nat.le_ceil _
  change ∃ k ≤ K, (p k).gap ≤ ε
  by_contra! hnone
  have hdesc (k : ℕ) (hk : k ≤ K) :
      (p k).potential ≤ p₀.potential - (k : ℝ) * (1 / 6) := by
    induction k with
    | zero => simp [p]
    | succ k ih =>
      have hstep : (p (k + 1)).potential ≤ (p k).potential - 1 / 6 :=
        (monotonePotentialRun_succ_iteration hM hε p₀ k).decrease (hnone (k + 1) hk)
      have hprev := ih ((Nat.le_succ k).trans hk)
      push_cast
      linarith only [hstep, hprev]
  have hlast := (p K).potential_eq
  change (p K).potential = N * Real.log N + (p K).barrierExcess +
    ρ * Real.log (p K).gap at hlast
  have hbar := (p K).barrierExcess_nonneg
  have hlog := mul_lt_mul_of_pos_left (Real.log_lt_log hε (hnone K le_rfl)) hρ
  linarith only [hdesc K le_rfl, hlast, hbar, hlog, hbudget, hK]

/-- At a central start the mixed potential method has the same
$O(\sqrt n\log(g_0/\epsilon))$ bound as the linear-programming method. -/
theorem monotonePotentialComplexity_centralStart (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {ε : ℝ} (hε : 0 < ε) (p₀ : MonotonePotentialState M b)
    (hc : ∀ i, p₀.x i * p₀.s i = p₀.gap / Fintype.card n) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    ∃ k ≤ ⌈6 * ρ * Real.log (p₀.gap / ε)⌉₊,
      (monotonePotentialRun hM hε p₀ k).gap ≤ ε := by
  have h := monotonePotentialComplexity hM hε p₀
  have hbar := (analyticPrimalDualPotential_min p₀.x_pos p₀.s_pos).2.mpr hc
  have hzero : p₀.barrierExcess = 0 := sub_eq_zero.mpr hbar
  dsimp only at h
  rw [hzero, add_zero, ← mul_assoc] at h
  exact h

/-- **Section 4.7** of [ye1997interior] for convex quadratic programming.
The mixed run gives a strictly positive primal and slack pair satisfying the
quadratic program's affine equations, with primal–dual objective gap at most $\epsilon$. -/
theorem quadraticProgram_monotonePotentialComplexity
    (Q : Matrix n n ℝ) (A : Matrix m n ℝ) (hQ : Q.PosSemidef) (b₀ : m → ℝ) (c : n → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (p₀ : MonotonePotentialState (quadraticProgramComplementarityMatrix Q A)
      (Sum.elim c (-b₀))) :
    let hM := quadraticProgramComplementarityMatrix_monotone Q A hQ.dotProduct_mulVec_nonneg
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    ∃ k ≤ ⌈6 * (ρ * Real.log (p₀.gap / ε) + p₀.barrierExcess)⌉₊,
      let p := monotonePotentialRun hM hε p₀ k
      p.x ∈ quadraticProgramFeasible A b₀ ∧
        QuadraticProgramDualFeasible Q A c p.x p.y p.s ∧
        quadraticProgramObjective Q c p.x -
          quadraticProgramDualObjective Q b₀ p.y p.x ≤ ε := by
  intro hM ρ
  obtain ⟨k, hk, hgap⟩ := monotonePotentialComplexity hM hε p₀
  let p := monotonePotentialRun hM hε p₀ k
  obtain ⟨hAx, hstat⟩ :=
    (quadraticProgramComplementarityMatrix_affine_iff Q A b₀ p.y c p.x p.s).mp p.affine
  have hx : p.x ∈ quadraticProgramFeasible A b₀ := ⟨hAx, fun i ↦ (p.x_pos i).le⟩
  have hd : QuadraticProgramDualFeasible Q A c p.x p.y p.s :=
    ⟨hstat, fun i ↦ (p.x_pos i).le, fun i ↦ (p.s_pos i).le⟩
  exact ⟨k, hk, hx, hd, (quadraticProgram_gap_eq_dotProduct hx hd).trans_le hgap⟩

end Ye
