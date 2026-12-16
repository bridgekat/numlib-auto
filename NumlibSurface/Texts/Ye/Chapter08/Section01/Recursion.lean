/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section01.FirstTerminal
import NumlibSurface.Texts.Ye.Chapter08.Section01.Successor

/-!
# Ye, Section 8.1.1–8.1.2: The recursive nested-polytope algorithm

The algorithm starts with the canonical vector at the square initial
block. It runs to the first stopping index at each level and appends the
next slab to that terminal vector. The stopping test is the strict
$3/4$ threshold of the affine run in Theorem 3.9. The reduction carries over
across the append, so the total number of steps is bounded by
$12k\log(\bar w^k/\epsilon)$ [ye1997interior].
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}

/-- **Section 8.1.1** of [ye1997interior]. A terminal vector and
cumulative step count are obtained from the first-terminal run at the
initial block, then successively by appending one slab and recentering. -/
inductive nestedPolytopeIteration (P : NestedPolytopes m n) :
    (k : ℕ) → (hk : k ≤ n) → (Fin k × Bool → ℝ) → ℕ → Prop
  | initial {t : ℕ}
      (ht : IsFirstAffinePotentialTerminal (P.slabMatrix P.initial_le)
        (P.slabRhs P.initial_le) (P.initialPrimal P.initial_le) t) :
      nestedPolytopeIteration P (Fintype.card m) P.initial_le
        (affinePotentialRun (P.slabMatrix P.initial_le) (P.slabRhs P.initial_le)
          (P.initialPrimal P.initial_le) t) t
  | successor {k : ℕ} (hk : k + 1 ≤ n) {u : Fin k × Bool → ℝ} {T t : ℕ}
      (hprev : nestedPolytopeIteration P k (Nat.le_of_succ_le hk) u T)
      (ht : IsFirstAffinePotentialTerminal (P.slabMatrix hk) (P.slabRhs hk)
        (P.extendPrimal hk u) t) :
      nestedPolytopeIteration P (k + 1) hk
        (affinePotentialRun (P.slabMatrix hk) (P.slabRhs hk) (P.extendPrimal hk u) t) (T + t)

/-- A level reached by the recursive run is at or beyond its initial block. -/
theorem nestedPolytopeIteration.initial_le {P : NestedPolytopes m n}
    {k T : ℕ} {hk : k ≤ n} {u : Fin k × Bool → ℝ}
    (hr : nestedPolytopeIteration P k hk u T) : Fintype.card m ≤ k := by
  induction hr with
  | initial => exact le_rfl
  | successor _ _ _ ih => exact ih.trans (Nat.le_succ _)

private theorem NestedPolytopes.exists_firstTerminal [Nonempty m] (P : NestedPolytopes m n)
    {k : ℕ} (hk : k ≤ n) (hmk : Fintype.card m ≤ k) {ε : ℝ} (hε : P.HasMargin ε)
    {x : Fin k × Bool → ℝ} (hx : x ∈ primalAnalyticCone (P.slabMatrix hk)) :
    ∃ t, IsFirstAffinePotentialTerminal (P.slabMatrix hk) (P.slabRhs hk) x t := by
  have hk₀ := (Fintype.card_pos (α := m)).trans_le hmk
  let : Nonempty (Fin k) := ⟨⟨0, hk₀⟩⟩
  obtain ⟨y, hy⟩ := (P.existsUnique_dualAnalyticCenter hε hk hmk).exists
  exact (existsUnique_affinePotentialRun_firstTerminal _
    (P.slabMatrix_linearIndependent hk hmk) hx hy).exists

private theorem NestedPolytopes.firstTerminal_spec [Nonempty m] (P : NestedPolytopes m n)
    {k : ℕ} (hk : k ≤ n) (hmk : Fintype.card m ≤ k) {ε : ℝ} (hε : P.HasMargin ε)
    {x : Fin k × Bool → ℝ} (hx : x ∈ primalAnalyticCone (P.slabMatrix hk)) {t : ℕ}
    (ht : IsFirstAffinePotentialTerminal (P.slabMatrix hk) (P.slabRhs hk) x t) :
    let u := affinePotentialRun (P.slabMatrix hk) (P.slabRhs hk) x t
    let y := primalCenterDualFit (P.slabMatrix hk) (P.slabRhs hk) u
    u ∈ primalAnalyticCone (P.slabMatrix hk) ∧ P.slabRhs hk ⬝ᵥ u = 2 * (k : ℝ) ∧
      (y ∈ strictAnalyticPolytope (P.slabMatrix hk) (P.slabRhs hk) ∧
        primalDualCenterProximity u (polytopeSlack (P.slabMatrix hk) (P.slabRhs hk) y) < 3 / 4 ∧
        dualCenterProximity (P.slabMatrix hk)
          (polytopeSlack (P.slabMatrix hk) (P.slabRhs hk) y) < 3 / 4) ∧
      P.potential hk u - P.potential hk x ≤ -(t : ℝ) / 6 := by
  have hk₀ := (Fintype.card_pos (α := m)).trans_le hmk
  let : Nonempty (Fin k) := ⟨⟨0, hk₀⟩⟩
  obtain ⟨z, hz⟩ := hε.exists_slack_ge hk
  have hstrict : z ∈ strictAnalyticPolytope (P.slabMatrix hk) (P.slabRhs hk) :=
    fun i => hε.1.trans_le (hz i)
  have hA := P.slabMatrix_linearIndependent hk hmk
  have hs := ht.normalized_center hA hx hstrict
  have hn : (Fintype.card (Fin k × Bool) : ℝ) = 2 * (k : ℝ) := by
    simp [Fintype.card_prod, mul_comm]
  refine ⟨hs.1, hs.2.1.trans hn, hs.2.2, ?_⟩
  exact ht.decrease hA hx hstrict

/-- **Equation (8.3)** of [ye1997interior]. Every terminal output of the
recursive algorithm is normalized and gives a strictly feasible fitted
$(3/4)$-approximate center. Its potential has decreased by at least
one sixth per cumulative step relative to the canonical initialization. -/
theorem nestedPolytopeIteration.spec [Nonempty m] {P : NestedPolytopes m n}
    {k T : ℕ} {hk : k ≤ n} {u : Fin k × Bool → ℝ}
    (hr : nestedPolytopeIteration P k hk u T) {ε : ℝ} (hε : P.HasMargin ε) :
    let y := primalCenterDualFit (P.slabMatrix hk) (P.slabRhs hk) u
    u ∈ primalAnalyticCone (P.slabMatrix hk) ∧
      P.slabRhs hk ⬝ᵥ u = 2 * (k : ℝ) ∧
      (y ∈ strictAnalyticPolytope (P.slabMatrix hk) (P.slabRhs hk) ∧
        primalDualCenterProximity u (polytopeSlack (P.slabMatrix hk) (P.slabRhs hk) y) < 3 / 4 ∧
        dualCenterProximity (P.slabMatrix hk)
          (polytopeSlack (P.slabMatrix hk) (P.slabRhs hk) y) < 3 / 4) ∧
      P.potential hk u - P.potential hk (P.initialPrimal hk) ≤ -(T : ℝ) / 6 := by
  induction hr with
  | initial ht =>
    exact P.firstTerminal_spec P.initial_le le_rfl hε
      (P.initialPrimal_mem_primalCone hε P.initial_le) ht
  | @successor j hnext x Told t hprev ht ih =>
    let hprior := Nat.le_of_succ_le hnext
    have hstart := P.extendPrimal_mem_primalCone hε hnext ih.1
    have hs := P.firstTerminal_spec hnext (hprev.initial_le.trans (Nat.le_succ _)) hε hstart ht
    refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
    have hcarry := P.extendPrimal_potential_difference hε hnext ih.2.1
    have hprevdrop := ih.2.2.2
    have hnewdrop := hs.2.2.2
    change P.potential hprior x - P.potential hprior (P.initialPrimal hprior) ≤
      -(Told : ℝ) / 6 at hprevdrop
    rw [Nat.cast_add]
    linarith only [hcarry, hprevdrop, hnewdrop]

/-- With a common positive margin, the recursive procedure reaches every
prefix at or beyond the square initial block. -/
theorem exists_nestedPolytopeIteration [Nonempty m] (P : NestedPolytopes m n)
    {ε : ℝ} (hε : P.HasMargin ε) {k : ℕ} (hmk : Fintype.card m ≤ k) (hk : k ≤ n) :
    ∃ (u : Fin k × Bool → ℝ) (T : ℕ), nestedPolytopeIteration P k hk u T := by
  revert hk
  induction hmk with
  | refl =>
    intro hk
    obtain ⟨t, ht⟩ :=
      P.exists_firstTerminal hk le_rfl hε (P.initialPrimal_mem_primalCone hε hk)
    exact ⟨_, t, nestedPolytopeIteration.initial ht⟩
  | @step j hj ih =>
    intro hk
    obtain ⟨u, T, hprev⟩ := ih (Nat.le_of_succ_le hk)
    have hx := P.extendPrimal_mem_primalCone hε hk (hprev.spec hε).1
    obtain ⟨t, ht⟩ := P.exists_firstTerminal hk (Nat.le_trans hj (Nat.le_succ _)) hε hx
    exact ⟨_, T + t, nestedPolytopeIteration.successor hk hprev ht⟩

/-- The trace to a terminal level includes each earlier prefix, with a
cumulative count bounded by the terminal count. -/
theorem nestedPolytopeIteration.prefix {P : NestedPolytopes m n}
    {k T : ℕ} {hk : k ≤ n} {u : Fin k × Bool → ℝ} (hr : nestedPolytopeIteration P k hk u T)
    {j : ℕ} (hmj : Fintype.card m ≤ j) (hjk : j ≤ k) :
    ∃ (x : Fin j × Bool → ℝ) (S : ℕ), S ≤ T ∧
      nestedPolytopeIteration P j (hjk.trans hk) x S := by
  revert hjk
  induction hr with
  | @initial t ht =>
    intro hjk
    obtain rfl := le_antisymm hjk hmj
    exact ⟨_, t, le_rfl, nestedPolytopeIteration.initial ht⟩
  | @successor l hnext w Told t hprev hterm ih =>
    intro hjl
    by_cases hj : j ≤ l
    · obtain ⟨x, S, hS, htrace⟩ := ih hj
      exact ⟨x, S, hS.trans (Nat.le_add_right _ _), htrace⟩
    · have heq : j = l + 1 := by omega
      subst j
      exact ⟨_, Told + t, le_rfl, nestedPolytopeIteration.successor hnext hprev hterm⟩

/-- Every prefix of the trace has a fitted approximate center and uses
at most the terminal number of iterations. -/
theorem nestedPolytopeIteration.approximate_prefix [Nonempty m] {P : NestedPolytopes m n}
    {k T : ℕ} {hk : k ≤ n} {u : Fin k × Bool → ℝ} (hr : nestedPolytopeIteration P k hk u T)
    {ε : ℝ} (hε : P.HasMargin ε) {j : ℕ} (hmj : Fintype.card m ≤ j) (hjk : j ≤ k) :
    let hj := hjk.trans hk
    ∃ (x : Fin j × Bool → ℝ) (S : ℕ), S ≤ T ∧ nestedPolytopeIteration P j hj x S ∧
      let y := primalCenterDualFit (P.slabMatrix hj) (P.slabRhs hj) x
      y ∈ strictAnalyticPolytope (P.slabMatrix hj) (P.slabRhs hj) ∧
        primalDualCenterProximity x (polytopeSlack (P.slabMatrix hj) (P.slabRhs hj) y) < 3 / 4 ∧
        dualCenterProximity (P.slabMatrix hj)
          (polytopeSlack (P.slabMatrix hj) (P.slabRhs hj) y) < 3 / 4 := by
  obtain ⟨x, S, hS, hp⟩ := hr.prefix hmj hjk
  exact ⟨x, S, hS, hp, (hp.spec hε).2.2.1⟩

/-- The cumulative number of iterations obeys the explicit bound in
the proof of Theorem 8.2. -/
theorem nestedPolytopeIteration.steps_le [Nonempty m] {P : NestedPolytopes m n}
    {k T : ℕ} {hk : k ≤ n} {u : Fin k × Bool → ℝ} (hr : nestedPolytopeIteration P k hk u T)
    {ε : ℝ} (hε : P.HasMargin ε) (hk₀ : 0 < k) :
    (T : ℝ) ≤ 12 * (k : ℝ) * Real.log (P.maxHalfWidth hk hk₀ / ε) := by
  have hs := hr.spec hε
  have hlow := lemma_8_1 P hk hk₀ hε hs.1
  have hup := P.initialPrimal_potential_le hε hk hk₀
  have hW : 0 < P.maxHalfWidth hk hk₀ :=
    (hε.1.trans_le (hε.le_halfWidth (Fin.castLE hk ⟨0, hk₀⟩))).trans_le
      (P.halfWidth_le_maxHalfWidth hk hk₀ ⟨0, hk₀⟩)
  have hdrop := hs.2.2.2
  rw [Real.log_div hW.ne' hε.1.ne']
  nlinarith only [hlow, hup, hdrop]

/-- **Theorem 8.2** of [ye1997interior]. The recursive algorithm reaches
approximate centers through level $k$ in at most
$12k\log(\bar w^k/\epsilon)$ potential-reduction steps. Its run records
the terminal states of the intervening prefixes. -/
theorem theorem_8_2 [Nonempty m] (P : NestedPolytopes m n)
    {ε : ℝ} (hε : P.HasMargin ε) {k : ℕ} (hmk : Fintype.card m ≤ k) (hk : k ≤ n) :
    let hk₀ := (Fintype.card_pos (α := m)).trans_le hmk
    ∃ (u : Fin k × Bool → ℝ) (T : ℕ), nestedPolytopeIteration P k hk u T ∧
      (T : ℝ) ≤ 12 * (k : ℝ) * Real.log (P.maxHalfWidth hk hk₀ / ε) := by
  obtain ⟨u, T, hr⟩ := exists_nestedPolytopeIteration P hε hmk hk
  exact ⟨u, T, hr, hr.steps_le hε ((Fintype.card_pos (α := m)).trans_le hmk)⟩

end Ye
