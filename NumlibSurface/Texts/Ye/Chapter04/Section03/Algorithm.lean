/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section05
import NumlibSurface.Texts.Ye.Chapter04.Section03.LineSearch

/-!
# Ye, Section 4.3: Potential reduction algorithm, Algorithm 4.3

Algorithm 4.3 of [ye1997interior] reduces the primal–dual potential $\psi_{n+\rho}$ with
$\rho=\sqrt n$. Each outer iteration searches the affine dual family and accepts a minimizing dual
trial when it improves the potential. It then searches the primal ray formed with the accepted
dual objective value. An iteration that continues past both searches decreases the potential by
at least $1/20$.

## Main results

* Algorithm 4.3, `Ye.IsPrimalDualPotentialIteration` and `Ye.primalDualPotentialRun`: the
  sequential dual and primal searches with a tolerance exit.
* `Ye.primalDualPotentialRun_reaches_gap_le` bounds the number of iterations from any strictly
  feasible start, including the initial analytic barrier excess.
* Corollary 4.10, `Ye.corollary_4_10`. From a central start the run reaches gap $\epsilon$
  within $\lceil 20\sqrt n\log(g_0/\epsilon)\rceil_+$ iterations.

## Deviations from the source

* **Algorithm 4.3** (reading). The minimizations in Steps 2 and 3 range over strictly feasible
  trials, and a trial with gap at most the tolerance can end either search, since the
  infimum need not be attained. See `Ye.IsPrimalDualPotentialIteration`.
* **Corollary 4.10** (typo). The source refers to Algorithm 4.9; the intended algorithm is
  Algorithm 4.3. See `Ye.corollary_4_10`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A strictly feasible primal-dual state of the LP potential reduction method. -/
structure PrimalDualPotentialState (P : LinearProgram m n) where
  x : n → ℝ
  ys : (m → ℝ) × (n → ℝ)
  primalInterior : x ∈ P.primalInterior
  dualInterior : ys ∈ P.dualInterior

namespace PrimalDualPotentialState

variable {P : LinearProgram m n}

/-- The objective gap of an iterate. -/
def gap (q : PrimalDualPotentialState P) : ℝ := P.dualityGap q.x q.ys

/-- The primal-dual potential of an iterate. -/
noncomputable def potential (q : PrimalDualPotentialState P) (ρ : ℝ) : ℝ :=
  lpPrimalDualPotential ρ q.x q.ys.2

/-- The gap is the sum of the complementarity products. -/
theorem gap_eq_dotProduct (q : PrimalDualPotentialState P) : q.gap = q.x ⬝ᵥ q.ys.2 :=
  LinearProgram.dualityGap_eq_dotProduct q.primalInterior.1 q.dualInterior.1

/-- Strictly feasible states have positive gap when the dimension is positive. -/
theorem gap_pos [Nonempty n] (q : PrimalDualPotentialState P) : 0 < q.gap := by
  rw [gap_eq_dotProduct, dotProduct]
  exact Finset.sum_pos (fun i _ => mul_pos (q.primalInterior.2 i) (q.dualInterior.2 i))
    Finset.univ_nonempty

/-- The analytic potential in excess of its central value. -/
noncomputable def barrierExcess (q : PrimalDualPotentialState P) : ℝ :=
  analyticPrimalDualPotential q.x q.ys.2 -
    (Fintype.card n : ℝ) * Real.log (Fintype.card n)

/-- The analytic potential is at least its central value. -/
theorem barrierExcess_nonneg [Nonempty n] (q : PrimalDualPotentialState P) :
    0 ≤ q.barrierExcess :=
  sub_nonneg.mpr (analyticPrimalDualPotential_min q.primalInterior.2 q.dualInterior.2).1

/-- The weighted potential splits into the central value, the barrier excess, and
the logarithm of the objective gap. -/
theorem potential_eq_barrierExcess_add_log_gap (q : PrimalDualPotentialState P) (ρ : ℝ) :
    q.potential ρ = (Fintype.card n : ℝ) * Real.log (Fintype.card n) +
      q.barrierExcess + ρ * Real.log q.gap := by
  rw [potential, lpPrimalDualPotential_eq, gap_eq_dotProduct, barrierExcess]
  ring

end PrimalDualPotentialState

variable [DecidableEq m] [DecidableEq n]

/-- The accepted dual line-search update in Algorithm 4.3 either leaves the
old pair in place when no trial improves it, or takes a strictly improving minimizer. -/
def IsDualPotentialSearchUpdate (P : LinearProgram m n) (ρ : ℝ)
    (q : PrimalDualPotentialState P) (ys : (m → ℝ) × (n → ℝ)) : Prop :=
  let D := dualPotentialSearchDomain P q.x ρ
  let f := fun z => lpPrimalDualPotential ρ q.x (dualPotentialTrial P q.x z ρ).2
  (ys = q.ys ∧ ∀ z ∈ D, q.potential ρ ≤ f z) ∨
    ∃ z ∈ D, ys = dualPotentialTrial P q.x z ρ ∧ IsMinOn f D z ∧ f z < q.potential ρ

/-- The accepted dual state has potential no higher than the old state or any
strictly feasible candidate in the affine family. -/
theorem IsDualPotentialSearchUpdate.potential_le {P : LinearProgram m n} {ρ : ℝ}
    {q : PrimalDualPotentialState P} {ys : (m → ℝ) × (n → ℝ)}
    (h : IsDualPotentialSearchUpdate P ρ q ys) :
    let D := dualPotentialSearchDomain P q.x ρ
    let f := fun z => lpPrimalDualPotential ρ q.x (dualPotentialTrial P q.x z ρ).2
    lpPrimalDualPotential ρ q.x ys.2 ≤ q.potential ρ ∧
      ∀ z ∈ D, lpPrimalDualPotential ρ q.x ys.2 ≤ f z := by
  rcases h with ⟨rfl, hbest⟩ | ⟨z, _, rfl, hmin, hbetter⟩
  · exact ⟨le_rfl, hbest⟩
  · exact ⟨hbetter.le, isMinOn_iff.mp hmin⟩

/-- A dual search either supplies a tolerance exit or an accepted dual state.
An empty candidate family leaves the dual state unchanged. -/
theorem exists_dualPotentialSearch_gap_le_or_update [Nonempty n]
    (P : LinearProgram m n) (q : PrimalDualPotentialState P) {ρ ε : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) :
    (∃ z ∈ dualPotentialSearchDomain P q.x ρ,
      P.dualityGap q.x (dualPotentialTrial P q.x z ρ) ≤ ε) ∨
    ∃ ys ∈ P.dualInterior, IsDualPotentialSearchUpdate P ρ q ys := by
  let D := dualPotentialSearchDomain P q.x ρ
  let f := fun z => lpPrimalDualPotential ρ q.x (dualPotentialTrial P q.x z ρ).2
  by_cases hD : D.Nonempty
  · rcases exists_dualPotentialSearch_gap_le_or_isMinOn P q.primalInterior.2 hρ hε hD with
      ⟨z, hz, htol⟩ | ⟨z, hz, hmin⟩
    · left
      refine ⟨z, hz, ?_⟩
      rw [LinearProgram.dualityGap_eq_dotProduct q.primalInterior.1
        (show dualPotentialTrial P q.x z ρ ∈ P.dualInterior from hz).1]
      exact htol
    · right
      by_cases hbetter : f z < q.potential ρ
      · exact ⟨dualPotentialTrial P q.x z ρ, hz, Or.inr ⟨z, hz, rfl, hmin, hbetter⟩⟩
      · exact ⟨q.ys, q.dualInterior, Or.inl ⟨rfl, fun t ht =>
          (le_of_not_gt hbetter).trans (isMinOn_iff.mp hmin t ht)⟩⟩
  · right
    exact ⟨q.ys, q.dualInterior, Or.inl ⟨rfl, fun t ht => (hD ⟨t, ht⟩).elim⟩⟩

/-- **Algorithm 4.3** of [ye1997interior], with a tolerance exit. Once the
current gap is at most the tolerance the state is kept fixed. Otherwise the dual
search can return a tolerance point. If it continues, it accepts the minimizing
dual trial only on strict improvement and then searches the primal ray formed at
the accepted dual objective. The primal search may also stop at a tolerance point.

**Reading.** Steps 2 and 3 of the source take $\arg\min$ of the potential over the dual
family and over the primal ray. The potential is defined only at strictly feasible trials,
so the minimizations range over those, and the minimum need not be attained when the
infimum is approached at the boundary. A strictly feasible trial whose gap is at most the
positive tolerance therefore ends either search;
`Ye.exists_dualPotentialSearch_gap_le_or_isMinOn` and
`Ye.exists_primalPotentialRay_gap_le_or_isMinOn` show that one of the two alternatives always
exists. -/
def IsPrimalDualPotentialIteration (P : LinearProgram m n) (ε : ℝ)
    (q next : PrimalDualPotentialState P) : Prop :=
  let ρ := Real.sqrt (Fintype.card n : ℝ)
  let z := P.dualObjective next.ys
  let f := fun t => lpPrimalDualPotential ρ (primalPotentialRay P q.x z ρ t) next.ys.2
  (q.gap ≤ ε ∧ next = q) ∨
    (ε < q.gap ∧
      ((∃ t ∈ dualPotentialSearchDomain P q.x ρ,
        next.x = q.x ∧ next.ys = dualPotentialTrial P q.x t ρ ∧ next.gap ≤ ε) ∨
      (IsDualPotentialSearchUpdate P ρ q next.ys ∧
        ∃ t ∈ primalPotentialRayDomain P q.x z ρ,
          next.x = primalPotentialRay P q.x z ρ t ∧
            (next.gap ≤ ε ∨ IsMinOn f (primalPotentialRayDomain P q.x z ρ) t))))

/-- A strictly feasible state admits an outer iteration. The positive tolerance
allows the search to stop before a potential infimum at the boundary. -/
theorem exists_primalDualPotentialIteration [Nonempty n] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε) (q : PrimalDualPotentialState P) :
    ∃ next, IsPrimalDualPotentialIteration P ε q next := by
  let ρ := Real.sqrt (Fintype.card n : ℝ)
  have hρ : 0 < ρ := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast Fintype.card_pos (α := n)
  by_cases htol : q.gap ≤ ε
  · exact ⟨q, Or.inl ⟨htol, rfl⟩⟩
  have hbefore : ε < q.gap := lt_of_not_ge htol
  rcases exists_dualPotentialSearch_gap_le_or_update P q hρ hε with
    ⟨z, hz, htol'⟩ | ⟨ys, hys, hupdate⟩
  · let next : PrimalDualPotentialState P :=
      ⟨q.x, dualPotentialTrial P q.x z ρ, q.primalInterior, hz⟩
    exact ⟨next, Or.inr ⟨hbefore, Or.inl ⟨z, hz, rfl, rfl, htol'⟩⟩⟩
  · let z := P.dualObjective ys
    let u := primalPotentialRay P q.x z ρ
    have hG := isUnit_lpScaledGram_det_of_linearIndependent P hA q.primalInterior.2
    rcases exists_primalPotentialRay_gap_le_or_isMinOn P q.primalInterior hys hG hρ hε with
      ⟨t, ht, htol'⟩ | ⟨t, ht, hmin⟩
    · let next : PrimalDualPotentialState P := ⟨u t, ys, ht.2, hys⟩
      have hgap := next.gap_eq_dotProduct
      have hnext : next.gap ≤ ε := hgap.trans_le htol'
      exact ⟨next, Or.inr ⟨hbefore, Or.inr ⟨hupdate, t, ht, rfl, Or.inl hnext⟩⟩⟩
    · let next : PrimalDualPotentialState P := ⟨u t, ys, ht.2, hys⟩
      exact ⟨next, Or.inr ⟨hbefore, Or.inr ⟨hupdate, t, ht, rfl, Or.inr hmin⟩⟩⟩

/-- An iteration whose result still exceeds the gap tolerance decreases the
primal-dual potential by at least $1/20$. -/
theorem IsPrimalDualPotentialIteration.decreases [Nonempty n] {P : LinearProgram m n}
    {ε : ℝ} {q next : PrimalDualPotentialState P}
    (h : IsPrimalDualPotentialIteration P ε q next)
    (hA : LinearIndependent ℝ P.A) (hnext : ε < next.gap) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    next.potential ρ ≤ q.potential ρ - 1 / 20 := by
  let ρ := Real.sqrt (Fintype.card n : ℝ)
  let z := P.dualObjective next.ys
  change next.potential ρ ≤ q.potential ρ - 1 / 20
  rcases h with ⟨hdone, rfl⟩ | ⟨_, hdual | ⟨hupdate, t, ht, hxt, hprimal⟩⟩
  · exact (hnext.not_ge hdone).elim
  · obtain ⟨_, _, _, _, htol⟩ := hdual
    exact (hnext.not_ge htol).elim
  rcases hprimal with htol | hmin
  · exact (hnext.not_ge htol).elim
  have hmid := hupdate.potential_le
  obtain ⟨δ, hδ, htrial⟩ := theorem_4_9 (m := m) (n := n)
  have hG := isUnit_lpScaledGram_det_of_linearIndependent P hA q.primalInterior.2
  rcases htrial P q.x next.ys q.primalInterior next.dualInterior hG with
    ⟨hu, hpr⟩ | ⟨hd, hdp⟩
  · let p := primalPotentialProjectedGradient P q.x z ρ
    let t₀ := (3 / 10 : ℝ) / ‖(WithLp.toLp 2 p : EuclideanSpace ℝ n)‖
    have hu₀ : t₀ ∈ primalPotentialRayDomain P q.x z ρ :=
      ⟨div_nonneg (by norm_num) (norm_nonneg _), hu⟩
    have hbest := isMinOn_iff.mp hmin t₀ hu₀
    change lpPrimalDualPotential ρ (primalPotentialRay P q.x z ρ t) next.ys.2 ≤
      lpPrimalDualPotential ρ (primalPotentialRay P q.x z ρ t₀) next.ys.2 at hbest
    rw [← hxt] at hbest
    change next.potential ρ ≤
      lpPrimalDualPotential ρ (primalPotentialStep P q.x z ρ (3 / 10)) next.ys.2 at hbest
    exact hbest.trans (hpr.trans (by linarith only [hmid.1, hδ]))
  · have hbest := hmid.2 z hd
    linarith only [hbest, hdp, hδ]

/-- **Algorithm 4.3** of [ye1997interior]. A run chooses an admissible sequential
iteration at each step, including tolerance exits. The state stays fixed after
the gap reaches the tolerance. -/
noncomputable def primalDualPotentialRun [Nonempty n] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) : ℕ → PrimalDualPotentialState P :=
  fun k => Nat.rec q₀
    (fun _ q => Classical.choose (exists_primalDualPotentialIteration P hA hε q)) k

/-- The run starts at the given state. -/
@[simp] theorem primalDualPotentialRun_zero [Nonempty n] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε) (q₀ : PrimalDualPotentialState P) :
    primalDualPotentialRun P hA hε q₀ 0 = q₀ := rfl

/-- Every successor of the run satisfies the sequential line-search specification. -/
theorem primalDualPotentialRun_succ_iteration [Nonempty n] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε) (q₀ : PrimalDualPotentialState P)
    (k : ℕ) :
    IsPrimalDualPotentialIteration P ε (primalDualPotentialRun P hA hε q₀ k)
      (primalDualPotentialRun P hA hε q₀ (k + 1)) :=
  Classical.choose_spec (exists_primalDualPotentialIteration P hA hε _)

omit [DecidableEq m] [DecidableEq n] in
/-- The barrier excess is zero at a central start. -/
theorem PrimalDualPotentialState.barrierExcess_eq_zero_of_isLPCentralPoint [Nonempty n]
    {P : LinearProgram m n} {q : PrimalDualPotentialState P} {μ : ℝ}
    (hcentral : IsLPCentralPoint P μ q.x q.ys) :
    q.barrierExcess = 0 := by
  let N : ℝ := Fintype.card n
  have hN : 0 < N := by
    change 0 < (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hconst (i : n) : q.x i * q.ys.2 i = μ := hcentral.2.2.2 i
  have hsum : q.x ⬝ᵥ q.ys.2 = N * μ := by
    simp only [dotProduct, hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
  have hmean : (q.x ⬝ᵥ q.ys.2) / N = μ := by
    rw [hsum, mul_comm, mul_div_cancel_right₀ _ hN.ne']
  apply sub_eq_zero.mpr
  apply (analyticPrimalDualPotential_min q.primalInterior.2 q.dualInterior.2).2.mpr
  intro i
  change q.x i * q.ys.2 i = (q.x ⬝ᵥ q.ys.2) / N
  rw [hmean, hconst]


/-- The potential reduction run reaches the gap tolerance within the ceiling of
the available potential decrease divided by $1/20$. An arbitrary strictly
feasible start contributes its nonnegative initial barrier excess to the budget. -/
theorem primalDualPotentialRun_reaches_gap_le [Nonempty n] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    let budget := ρ * Real.log (q₀.gap / ε) + q₀.barrierExcess
    ∃ k ≤ ⌈budget / (1 / 20 : ℝ)⌉₊, (primalDualPotentialRun P hA hε q₀ k).gap ≤ ε := by
  let N : ℝ := Fintype.card n
  let ρ := Real.sqrt N
  let δ : ℝ := 1 / 20
  let q := primalDualPotentialRun P hA hε q₀
  let budget := ρ * Real.log (q₀.gap / ε) + q₀.barrierExcess
  let K : ℕ := ⌈budget / δ⌉₊
  have hδ : 0 < δ := by norm_num [δ]
  have hρ : 0 < ρ := by
    apply Real.sqrt_pos.mpr
    change 0 < (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hbudget : q₀.potential ρ = N * Real.log N + ρ * Real.log ε + budget := by
    rw [PrimalDualPotentialState.potential_eq_barrierExcess_add_log_gap]
    dsimp only [budget]
    rw [Real.log_div q₀.gap_pos.ne' hε.ne']
    ring
  have hK : budget ≤ (K : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  change ∃ k ≤ K, (q k).gap ≤ ε
  by_contra! hnone
  have hdesc (k : ℕ) (hk : k ≤ K) :
      (q k).potential ρ ≤ q₀.potential ρ - (k : ℝ) * δ := by
    induction k with
    | zero => simp [q]
    | succ k ih =>
      have hstep : (q (k + 1)).potential ρ ≤ (q k).potential ρ - δ :=
        (primalDualPotentialRun_succ_iteration P hA hε q₀ k).decreases hA
          (hnone (k + 1) hk)
      have ih' := ih ((Nat.le_succ k).trans hk)
      push_cast
      linarith only [hstep, ih']
  have hlast := (q K).potential_eq_barrierExcess_add_log_gap ρ
  have hbar := (q K).barrierExcess_nonneg
  have hlog := mul_lt_mul_of_pos_left (Real.log_lt_log hε (hnone K le_rfl)) hρ
  linarith only [hdesc K le_rfl, hlast, hbar, hlog, hbudget, hK]

/-- **Corollary 4.10** of [ye1997interior]. From a central start, Algorithm 4.3
with tolerance exits reaches an objective gap at most $\epsilon$ within
$\lceil 20\sqrt n \log(g_0/\epsilon)\rceil_+$ outer iterations.

**Typo.** The source states the corollary for Algorithm 4.9, which does not exist; the
corollary follows Algorithm 4.3 and Theorem 4.9. -/
theorem corollary_4_10 [Nonempty n] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) {μ : ℝ} (hc : IsLPCentralPoint P μ q₀.x q₀.ys) :
    ∃ k ≤ ⌈20 * Real.sqrt (Fintype.card n : ℝ) * Real.log (q₀.gap / ε)⌉₊,
      (primalDualPotentialRun P hA hε q₀ k).gap ≤ ε := by
  have h := primalDualPotentialRun_reaches_gap_le P hA hε q₀
  dsimp only at h
  rw [q₀.barrierExcess_eq_zero_of_isLPCentralPoint hc, add_zero] at h
  have he :
      Real.sqrt (Fintype.card n : ℝ) * Real.log (q₀.gap / ε) / (1 / 20 : ℝ) =
        20 * Real.sqrt (Fintype.card n : ℝ) * Real.log (q₀.gap / ε) := by ring
  rwa [he] at h

end Ye
