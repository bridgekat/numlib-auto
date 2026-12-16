/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter03.Section03.PotentialSteps

/-!
# Ye, Section 3.3.2: Affine potential termination

The affine potential algorithm in [ye1997interior] uses normalized primal
iterates. Each step before the proximity threshold decreases the potential
by a fixed amount, and the analytic center supplies the lower bound.

## Main definitions

* `Ye.affinePotentialRun` is the normalized run at radius $1/3$.

## Main results

* Theorem 3.9, `Ye.theorem_3_9`. An approximate center of proximity below $3/4$
  is reached within six times the initial potential excess.

## Deviations from the source

* **Theorem 3.9** (reading). The run uses the radius $1/3$ and normalizes the objective, which
  gives the explicit bound $6(\mathcal P(x)-\mathcal P(x^a))$. See `Ye.theorem_3_9`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq n] in
/-- Primal normalization to objective value $n$ on a positive ray. -/
noncomputable def normalizePrimalAnalyticObjective (c x : n → ℝ) : n → ℝ :=
  ((Fintype.card n : ℝ) / (c ⬝ᵥ x)) • x

omit [DecidableEq m] [DecidableEq n] in
/-- On the strict primal cone with strictly feasible dual, normalization
preserves the cone and potential and puts the objective at $n$. -/
theorem normalizePrimalAnalyticObjective_spec [Nonempty n] {A : Matrix m n ℝ}
    {c x : n → ℝ} {y : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c) :
    let u := normalizePrimalAnalyticObjective c x
    u ∈ primalAnalyticCone A ∧ c ⬝ᵥ u = (Fintype.card n : ℝ) ∧
      primalAnalyticPotential c u = primalAnalyticPotential c x := by
  let a := (Fintype.card n : ℝ) / (c ⬝ᵥ x)
  have hg := primalAnalyticCone_objective_pos hx hy
  have ha : 0 < a := div_pos (by positivity) hg
  change a • x ∈ primalAnalyticCone A ∧ c ⬝ᵥ (a • x) = (Fintype.card n : ℝ) ∧ _
  refine ⟨⟨?_, fun i => mul_pos ha (hx.2 i)⟩, ?_, primalAnalyticPotential_smul hx.2 hg ha⟩
  · rw [mulVec_smul, hx.1, smul_zero]
  · rw [dotProduct_smul, smul_eq_mul]
    exact div_mul_cancel₀ _ hg.ne'

/-- The initialized affine potential run uses radius $1/3$ and normalizes
the objective after every step. When $\eta_p<3/4$ it keeps the current
iterate. -/
noncomputable def affinePotentialRun (A : Matrix m n ℝ) (c x : n → ℝ) : ℕ → (n → ℝ)
  | 0 => normalizePrimalAnalyticObjective c x
  | k + 1 =>
    let u := affinePotentialRun A c x k
    if 3 / 4 ≤ primalCenterProximity A c u then
      normalizePrimalAnalyticObjective c (affinePotentialStep A c u (1 / 3))
    else u

/-- Each affine potential iterate stays strictly feasible and normalized.
Whenever the stopping threshold has not been reached, the next iterate has
potential at least $1/6$ lower. -/
theorem affinePotentialRun_progress [Nonempty n] (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c x : n → ℝ} {y : m → ℝ}
    (hx : x ∈ primalAnalyticCone A) (hy : y ∈ strictAnalyticPolytope A c) (k : ℕ) :
    let u := affinePotentialRun A c x k
    u ∈ primalAnalyticCone A ∧ c ⬝ᵥ u = (Fintype.card n : ℝ) ∧
      (3 / 4 ≤ primalCenterProximity A c u →
        primalAnalyticPotential c (affinePotentialRun A c x (k + 1)) ≤
          primalAnalyticPotential c u - 1 / 6) := by
  have hupdate {u : n → ℝ} (hu : u ∈ primalAnalyticCone A) (hn : c ⬝ᵥ u = (Fintype.card n : ℝ))
      (hr : 3 / 4 ≤ primalCenterProximity A c u) :
      let v := normalizePrimalAnalyticObjective c (affinePotentialStep A c u (1 / 3))
      v ∈ primalAnalyticCone A ∧ c ⬝ᵥ v = (Fintype.card n : ℝ) ∧
        primalAnalyticPotential c v ≤ primalAnalyticPotential c u - 1 / 6 := by
    have hp : 0 < primalCenterProximity A c u := lt_of_lt_of_le (by norm_num) hr
    have h := affinePotentialStep_decrease A hA hu hy hn (by norm_num : 0 ≤ (1 / 3 : ℝ))
      (by norm_num) hp
    obtain ⟨hv, hvnorm, hV⟩ := normalizePrimalAnalyticObjective_spec h.1 hy
    refine ⟨hv, hvnorm, ?_⟩
    have hh := h.2
    norm_num at hh
    rw [hV]
    linarith only [hh, hr]
  have hfeasible (j : ℕ) :
      affinePotentialRun A c x j ∈ primalAnalyticCone A ∧
        c ⬝ᵥ affinePotentialRun A c x j = (Fintype.card n : ℝ) := by
    induction j with
    | zero =>
      exact ⟨(normalizePrimalAnalyticObjective_spec hx hy).1,
        (normalizePrimalAnalyticObjective_spec hx hy).2.1⟩
    | succ j ih =>
      rw [affinePotentialRun]
      dsimp only
      split_ifs with hr
      · have huv := hupdate ih.1 ih.2 hr
        exact ⟨huv.1, huv.2.1⟩
      · exact ih
  refine ⟨(hfeasible k).1, (hfeasible k).2, fun hk => ?_⟩
  rw [affinePotentialRun]
  dsimp only
  rw [ite_eq_left hk]
  exact (hupdate (hfeasible k).1 (hfeasible k).2 hk).2.2

omit [DecidableEq m] [DecidableEq n] in
/-- The reciprocal slack of a dual analytic center attains the minimum
primal potential. -/
theorem primalAnalyticPotential_min_of_dualAnalyticCenter [Nonempty n] {A : Matrix m n ℝ}
    {c x : n → ℝ} {ya : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hya : IsDualAnalyticCenter A c ya) :
    let xa : n → ℝ := fun i => (polytopeSlack A c ya i)⁻¹
    primalAnalyticPotential c xa ≤ primalAnalyticPotential c x := by
  let sa := polytopeSlack A c ya
  let xa : n → ℝ := fun i => (sa i)⁻¹
  let N : ℝ := Fintype.card n
  have hs : ∀ i, 0 < sa i := hya.positive_slack
  have hxa : xa ∈ primalAnalyticCone A :=
    ⟨(isDualAnalyticCenter_iff_mulVec_inv_eq_zero hs).mp hya, fun i => inv_pos.mpr (hs i)⟩
  have hcomp (i : n) : xa i * sa i = 1 := inv_mul_cancel₀ (hs i).ne'
  have hsum : xa ⬝ᵥ sa = N := by simp [dotProduct, hcomp, N]
  have hN : N ≠ 0 := by positivity
  have hmin : analyticPrimalDualPotential xa sa = N * Real.log N := by
    apply (analyticPrimalDualPotential_min hxa.2 hs).2.mpr
    intro i
    change xa i * sa i = (xa ⬝ᵥ sa) / N
    rw [hsum, div_self hN, hcomp]
  have hbound := (analyticPrimalDualPotential_min hx.2 hs).1
  rw [← hmin, analyticPrimalDualPotential_eq_primal_sub_dual hxa hya.1,
    analyticPrimalDualPotential_eq_primal_sub_dual hx hya.1] at hbound
  linarith only [hbound]

/-- **Theorem 3.9** of [ye1997interior]. Beginning at any point of the strict
primal cone, the affine potential algorithm reaches primal proximity below
$3/4$ within $6(\mathcal P(x)-\mathcal P(x^a))$ steps for radius $1/3$.
The primal center $x^a$ is the reciprocal of the slack of a dual analytic
center, and the objective is normalized after each step.

**Reading.** The source bounds the iteration count by $O(\mathcal P(x)-\mathcal P(x^a))$ for
the algorithm of §3.3.2 with an unspecified constant step. The statement fixes the radius
$\alpha = 1/3$, which gives the constant $6$. -/
theorem theorem_3_9 [Nonempty n] (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A)
    {c x : n → ℝ} {ya : m → ℝ} (hx : x ∈ primalAnalyticCone A) (hya : IsDualAnalyticCenter A c ya) :
    let xa : n → ℝ := fun i => (polytopeSlack A c ya i)⁻¹
    ∃ k : ℕ, (k : ℝ) ≤ 6 * (primalAnalyticPotential c x - primalAnalyticPotential c xa) ∧
      let u := affinePotentialRun A c x k
      u ∈ primalAnalyticCone A ∧ c ⬝ᵥ u = (Fintype.card n : ℝ) ∧
        primalCenterProximity A c u < 3 / 4 := by
  let u := affinePotentialRun A c x
  let V : ℕ → ℝ := fun k => primalAnalyticPotential c (u k)
  let xa : n → ℝ := fun i => (polytopeSlack A c ya i)⁻¹
  let Vmin := primalAnalyticPotential c xa
  let good : ℕ → Prop := fun k => primalCenterProximity A c (u k) < 3 / 4
  have hprog (j : ℕ) := affinePotentialRun_progress A hA hx hya.1 j
  have hV₀ : V 0 = primalAnalyticPotential c x :=
    (normalizePrimalAnalyticObjective_spec hx hya.1).2.2
  have hVmin (j : ℕ) : Vmin ≤ V j :=
    primalAnalyticPotential_min_of_dualAnalyticCenter (hprog j).1 hya
  have hbudget (j : ℕ) (hj : ∀ i < j, ¬ good i) : V j ≤ V 0 - (j : ℝ) / 6 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hprev := ih fun i hi => hj i (hi.trans (Nat.lt_succ_self j))
      have hdec : V (j + 1) ≤ V j - 1 / 6 :=
        (hprog j).2.2 (le_of_not_gt (hj j (Nat.lt_succ_self j)))
      rw [Nat.cast_succ]
      linarith only [hprev, hdec]
  have hex : ∃ k, good k := by
    by_contra! hn
    obtain ⟨j, hj⟩ := exists_nat_gt (6 * (V 0 - Vmin))
    have hb := hbudget j fun i _ => hn i
    linarith only [hj, hb, hVmin j]
  classical
  let k := Nat.find hex
  have hk : good k := Nat.find_spec hex
  have hb := hbudget k fun _ hi => Nat.find_min hex hi
  exact ⟨k, by linarith only [hb, hVmin k, hV₀], (hprog k).1, (hprog k).2.1, hk⟩

end Ye
