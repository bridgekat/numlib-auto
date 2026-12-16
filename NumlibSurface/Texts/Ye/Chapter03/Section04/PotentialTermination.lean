/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter03.Section04.Potential

/-!
# Ye, Section 3.4.2: Symmetric primal-dual potential termination

The fixed decrease in Theorem 3.13 and the lower bound on the analytic
primal-dual potential bound the number of steps to a prescribed positive
proximity threshold [ye1997interior].

## Main definitions

* `Ye.primalDualAnalyticPotentialRun` repeatedly applies the canonical
  damped step while the proximity is at least the threshold.

## Main results

* `Ye.primalDualAnalyticPotentialRun_first_below` gives the exact first-stop
  bound from the initial potential excess above $n\log n$.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n] [DecidableEq m] [DecidableEq n]

/-- The symmetric primal-dual potential run of [ye1997interior], Section
3.4.2. The run starts at the supplied normalized pair and keeps the first
iterate with proximity below the positive threshold $\eta_0$. -/
noncomputable def primalDualAnalyticPotentialRun (A : Matrix m n ℝ) (c x : n → ℝ)
    (y : m → ℝ) (η₀ : ℝ) : ℕ → (n → ℝ) × (m → ℝ)
  | 0 => (x, y)
  | k + 1 =>
    let p := primalDualAnalyticPotentialRun A c x y η₀ k
    if η₀ ≤ primalDualCenterProximity p.1 (polytopeSlack A c p.2) then
      let q := primalDualAnalyticDampedStep A c p.1 p.2 (η₀ / 4)
      (q.1, q.2.1)
    else p

/-- Each iterate remains strictly feasible and normalized. At every step
before the first iterate below the threshold, the potential decreases by
at least $\eta_0^2/12$. -/
theorem primalDualAnalyticPotentialRun_progress (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₁ : η₀ < 1)
    {c x : n → ℝ} {y : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c)
    (hnorm : x ⬝ᵥ polytopeSlack A c y = (Fintype.card n : ℝ)) (k : ℕ) :
    let p := primalDualAnalyticPotentialRun A c x y η₀ k
    let s := polytopeSlack A c p.2
    p.1 ∈ primalAnalyticCone A ∧ p.2 ∈ strictAnalyticPolytope A c ∧
      p.1 ⬝ᵥ s = (Fintype.card n : ℝ) ∧
      (η₀ ≤ primalDualCenterProximity p.1 s →
        let pNext := primalDualAnalyticPotentialRun A c x y η₀ (k + 1)
        analyticPrimalDualPotential pNext.1 (polytopeSlack A c pNext.2) ≤
          analyticPrimalDualPotential p.1 s - η₀ ^ 2 / 12) := by
  let p := primalDualAnalyticPotentialRun A c x y η₀
  have hupdate {u : (n → ℝ) × (m → ℝ)} (hu : u.1 ∈ primalAnalyticCone A)
      (hv : u.2 ∈ strictAnalyticPolytope A c)
      (hn : u.1 ⬝ᵥ polytopeSlack A c u.2 = (Fintype.card n : ℝ))
      (hr : η₀ ≤ primalDualCenterProximity u.1 (polytopeSlack A c u.2)) :
      let q := primalDualAnalyticDampedStep A c u.1 u.2 (η₀ / 4)
      q.1 ∈ primalAnalyticCone A ∧ q.2.1 ∈ strictAnalyticPolytope A c ∧
        q.1 ⬝ᵥ polytopeSlack A c q.2.1 = (Fintype.card n : ℝ) ∧
        analyticPrimalDualPotential q.1 (polytopeSlack A c q.2.1) ≤
          analyticPrimalDualPotential u.1 (polytopeSlack A c u.2) - η₀ ^ 2 / 12 := by
    obtain ⟨-, -, -, hprimal, hdual, hslack, hgap, hdec⟩ :=
      theorem_3_13 A hA hη₀ hη₁ hu hv hn hr
    refine ⟨hprimal, hdual, ?_, ?_⟩
    · rw [← hslack]
      exact hgap
    · rw [← hslack]
      linarith only [hdec]
  have hfeasible (j : ℕ) : (p j).1 ∈ primalAnalyticCone A ∧
      (p j).2 ∈ strictAnalyticPolytope A c ∧
      (p j).1 ⬝ᵥ polytopeSlack A c (p j).2 = (Fintype.card n : ℝ) := by
    induction j with
    | zero => exact ⟨hx, hy, hnorm⟩
    | succ j ih =>
      dsimp only [p]
      rw [primalDualAnalyticPotentialRun]
      dsimp only
      split_ifs with hr
      · obtain ⟨hu, hv, hn, -⟩ := hupdate ih.1 ih.2.1 ih.2.2 hr
        exact ⟨hu, hv, hn⟩
      · exact ih
  refine ⟨(hfeasible k).1, (hfeasible k).2.1, (hfeasible k).2.2, fun hk => ?_⟩
  rw [primalDualAnalyticPotentialRun]
  dsimp only
  rw [ite_eq_left hk]
  exact (hupdate (hfeasible k).1 (hfeasible k).2.1 (hfeasible k).2.2 hk).2.2.2

/-- The iteration bound following **Theorem 3.13** of [ye1997interior].
The symmetric run reaches its first pair of proximity below $\eta_0$
within $(\psi_n(x^0,s^0)-n\log n)/(\eta_0^2/12)$ steps. -/
theorem primalDualAnalyticPotentialRun_first_below (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₁ : η₀ < 1)
    {c x : n → ℝ} {y : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c)
    (hnorm : x ⬝ᵥ polytopeSlack A c y = (Fintype.card n : ℝ)) :
    let N : ℝ := Fintype.card n
    let p := primalDualAnalyticPotentialRun A c x y η₀
    ∃ k : ℕ, (k : ℝ) ≤
      (analyticPrimalDualPotential x (polytopeSlack A c y) - N * Real.log N) / (η₀ ^ 2 / 12) ∧
      (p k).1 ∈ primalAnalyticCone A ∧ (p k).2 ∈ strictAnalyticPolytope A c ∧
      (p k).1 ⬝ᵥ polytopeSlack A c (p k).2 = N ∧
      primalDualCenterProximity (p k).1 (polytopeSlack A c (p k).2) < η₀ ∧
      ∀ j < k, η₀ ≤ primalDualCenterProximity (p j).1 (polytopeSlack A c (p j).2) := by
  let N : ℝ := Fintype.card n
  let δ := η₀ ^ 2 / 12
  let p := primalDualAnalyticPotentialRun A c x y η₀
  let s (j : ℕ) := polytopeSlack A c (p j).2
  let V (j : ℕ) := analyticPrimalDualPotential (p j).1 (s j)
  let Vmin := N * Real.log N
  let good (j : ℕ) := primalDualCenterProximity (p j).1 (s j) < η₀
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hprog (j : ℕ) := primalDualAnalyticPotentialRun_progress A hA hη₀ hη₁ hx hy hnorm j
  have hVmin (j : ℕ) : Vmin ≤ V j :=
    (analyticPrimalDualPotential_min (hprog j).1.2 (hprog j).2.1).1
  have hbudget (j : ℕ) (hj : ∀ i < j, ¬ good i) : V j ≤ V 0 - (j : ℝ) * δ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hprev := ih fun i hi => hj i (hi.trans (Nat.lt_succ_self j))
      have hdec : V (j + 1) ≤ V j - δ :=
        (hprog j).2.2.2 (le_of_not_gt (hj j (Nat.lt_succ_self j)))
      rw [Nat.cast_succ]
      linarith only [hprev, hdec]
  have hex : ∃ j, good j := by
    by_contra! hn
    obtain ⟨j, hj⟩ := exists_nat_gt ((V 0 - Vmin) / δ)
    have hgt := (div_lt_iff₀ hδ).mp hj
    have hbound := hbudget j fun i _ => hn i
    linarith only [hgt, hbound, hVmin j]
  classical
  let k := Nat.find hex
  have hk : good k := Nat.find_spec hex
  have hfirst (j : ℕ) (hj : j < k) : ¬ good j := Nat.find_min hex hj
  have hkbound := hbudget k hfirst
  refine ⟨k, ?_, (hprog k).1, (hprog k).2.1, (hprog k).2.2.1, hk, ?_⟩
  · change (k : ℝ) ≤ (V 0 - Vmin) / δ
    apply (le_div_iff₀ hδ).2
    linarith only [hkbound, hVmin k]
  · exact fun j hj => le_of_not_gt (hfirst j hj)

end Ye
