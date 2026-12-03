/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Order.MonotoneConvergence
import Numlib.Optimization.Optimality.Dini

/-!
# Dyadic Armijo line search for Dini descent
-/

open Filter Set Topology Optimization

namespace LineSearch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {x d : E} {γ σ : ℝ}

/-- The Armijo test for a specified positive forcing value along the trial direction. -/
def DiniArmijo (f : E → ℝ) (γ σ : ℝ) (x d : E) (t : ℝ) : Prop :=
  f (x + t • d) ≤ f x - γ * t * σ

/-- All sufficiently small nonnegative steps pass the Armijo test when the forcing
value is positive and at most the negative upper Dini derivative. -/
theorem exists_armijo_interval_of_upperDiniDerivative_le
    (hγ : γ < 1) (hσ : 0 < σ) (hD : upperDiniDerivative f x d ≤ ((-σ : ℝ) : EReal)) :
    ∃ b ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 b, DiniArmijo f γ σ x d t := by
  have hlt : upperDiniDerivative f x d < ((-γ * σ : ℝ) : EReal) :=
    hD.trans_lt (EReal.coe_lt_coe_iff.mpr (by nlinarith [mul_pos (sub_pos.mpr hγ) hσ]))
  have hev := eventually_rightLineSlope_lt_of_upperDiniDerivative_lt hlt
  obtain ⟨r, hr, hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  refine ⟨min r 1, ⟨lt_min hr one_pos, min_le_right _ _⟩, fun t ht => ?_⟩
  by_cases hzero : t = 0
  · simp [hzero, DiniArmijo]
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hzero)
  have hs := hI (show t ∈ Ioc 0 r from ⟨ht0, ht.2.trans (min_le_left _ _)⟩)
  change rightLineSlope f x t d < -γ * σ at hs
  rw [rightLineSlope, smul_eq_mul, ← div_eq_inv_mul, div_lt_iff₀ ht0] at hs
  unfold DiniArmijo
  linarith

/-- The $i$-th trial step in a halving line search. -/
noncomputable def dyadicStep (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i

theorem dyadicStep_pos (i : ℕ) : 0 < dyadicStep i := by
  unfold dyadicStep
  positivity

theorem dyadicStep_le_one (i : ℕ) : dyadicStep i ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem two_mul_dyadicStep_succ (i : ℕ) : 2 * dyadicStep (i + 1) = dyadicStep i := by
  unfold dyadicStep
  rw [pow_succ]
  ring

/-- The accepted halving index is the first index to pass the Armijo test. -/
def IsDiniArmijoIndex (f : E → ℝ) (γ σ : ℝ) (x d : E) (i : ℕ) : Prop :=
  IsLeast {j | DiniArmijo f γ σ x d (dyadicStep j)} i

/-- Dyadic backtracking terminates and selects a unique least accepted index. -/
theorem existsUnique_diniArmijoIndex (hγ : γ < 1) (hσ : 0 < σ)
    (hD : upperDiniDerivative f x d ≤ ((-σ : ℝ) : EReal)) :
    ∃! i, IsDiniArmijoIndex f γ σ x d i := by
  obtain ⟨b, hb, h⟩ := exists_armijo_interval_of_upperDiniDerivative_le hγ hσ hD
  have hlim : Tendsto dyadicStep atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  obtain ⟨i, hi⟩ := (hlim.eventually (gt_mem_nhds hb.1)).exists
  have he : ∃ i, DiniArmijo f γ σ x d (dyadicStep i) :=
    ⟨i, h _ ⟨(dyadicStep_pos i).le, hi.le⟩⟩
  classical
  have hi : IsDiniArmijoIndex f γ σ x d (Nat.find he) :=
    ⟨Nat.find_spec he, fun _ hj => Nat.find_min' he hj⟩
  exact ⟨_, hi, fun _ hj => hj.unique hi⟩

/-- The immediate predecessor of a positive accepted dyadic index fails Armijo. -/
theorem IsDiniArmijoIndex.not_armijo_two_mul {i : ℕ}
    (h : IsDiniArmijoIndex f γ σ x d i) (hi : 0 < i) :
    ¬ DiniArmijo f γ σ x d (2 * dyadicStep i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [two_mul_dyadicStep_succ]
  exact fun hj => (Nat.not_succ_le_self j) (h.2 hj)

/-- Admissible directions are feasible displacements with negative upper Dini derivative.
At each feasible nonstationary point at least one direction is available. -/
structure IsDiniDirectionMap (f : E → ℝ) (X : Set E) (Ξ : E → Set E) : Prop where
  feasible : ∀ {x d}, x ∈ X → d ∈ Ξ x → x + d ∈ X
  descent : ∀ {x d}, x ∈ X → d ∈ Ξ x → upperDiniDerivative f x d < 0
  available : ∀ {x}, x ∈ X → ¬ IsDiniStationary f X x → (Ξ x).Nonempty

/-- The map of all feasible Dini descent displacements provides a direction
at every nonstationary point of a locally Lipschitz objective on a convex set. -/
theorem isDiniDirectionMap_feasibleDescent {X : Set E} (hX : Convex ℝ X)
    (hL : ∀ x ∈ X, ∃ L : NNReal, ∃ U ∈ 𝓝 x, LipschitzOnWith L f U) :
    IsDiniDirectionMap f X (fun x => {d | x + d ∈ X ∧ upperDiniDerivative f x d < 0}) := by
  refine ⟨fun _ hd => hd.1, fun _ hd => hd.2, ?_⟩
  intro x hx hn
  obtain ⟨L, U, hU, hLip⟩ := hL x hx
  rw [isDiniStationary_iff_nonneg_feasibleDisplacement hX hx hU hLip] at hn
  push Not at hn
  exact hn

/-- A line search either stops at a Dini stationary point or yields an admissible
direction, a least accepted index, and a feasible next point. -/
theorem IsDiniDirectionMap.stop_or_exists_step {X : Set E} {Ξ : E → Set E}
    {σ : E → E → ℝ} (hΞ : IsDiniDirectionMap f X Ξ) (hX : Convex ℝ X) (hx : x ∈ X)
    (hγ : γ < 1)
    (hσ : ∀ {x d}, x ∈ X → d ∈ Ξ x →
      0 < σ x d ∧ upperDiniDerivative f x d ≤ ((-σ x d : ℝ) : EReal)) :
    IsDiniStationary f X x ∨
      ∃ d ∈ Ξ x, ∃ i, IsDiniArmijoIndex f γ (σ x d) x d i ∧
        x + dyadicStep i • d ∈ X := by
  by_cases hstop : IsDiniStationary f X x
  · exact Or.inl hstop
  · obtain ⟨d, hd⟩ := hΞ.available hx hstop
    obtain ⟨i, hi, _⟩ := existsUnique_diniArmijoIndex hγ (hσ hx hd).1 (hσ hx hd).2
    exact Or.inr ⟨d, hd, i, hi, hX.add_smul_mem hx (hΞ.feasible hx hd)
      ⟨(dyadicStep_pos i).le, dyadicStep_le_one i⟩⟩

/-- An infinite run of the general line search has feasible nonstationary iterates,
an admissible direction at each iterate, and the least accepted dyadic index at
each step. The direction may be chosen arbitrarily from the admissible set. -/
structure DiniArmijoRun (f : E → ℝ) (X : Set E) (Ξ : E → Set E)
    (σ : E → E → ℝ) (γ : ℝ) (x d : ℕ → E) (i : ℕ → ℕ) : Prop where
  feasible : ∀ k, x k ∈ X
  nonstationary : ∀ k, ¬ IsDiniStationary f X (x k)
  direction : ∀ k, d k ∈ Ξ (x k)
  leastIndex : ∀ k, IsDiniArmijoIndex f γ (σ (x k) (d k)) (x k) (d k) (i k)
  next : ∀ k, x (k + 1) = x k + dyadicStep (i k) • d k

/-- The line-search assumption (LS) on a subsequence indexed by `κ`.
It controls the upper limit of the forcing-corrected quotients for every
positive vanishing sequence of test steps on that subsequence. -/
def DiniLineSearchCondition (f : E → ℝ) (σ : E → E → ℝ)
    (x d : ℕ → E) (κ : ℕ → ℕ) : Prop :=
  ∀ t : ℕ → ℝ, (∀ n, 0 < t n) → Tendsto t atTop (𝓝 0) →
    limsup (fun n => (((f (x (κ n) + t n • d (κ n)) - f (x (κ n)) +
      t n * σ (x (κ n)) (d (κ n))) / t n : ℝ) : EReal)) atTop ≤ 0

/-- A lower bound on the objective along a subsequence forces the product
of the step size and forcing value to tend to zero throughout the run. -/
theorem DiniArmijoRun.tendsto_step_mul_forcing {X : Set E} {Ξ : E → Set E}
    {σ : E → E → ℝ} {x d : ℕ → E} {i κ : ℕ → ℕ}
    (h : DiniArmijoRun f X Ξ σ γ x d i) (hγ : 0 < γ)
    (hσ : ∀ k, 0 ≤ σ (x k) (d k)) (hκ : StrictMono κ)
    (hb : BddBelow (range fun n => f (x (κ n)))) :
    Tendsto (fun k => dyadicStep (i k) * σ (x k) (d k)) atTop (𝓝 0) := by
  let s k := σ (x k) (d k)
  let τ k := dyadicStep (i k)
  have hdec (k : ℕ) : f (x (k + 1)) ≤ f (x k) - γ * τ k * s k := by
    rw [h.next]
    exact (h.leastIndex k).1
  have hanti : Antitone (f ∘ x) :=
    antitone_nat_of_succ_le fun k => (hdec k).trans (by
      have hp : 0 ≤ γ * τ k * s k := mul_nonneg
        (mul_nonneg hγ.le (dyadicStep_pos _).le) (hσ k)
      exact sub_le_self _ hp)
  obtain ⟨B, hB⟩ := hb
  have hbounded : BddBelow (range (f ∘ x)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hB (mem_range_self k)).trans (hanti (hκ.id_le k))
  have hlim := tendsto_atTop_ciInf hanti hbounded
  have hdiff : Tendsto (fun k => f (x k) - f (x (k + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using
      hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  have hbnd : Tendsto (fun k => (f (x k) - f (x (k + 1))) / γ)
      atTop (𝓝 (0 : ℝ)) := by simpa only [zero_div] using hdiff.div_const γ
  refine squeeze_zero (fun k => mul_nonneg (dyadicStep_pos _).le (hσ k))
    (fun k => ?_) hbnd
  exact (le_div_iff₀ hγ).mpr (by linarith [hdec k])

/-- A vanishing product of trial step and forcing value, the rejected
predecessor trials, and (LS) force the subsequence's forcing values to zero. -/
theorem tendsto_forcing_of_limsup_of_predecessor {σ : E → E → ℝ} {x d : ℕ → E}
    {i κ : ℕ → ℕ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (hσ : ∀ k, 0 < σ (x k) (d k))
    (hprod : Tendsto (fun n ↦ dyadicStep (i (κ n)) * σ (x (κ n)) (d (κ n))) atTop (𝓝 0))
    (hprev : ∀ n, 0 < i (κ n) → ¬ DiniArmijo f γ (σ (x (κ n)) (d (κ n)))
      (x (κ n)) (d (κ n)) (2 * dyadicStep (i (κ n))))
    (hLS : DiniLineSearchCondition f σ x d κ) :
    Tendsto (fun n ↦ σ (x (κ n)) (d (κ n))) atTop (𝓝 0) := by
  let s k := σ (x k) (d k)
  let τ k := dyadicStep (i k)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let t (n : ℕ) : ℝ :=
    if ε ≤ s (κ n) then 2 * τ (κ n) else 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : 0 < t n := by
    dsimp only [t]
    split_ifs
    · exact mul_pos (by norm_num) (dyadicStep_pos _)
    · positivity
  have htlim : Tendsto t atTop (𝓝 (0 : ℝ)) := by
    let g (n : ℕ) := 2 * (τ (κ n) * s (κ n)) / ε + 1 / ((n : ℝ) + 1)
    have hg : Tendsto g atTop (𝓝 0) := by
      simpa only [g, Function.comp_apply, mul_zero, zero_div, add_zero] using
        (((hprod).const_mul (2 : ℝ)).div_const ε).add
          tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero (fun n => (ht n).le) (fun n => ?_) hg
    by_cases hn : ε ≤ s (κ n)
    · have hle : 2 * τ (κ n) ≤ 2 * (τ (κ n) * s (κ n)) / ε := by
        apply (le_div_iff₀ hε).mpr
        linarith [mul_le_mul_of_nonneg_left hn (dyadicStep_pos (i (κ n))).le]
      exact (ite_eq_left hn).trans_le (hle.trans (le_add_of_nonneg_right (by positivity)))
    · exact (ite_eq_right hn).trans_le (le_add_of_nonneg_left (by
        exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg
          (dyadicStep_pos _).le (hσ _).le)) hε.le))
  have hthreshold : 0 < (1 - γ) * ε := mul_pos (sub_pos.mpr hγ.2) hε
  have hLS' := eventually_lt_of_limsup_lt
    ((hLS t ht htlim).trans_lt (EReal.coe_pos.mpr hthreshold))
  filter_upwards [hLS', htlim.eventually (gt_mem_nhds (show (0 : ℝ) < 2 by norm_num))]
    with n hLSn htn
  rw [Real.dist_eq, sub_zero, abs_of_pos (hσ (κ n))]
  by_contra! hn
  change ε ≤ s (κ n) at hn
  have htn' : t n = 2 * τ (κ n) := ite_eq_left hn
  have hipos : 0 < i (κ n) := by
    by_contra! hi
    have he : i (κ n) = 0 := Nat.eq_zero_of_le_zero hi
    have heq : t n = 2 := by simp [htn', τ, he, dyadicStep]
    exact (ne_of_lt htn) heq
  have hfail := hprev n hipos
  rw [← show t n = 2 * dyadicStep (i (κ n)) from htn', DiniArmijo, not_le] at hfail
  have hnLS := EReal.coe_lt_coe_iff.mp hLSn
  rw [div_lt_iff₀ (ht n)] at hnLS
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hγ.2.le)) (ht n).le
  dsimp only [s] at hmul hfail
  nlinarith

/-- For a bounded-below subsequence of an infinite Armijo run satisfying (LS),
the forcing values on that subsequence tend to zero. -/
theorem DiniArmijoRun.tendsto_forcing_of_limsup {X : Set E} {Ξ : E → Set E}
    {σ : E → E → ℝ} {x d : ℕ → E} {i κ : ℕ → ℕ}
    (h : DiniArmijoRun f X Ξ σ γ x d i) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hσ : ∀ k, 0 < σ (x k) (d k)) (hκ : StrictMono κ)
    (hb : BddBelow (range fun n => f (x (κ n)))) (hLS : DiniLineSearchCondition f σ x d κ) :
    Tendsto (fun n => σ (x (κ n)) (d (κ n))) atTop (𝓝 0) :=
  tendsto_forcing_of_limsup_of_predecessor hγ hσ
    ((h.tendsto_step_mul_forcing hγ.1 (fun k ↦ (hσ k).le) hκ hb).comp hκ.tendsto_atTop)
    (fun n hn ↦ (h.leastIndex (κ n)).not_armijo_two_mul hn) hLS

end LineSearch
