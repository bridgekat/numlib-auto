/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section07.Potential
import NumlibSurface.Texts.Ye.Chapter04.Section07.LineSearch

/-!
# Ye, Section 4.7: Mixed potential-reduction iteration

The algorithm of [ye1997interior] takes a common strictly feasible line-search step
in the primal, free, and slack coordinates, using the mixed Newton direction.
The line search accepts a trial that meets the tolerance or attains a minimum of
the potential along the feasible ray.

## Main definitions

* `Ye.MonotonePotentialState` records a strictly feasible mixed triple.
* `Ye.IsMonotonePotentialIteration` and `Ye.monotonePotentialRun` give the common
  feasible step with a tolerance guard.

## Main results

* `Ye.IsMonotonePotentialIteration.decrease` gives progress of at least $1/6$ until
  the gap tolerance is met.

## Deviations from the source

* **§4.7, line search** (reading). The minimum is taken over strictly feasible trials, with a
  tolerance exit when a positive trial already meets the tolerance. See
  `Ye.IsMonotonePotentialIteration`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {n m : Type*} [Fintype n] [Fintype m]

/-- An interior point of the mixed complementarity system of Equation (1.5).
Only the complementary primal and slack coordinates are constrained to be positive. -/
structure MonotonePotentialState (M : Matrix (n ⊕ m) (n ⊕ m) ℝ) (b : (n ⊕ m) → ℝ) where
  x : n → ℝ
  y : m → ℝ
  s : n → ℝ
  affine : M *ᵥ Sum.elim x y + b = Sum.elim s (fun _ ↦ 0)
  x_pos : ∀ i, 0 < x i
  s_pos : ∀ i, 0 < s i

namespace MonotonePotentialState

variable {M : Matrix (n ⊕ m) (n ⊕ m) ℝ} {b : (n ⊕ m) → ℝ}

/-- The complementarity gap of the mixed state. -/
def gap (p : MonotonePotentialState M b) : ℝ :=
  p.x ⬝ᵥ p.s

/-- The symmetric potential at the source's weight $\rho=\sqrt n$. -/
noncomputable def potential (p : MonotonePotentialState M b) : ℝ :=
  lpPrimalDualPotential (Real.sqrt (Fintype.card n : ℝ)) p.x p.s

/-- The analytic potential excess above its central value. -/
noncomputable def barrierExcess (p : MonotonePotentialState M b) : ℝ :=
  analyticPrimalDualPotential p.x p.s - Fintype.card n * Real.log (Fintype.card n)

variable [Nonempty n]

/-- Strictly positive complementary coordinates give positive gap. -/
theorem gap_pos (p : MonotonePotentialState M b) : 0 < p.gap :=
  Finset.sum_pos (fun i _ ↦ mul_pos (p.x_pos i) (p.s_pos i)) Finset.univ_nonempty

omit [Nonempty n] in
/-- The symmetric potential is the central barrier value plus the excess
and the weighted log gap. -/
theorem potential_eq (p : MonotonePotentialState M b) :
    p.potential = Fintype.card n * Real.log (Fintype.card n) + p.barrierExcess +
      Real.sqrt (Fintype.card n : ℝ) * Real.log p.gap := by
  unfold potential barrierExcess gap
  rw [lpPrimalDualPotential_eq]
  ring

/-- The analytic potential excess of a positive pair is nonnegative. -/
theorem barrierExcess_nonneg (p : MonotonePotentialState M b) : 0 ≤ p.barrierExcess :=
  sub_nonneg.mpr (analyticPrimalDualPotential_min p.x_pos p.s_pos).1

/-- The Newton direction targets $\gamma\mu=(x^Ts)/(n+\sqrt n)$ as in (4.39). -/
noncomputable def direction (p : MonotonePotentialState M b) (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) :
    PrimalDualAnalyticNewtonDirections m n :=
  monotoneNewtonDirection M hM p.x_pos p.s_pos
    (symmetricPotentialTarget p.x p.s (Real.sqrt (Fintype.card n : ℝ)))

omit [Nonempty n] in
/-- The mixed potential direction satisfies the two Newton equations. -/
theorem direction_spec (p : MonotonePotentialState M b) (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) :
    IsMonotoneNewtonDirection M p.x p.s (symmetricPotentialTarget p.x p.s
      (Real.sqrt (Fintype.card n : ℝ))) (p.direction hM) :=
  monotoneNewtonDirection_spec M hM p.x_pos p.s_pos _

/-- The feasible common line-search parameters move the complementary coordinates
along the same step and preserve their positivity. -/
def rayDomain (p : MonotonePotentialState M b) (d : PrimalDualAnalyticNewtonDirections m n) :
    Set ℝ :=
  {t | 0 ≤ t ∧ (∀ i, 0 < (p.x + t • d.primal) i) ∧ ∀ i, 0 < (p.s + t • d.slack) i}

/-- The potential of a trial point on the mixed Newton ray. -/
noncomputable def rayPotential (p : MonotonePotentialState M b)
    (d : PrimalDualAnalyticNewtonDirections m n) (t : ℝ) : ℝ :=
  lpPrimalDualPotential (Real.sqrt (Fintype.card n : ℝ))
    (p.x + t • d.primal) (p.s + t • d.slack)

/-- The gap of a trial point on the mixed Newton ray. -/
def rayGap (p : MonotonePotentialState M b) (d : PrimalDualAnalyticNewtonDirections m n)
    (t : ℝ) : ℝ :=
  (p.x + t • d.primal) ⬝ᵥ (p.s + t • d.slack)

/-- The negative directional derivative of the gap ensures a finite
strictly feasible ray, even though the gap itself is quadratic. -/
theorem direction_negative (p : MonotonePotentialState M b) (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) :
    (∃ i, (p.direction hM).primal i < 0) ∨ ∃ i, (p.direction hM).slack i < 0 := by
  let N : ℝ := Fintype.card n
  let ρ := Real.sqrt N
  let t := symmetricPotentialTarget p.x p.s ρ
  let d := p.direction hM
  have hρ : 0 < ρ := by positivity
  have ht : N * t < p.gap := by
    change N * (p.gap / (N + ρ)) < p.gap
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < N + ρ)).2
    simpa only [mul_comm N p.gap] using mul_lt_mul_of_pos_left
      (lt_add_of_pos_right N hρ) p.gap_pos
  by_contra! h
  have hd := p.direction_spec hM
  have hsum : 0 ≤ ∑ i, (p.s i * d.primal i + p.x i * d.slack i) :=
    Finset.sum_nonneg fun i _ ↦ add_nonneg (mul_nonneg (p.s_pos i).le (h.1 i))
      (mul_nonneg (p.x_pos i).le (h.2 i))
  change 0 ≤ ∑ i, (p.s i * (p.direction hM).primal i + p.x i * (p.direction hM).slack i) at hsum
  simp only [hd.complementarity, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  change 0 ≤ N * t - p.gap at hsum
  linarith only [hsum, ht]

/-- The strictly feasible ray either reaches tolerance or attains a potential minimum. -/
theorem exists_ray_gap_le_or_isMinOn (p : MonotonePotentialState M b)
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) {ε : ℝ} (hε : 0 < ε) :
    let d := p.direction hM
    (∃ t ∈ p.rayDomain d, p.rayGap d t ≤ ε) ∨
      ∃ t ∈ p.rayDomain d, IsMinOn (p.rayPotential d) (p.rayDomain d) t :=
  exists_gap_le_or_isMinOn_pairedPotentialRay p.x p.s (p.direction hM).primal
    (p.direction hM).slack p.x_pos p.s_pos (p.direction_negative hM) hε

/-- The fixed damped trial supplies a feasible step that lowers the potential by $1/6$. -/
theorem exists_ray_decrease (p : MonotonePotentialState M b) (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) :
    let d := p.direction hM
    ∃ t ∈ p.rayDomain d, p.rayPotential d t ≤ p.potential - 1 / 6 := by
  intro d
  let θ := symmetricPotentialStepSize p.x p.s (Real.sqrt (Fintype.card n : ℝ)) (1 / 2)
  have hθ : 0 ≤ θ := by dsimp [θ, symmetricPotentialStepSize]; positivity
  obtain ⟨hx, hs, hp⟩ := (p.direction_spec hM).fixed_potential_decrease hM p.x_pos p.s_pos
  exact ⟨θ, ⟨hθ, hx, hs⟩, hp⟩

/-- A positive trial on an affine mixed direction remains strictly feasible. -/
noncomputable def advance (p : MonotonePotentialState M b) (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    (θ : ℝ) (hθ : θ ∈ p.rayDomain (p.direction hM)) : MonotonePotentialState M b := by
  let d := p.direction hM
  have hd := (p.direction_spec hM).affine
  refine ⟨p.x + θ • d.primal, p.y + θ • d.multiplier, p.s + θ • d.slack,
    ?_, hθ.2.1, hθ.2.2⟩
  have hin : Sum.elim (p.x + θ • d.primal) (p.y + θ • d.multiplier) =
      Sum.elim p.x p.y + θ • Sum.elim d.primal d.multiplier := by
    funext j
    cases j <;> rfl
  have hout : Sum.elim (p.s + θ • d.slack) (fun _ : m ↦ 0) =
      Sum.elim p.s (fun _ ↦ 0) + θ • Sum.elim d.slack (fun _ ↦ 0) := by
    funext j
    cases j <;> simp
  rw [hin, hout, mulVec_add, mulVec_smul, hd, ← p.affine]
  abel

end MonotonePotentialState

variable [Nonempty n]
variable {M : Matrix (n ⊕ m) (n ⊕ m) ℝ} {b : (n ⊕ m) → ℝ}

/-- **Section 4.7** of [ye1997interior], one iteration of the potential reduction algorithm for
the mixed monotone complementarity problem. A point with gap at most $\epsilon$ is retained.
Otherwise the iterate moves along the Newton direction (4.39) to a strictly feasible point that
either meets the tolerance or minimizes the potential over the strictly feasible ray.

**Reading.** The source carries the line search of Algorithm 4.4 over to this setting. The
potential is defined only at strictly feasible trials, and its minimum on the ray need not be
attained when the infimum is approached at the boundary; a strictly feasible trial that meets
the positive tolerance therefore ends the search. -/
def IsMonotonePotentialIteration (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) (ε : ℝ)
    (p next : MonotonePotentialState M b) : Prop :=
  (p.gap ≤ ε ∧ next = p) ∨
    (ε < p.gap ∧
      ∃ θ, ∃ hθ : θ ∈ p.rayDomain (p.direction hM), next = p.advance hM θ hθ ∧
        (p.rayGap (p.direction hM) θ ≤ ε ∨
          IsMinOn (p.rayPotential (p.direction hM)) (p.rayDomain (p.direction hM)) θ))

/-- A mixed line-search iteration always exists at positive tolerance. -/
theorem exists_monotonePotentialIteration (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {ε : ℝ} (hε : 0 < ε) (p : MonotonePotentialState M b) :
    ∃ next, IsMonotonePotentialIteration hM ε p next := by
  by_cases hdone : p.gap ≤ ε
  · exact ⟨p, Or.inl ⟨hdone, rfl⟩⟩
  · rcases p.exists_ray_gap_le_or_isMinOn hM hε with ⟨θ, hθ, hgap⟩ | ⟨θ, hθ, hmin⟩
    · exact ⟨_, Or.inr ⟨lt_of_not_ge hdone, θ, hθ, rfl, Or.inl hgap⟩⟩
    · exact ⟨_, Or.inr ⟨lt_of_not_ge hdone, θ, hθ, rfl, Or.inr hmin⟩⟩

/-- An iteration whose successor is above tolerance decreases the potential by $1/6$. -/
theorem IsMonotonePotentialIteration.decrease {hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w}
    {ε : ℝ} {p next : MonotonePotentialState M b}
    (h : IsMonotonePotentialIteration hM ε p next) (hn : ε < next.gap) :
    next.potential ≤ p.potential - 1 / 6 := by
  rcases h with ⟨hstop, rfl⟩ | ⟨_, θ, hθ, rfl, hstop | hmin⟩
  · exact (not_lt_of_ge hstop hn).elim
  · exact (not_lt_of_ge hstop hn).elim
  · obtain ⟨t, ht, htrial⟩ := p.exists_ray_decrease hM
    exact ((isMinOn_iff.mp hmin) t ht).trans htrial

/-- The mixed potential-reduction run of Section 4.7, with positivity and
tolerance exits in the common line search. -/
noncomputable def monotonePotentialRun (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {ε : ℝ} (hε : 0 < ε) (p₀ : MonotonePotentialState M b) :
    ℕ → MonotonePotentialState M b :=
  fun k ↦ Nat.rec p₀
    (fun _ p ↦ Classical.choose (exists_monotonePotentialIteration hM hε p)) k

/-- The run starts at the given strictly feasible mixed point. -/
@[simp] theorem monotonePotentialRun_zero (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {ε : ℝ} (hε : 0 < ε) (p₀ : MonotonePotentialState M b) :
    monotonePotentialRun hM hε p₀ 0 = p₀ := rfl

/-- Successors of the mixed run follow the line-search rule. -/
theorem monotonePotentialRun_succ_iteration (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {ε : ℝ} (hε : 0 < ε) (p₀ : MonotonePotentialState M b) (k : ℕ) :
    IsMonotonePotentialIteration hM ε (monotonePotentialRun hM hε p₀ k)
      (monotonePotentialRun hM hε p₀ (k + 1)) :=
  Classical.choose_spec (exists_monotonePotentialIteration hM hε _)

end Ye
