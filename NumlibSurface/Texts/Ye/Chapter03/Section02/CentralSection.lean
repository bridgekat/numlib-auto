/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter03.Section02.Newton

/-!
# Ye, Section 3.2.3: Approximate central-section method

A step translates an unfinished inequality toward its target while retaining a fixed
fraction of its slack at the incumbent center. The old primal fit bounds the new
proximity. A uniform number of full dual Newton steps restores the required accuracy.
This is §3.2.3 of [ye1997interior].

## Main results

* `Ye.lemma_3_5` proves the one-coordinate perturbation bound.
* `Ye.algorithm_3_2` constructs the run and `Ye.algorithm_3_2_succ` characterizes its steps.

## Deviations from the source

* **Algorithm 3.2** (reading). The requested accuracy $\eta$ is positive, so that recentering takes
  finitely many Newton steps. See `Ye.algorithm_3_2`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [DecidableEq n]

/-- The central-section translation of coordinate $i$ keeps at least a fraction
$\beta$ of its old slack and never moves below the target right-hand side. -/
noncomputable def centralSectionRightHandSide (A : Matrix m n ℝ)
    (target current : n → ℝ) (y : m → ℝ) (β : ℝ) (i : n) : n → ℝ :=
  Function.update current i
    (max (target i) (translatedRightHandSide A current y (Pi.single i (1 - β)) i))

/-- The translated coordinate is the maximum of the target and the level
corresponding to retention of fraction $\beta$ of its slack. -/
theorem centralSectionRightHandSide_apply_same (A : Matrix m n ℝ)
    (target current : n → ℝ) (y : m → ℝ) (β : ℝ) (i : n) :
    centralSectionRightHandSide A target current y β i i =
      max (target i) (β * polytopeSlack A current y i + (Aᵀ *ᵥ y) i) := by
  simp only [centralSectionRightHandSide, Function.update_self, translatedRightHandSide,
    Pi.single_eq_same]
  congr 1
  simp only [polytopeSlack, Pi.sub_apply]
  ring

/-- The right-hand side is unchanged at every other coordinate. -/
theorem centralSectionRightHandSide_apply_ne (A : Matrix m n ℝ)
    (target current : n → ℝ) (y : m → ℝ) (β : ℝ) {i j : n} (hji : j ≠ i) :
    centralSectionRightHandSide A target current y β i j = current j := by
  simp [centralSectionRightHandSide, Function.update_of_ne hji]

/-- At a strictly feasible point a central-section translation of an
unfinished coordinate decreases that coordinate and retains the target lower bound. -/
theorem centralSectionRightHandSide_bounds (A : Matrix m n ℝ)
    {target current : n → ℝ} {y : m → ℝ} (hy : y ∈ strictAnalyticPolytope A current)
    (hct : target ≤ current) {β : ℝ} (hβ : β < 1) {i : n} (hi : target i < current i) :
    let rhs := centralSectionRightHandSide A target current y β i
    target ≤ rhs ∧ rhs ≤ current ∧ rhs i < current i := by
  let rhs := centralSectionRightHandSide A target current y β i
  have hs : 0 < polytopeSlack A current y i := hy i
  have hlt' : β * polytopeSlack A current y i + (Aᵀ *ᵥ y) i < current i := by
    have hprod := mul_lt_mul_of_pos_right hβ hs
    simp only [one_mul, polytopeSlack, Pi.sub_apply] at hprod ⊢
    linarith only [hprod]
  have hi' : rhs i < current i := by
    change centralSectionRightHandSide A target current y β i i < current i
    rw [centralSectionRightHandSide_apply_same]
    exact max_lt hi hlt'
  refine ⟨fun j => ?_, fun j => ?_, hi'⟩
  · by_cases hj : j = i
    · subst j
      change target i ≤ centralSectionRightHandSide A target current y β i i
      rw [centralSectionRightHandSide_apply_same]
      exact le_max_left _ _
    · change target j ≤ centralSectionRightHandSide A target current y β i j
      rw [centralSectionRightHandSide_apply_ne A target current y β hj]
      exact hct j
  · by_cases hj : j = i
    · subst j
      exact hi'.le
    · change centralSectionRightHandSide A target current y β i j ≤ current j
      rw [centralSectionRightHandSide_apply_ne A target current y β hj]

/-- At the old multiplier, the translated slack retains at least fraction
$\beta$ of that coordinate's old slack, and all other slacks are unchanged. -/
theorem centralSectionRightHandSide_slack_bounds (A : Matrix m n ℝ)
    {target current : n → ℝ} {y : m → ℝ} (hy : y ∈ strictAnalyticPolytope A current)
    (hct : target ≤ current) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {i : n}
    (hi : target i < current i) :
    let rhs := centralSectionRightHandSide A target current y β i
    let s := polytopeSlack A current y
    let sNext := polytopeSlack A rhs y
    y ∈ strictAnalyticPolytope A rhs ∧ (∀ j ≠ i, sNext j = s j) ∧
      β * s i ≤ sNext i ∧ sNext i ≤ s i := by
  let rhs := centralSectionRightHandSide A target current y β i
  let s := polytopeSlack A current y
  let sNext := polytopeSlack A rhs y
  have hlower : β * s i ≤ sNext i := by
    change β * s i ≤ (centralSectionRightHandSide A target current y β i) i - (Aᵀ *ᵥ y) i
    rw [centralSectionRightHandSide_apply_same]
    exact (le_sub_iff_add_le).mpr (le_max_right _ _)
  have hu : sNext i ≤ s i :=
    sub_le_sub_right ((centralSectionRightHandSide_bounds A hy hct hβ.2 hi).2.1 i) _
  have hsame (j : n) (hji : j ≠ i) : sNext j = s j := by
    change (centralSectionRightHandSide A target current y β i) j - (Aᵀ *ᵥ y) j =
      current j - (Aᵀ *ᵥ y) j
    rw [centralSectionRightHandSide_apply_ne A target current y β hji]
  refine ⟨fun j => ?_, hsame, hlower, hu⟩
  by_cases hj : j = i
  · subst j
    exact (mul_pos hβ.1 (hy i)).trans_le hlower
  · change 0 < sNext j
    rw [hsame j hj]
    exact hy j

variable [Fintype n]

omit [Fintype m] [DecidableEq n] in
/-- Changing one slack while retaining fraction $\beta$ increases the residual
norm by at most $(1-\beta)(1+\eta)$ when its old norm is at most $\eta$. -/
theorem primalDualCenterProximity_le_of_single_slack_change {x s sNext : n → ℝ}
    {η β : ℝ} (hx : ∀ j, 0 ≤ x j) (hβ : β ≤ 1)
    (hη : primalDualCenterProximity x s ≤ η) (i : n)
    (hsame : ∀ j ≠ i, sNext j = s j) (hlower : β * s i ≤ sNext i) (hupper : sNext i ≤ s i) :
    primalDualCenterProximity x sNext ≤ η + (1 - β) * (1 + η) := by
  classical
  let r : n → ℝ := fun j => x j * s j - 1
  let d : n → ℝ := Pi.single i (x i * (sNext i - s i))
  have he : (fun j => x j * sNext j - 1) = r + d := by
    ext j
    by_cases hj : j = i
    · subst j
      simp only [Pi.add_apply, r, d, Pi.single_eq_same]
      ring
    · have hh : d j = 0 := by simp [d, Pi.single_eq_of_ne hj]
      simp only [Pi.add_apply, r, hh, hsame j hj, add_zero]
  have hprod : x i * s i ≤ 1 + η := by
    have hi : |r i| ≤ ‖(WithLp.toLp 2 r : EuclideanSpace ℝ n)‖ :=
      PiLp.norm_apply_le (WithLp.toLp 2 r) i
    have hri := (le_abs_self (r i)).trans (hi.trans hη)
    dsimp only [r] at hri
    linarith
  have hd : ‖(WithLp.toLp 2 d : EuclideanSpace ℝ n)‖ ≤ (1 - β) * (1 + η) := by
    rw [show d = Pi.single i (x i * (sNext i - s i)) from rfl,
      PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hx i) (sub_nonpos.mpr hupper))]
    calc
      -(x i * (sNext i - s i)) = x i * (s i - sNext i) := by ring
      _ ≤ x i * ((1 - β) * s i) := by
        apply mul_le_mul_of_nonneg_left _ (hx i)
        rw [sub_mul, one_mul]
        linarith only [hlower]
      _ = (1 - β) * (x i * s i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr hβ)
  unfold primalDualCenterProximity
  rw [he, WithLp.toLp_add]
  exact (norm_add_le _ _).trans (add_le_add hη hd)

variable [DecidableEq m]

/-- **Lemma 3.5** of [ye1997interior]. The primal fit at the preceding approximate
center is strictly positive, satisfies the homogeneous primal equations, and
witnesses a proximity below one after translating a single inequality. -/
theorem lemma_3_5 (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A)
    {target current : n → ℝ} {y : m → ℝ} (hy : y ∈ strictAnalyticPolytope A current)
    (hct : target ≤ current) {η β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (hη : dualCenterProximity A (polytopeSlack A current y) ≤ η)
    (hγ : η + (1 - β) * (1 + η) < 1) {i : n} (hi : target i < current i) :
    let rhs := centralSectionRightHandSide A target current y β i
    let sNext := polytopeSlack A rhs y
    ∃ x : n → ℝ, (∀ j, 0 < x j) ∧ A *ᵥ x = 0 ∧
      primalDualCenterProximity x sNext ≤ η + (1 - β) * (1 + η) := by
  let s := polytopeSlack A current y
  let x := dualCenterPrimalFit A s
  have hη₀ : 0 ≤ η := (norm_nonneg _).trans hη
  have hη₁ : η < 1 := by
    have hh := mul_nonneg (sub_nonneg.mpr hβ.2.le) (by linarith : 0 ≤ 1 + η)
    linarith only [hh, hγ]
  have hs : ∀ j, 0 < s j := hy
  have hx := dualCenterPrimalFit_pos A hs (hη.trans_lt hη₁)
  obtain ⟨_, hsame, hlower, hupper⟩ := centralSectionRightHandSide_slack_bounds A hy hct hβ hi
  refine ⟨x, hx, dualCenterPrimalFit_mulVec_eq_zero A hA hs, ?_⟩
  exact primalDualCenterProximity_le_of_single_slack_change
    (fun j => (hx j).le) hβ.2.le hη i hsame hlower hupper


/-- A fixed Newton count reduces the worst post-translation proximity
$\eta+(1-\beta)(1+\eta)$ to the positive requested accuracy $\eta$. -/
theorem exists_centralSectionNewtonSteps {η β : ℝ} (hη : 0 < η) (hβ : β < 1)
    (hγ : η + (1 - β) * (1 + η) < 1) :
    ∃ k : ℕ, (η + (1 - β) * (1 + η)) ^ (2 ^ k) ≤ η := by
  let γ := η + (1 - β) * (1 + η)
  have hγ₀ : 0 ≤ γ := by
    exact add_nonneg hη.le (mul_nonneg (sub_nonneg.mpr hβ.le) (by linarith only [hη]))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hη hγ
  exact ⟨k, (pow_le_pow_of_le_one hγ₀ hγ.le k.lt_two_pow_self.le).trans hk.le⟩

/-- The least uniform number of full Newton steps needed to recenter after a cut. -/
noncomputable def centralSectionNewtonSteps {η β : ℝ} (hη : 0 < η) (hβ : β < 1)
    (hγ : η + (1 - β) * (1 + η) < 1) : ℕ :=
  Nat.find (exists_centralSectionNewtonSteps hη hβ hγ)

/-- The chosen Newton count attains the requested accuracy under the worst-case
post-translation bound. -/
theorem centralSectionNewtonSteps_spec {η β : ℝ} (hη : 0 < η) (hβ : β < 1)
    (hγ : η + (1 - β) * (1 + η) < 1) :
    (η + (1 - β) * (1 + η)) ^ (2 ^ centralSectionNewtonSteps hη hβ hγ) ≤ η :=
  Nat.find_spec (exists_centralSectionNewtonSteps hη hβ hγ)

/-- The linear-inequality data and approximate dual center maintained by Algorithm 3.2. -/
structure CentralSectionState (A : Matrix m n ℝ) (target : n → ℝ) (η : ℝ) where
  rhs : n → ℝ
  center : m → ℝ
  target_le : target ≤ rhs
  strict : center ∈ strictAnalyticPolytope A rhs
  approximate : dualCenterProximity A (polytopeSlack A rhs center) ≤ η

/-- A clipped central-section cut followed by the uniform number of full
Newton steps gives another approximate center. -/
noncomputable def centralSectionApproximateUpdate (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {target : n → ℝ} {η β : ℝ}
    (hη : 0 < η) (hβ : β ∈ Set.Ioo 0 1) (hγ : η + (1 - β) * (1 + η) < 1)
    (q : CentralSectionState A target η) {i : n} (hi : target i < q.rhs i) :
    CentralSectionState A target η := by
  let rhs := centralSectionRightHandSide A target q.rhs q.center β i
  let s := polytopeSlack A rhs q.center
  let k := centralSectionNewtonSteps hη hβ.2 hγ
  have hstrict : q.center ∈ strictAnalyticPolytope A rhs :=
    (centralSectionRightHandSide_slack_bounds A q.strict q.target_le hβ hi).1
  have hprox : dualCenterProximity A s ≤ η + (1 - β) * (1 + η) := by
    obtain ⟨x, _, hx, hbound⟩ := lemma_3_5 A hA q.strict q.target_le hβ q.approximate hγ hi
    exact (dualCenterProximity_le_primalDualCenterProximity A hA hstrict hx).trans hbound
  obtain ⟨hfeas, hnew⟩ := dualAnalyticNewtonRun_proximity_le A hA hstrict (hprox.trans_lt hγ) k
  refine ⟨rhs, dualAnalyticNewtonRun A rhs q.center k,
    (centralSectionRightHandSide_bounds A q.strict q.target_le hβ.2 hi).1, hfeas, ?_⟩
  exact hnew.trans ((pow_le_pow_left₀ (norm_nonneg _) hprox _).trans
    (centralSectionNewtonSteps_spec hη hβ.2 hγ))

omit [Fintype n] [DecidableEq n] in
private theorem exists_centralSection_unfinished {target rhs : n → ℝ}
    (hle : target ≤ rhs) (hne : rhs ≠ target) :
    ∃ i, target i < rhs i := by
  by_contra! h
  exact hne (le_antisymm h hle)

/-- One approximate central-section step chooses an unfinished inequality.
When all inequalities have reached the target the state is kept fixed. -/
noncomputable def centralSectionApproximateStep (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {target : n → ℝ} {η β : ℝ}
    (hη : 0 < η) (hβ : β ∈ Set.Ioo 0 1) (hγ : η + (1 - β) * (1 + η) < 1)
    (q : CentralSectionState A target η) : CentralSectionState A target η := by
  classical
  exact if h : q.rhs = target then q else
    centralSectionApproximateUpdate A hA hη hβ hγ q
      (Classical.choose_spec (exists_centralSection_unfinished q.target_le h))

/-- **Algorithm 3.2** of [ye1997interior]. The approximate central-section run
translates one unfinished inequality at each outer step and restores the
positive target proximity by full dual Newton steps.

**Reading.** The source allows any accuracy $0 \le \eta < 1$. The run requires $\eta > 0$, so
that a finite number of full Newton steps restores the accuracy after each cut. -/
noncomputable def algorithm_3_2 (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A)
    {target : n → ℝ} {η β : ℝ} (hη : 0 < η) (hβ : β ∈ Set.Ioo 0 1)
    (hγ : η + (1 - β) * (1 + η) < 1) (q₀ : CentralSectionState A target η) (k : ℕ) :
    CentralSectionState A target η :=
  (centralSectionApproximateStep A hA hη hβ hγ)^[k] q₀

/-- The approximate central-section run starts at the given state. -/
@[simp] theorem algorithm_3_2_zero (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A)
    {target : n → ℝ} {η β : ℝ} (hη : 0 < η) (hβ : β ∈ Set.Ioo 0 1)
    (hγ : η + (1 - β) * (1 + η) < 1) (q₀ : CentralSectionState A target η) :
    algorithm_3_2 A hA hη hβ hγ q₀ 0 = q₀ := rfl

/-- A central-section successor is fixed at the target, or is obtained by
one clipped translation followed by the specified full Newton run. -/
theorem algorithm_3_2_succ (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A)
    {target : n → ℝ} {η β : ℝ} (hη : 0 < η) (hβ : β ∈ Set.Ioo 0 1)
    (hγ : η + (1 - β) * (1 + η) < 1)
    (q₀ : CentralSectionState A target η) (k : ℕ) :
    let q := algorithm_3_2 A hA hη hβ hγ q₀ k
    let next := algorithm_3_2 A hA hη hβ hγ q₀ (k + 1)
    (q.rhs = target ∧ next = q) ∨
      ∃ i, target i < q.rhs i ∧
        next.rhs = centralSectionRightHandSide A target q.rhs q.center β i ∧
        next.center = dualAnalyticNewtonRun A next.rhs q.center
          (centralSectionNewtonSteps hη hβ.2 hγ) := by
  classical
  let q := algorithm_3_2 A hA hη hβ hγ q₀ k
  let next := algorithm_3_2 A hA hη hβ hγ q₀ (k + 1)
  have hstep : next = centralSectionApproximateStep A hA hη hβ hγ q :=
    Function.iterate_succ_apply' _ _ _
  change (q.rhs = target ∧ next = q) ∨
    ∃ i, target i < q.rhs i ∧
      next.rhs = centralSectionRightHandSide A target q.rhs q.center β i ∧
      next.center = dualAnalyticNewtonRun A next.rhs q.center (centralSectionNewtonSteps hη hβ.2 hγ)
  rw [hstep, centralSectionApproximateStep]
  split
  · rename_i h
    exact Or.inl ⟨h, rfl⟩
  · rename_i h
    let i := Classical.choose (exists_centralSection_unfinished q.target_le h)
    have hi : target i < q.rhs i :=
      Classical.choose_spec (exists_centralSection_unfinished q.target_le h)
    exact Or.inr ⟨i, hi, rfl, rfl⟩

/-- The run keeps all translated right-hand sides above the target and makes
them coordinatewise nonincreasing. -/
theorem algorithm_3_2_rhs_antitone (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A)
    {target : n → ℝ} {η β : ℝ} (hη : 0 < η) (hβ : β ∈ Set.Ioo 0 1)
    (hγ : η + (1 - β) * (1 + η) < 1) (q₀ : CentralSectionState A target η) :
    Antitone (fun k => (algorithm_3_2 A hA hη hβ hγ q₀ k).rhs) := by
  apply antitone_nat_of_succ_le
  intro k
  let q := algorithm_3_2 A hA hη hβ hγ q₀ k
  let next := algorithm_3_2 A hA hη hβ hγ q₀ (k + 1)
  change next.rhs ≤ q.rhs
  rcases algorithm_3_2_succ A hA hη hβ hγ q₀ k with ⟨_, hnext⟩ | ⟨i, hi, hrhs, _⟩
  · exact (congrArg CentralSectionState.rhs hnext).le
  · rw [show next.rhs = _ from hrhs]
    exact (centralSectionRightHandSide_bounds A q.strict q.target_le hβ.2 hi).2.1

end Ye
