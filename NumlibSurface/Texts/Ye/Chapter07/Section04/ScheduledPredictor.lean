/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter07.Section03.Convergence

/-!
# Ye, Section 7.4: Predictors with a scheduled neighborhood radius

In both variants of §7.4 of [ye1997interior], a predictor step enlarges the neighborhood
radius by a positive increment $\tau$. The closed feasible prefix lets the step return an exact
complementary solution when the maximum reaches such an endpoint. Otherwise it returns an
interior point in the enlarged neighborhood.

## Main definitions

* `Ye.IsLCPScheduledPredictorStep` and `Ye.lcpScheduledPredictorStep`: one predictor step with
  increment $\tau$.
* `Ye.lcpScheduledPredictorRun`: predictors along a schedule of increments.

## Main results

* Equation (7.29), `Ye.IsLCPScheduledPredictorStep.gap_le_sq`: if both predictor directions
  have norm at most $K\mu$, the gap after the step is at most $(n/\tau+1)K^2g^2$, where $g$ is
  the current gap.
* `Ye.lcpScheduledPredictorRun_bounds`: uniform direction and gap bounds along a schedule.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {n : Type*} [Fintype n] {M : Matrix n n ℝ} {q : n → ℝ}

/-- The primal and slack vectors of either kind of predictor state. -/
def LCPPredictorCorrectorState.pair {ρ : ℝ} :
    LCPPredictorCorrectorState M q ρ → (n → ℝ) × (n → ℝ)
  | .interior a _ => (a.x, a.s)
  | .solution x s _ => (x, s)

/-- The maintained gap agrees with the dot product of the two state vectors. -/
theorem LCPPredictorCorrectorState.gap_eq_pair_dot {ρ : ℝ}
    (a : LCPPredictorCorrectorState M q ρ) : a.gap = a.pair.1 ⬝ᵥ a.pair.2 := by
  cases a with
  | interior a ha => rfl
  | solution x s h =>
    change 0 = ∑ i, x i * s i
    simp only [h.2, Finset.sum_const_zero]

/-- One predictor of §7.4 uses the Newton target zero and the greatest
admissible step in the enlarged neighborhood. -/
def IsLCPScheduledPredictorStep (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) (τ : ℝ) {ρ σ : ℝ}
    (a : LCPPredictorCorrectorState M q ρ) (b : LCPPredictorCorrectorState M q σ) : Prop :=
  match a with
  | .solution x s _ => b.pair = (x, s)
  | .interior a _ =>
    let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
      lcpNewtonDirection M hM a.primal_pos a.slack_pos 0
    ∃ θ, IsGreatest (lcpPredictorDomain a d (ρ + τ)) θ ∧
      b.pair = lcpNewtonRay a.x a.s d θ

variable [Nonempty n]

/-- A scheduled predictor exists for every admissible interior or terminal
state. -/
theorem exists_lcpScheduledPredictorStep (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {ρ τ : ℝ} (hτ : 0 < τ) (hr : ρ + τ < 1) (a : LCPPredictorCorrectorState M q ρ) :
    ∃ b : LCPPredictorCorrectorState M q (ρ + τ), IsLCPScheduledPredictorStep hM τ a b := by
  cases a with
  | solution x s h => exact ⟨.solution x s h, rfl⟩
  | interior a ha =>
    let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
      lcpNewtonDirection M hM a.primal_pos a.slack_pos 0
    have hd : IsLCPNewtonDirection M a.x a.s 0 d :=
      lcpNewtonDirection_spec M hM a.primal_pos a.slack_pos 0
    have ha' : a ∈ lcpCentralNeighborhoodTwo (ρ + τ) :=
      ha.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hτ.le) a.mean_pos.le)
    obtain ⟨θ, hθ⟩ := lcpPredictorDomain_exists_isGreatest a d ha'
    let u := lcpNewtonRay a.x a.s d θ
    obtain ⟨hf, hp | hs⟩ := lcpPredictorDomain_endpoint a hd hM hr hθ.1
    · let p : LCPPathFollowingState M q := ⟨u.1, u.2, hf.1, hp.1, hp.2⟩
      have hp' : p ∈ lcpCentralNeighborhoodTwo (ρ + τ) := hθ.1.2 θ ⟨hθ.1.1.1, le_rfl⟩
      exact ⟨.interior p hp', θ, hθ, rfl⟩
    · exact ⟨.solution u.1 u.2 ⟨hf, hs⟩, θ, hθ, rfl⟩

/-- The scheduled predictor, held at an exact solution if attained. -/
noncomputable def lcpScheduledPredictorStep (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {ρ τ : ℝ} (hτ : 0 < τ) (hr : ρ + τ < 1) (a : LCPPredictorCorrectorState M q ρ) :
    LCPPredictorCorrectorState M q (ρ + τ) :=
  (exists_lcpScheduledPredictorStep hM hτ hr a).choose

/-- The constructed step uses the greatest admissible predictor prefix. -/
theorem lcpScheduledPredictorStep_spec (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {ρ τ : ℝ} (hτ : 0 < τ) (hr : ρ + τ < 1) (a : LCPPredictorCorrectorState M q ρ) :
    IsLCPScheduledPredictorStep hM τ a (lcpScheduledPredictorStep hM hτ hr a) :=
  (exists_lcpScheduledPredictorStep hM hτ hr a).choose_spec

/-- The exact gap equation for a scheduled predictor from an interior state. -/
theorem IsLCPScheduledPredictorStep.gap_eq_ray {hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w}
    {ρ σ τ : ℝ} {a : LCPPathFollowingState M q} {ha : a ∈ lcpCentralNeighborhoodTwo ρ}
    {b : LCPPredictorCorrectorState M q σ}
    (hs : IsLCPScheduledPredictorStep hM τ (.interior a ha) b) :
    let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
      lcpNewtonDirection M hM a.primal_pos a.slack_pos 0
    ∃ θ, IsGreatest (lcpPredictorDomain a d (ρ + τ)) θ ∧
      b.gap = (1 - θ) * a.gap + θ ^ 2 * (d.primal ⬝ᵥ d.slack) := by
  intro d
  obtain ⟨θ, hθ, he⟩ := hs
  have hd : IsLCPNewtonDirection M a.x a.s 0 d :=
    lcpNewtonDirection_spec M hM a.primal_pos a.slack_pos 0
  have h := (hd.mean_residual θ).1
  simp only [pathFollowingMean, mul_zero, add_zero] at h
  rw [b.gap_eq_pair_dot, he]
  refine ⟨θ, hθ, ?_⟩
  have hN : (Fintype.card n : ℝ) ≠ 0 := by positivity
  field_simp [hN] at h
  exact h

/-- A scheduled predictor never increases the complementarity gap. -/
theorem IsLCPScheduledPredictorStep.gap_nonincreasing {hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w}
    {ρ σ τ : ℝ} {a : LCPPredictorCorrectorState M q ρ} {b : LCPPredictorCorrectorState M q σ}
    (hs : IsLCPScheduledPredictorStep hM τ a b) : b.gap ≤ a.gap := by
  cases a with
  | solution x s h =>
    have he : b.pair = (x, s) := hs
    rw [b.gap_eq_pair_dot, he, LCPPredictorCorrectorState.gap_eq_pair_dot (.solution x s h)]
    rfl
  | interior a ha =>
    obtain ⟨θ, hθ, hgap⟩ := hs.gap_eq_ray
    let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
      lcpNewtonDirection M hM a.primal_pos a.slack_pos 0
    have hd : IsLCPNewtonDirection M a.x a.s 0 d :=
      lcpNewtonDirection_spec M hM a.primal_pos a.slack_pos 0
    have hE := (lcpPredictor_product_bounds a hM hd).1
    have hθ₀ := hθ.1.1.1
    have hθ₁ := hθ.1.1.2
    have hθ₂ : θ ^ 2 ≤ θ := by nlinarith only [mul_nonneg hθ₀ (sub_nonneg.mpr hθ₁)]
    change b.gap ≤ a.gap
    rw [hgap]
    have hmul := mul_le_mul hθ₂ hE (hd.dot_nonneg hM) hθ₀
    nlinarith only [hmul, mul_nonneg hθ₀ a.gap_pos.le]

omit [Nonempty n] in
private theorem scheduledProduct_norm_le (u v : n → ℝ) :
    ‖WithLp.toLp 2 (fun j => u j * v j)‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow]
  conv_rhs => rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (WithLp.toLp 2 v) j) 2) (sq_nonneg _)

/-- **Equation (7.29)** of [ye1997interior]. The linear direction bounds of
Theorem 7.12 give a quadratic estimate for one scheduled predictor. -/
theorem IsLCPScheduledPredictorStep.gap_le_sq {hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w}
    {ρ σ τ : ℝ} {a : LCPPathFollowingState M q} {ha : a ∈ lcpCentralNeighborhoodTwo ρ}
    {b : LCPPredictorCorrectorState M q σ}
    (hs : IsLCPScheduledPredictorStep hM τ (.interior a ha) b)
    (hρ : 0 ≤ ρ) (hτ : 0 < τ) {K : ℝ} (hK : 0 ≤ K) :
    let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
      lcpNewtonDirection M hM a.primal_pos a.slack_pos 0
    ‖WithLp.toLp 2 d.primal‖ ≤ K * a.mean →
    ‖WithLp.toLp 2 d.slack‖ ≤ K * a.mean →
      b.gap ≤ ((Fintype.card n : ℝ) / τ + 1) * K ^ 2 * a.gap ^ 2 := by
  intro d hdx hds
  let N : ℝ := Fintype.card n
  let R := ‖WithLp.toLp 2 (fun j => d.primal j * d.slack j)‖
  let E := d.primal ⬝ᵥ d.slack
  have hd : IsLCPNewtonDirection M a.x a.s 0 d :=
    lcpNewtonDirection_spec M hM a.primal_pos a.slack_pos 0
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hgap : a.gap = N * a.mean := a.gap_eq_card_mul_mean
  have hmugap : a.mean ≤ a.gap := by
    rw [hgap]
    exact le_mul_of_one_le_left a.mean_pos.le hN
  have hn : ‖WithLp.toLp 2 d.primal‖ * ‖WithLp.toLp 2 d.slack‖ ≤ K ^ 2 * a.mean ^ 2 :=
    (mul_le_mul hdx hds (norm_nonneg _) (mul_nonneg hK a.mean_pos.le)).trans_eq (by ring)
  have hR : R ≤ K ^ 2 * a.mean ^ 2 := (scheduledProduct_norm_le _ _).trans hn
  have hE : E ≤ K ^ 2 * a.mean ^ 2 := by
    have he : E ≤ ‖d.primal ⬝ᵥ d.slack‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    exact (he.trans (PiLp.norm_dotProduct_le (p := 2) (q := 2) d.primal d.slack)).trans hn
  obtain ⟨θ, hθ, hbound⟩ := hs.gap_eq_ray
  have hdef : 1 - θ ≤ R / (τ * a.mean) := lcpPredictor_step_deficit a hd hM hρ hτ ha hθ
  have hθ₂ : θ ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hθ.1.1.1 hθ.1.1.2 2
  have hdefb : (1 - θ) * a.gap ≤ (N / τ) * R := by
    apply (mul_le_mul_of_nonneg_right hdef a.gap_pos.le).trans
    rw [hgap]
    field_simp [hτ.ne', a.mean_pos.ne']
    exact le_rfl
  have hfirst := hdefb.trans (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ N / τ))
  have hsecond : θ ^ 2 * E ≤ K ^ 2 * a.mean ^ 2 :=
    (mul_le_mul_of_nonneg_right hθ₂ (hd.dot_nonneg hM)).trans ((one_mul E).trans_le hE)
  calc
    b.gap ≤ (N / τ) * (K ^ 2 * a.mean ^ 2) + K ^ 2 * a.mean ^ 2 :=
      hbound.trans_le (add_le_add hfirst hsecond)
    _ = (N / τ + 1) * K ^ 2 * a.mean ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.mean_pos.le hmugap 2) (by positivity)

omit [Nonempty n] in
/-- The Euclidean displacement of a scheduled step is bounded by the
larger of the two predictor direction norms. -/
theorem IsLCPScheduledPredictorStep.displacement_le {hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w}
    {ρ σ τ : ℝ} {a : LCPPathFollowingState M q} {ha : a ∈ lcpCentralNeighborhoodTwo ρ}
    {b : LCPPredictorCorrectorState M q σ}
    (hs : IsLCPScheduledPredictorStep hM τ (.interior a ha) b) :
    let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
      lcpNewtonDirection M hM a.primal_pos a.slack_pos 0
    ‖(WithLp.toLp 2 (b.pair.1 - a.x) : EuclideanSpace ℝ n)‖ ≤ ‖WithLp.toLp 2 d.primal‖ ∧
    ‖(WithLp.toLp 2 (b.pair.2 - a.s) : EuclideanSpace ℝ n)‖ ≤ ‖WithLp.toLp 2 d.slack‖ := by
  intro d
  obtain ⟨θ, hθ, he⟩ := hs
  rw [he]
  change ‖(WithLp.toLp 2 (a.x + θ • d.primal - a.x) : EuclideanSpace ℝ n)‖ ≤ _ ∧
    ‖(WithLp.toLp 2 (a.s + θ • d.slack - a.s) : EuclideanSpace ℝ n)‖ ≤ _
  simp only [add_sub_cancel_left, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hθ.1.1.1]
  exact ⟨mul_le_of_le_one_left (norm_nonneg _) hθ.1.1.2,
    mul_le_of_le_one_left (norm_nonneg _) hθ.1.1.2⟩


/-- The cumulative radius after the first scheduled increments. -/
noncomputable def lcpPredictorRadius (ρ : ℝ) (τ : ℕ → ℝ) : ℕ → ℝ
  | 0 => ρ
  | k + 1 => lcpPredictorRadius ρ τ k + τ k

/-- Run predictors without correction along a valid radius schedule. -/
noncomputable def lcpScheduledPredictorRun (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {ρ : ℝ} (τ : ℕ → ℝ) (hτ : ∀ k, 0 < τ k)
    (hr : ∀ k, lcpPredictorRadius ρ τ (k + 1) < 1) (a : LCPPredictorCorrectorState M q ρ) :
    (k : ℕ) → LCPPredictorCorrectorState M q (lcpPredictorRadius ρ τ k)
  | 0 => a
  | k + 1 => lcpScheduledPredictorStep hM (hτ k) (hr k)
      (lcpScheduledPredictorRun hM τ hτ hr a k)

/-- Each successor in the scheduled run performs the prescribed predictor. -/
theorem lcpScheduledPredictorRun_succ_spec (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {ρ : ℝ} (τ : ℕ → ℝ) (hτ : ∀ k, 0 < τ k)
    (hr : ∀ k, lcpPredictorRadius ρ τ (k + 1) < 1) (a : LCPPredictorCorrectorState M q ρ)
    (k : ℕ) :
    IsLCPScheduledPredictorStep hM (τ k) (lcpScheduledPredictorRun hM τ hτ hr a k)
      (lcpScheduledPredictorRun hM τ hτ hr a (k + 1)) :=
  lcpScheduledPredictorStep_spec hM (hτ k) (hr k) _

/-- The gap along a scheduled predictor run is antitone. -/
theorem lcpScheduledPredictorRun_gap_antitone (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {ρ : ℝ} (τ : ℕ → ℝ) (hτ : ∀ k, 0 < τ k)
    (hr : ∀ k, lcpPredictorRadius ρ τ (k + 1) < 1) (a : LCPPredictorCorrectorState M q ρ) :
    Antitone fun k => (lcpScheduledPredictorRun hM τ hτ hr a k).gap :=
  antitone_nat_of_succ_le fun k =>
    (lcpScheduledPredictorRun_succ_spec hM τ hτ hr a k).gap_nonincreasing

/-- Under Assumption 7.1, a fixed upper bound on the scheduled radii gives
uniform direction control on the run's initial gap sublevel. -/
theorem lcpScheduledPredictorRun_bounds (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) (hs : assumption_7_1 M q)
    {ρ ρmax : ℝ} (τ : ℕ → ℝ) (hτ : ∀ k, 0 < τ k)
    (hρ : ∀ k, 0 ≤ lcpPredictorRadius ρ τ k)
    (hmax : ∀ k, lcpPredictorRadius ρ τ k ≤ ρmax) (hmax₁ : ρmax < 1)
    (seed : LCPPathFollowingState M q) {G : ℝ} (hG : 0 ≤ G) :
    ∃ K > 0, ∀ (a : LCPPathFollowingState M q) (ha : a ∈ lcpCentralNeighborhoodTwo ρ),
      a.gap ≤ G →
      let run := lcpScheduledPredictorRun hM τ hτ (fun k => (hmax (k + 1)).trans_lt hmax₁)
        (.interior a ha)
      ∀ k : ℕ,
        (run (k + 1)).gap ≤ ((Fintype.card n : ℝ) / τ k + 1) * K ^ 2 * (run k).gap ^ 2 ∧
        ‖(WithLp.toLp 2 ((run (k + 1)).pair.1 - (run k).pair.1) : EuclideanSpace ℝ n)‖ ≤
          K * (run k).gap ∧
        ‖(WithLp.toLp 2 ((run (k + 1)).pair.2 - (run k).pair.2) : EuclideanSpace ℝ n)‖ ≤
          K * (run k).gap := by
  classical
  let hr (k : ℕ) := (hmax (k + 1)).trans_lt hmax₁
  obtain ⟨xs, ss, hstar⟩ := hs
  let I := ({i | 0 < xs i} : Set n).toFinite.toFinset
  have hI : (↑I : Set n) = {i | 0 < xs i} := Set.Finite.coe_toFinset _
  have hmax₀ : 0 ≤ ρmax := (hρ 0).trans (hmax 0)
  obtain ⟨K, hK, hdir⟩ := theorem_7_12 hM seed hstar hmax₀ hmax₁ hG I hI
  let N : ℝ := Fintype.card n
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  refine ⟨K, hK, fun a ha hGa k => ?_⟩
  let init : LCPPredictorCorrectorState M q ρ := .interior a ha
  let run := lcpScheduledPredictorRun hM τ hτ hr init
  have hstep : IsLCPScheduledPredictorStep hM (τ k) (run k) (run (k + 1)) :=
    lcpScheduledPredictorRun_succ_spec hM τ hτ hr init k
  have hGk : (run k).gap ≤ G :=
    (lcpScheduledPredictorRun_gap_antitone hM τ hτ hr init (Nat.zero_le k)).trans hGa
  change (run (k + 1)).gap ≤ ((Fintype.card n : ℝ) / τ k + 1) * K ^ 2 * (run k).gap ^ 2 ∧
    ‖WithLp.toLp 2 ((run (k + 1)).pair.1 - (run k).pair.1)‖ ≤ K * (run k).gap ∧
    ‖WithLp.toLp 2 ((run (k + 1)).pair.2 - (run k).pair.2)‖ ≤ K * (run k).gap
  cases he : run k with
  | solution x s h =>
    rw [he] at hstep
    have hp : (run (k + 1)).pair = (x, s) := hstep
    rw [(run (k + 1)).gap_eq_pair_dot, hp]
    have hz : x ⬝ᵥ s = 0 := by
      unfold dotProduct
      simp only [h.2, Finset.sum_const_zero]
    simp only [hz, LCPPredictorCorrectorState.gap, LCPPredictorCorrectorState.pair,
      sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
      WithLp.toLp_zero, norm_zero, le_rfl, and_self]
  | interior p hp =>
    rw [he] at hstep hGk
    let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
      lcpNewtonDirection M hM p.primal_pos p.slack_pos 0
    have hd : IsLCPNewtonDirection M p.x p.s 0 d :=
      lcpNewtonDirection_spec M hM p.primal_pos p.slack_pos 0
    have hpmax : p ∈ lcpCentralNeighborhoodTwo ρmax :=
      hp.trans (mul_le_mul_of_nonneg_right (hmax k) p.mean_pos.le)
    obtain ⟨hx, hy⟩ := hdir p hpmax hGk d hd
    obtain ⟨hdx, hds⟩ := hstep.displacement_le
    have hμ : p.mean ≤ p.gap := by
      rw [p.gap_eq_card_mul_mean]
      exact le_mul_of_one_le_left p.mean_pos.le hN
    have hKm := mul_le_mul_of_nonneg_left hμ hK.le
    exact ⟨hstep.gap_le_sq (hρ k) (hτ k) hK.le hx hy,
      (hdx.trans hx).trans hKm, (hds.trans hy).trans hKm⟩

end Ye
