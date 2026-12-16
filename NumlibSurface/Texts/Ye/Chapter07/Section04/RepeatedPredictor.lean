/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter07.Section01
import NumlibSurface.Texts.Ye.Chapter07.Section04.ScheduledPredictor

/-!
# Ye, Section 7.4.1: Variant 1

Variant 1 of [ye1997interior] takes $T\ge1$ predictor steps with radius increments
$\tau_1,\dots,\tau_T$ summing to $\eta$, followed by one full corrector that returns to
$\mathcal N_2(\eta)$. Each iteration solves $T+1$ linear systems.

## Main definitions

* `Ye.lcpRepeatedPredictorBlock`: the block of predictor steps, with the gap after each solve.
* `Ye.repeatedPredictorRun`: the run of Variant 1.
* `Ye.repeatedPredictorSolveGap`: the gap after each linear solve.

## Main results

* `Ye.repeatedPredictorRun_gap_power`: on a small gap sublevel, the gaps $g_k$ after complete
  cycles tend to zero and satisfy $g_{k+1}\le Cg_k^{2^T}$.
* Theorem 7.14, `Ye.theorem_7_14`: the run converges, and either terminates exactly or has
  average order per linear solve eventually above every $p<2^{T/(T+1)}$.

## Deviations from the source

* **Theorem 7.14** (reading). "The average order is $2^{T/(T+1)}$" is read as an asymptotic
  lower bound over complete cycles, with exact termination as a separate case. See
  `Ye.theorem_7_14`.
-/

open Filter Matrix Set
open scoped Matrix Topology

namespace Ye

variable {n : Type*} [Fintype n] {M : Matrix n n ℝ} {q : n → ℝ}

private def relabelPredictorState {ρ σ : ℝ} (h : ρ = σ)
    (a : LCPPredictorCorrectorState M q ρ) : LCPPredictorCorrectorState M q σ := h ▸ a

private theorem relabelPredictorState_gap {ρ σ : ℝ} (h : ρ = σ)
    (a : LCPPredictorCorrectorState M q ρ) : (relabelPredictorState h a).gap = a.gap := by
  subst σ
  rfl

/-- The last state and the gap history of one block of predictors. -/
structure LCPRepeatedPredictorBlockResult (M : Matrix n n ℝ) (q : n → ℝ) (ρ : ℝ) where
  /-- The state after the last predictor. -/
  state : LCPPredictorCorrectorState M q ρ
  /-- Gaps recorded in chronological order during the block. -/
  trace : List ℝ

variable [Nonempty n]

private theorem positive_increment_tail {t : ℝ} {τ : List ℝ}
    (h : ∀ u ∈ t :: τ, 0 < u) : ∀ u ∈ τ, 0 < u :=
  fun u hu => h u (List.mem_cons_of_mem t hu)

private theorem first_radius_lt {ρ t : ℝ} {τ : List ℝ}
    (h : ∀ u ∈ t :: τ, 0 < u) (hr : ρ + (t :: τ).sum < 1) : ρ + t < 1 := by
  have hsum := List.sum_nonneg (fun u hu => (positive_increment_tail h u hu).le)
  rw [List.sum_cons] at hr
  linarith only [hsum, hr]

/-- The finite predictor block of §7.4.1 executes every positive
increment in the given order. -/
noncomputable def lcpRepeatedPredictorBlock (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    (τ : List ℝ) (hτ : ∀ t ∈ τ, 0 < t) {ρ : ℝ} (hr : ρ + τ.sum < 1)
    (a : LCPPredictorCorrectorState M q ρ) :
    LCPRepeatedPredictorBlockResult M q (ρ + τ.sum) :=
  match τ with
  | [] => ⟨relabelPredictorState (by simp) a, []⟩
  | t :: ts =>
    let b := lcpScheduledPredictorStep hM (hτ t List.mem_cons_self) (first_radius_lt hτ hr) a
    let c := lcpRepeatedPredictorBlock hM ts (positive_increment_tail hτ)
      (by simpa only [List.sum_cons, ← add_assoc] using hr) b
    ⟨relabelPredictorState (by rw [List.sum_cons, add_assoc]) c.state, b.gap :: c.trace⟩

/-- One gap is recorded per scheduled predictor solve. -/
theorem lcpRepeatedPredictorBlock_trace_length (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    (τ : List ℝ) (hτ : ∀ t ∈ τ, 0 < t) {ρ : ℝ} (hr : ρ + τ.sum < 1)
    (a : LCPPredictorCorrectorState M q ρ) :
    (lcpRepeatedPredictorBlock hM τ hτ hr a).trace.length = τ.length := by
  induction τ generalizing ρ with
  | nil => rfl
  | cons t ts ih => simp only [lcpRepeatedPredictorBlock, List.length_cons, ih]

/-- Every microstep in a predictor block leaves the gap below the initial
gap of that block. -/
theorem lcpRepeatedPredictorBlock_gap_bounds (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    (τ : List ℝ) (hτ : ∀ t ∈ τ, 0 < t) {ρ : ℝ} (hr : ρ + τ.sum < 1)
    (a : LCPPredictorCorrectorState M q ρ) :
    let block := lcpRepeatedPredictorBlock hM τ hτ hr a
    block.state.gap ≤ a.gap ∧ ∀ g ∈ block.trace, g ≤ a.gap := by
  induction τ generalizing ρ with
  | nil => simp only [lcpRepeatedPredictorBlock, relabelPredictorState_gap, le_refl,
      List.not_mem_nil, false_implies, implies_true, and_self]
  | cons t ts ih =>
    let b := lcpScheduledPredictorStep hM (hτ t List.mem_cons_self) (first_radius_lt hτ hr) a
    have hb : b.gap ≤ a.gap :=
      (lcpScheduledPredictorStep_spec hM (hτ t List.mem_cons_self) (first_radius_lt hτ hr)
        a).gap_nonincreasing
    have ht := ih (positive_increment_tail hτ)
      (by simpa only [List.sum_cons, ← add_assoc] using hr) b
    simp only [lcpRepeatedPredictorBlock, relabelPredictorState_gap]
    refine ⟨ht.1.trans hb, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hb
    · exact (ht.2 g hg).trans hb

/-- One full corrector maps the enlarged neighborhood back to the starting
one. Terminal pairs are carried through unchanged. -/
def IsLCPRepeatedCorrectorStep (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) {η : ℝ}
    (a : LCPPredictorCorrectorState M q (η + η)) (b : LCPPredictorCorrectorState M q η) : Prop :=
  match a with
  | .solution x s _ => b.pair = (x, s)
  | .interior a _ =>
    let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
      lcpNewtonDirection M hM a.primal_pos a.slack_pos a.mean
    b.pair = lcpNewtonRay a.x a.s d 1

private theorem exists_lcpRepeatedCorrectorStep (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {η : ℝ} (hη : 0 < η) (hη₂ : η ≤ 1 / 4) (a : LCPPredictorCorrectorState M q (η + η)) :
    ∃ b, IsLCPRepeatedCorrectorStep hM a b ∧
      b.gap ≤ (1 + 1 / (8 * (Fintype.card n : ℝ))) * a.gap := by
  cases a with
  | solution x s h =>
    exact ⟨.solution x s h, rfl, by simp only [LCPPredictorCorrectorState.gap, mul_zero, le_rfl]⟩
  | interior a ha =>
    let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
      lcpNewtonDirection M hM a.primal_pos a.slack_pos a.mean
    have hd : IsLCPNewtonDirection M a.x a.s a.mean d :=
      lcpNewtonDirection_spec M hM a.primal_pos a.slack_pos a.mean
    obtain ⟨b, hx, hsl, hb, _, hgb⟩ := lcpCorrector_fullStep a hM hd hη hη₂ hη le_rfl ha
    exact ⟨.interior b hb, Prod.ext hx hsl, hgb⟩

/-- The full correction used at the end of each finite predictor block. -/
noncomputable def lcpRepeatedCorrectorStep (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {η : ℝ} (hη : 0 < η) (hη₂ : η ≤ 1 / 4) (a : LCPPredictorCorrectorState M q (η + η)) :
    LCPPredictorCorrectorState M q η :=
  (exists_lcpRepeatedCorrectorStep hM hη hη₂ a).choose

/-- The constructed correction has the exact full Newton update and the
gap factor from Equation (7.15). -/
theorem lcpRepeatedCorrectorStep_spec (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {η : ℝ} (hη : 0 < η) (hη₂ : η ≤ 1 / 4) (a : LCPPredictorCorrectorState M q (η + η)) :
    let b := lcpRepeatedCorrectorStep hM hη hη₂ a
    IsLCPRepeatedCorrectorStep hM a b ∧
      b.gap ≤ (1 + 1 / (8 * (Fintype.card n : ℝ))) * a.gap :=
  (exists_lcpRepeatedCorrectorStep hM hη hη₂ a).choose_spec

private theorem repeated_radius_lt {η : ℝ} {τ : List ℝ} (hη₂ : η ≤ 1 / 4)
    (hsum : τ.sum = η) : η + τ.sum < 1 := by
  rw [hsum]
  linarith only [hη₂]

/-- One outer iteration first carries out the scheduled predictors and
then performs the full correction. -/
noncomputable def lcpRepeatedPredictorCycle (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {η : ℝ} (hη : 0 < η) (hη₂ : η ≤ 1 / 4) (τ : List ℝ) (hτ : ∀ t ∈ τ, 0 < t)
    (hsum : τ.sum = η) (a : LCPPredictorCorrectorState M q η) :
    LCPPredictorCorrectorState M q η :=
  let b := lcpRepeatedPredictorBlock hM τ hτ (repeated_radius_lt hη₂ hsum) a
  lcpRepeatedCorrectorStep hM hη hη₂ (relabelPredictorState (by rw [hsum]) b.state)

/-- **Variant 1** of [ye1997interior]. Each iteration runs the given
predictor block and then performs a full correction. -/
noncomputable def repeatedPredictorRun (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {η : ℝ} (hη : 0 < η) (hη₂ : η ≤ 1 / 4) (τ : List ℝ) (hτ : ∀ t ∈ τ, 0 < t)
    (hsum : τ.sum = η) (a : LCPPredictorCorrectorState M q η) :
    ℕ → LCPPredictorCorrectorState M q η
  | 0 => a
  | k + 1 => lcpRepeatedPredictorCycle hM hη hη₂ τ hτ hsum
      (repeatedPredictorRun hM hη hη₂ τ hτ hsum a k)

/-- The gap after each linear solve in the repeated predictor variant.
Cycle endpoints are indexed by multiples of $T+1$, where $T$ is the
number of scheduled predictors. -/
noncomputable def repeatedPredictorSolveGap (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {η : ℝ} (hη : 0 < η) (hη₂ : η ≤ 1 / 4) (τ : List ℝ) (hτ : ∀ t ∈ τ, 0 < t)
    (hsum : τ.sum = η) (a : LCPPredictorCorrectorState M q η) (j : ℕ) : ℝ :=
  let K := τ.length + 1
  let p := repeatedPredictorRun hM hη hη₂ τ hτ hsum a (j / K)
  let t := j % K
  if t = 0 then p.gap
  else (lcpRepeatedPredictorBlock hM τ hτ (repeated_radius_lt hη₂ hsum) p).trace[t - 1]?.getD 0

/-- At the end of a block the solve-indexed gap agrees with the
outer-iteration gap. -/
theorem repeatedPredictorSolveGap_cycle (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {η : ℝ} (hη : 0 < η) (hη₂ : η ≤ 1 / 4) (τ : List ℝ) (hτ : ∀ t ∈ τ, 0 < t)
    (hsum : τ.sum = η) (a : LCPPredictorCorrectorState M q η) (k : ℕ) :
    repeatedPredictorSolveGap hM hη hη₂ τ hτ hsum a (k * (τ.length + 1)) =
      (repeatedPredictorRun hM hη hη₂ τ hτ hsum a k).gap := by
  unfold repeatedPredictorSolveGap
  have hz : k * (τ.length + 1) % (τ.length + 1) = 0 := by simp
  simp [hz, Nat.mul_div_cancel _ (Nat.zero_lt_succ _)]


private noncomputable def repeatedPredictorCoefficient (N K : ℝ) : List ℝ → ℝ
  | [] => 1
  | t :: ts =>
    repeatedPredictorCoefficient N K ts * ((N / t + 1) * K ^ 2) ^ (2 ^ ts.length : ℕ)

private theorem repeatedPredictorCoefficient_pos {N K : ℝ} (hN : 0 ≤ N) (hK : 0 < K)
    (τ : List ℝ) (hτ : ∀ t ∈ τ, 0 < t) :
    0 < repeatedPredictorCoefficient N K τ := by
  induction τ with
  | nil => exact zero_lt_one
  | cons t ts ih =>
    have ht := hτ t List.mem_cons_self
    have htail := ih (positive_increment_tail hτ)
    change 0 < repeatedPredictorCoefficient N K ts * ((N / t + 1) * K ^ 2) ^ _
    positivity

private theorem lcpRepeatedPredictorBlock_gap_le_power (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {R G K : ℝ} (hK : 0 < K)
    (hdir : ∀ a : LCPPathFollowingState M q, a ∈ lcpCentralNeighborhoodTwo R →
      a.gap ≤ G → ∀ d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n,
        IsLCPNewtonDirection M a.x a.s 0 d →
        ‖WithLp.toLp 2 d.primal‖ ≤ K * a.mean ∧ ‖WithLp.toLp 2 d.slack‖ ≤ K * a.mean)
    (τ : List ℝ) (hτ : ∀ t ∈ τ, 0 < t) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hr : ρ + τ.sum < 1) (hR : ρ + τ.sum ≤ R)
    (a : LCPPredictorCorrectorState M q ρ) (hGa : a.gap ≤ G) :
    (lcpRepeatedPredictorBlock hM τ hτ hr a).state.gap ≤
      repeatedPredictorCoefficient (Fintype.card n : ℝ) K τ * a.gap ^ (2 ^ τ.length : ℕ) := by
  induction τ generalizing ρ with
  | nil => simp only [lcpRepeatedPredictorBlock, relabelPredictorState_gap,
      repeatedPredictorCoefficient, List.length_nil, pow_zero, pow_one, one_mul, le_refl]
  | cons t ts ih =>
    let N : ℝ := Fintype.card n
    let b := lcpScheduledPredictorStep hM (hτ t List.mem_cons_self) (first_radius_lt hτ hr) a
    have hstep : IsLCPScheduledPredictorStep hM t a b :=
      lcpScheduledPredictorStep_spec hM (hτ t List.mem_cons_self) (first_radius_lt hτ hr) a
    have hGb := hstep.gap_nonincreasing.trans hGa
    have hsum : 0 ≤ (t :: ts).sum :=
      List.sum_nonneg (fun u hu => (hτ u hu).le)
    have hrR : ρ ≤ R := (le_add_of_nonneg_right hsum).trans hR
    have hb : b.gap ≤ (N / t + 1) * K ^ 2 * a.gap ^ 2 := by
      cases a with
      | solution x s h =>
        have hz := hstep.gap_nonincreasing
        change b.gap ≤ 0 at hz
        simpa only [LCPPredictorCorrectorState.gap, zero_pow (by decide : (2 : ℕ) ≠ 0),
          mul_zero] using hz
      | interior a ha =>
        let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
          lcpNewtonDirection M hM a.primal_pos a.slack_pos 0
        have hd : IsLCPNewtonDirection M a.x a.s 0 d :=
          lcpNewtonDirection_spec M hM a.primal_pos a.slack_pos 0
        have ha' : a ∈ lcpCentralNeighborhoodTwo R :=
          ha.trans (mul_le_mul_of_nonneg_right hrR a.mean_pos.le)
        obtain ⟨hx, hs⟩ := hdir a ha' hGa d hd
        exact hstep.gap_le_sq hρ (hτ t List.mem_cons_self) hK.le hx hs
    have htail := ih (positive_increment_tail hτ)
      (add_nonneg hρ (hτ t List.mem_cons_self).le)
      (by simpa only [List.sum_cons, ← add_assoc] using hr)
      (by simpa only [List.sum_cons, ← add_assoc] using hR) b hGb
    let W := repeatedPredictorCoefficient N K ts
    have hW : 0 < W := repeatedPredictorCoefficient_pos (Nat.cast_nonneg _) hK ts
      (positive_increment_tail hτ)
    simp only [lcpRepeatedPredictorBlock, relabelPredictorState_gap,
      repeatedPredictorCoefficient, List.length_cons]
    refine htail.trans ?_
    calc
      W * b.gap ^ (2 ^ ts.length : ℕ) ≤
          W * (((N / t + 1) * K ^ 2) * a.gap ^ 2) ^ (2 ^ ts.length : ℕ) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.gap_nonneg hb _) hW.le
      _ = _ := by rw [mul_pow, ← mul_assoc, ← pow_mul, Nat.pow_succ, Nat.mul_comm 2]

/-- Once the initial gap is small enough, the run of Variant 1 converges, its full-cycle gaps
stay at most $1/2$, and they satisfy $g_{k+1}\le Cg_k^{2^T}$ for $T$ predictor solves in each
cycle. -/
theorem repeatedPredictorRun_gap_power (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) (hs : assumption_7_1 M q)
    (seed : LCPPathFollowingState M q) {η : ℝ} (hη : 0 < η) (hη₂ : η ≤ 1 / 4)
    (τ : List ℝ) (hτ : ∀ t ∈ τ, 0 < t) (hsum : τ.sum = η) :
    ∃ δ > 0, ∃ C > 0, ∀ (a : LCPPathFollowingState M q) (ha : a ∈ lcpCentralNeighborhoodTwo η),
      a.gap ≤ δ →
      let run := repeatedPredictorRun hM hη hη₂ τ hτ hsum (.interior a ha)
      Tendsto (fun k => (run k).gap) atTop (𝓝 0) ∧
        (∀ k, (run (k + 1)).gap ≤ C * (run k).gap ^ (2 ^ τ.length : ℕ)) ∧
        (∀ k, (run k).gap ≤ 1 / 2) := by
  classical
  obtain ⟨xs, ss, hstar⟩ := hs
  let I := ({i | 0 < xs i} : Set n).toFinite.toFinset
  have hI : (↑I : Set n) = {i | 0 < xs i} := Set.Finite.coe_toFinset _
  have hηlo : 0 ≤ 2 * η := by positivity
  have hηhi : 2 * η < 1 := by linarith only [hη₂]
  obtain ⟨K, hK, hdir⟩ := theorem_7_12 hM seed hstar hηlo hηhi seed.gap_pos.le I hI
  let N : ℝ := Fintype.card n
  let G := repeatedPredictorCoefficient N K τ
  let C := (1 + 1 / (8 * N)) * G
  have hG : 0 < G := repeatedPredictorCoefficient_pos (Nat.cast_nonneg _) hK τ hτ
  have hC : 0 < C := by dsimp only [C, N]; positivity
  let δ := min seed.gap (min (1 / 2) (1 / (2 * C)))
  have hδpos : 0 < δ := lt_min seed.gap_pos (lt_min (by norm_num) (by positivity))
  have hδhalf : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδC : C * δ ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp
      ((min_le_right seed.gap _).trans (min_le_right (1 / 2) (1 / (2 * C))))
    linarith only [h]
  have hlen : 1 ≤ τ.length := by
    cases τ with
    | nil => simp only [List.sum_nil] at hsum; linarith only [hη, hsum]
    | cons a xs => exact Nat.succ_le_succ (Nat.zero_le _)
  have hpow : 2 ≤ 2 ^ τ.length := by
    rw [← pow_one 2]
    exact Nat.pow_le_pow_right two_pos hlen
  refine ⟨δ, hδpos, C, hC, fun a ha haδ => ?_⟩
  let run := repeatedPredictorRun hM hη hη₂ τ hτ hsum (.interior a ha)
  let g (k : ℕ) := (run k).gap
  have hlocal (k : ℕ) (hk : g k ≤ δ) : g (k + 1) ≤ C * g k ^ (2 ^ τ.length : ℕ) := by
    let b := lcpRepeatedPredictorBlock hM τ hτ (repeated_radius_lt hη₂ hsum) (run k)
    let b' := relabelPredictorState (M := M) (q := q) (show η + τ.sum = η + η by rw [hsum])
      b.state
    have hb : b.state.gap ≤ G * g k ^ (2 ^ τ.length : ℕ) :=
      lcpRepeatedPredictorBlock_gap_le_power hM hK hdir τ hτ hη.le _
        (by rw [hsum]; linarith) _ (hk.trans (min_le_left _ _))
    have hc := (lcpRepeatedCorrectorStep_spec hM hη hη₂ b').2
    change g (k + 1) ≤ (1 + 1 / (8 * N)) * b'.gap at hc
    change g (k + 1) ≤ C * g k ^ (2 ^ τ.length : ℕ)
    calc
      _ ≤ (1 + 1 / (8 * N)) * b.state.gap := by
        simpa only [b', relabelPredictorState_gap] using hc
      _ ≤ _ := by
        unfold C
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hb (by dsimp only [N]; positivity)
  have hhalf (k : ℕ) (hk : g k ≤ δ) : g (k + 1) ≤ g k / 2 := by
    have hnon := (run k).gap_nonneg
    have hle : g k ≤ 1 := hk.trans (hδhalf.trans (by norm_num))
    calc
      _ ≤ C * g k ^ (2 ^ τ.length : ℕ) := hlocal k hk
      _ ≤ C * g k ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hnon hle hpow) hC.le
      _ ≤ g k / 2 := by
        have hh := (mul_le_mul_of_nonneg_left hk hC.le).trans hδC
        have h := mul_le_mul_of_nonneg_right hh hnon
        nlinarith only [h]
  have hδall (k : ℕ) : g k ≤ δ := by
    induction k with
    | zero => exact haδ
    | succ k ih => exact (hhalf k ih).trans ((half_le_self (run k).gap_nonneg).trans ih)
  have hgeom (k : ℕ) : g k ≤ (1 / 2 : ℝ) ^ k * g 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := div_le_div_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 2)
      rw [pow_succ]
      linarith only [hhalf k (hδall k), hh]
  have hconv : Tendsto g atTop (𝓝 0) := by
    apply squeeze_zero (fun k => (run k).gap_nonneg) hgeom
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 : ℝ) / 2 < 1)).mul_const (g 0)
  exact ⟨hconv, fun k => hlocal k (hδall k), fun k => (hδall k).trans hδhalf⟩


private theorem lcpRepeatedPredictorBlock_final_le_trace (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    (τ : List ℝ) (hτ : ∀ t ∈ τ, 0 < t) {ρ : ℝ} (hr : ρ + τ.sum < 1)
    (a : LCPPredictorCorrectorState M q ρ) :
    let block := lcpRepeatedPredictorBlock hM τ hτ hr a
    ∀ g ∈ block.trace, block.state.gap ≤ g := by
  induction τ generalizing ρ with
  | nil => simp only [lcpRepeatedPredictorBlock, List.not_mem_nil, false_implies, implies_true]
  | cons t ts ih =>
    let b := lcpScheduledPredictorStep hM (hτ t List.mem_cons_self) (first_radius_lt hτ hr) a
    have ht' : ρ + t + ts.sum < 1 := by simpa only [List.sum_cons, ← add_assoc] using hr
    have ht := ih (positive_increment_tail hτ) ht' b
    simp only [lcpRepeatedPredictorBlock, relabelPredictorState_gap]
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact (lcpRepeatedPredictorBlock_gap_bounds hM ts (positive_increment_tail hτ) ht' b).1
    · exact ht g hg

private theorem repeatedPredictorSolveGap_mem_Ioo (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {η : ℝ} (hη : 0 < η) (hη₂ : η ≤ 1 / 4) (τ : List ℝ) (hτ : ∀ t ∈ τ, 0 < t)
    (hsum : τ.sum = η) (a : LCPPredictorCorrectorState M q η)
    (hg : ∀ k, (repeatedPredictorRun hM hη hη₂ τ hτ hsum a k).gap ∈ Ioo (0 : ℝ) 1)
    (j : ℕ) : repeatedPredictorSolveGap hM hη hη₂ τ hτ hsum a j ∈ Ioo (0 : ℝ) 1 := by
  let K := τ.length + 1
  let k := j / K
  let t := j % K
  let p := repeatedPredictorRun hM hη hη₂ τ hτ hsum a k
  let block := lcpRepeatedPredictorBlock hM τ hτ (repeated_radius_lt hη₂ hsum) p
  change (if t = 0 then p.gap else block.trace[t - 1]?.getD 0) ∈ Ioo (0 : ℝ) 1
  by_cases ht : t = 0
  · simpa only [ite_eq_left ht] using hg k
  rw [ite_eq_right ht]
  have htK : t < τ.length + 1 := Nat.mod_lt _ (Nat.zero_lt_succ _)
  have hlen : block.trace.length = τ.length :=
    lcpRepeatedPredictorBlock_trace_length hM τ hτ _ p
  have ht' : t - 1 < block.trace.length := by omega
  rw [List.getElem?_eq_getElem ht']
  let b := relabelPredictorState (M := M) (q := q) (show η + τ.sum = η + η by rw [hsum])
    block.state
  have hcorr := (lcpRepeatedCorrectorStep_spec hM hη hη₂ b).2
  change (repeatedPredictorRun hM hη hη₂ τ hτ hsum a (k + 1)).gap ≤
    (1 + 1 / (8 * (Fintype.card n : ℝ))) * b.gap at hcorr
  have hb : 0 < block.state.gap := by
    have hpos := (hg (k + 1)).1.trans_le hcorr
    simpa only [b, relabelPredictorState_gap] using
      pos_of_mul_pos_right hpos (by positivity : (0 : ℝ) ≤ 1 + 1 / (8 * Fintype.card n))
  refine ⟨hb.trans_le ?_, ?_⟩
  · exact lcpRepeatedPredictorBlock_final_le_trace hM τ hτ _ p _ (List.getElem_mem _)
  · exact ((lcpRepeatedPredictorBlock_gap_bounds hM τ hτ _ p).2 _
      (List.getElem_mem _)).trans_lt (hg k).2

private theorem eventually_power_le_of_cycle_bound {g : ℕ → ℝ} {C : ℝ} {T : ℕ}
    (hg : ∀ k, 0 < g k) (hlim : Tendsto g atTop (𝓝 0))
    (hcycle : ∀ k, g (k + 1) ≤ C * g k ^ (2 ^ T : ℕ)) {p : ℝ}
    (hp : 0 < p) (hpT : p < (2 : ℝ) ^ ((T : ℝ) / (T + 1))) :
    ∀ᶠ k in atTop, g (k + 1) ≤ g k ^ (p ^ (T + 1)) := by
  let L := T + 1
  let U := (2 : ℝ) ^ ((T : ℝ) / L)
  have hL : (L : ℝ) ≠ 0 := by dsimp only [L]; positivity
  have hU : U ^ L = (2 : ℝ) ^ T := by
    change ((2 : ℝ) ^ ((T : ℝ) / L)) ^ L = (2 : ℝ) ^ T
    rw [← Real.rpow_natCast _ L, ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ hL, Real.rpow_natCast]
  have hpU : p < U := by simpa only [U, L, Nat.cast_add, Nat.cast_one] using hpT
  have hpow : p ^ L < (2 : ℝ) ^ T := by
    rw [← hU]
    exact pow_lt_pow_left₀ hpU hp.le (Nat.succ_ne_zero T)
  let d := (2 : ℝ) ^ T - p ^ L
  have hd : 0 < d := sub_pos.mpr hpow
  have hc : ContinuousAt (fun x : ℝ => x ^ d) 0 :=
    Real.continuousAt_rpow_const 0 d (Or.inr hd.le)
  have hsmall : Tendsto (fun k => C * g k ^ d) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hd.ne', mul_zero, Function.comp_apply] using
      (hc.tendsto.comp hlim).const_mul C
  filter_upwards [hsmall.eventually (eventually_lt_nhds zero_lt_one)] with k hk
  have hfactor : C * g k ^ (2 ^ T : ℕ) = (C * g k ^ d) * g k ^ (p ^ L) := by
    rw [mul_assoc, ← Real.rpow_add (hg k), show d + p ^ L = (2 : ℝ) ^ T by
      unfold d; ring]
    norm_cast
  exact (hcycle k).trans (hfactor ▸ (mul_le_of_le_one_left (Real.rpow_nonneg (hg k).le _) hk.le))

/-- **Theorem 7.14** of [ye1997interior]. Assume Assumption 7.1, let $0<\eta\le1/4$, and let
$\tau_1,\dots,\tau_T$ be positive with sum $\eta$. There is $\delta>0$ such that for every start
in $\mathcal N_2(\eta)$ with gap at most $\delta$, the gaps of Variant 1 tend to zero, and either
some gap is zero or, for every $0<p<2^{T/(T+1)}$, the average order (Definition 7.1) of the
gaps after the linear solves over each complete cycle of $T+1$ solves is eventually at least
$p$.

**Reading.** The source states that the average convergence order is $2^{T/(T+1)}$ per
linear solve. The average order is defined for positive residuals, and the run can reach an
exact solution (`Ye.theorem_7_14_finite_termination_example`), so that case is separate; the
order is read as an asymptotic lower bound, as given by the quadratic estimate (7.29). -/
theorem theorem_7_14 (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) (hs : assumption_7_1 M q)
    (seed : LCPPathFollowingState M q) {η : ℝ} (hη : 0 < η) (hη₂ : η ≤ 1 / 4)
    (τ : List ℝ) (hτ : ∀ t ∈ τ, 0 < t) (hsum : τ.sum = η) :
    ∃ δ > 0, ∀ (a : LCPPathFollowingState M q) (ha : a ∈ lcpCentralNeighborhoodTwo η),
      a.gap ≤ δ →
      let run := repeatedPredictorRun hM hη hη₂ τ hτ hsum (.interior a ha)
      let r := repeatedPredictorSolveGap hM hη hη₂ τ hτ hsum (.interior a ha)
      let T := τ.length
      Tendsto (fun k => (run k).gap) atTop (𝓝 0) ∧
      ((∃ k, (run k).gap = 0) ∨
        ∀ p : ℝ, 0 < p → p < (2 : ℝ) ^ ((T : ℝ) / (T + 1)) →
          ∀ᶠ k in atTop, p ≤ definition_7_1 r (k * (T + 1)) (T + 1)) := by
  obtain ⟨δ, hδ, C, _, hrun⟩ := repeatedPredictorRun_gap_power hM hs seed hη hη₂ τ hτ hsum
  refine ⟨δ, hδ, fun a ha haδ => ?_⟩
  let init : LCPPredictorCorrectorState M q η := .interior a ha
  let run := repeatedPredictorRun hM hη hη₂ τ hτ hsum init
  let g (k : ℕ) := (run k).gap
  let r := repeatedPredictorSolveGap hM hη hη₂ τ hτ hsum init
  let T := τ.length
  let K := T + 1
  have hK : 0 < K := Nat.zero_lt_succ T
  obtain ⟨hlim, hcycle, hhalf⟩ := hrun a ha haδ
  refine ⟨hlim, ?_⟩
  change (∃ k, g k = 0) ∨ ∀ p : ℝ, 0 < p → p < (2 : ℝ) ^ ((T : ℝ) / (T + 1)) →
    ∀ᶠ k in atTop, p ≤ definition_7_1 r (k * K) K
  by_cases hzero : ∃ k, g k = 0
  · exact Or.inl hzero
  have hg (k : ℕ) : 0 < g k := lt_of_le_of_ne (run k).gap_nonneg
    (fun he => hzero ⟨k, he.symm⟩)
  have hr (j : ℕ) : r j ∈ Ioo (0 : ℝ) 1 :=
    repeatedPredictorSolveGap_mem_Ioo hM hη hη₂ τ hτ hsum init
      (fun k => ⟨hg k, (hhalf k).trans_lt (by norm_num)⟩) j
  have hindex (k : ℕ) : r (k * K) = g k :=
    repeatedPredictorSolveGap_cycle hM hη hη₂ τ hτ hsum init k
  refine Or.inr fun p hp hpT => ?_
  have he := eventually_power_le_of_cycle_bound hg hlim hcycle hp hpT
  filter_upwards [he] with k hk
  have hnext : r (k * K + K) = g (k + 1) := by rw [← Nat.succ_mul, hindex]
  have hrel := pow_averageConvergenceOrder r hr (k * K) hK
  rw [hindex, hnext] at hrel
  change g (k + 1) ≤ g k ^ (p ^ K) at hk
  rw [hrel] at hk
  have hbase : g k < 1 := (hhalf k).trans_lt (by norm_num)
  have hpow := (Real.rpow_le_rpow_left_iff_of_base_lt_one (hg k) hbase).mp hk
  have hnon : 0 ≤ definition_7_1 r (k * K) K := by
    unfold definition_7_1
    apply Real.rpow_nonneg
    exact Finset.prod_nonneg fun i _ => div_nonneg_of_nonpos
      (Real.log_neg (hr _).1 (hr _).2).le (Real.log_neg (hr _).1 (hr _).2).le
  by_contra! hlt
  exact (pow_lt_pow_left₀ hlt hnon hK.ne').not_ge hpow

end Ye
