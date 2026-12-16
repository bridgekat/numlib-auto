/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter07.Section03.Corrector

/-!
# Ye, Section 7.3.1: Predictor–corrector algorithm for LCP

The predictor–corrector algorithm of [ye1997interior] for the monotone LCP takes a maximal
predictor step into $\mathcal N_2(\eta+\tau)$ and then one full corrector step. A state is
either a strictly feasible pair or an exact complementary solution, which the run keeps.

## Main definitions

* `Ye.LCPPredictorCorrectorState`: an interior state or an exact solution.
* `Ye.IsLCPPredictorCorrectorStep` and `Ye.lcpPredictorCorrectorRun`: one iteration and the
  run.

## Main results

* `Ye.IsLCPPredictorCorrectorStep.gap_bound`: the gap after a step is bounded by the predictor
  deficit.

## Deviations from the source

* **§7.3.1, the algorithm** (reading). A predictor that reaches an exact complementary solution
  ends the run there. See `Ye.IsLCPPredictorCorrectorStep`.
-/

open Matrix Set
open scoped Matrix BigOperators

namespace Ye

variable {n : Type*} [Fintype n] {M : Matrix n n ℝ} {q : n → ℝ}

/-- A predictor–corrector iterate is either an interior centered point or a
terminal complementary solution. -/
inductive LCPPredictorCorrectorState (M : Matrix n n ℝ) (q : n → ℝ) (η : ℝ)
  | interior (a : LCPPathFollowingState M q) (ha : a ∈ lcpCentralNeighborhoodTwo η)
  | solution (x s : n → ℝ) (h : LinearComplementaritySolution M q x s)

/-- Complementarity gap of the run, with zero at a terminal solution. -/
def LCPPredictorCorrectorState.gap {η : ℝ} : LCPPredictorCorrectorState M q η → ℝ
  | .interior a _ => a.gap
  | .solution _ _ _ => 0

/-- The gap is nonnegative at every state. -/
theorem LCPPredictorCorrectorState.gap_nonneg {η : ℝ} (a : LCPPredictorCorrectorState M q η) :
    0 ≤ a.gap := by
  cases a with
  | interior a ha => exact dotProduct_nonneg_of_nonneg a.feasible.2.1 a.feasible.2.2
  | solution x s h => exact le_rfl

/-- **§7.3.1** of [ye1997interior]. A step takes a greatest predictor prefix
and, at positive gap, one full corrector toward the predicted mean. Terminal
complementary states stay fixed.

**Reading.** The source describes only interior iterates. A predictor that reaches an exact
complementary solution ends the run there, and the solution is kept. -/
def IsLCPPredictorCorrectorStep (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) {η : ℝ} (τ : ℝ) :
    LCPPredictorCorrectorState M q η → LCPPredictorCorrectorState M q η → Prop
  | a@(.solution _ _ _), b => b = a
  | .interior a _, b =>
    let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
      lcpNewtonDirection M hM a.primal_pos a.slack_pos 0
    ∃ θ, IsGreatest (lcpPredictorDomain a d (η + τ)) θ ∧
      let u := lcpNewtonRay a.x a.s d θ
      match b with
      | .solution x s _ => x = u.1 ∧ s = u.2
      | .interior b _ =>
        ∃ pred : LCPPathFollowingState M q, pred.x = u.1 ∧ pred.s = u.2 ∧
          let e : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
            lcpNewtonDirection M hM pred.primal_pos pred.slack_pos pred.mean
          b.x = (lcpNewtonRay pred.x pred.s e 1).1 ∧
            b.s = (lcpNewtonRay pred.x pred.s e 1).2

variable [Nonempty n]

/-- The hypotheses of Section 7.3.1 give a valid successor for every state. -/
theorem exists_lcpPredictorCorrectorStep (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {η τ : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 4) (hτ : 0 < τ) (hτ₁ : τ ≤ η)
    (a : LCPPredictorCorrectorState M q η) :
    ∃ b, IsLCPPredictorCorrectorStep hM τ a b := by
  cases a with
  | solution x s h => exact ⟨.solution x s h, rfl⟩
  | interior a ha =>
    let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
      lcpNewtonDirection M hM a.primal_pos a.slack_pos 0
    have hd : IsLCPNewtonDirection M a.x a.s 0 d :=
      lcpNewtonDirection_spec M hM a.primal_pos a.slack_pos 0
    have ha' : a ∈ lcpCentralNeighborhoodTwo (η + τ) :=
      ha.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hτ.le) a.mean_pos.le)
    obtain ⟨θ, hθ⟩ := lcpPredictorDomain_exists_isGreatest a d ha'
    let u := lcpNewtonRay a.x a.s d θ
    have hr : η + τ < 1 := by linarith only [hη₁, hτ₁]
    obtain ⟨hf, hp | hs⟩ := lcpPredictorDomain_endpoint a hd hM hr hθ.1
    · let p : LCPPathFollowingState M q := ⟨u.1, u.2, hf.1, hp.1, hp.2⟩
      have hp' : p ∈ lcpCentralNeighborhoodTwo (η + τ) := hθ.1.2 θ ⟨hθ.1.1.1, le_rfl⟩
      let e : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
        lcpNewtonDirection M hM p.primal_pos p.slack_pos p.mean
      have he : IsLCPNewtonDirection M p.x p.s p.mean e :=
        lcpNewtonDirection_spec M hM p.primal_pos p.slack_pos p.mean
      obtain ⟨b, hx, hs, hb, _, _⟩ := lcpCorrector_fullStep p hM he hη hη₁ hτ hτ₁ hp'
      exact ⟨.interior b hb, θ, hθ, p, rfl, rfl, hx, hs⟩
    · exact ⟨.solution u.1 u.2 ⟨hf, hs⟩, θ, hθ, rfl, rfl⟩

/-- **§7.3.1** of [ye1997interior]. The uncapped monotone LCP
predictor–corrector run, held at an exact complementary solution if attained. -/
noncomputable def lcpPredictorCorrectorRun (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {η τ : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 4) (hτ : 0 < τ) (hτ₁ : τ ≤ η)
    (a : LCPPredictorCorrectorState M q η) : ℕ → LCPPredictorCorrectorState M q η :=
  fun k ↦ Nat.rec a (fun _ b ↦ Classical.choose
    (exists_lcpPredictorCorrectorStep hM hη hη₁ hτ hτ₁ b)) k

/-- The run starts at its initial state. -/
@[simp] theorem lcpPredictorCorrectorRun_zero (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {η τ : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 4) (hτ : 0 < τ) (hτ₁ : τ ≤ η)
    (a : LCPPredictorCorrectorState M q η) :
    lcpPredictorCorrectorRun hM hη hη₁ hτ hτ₁ a 0 = a := rfl

/-- The successive iterates have the required maximum predictor and corrector
step relation. -/
theorem lcpPredictorCorrectorRun_succ_step (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {η τ : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 4) (hτ : 0 < τ) (hτ₁ : τ ≤ η)
    (a : LCPPredictorCorrectorState M q η) (k : ℕ) :
    IsLCPPredictorCorrectorStep hM τ (lcpPredictorCorrectorRun hM hη hη₁ hτ hτ₁ a k)
      (lcpPredictorCorrectorRun hM hη hη₁ hτ hτ₁ a (k + 1)) :=
  Classical.choose_spec (exists_lcpPredictorCorrectorStep hM hη hη₁ hτ hτ₁
    (lcpPredictorCorrectorRun hM hη hη₁ hτ hτ₁ a k))

/-- The completed step satisfies the predictor's quadratic gap formula
followed by the multiplicative corrector bound of Equation (7.15). -/
theorem IsLCPPredictorCorrectorStep.gap_bound (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w)
    {η τ : ℝ} {a : LCPPathFollowingState M q} {ha : a ∈ lcpCentralNeighborhoodTwo η}
    {b : LCPPredictorCorrectorState M q η}
    (hη : 0 < η) (hη₁ : η ≤ 1 / 4) (hτ : 0 < τ) (hτ₁ : τ ≤ η)
    (hstep : IsLCPPredictorCorrectorStep hM τ (.interior a ha) b) :
    let d : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
      lcpNewtonDirection M hM a.primal_pos a.slack_pos 0
    ∃ θ, IsGreatest (lcpPredictorDomain a d (η + τ)) θ ∧
      b.gap ≤ (1 + 1 / (8 * (Fintype.card n : ℝ))) *
        ((1 - θ) * a.gap + θ ^ 2 * (d.primal ⬝ᵥ d.slack)) := by
  intro d
  obtain ⟨θ, hθ, hstep'⟩ := hstep
  refine ⟨θ, hθ, ?_⟩
  have hd : IsLCPNewtonDirection M a.x a.s 0 d :=
    lcpNewtonDirection_spec M hM a.primal_pos a.slack_pos 0
  have hmono := hd.dot_nonneg hM
  have hθle : θ ≤ 1 := hθ.1.1.2
  let u := lcpNewtonRay a.x a.s d θ
  have hgap : u.1 ⬝ᵥ u.2 = (1 - θ) * a.gap + θ ^ 2 * (d.primal ⬝ᵥ d.slack) := by
    have h := (hd.mean_residual θ).1
    simp only [pathFollowingMean, mul_zero, add_zero] at h
    change u.1 ⬝ᵥ u.2 / (Fintype.card n : ℝ) =
      (1 - θ) * (a.gap / (Fintype.card n : ℝ)) +
        θ ^ 2 * ((d.primal ⬝ᵥ d.slack) / (Fintype.card n : ℝ)) at h
    have hN : (Fintype.card n : ℝ) ≠ 0 := by positivity
    field_simp at h
    linarith only [h]
  cases b with
  | solution x s h =>
    change 0 ≤ _
    exact mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (sub_nonneg.mpr hθle) a.gap_pos.le) (mul_nonneg (sq_nonneg θ) hmono))
  | interior b hb =>
    obtain ⟨p, hp, hs, hbx, hbs⟩ := hstep'
    have hp' : p ∈ lcpCentralNeighborhoodTwo (η + τ) := by
      change ‖WithLp.toLp 2 (pathFollowingResidual p.x p.s)‖ ≤ (η + τ) * pathFollowingMean p.x p.s
      rw [hp, hs]
      exact hθ.1.2 θ ⟨hθ.1.1.1, le_rfl⟩
    let e : PrimalDualAnalyticNewtonDirections PEmpty.{1} n :=
      lcpNewtonDirection M hM p.primal_pos p.slack_pos p.mean
    have he : IsLCPNewtonDirection M p.x p.s p.mean e :=
      lcpNewtonDirection_spec M hM p.primal_pos p.slack_pos p.mean
    obtain ⟨b', hb'x, hb's, hb', _, hbound⟩ :=
      lcpCorrector_fullStep p hM he hη hη₁ hτ hτ₁ hp'
    have heq : b.gap = b'.gap := by
      change b.x ⬝ᵥ b.s = b'.x ⬝ᵥ b'.s
      rw [hbx, hbs, hb'x, hb's]
    have hpg : p.gap = u.1 ⬝ᵥ u.2 := by
      change p.x ⬝ᵥ p.s = _
      rw [hp, hs]
    change b.gap ≤ _
    rw [heq, ← hgap, ← hpg]
    exact hbound

end Ye
