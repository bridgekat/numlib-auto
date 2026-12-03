/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.Model
import Numlib.Nonlinear.Order

/-!
# Local convergence of nonlinear Newton models

A uniform inverse Lipschitz bound converts the model remainder and the inner
residual into a contraction near a zero. The two terms also yield the
superlinear and quadratic estimates for inexact trajectories.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Newton

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {G : E → F} {A : E → Set (E → F)} {a : E} {ρ ε : ℝ} {K : ℝ≥0}

/-- An inexact model trajectory takes a direction satisfying the forcing condition for some
admissible model at each iterate. The trajectory is constant after reaching a zero if the
models are injective on the direction ball and vanish at zero. -/
def IsInexactModelTrajectory (G : E → F) (A : E → Set (E → F)) (ε : ℝ) (η : ℕ → ℝ)
    (x₀ : E) (x : ℕ → E) : Prop :=
  x 0 = x₀ ∧ ∀ k, ∃ M ∈ A (x k), ∃ d : E,
    IsInexactModelStep G M ε (η k) (x k) d ∧ x (k + 1) = x k + d

/-- An exact trajectory for prescribed model choices, with zero directions continuing
a terminated trajectory at its zero. -/
def IsExactModelTrajectory (G : E → F) (S : ℕ → E → E → F) (ε : ℝ)
    (x₀ : E) (x : ℕ → E) : Prop :=
  x 0 = x₀ ∧ ∀ k, ∃ d ∈ ball 0 ε, G (x k) + S k (x k) d = 0 ∧ x (k + 1) = x k + d

private theorem norm_step_sub_le {M : E → F} {x d : E} {η : ℝ}
    (hM : HasModelChart M ρ K) (hερ : ε ≤ ρ) (hx : ‖x - a‖ < ρ)
    (hd : IsInexactModelStep G M ε η x d) :
    ‖x + d - a‖ ≤ (K : ℝ) * (‖G x + M (a - x)‖ + η * ‖G x‖) := by
  have ha : a - x ∈ ball 0 ρ := mem_ball_zero_iff.mpr (by rwa [norm_sub_rev])
  have hopen := hM.norm_sub_le (ball_subset_ball hερ hd.1) ha
  rw [show d - (a - x) = x + d - a by abel] at hopen
  refine hopen.trans (mul_le_mul_of_nonneg_left ?_ K.2)
  rw [show M d - M (a - x) = (G x + M d) - (G x + M (a - x)) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add_left hd.2 ‖G x + M (a - x)‖).trans_eq
    (add_comm _ _))

/-- A local Lipschitz bound implies a pointwise linear residual bound near a zero. -/
theorem eventually_norm_le_of_lipschitzOnWith {S : Set E} {L : ℝ≥0}
    (ha : G a = 0) (hS : S ∈ 𝓝 a) (hG : LipschitzOnWith L G S) :
    ∀ᶠ x in 𝓝 a, ‖G x‖ ≤ (L : ℝ) * ‖x - a‖ := by
  filter_upwards [hS] with x hx
  simpa only [dist_eq_norm, ha, sub_zero] using hG.dist_le_mul x hx a (mem_of_mem_nhds hS)

private theorem exists_localModelSteps (ha : G a = 0) (hG : ContinuousAt G a)
    (hA : ApproximationAt G A a) (hN : NonsingularAt A a ρ K)
    {L : ℝ} (hL : 0 < L) (hLip : ∀ᶠ x in 𝓝 a, ‖G x‖ ≤ L * ‖x - a‖) :
    ∃ ηbar > 0, ∀ ε > 0, ε ≤ ρ → ∃ δ > 0,
      (∀ x ∈ ball a δ, (A x).Nonempty) ∧
      (∀ x ∈ ball a δ, ∀ M ∈ A x, ∀ η ≤ ηbar, ∀ r : F, ‖r‖ ≤ η * ‖G x‖ →
        ∃! d : E, d ∈ ball 0 ε ∧ G x + M d = r) ∧
      (∀ x ∈ ball a δ, ∀ M ∈ A x, ∀ η ≤ ηbar, ∀ d,
        IsInexactModelStep G M ε η x d → ‖x + d - a‖ ≤ 1 / 2 * ‖x - a‖) := by
  let ηbar := 1 / (4 * ((K : ℝ) + 1) * (L + 1))
  have hηbar : 0 < ηbar := by dsimp [ηbar]; positivity
  have hb : (K : ℝ) * (ηbar + ηbar * L) ≤ 1 / 2 := by
    have heq : (K : ℝ) * (ηbar + ηbar * L) = (K : ℝ) / (4 * ((K : ℝ) + 1)) := by
      dsimp [ηbar]
      field_simp [show (K : ℝ) + 1 ≠ 0 by positivity, show L + 1 ≠ 0 by positivity]
      ring
    rw [heq, div_le_iff₀ (by positivity)]
    have hK0 : 0 ≤ (K : ℝ) := K.2
    linarith only [hK0]
  refine ⟨ηbar, hηbar, fun ε hε hερ ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hsolve⟩ :=
    existsUnique_inexactModelDirection ha hG hA hN hε hερ hηbar.le
  obtain ⟨δ₂, hδ₂, hloc⟩ := Metric.eventually_nhds_iff.mp
    ((hA.eventually_small hηbar).and (hN.and hLip))
  let δ := min δ₁ (min δ₂ ε)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hε)
  have hδ1 : δ ≤ δ₁ := min_le_left _ _
  have hδ2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, fun x hx ↦ (hloc (ball_subset_ball hδ2 hx)).1.1,
    fun x hx ↦ hsolve x (ball_subset_ball hδ1 hx), ?_⟩
  intro x hx M hM η hη d hd
  obtain ⟨hsmall, hchart, hres⟩ := hloc (ball_subset_ball hδ2 hx)
  have hxρ : ‖x - a‖ < ρ := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hx).trans_le (hδε.trans hερ)
  have hrem := (hsmall.2 M hM).2
  rw [ha, sub_zero] at hrem
  have hterm : η * ‖G x‖ ≤ (ηbar * L) * ‖x - a‖ := calc
    η * ‖G x‖ ≤ ηbar * ‖G x‖ := mul_le_mul_of_nonneg_right hη (norm_nonneg _)
    _ ≤ ηbar * (L * ‖x - a‖) := mul_le_mul_of_nonneg_left hres hηbar.le
    _ = _ := by ring
  calc
    ‖x + d - a‖ ≤ (K : ℝ) * (‖G x + M (a - x)‖ + η * ‖G x‖) :=
      norm_step_sub_le (hchart M hM) hερ hxρ hd
    _ ≤ (K : ℝ) * (ηbar * ‖x - a‖ + (ηbar * L) * ‖x - a‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hrem hterm) K.2
    _ = ((K : ℝ) * (ηbar + ηbar * L)) * ‖x - a‖ := by ring
    _ ≤ 1 / 2 * ‖x - a‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)

private theorem mem_ball_of_half_step {x y : E} {δ : ℝ} (hx : x ∈ ball a δ)
    (h : ‖y - a‖ ≤ 1 / 2 * ‖x - a‖) : y ∈ ball a δ := by
  rw [mem_ball, dist_eq_norm] at hx ⊢
  exact (h.trans (by linarith [norm_nonneg (x - a)])).trans_lt hx

omit [NormedAddCommGroup E] in
/-- A nonempty step relation on an invariant set produces a trajectory
from any prescribed initial point in that set. -/
theorem exists_trajectory {R : ℕ → E → E → Prop} {B : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ B) (hnext : ∀ k x, x ∈ B → ∃ y ∈ B, R k x y) :
    ∃ x : ℕ → E, x 0 = x₀ ∧ (∀ k, x k ∈ B) ∧ ∀ k, R k (x k) (x (k + 1)) := by
  classical
  let next (k : ℕ) (x : B) : B :=
    ⟨(hnext k x x.2).choose, (hnext k x x.2).choose_spec.1⟩
  let iter : ℕ → B := Nat.rec ⟨x₀, hx₀⟩ next
  let x (k : ℕ) : E := (iter k).val
  refine ⟨x, rfl, ?_, ?_⟩
  · intro k
    exact (iter k).property
  · intro k
    change R k (iter k).val (next k (iter k)).val
    exact (hnext k (iter k).val (iter k).property).choose_spec.2

private theorem rates_of_localModelTrajectory (ha : G a = 0)
    (hA : ApproximationAt G A a) (hN : NonsingularAt A a ρ K)
    (hερ : ε ≤ ρ) {L : ℝ} (hLip : ∀ᶠ x in 𝓝 a, ‖G x‖ ≤ L * ‖x - a‖)
    {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k) {x₀ : E} {x : ℕ → E}
    (hx : IsInexactModelTrajectory G A ε η x₀ x)
    (hhalf : ∀ k, ‖x (k + 1) - a‖ ≤ 1 / 2 * ‖x k - a‖) :
    ConvergesWithOrder x a 1 ∧
    (Tendsto η atTop (𝓝 0) → ConvergesSuperlinearly x a) ∧
    (StrongApproximationAt G A a → (∃ C > 0, ∀ k, η k ≤ C * ‖G (x k)‖) →
      ConvergesWithOrder x a 2) := by
  have hlin := convergesWithOrder_one_of_eventually_norm_sub_succ_le
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (Eventually.of_forall hhalf)
  have hlim := hlin.tendsto
  have hlocal : ∀ᶠ k in atTop, (∀ M ∈ A (x k), HasModelChart M ρ K) ∧
      ‖G (x k)‖ ≤ L * ‖x k - a‖ ∧ ‖x k - a‖ < ρ := by
    have hρ : 0 < ρ := by
      obtain ⟨M, _, d, hd, _⟩ := hx.2 0
      exact (lt_of_le_of_lt (norm_nonneg _) (mem_ball_zero_iff.mp hd.1)).trans_le hερ
    exact (hlim.eventually hN).and ((hlim.eventually hLip).and
      ((tendsto_iff_norm_sub_tendsto_zero.mp hlim).eventually (gt_mem_nhds hρ)))
  refine ⟨hlin, ?_, ?_⟩
  · intro hη0
    obtain ⟨Δ, hΔ, hΔ0, _, hΔbound⟩ := hA
    have hc : Tendsto (fun k ↦ (K : ℝ) * (Δ ‖x k - a‖ + η k * L)) atTop (𝓝 0) := by
      have hΔlim : Tendsto (fun k ↦ Δ ‖x k - a‖) atTop (𝓝 (Δ 0)) :=
        hΔ.tendsto.comp (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
      simpa only [hΔ0, zero_mul, add_zero, mul_zero] using
        (hΔlim.add (hη0.mul_const L)).const_mul (K : ℝ)
    have hrate : ∀ᶠ k in atTop,
        ‖x (k + 1) - a‖ ≤ ((K : ℝ) * (Δ ‖x k - a‖ + η k * L)) * ‖x k - a‖ := by
      filter_upwards [hlocal, hlim.eventually hΔbound] with k hk happ
      obtain ⟨M, hM, d, hd, he⟩ := hx.2 k
      have hr := (happ.2 M hM).2
      rw [ha, sub_zero] at hr
      rw [he]
      calc
        _ ≤ (K : ℝ) * (‖G (x k) + M (a - x k)‖ + η k * ‖G (x k)‖) :=
          norm_step_sub_le (hk.1 M hM) hερ hk.2.2 hd
        _ ≤ (K : ℝ) * (Δ ‖x k - a‖ * ‖x k - a‖ + η k * (L * ‖x k - a‖)) :=
          mul_le_mul_of_nonneg_left (add_le_add hr (mul_le_mul_of_nonneg_left hk.2.1 (hη k))) K.2
        _ = _ := by ring
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hrate
    let c (k : ℕ) := if k < N then 1 / 2 else (K : ℝ) * (Δ ‖x k - a‖ + η k * L)
    have hceq : c =ᶠ[atTop] fun k ↦ (K : ℝ) * (Δ ‖x k - a‖ + η k * L) :=
      (eventually_ge_atTop N).mono fun k hk ↦ ite_eq_right (not_lt_of_ge hk)
    refine ⟨c, hc.congr' hceq.symm, fun k ↦ ?_⟩
    by_cases hk : k < N
    · simpa only [c, ite_eq_left hk] using hhalf k
    · simpa only [c, ite_eq_right hk] using hN k (le_of_not_gt hk)
  · intro hStrong hforcing
    obtain ⟨C, hC, happ⟩ := hStrong
    obtain ⟨B, hB, hforce⟩ := hforcing
    let D := (K : ℝ) * (C + B * L ^ 2) + 1
    have hD : 0 < D := by dsimp [D]; positivity
    refine ⟨hlim, D, hD, ?_⟩
    filter_upwards [hlocal, hlim.eventually happ] with k hk happk
    obtain ⟨M, hM, d, hd, he⟩ := hx.2 k
    have hr := (happk.2 M hM).2
    rw [ha, sub_zero] at hr
    have hforce' : η k * ‖G (x k)‖ ≤ (B * L ^ 2) * ‖x k - a‖ ^ 2 := calc
      η k * ‖G (x k)‖ ≤ (B * ‖G (x k)‖) * ‖G (x k)‖ :=
        mul_le_mul_of_nonneg_right (hforce k) (norm_nonneg _)
      _ = B * ‖G (x k)‖ ^ 2 := by ring
      _ ≤ B * (L * ‖x k - a‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hk.2.1 _) hB.le
      _ = _ := by ring
    rw [he, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    calc
      _ ≤ (K : ℝ) * (‖G (x k) + M (a - x k)‖ + η k * ‖G (x k)‖) :=
        norm_step_sub_le (hk.1 M hM) hερ hk.2.2 hd
      _ ≤ (K : ℝ) * (C * ‖x k - a‖ ^ 2 + (B * L ^ 2) * ‖x k - a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hr hforce') K.2
      _ ≤ D * ‖x k - a‖ ^ 2 := by dsimp [D]; nlinarith [sq_nonneg ‖x k - a‖]

private theorem localInexactModelTrajectories (ha : G a = 0) (hA : ApproximationAt G A a)
    (hN : NonsingularAt A a ρ K) (hερ : ε ≤ ρ)
    {L : ℝ} (hLip : ∀ᶠ x in 𝓝 a, ‖G x‖ ≤ L * ‖x - a‖)
    {δ ηbar : ℝ} (hne : ∀ x ∈ ball a δ, (A x).Nonempty)
    (hsolve : ∀ x ∈ ball a δ, ∀ M ∈ A x, ∀ η ≤ ηbar, ∀ r : F, ‖r‖ ≤ η * ‖G x‖ →
      ∃! d : E, d ∈ ball 0 ε ∧ G x + M d = r)
    (hcontract : ∀ x ∈ ball a δ, ∀ M ∈ A x, ∀ η ≤ ηbar, ∀ d,
      IsInexactModelStep G M ε η x d → ‖x + d - a‖ ≤ 1 / 2 * ‖x - a‖)
    {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k ∧ η k ≤ ηbar) {x₀ : E} (hx₀ : x₀ ∈ ball a δ) :
    (∃ x, IsInexactModelTrajectory G A ε η x₀ x) ∧
      (∀ x, IsInexactModelTrajectory G A ε η x₀ x →
        (∀ k, x k ∈ ball a δ ∧ ‖x (k + 1) - a‖ ≤ 1 / 2 * ‖x k - a‖) ∧
        ConvergesWithOrder x a 1 ∧
        (Tendsto η atTop (𝓝 0) → ConvergesSuperlinearly x a) ∧
        (StrongApproximationAt G A a → (∃ C > 0, ∀ k, η k ≤ C * ‖G (x k)‖) →
          ConvergesWithOrder x a 2)) := by
  constructor
  · let R (k : ℕ) (x y : E) := ∃ M ∈ A x, ∃ d : E,
        IsInexactModelStep G M ε (η k) x d ∧ y = x + d
    obtain ⟨x, hstart, _, hiter⟩ := exists_trajectory (R := R) hx₀ (by
      intro k x hx
      obtain ⟨M, hM⟩ := hne x hx
      have hres : ‖(0 : F)‖ ≤ η k * ‖G x‖ := by
        rw [norm_zero]
        exact mul_nonneg (hη k).1 (norm_nonneg _)
      obtain ⟨d, hd, _⟩ := hsolve x hx M hM (η k) (hη k).2 0 hres
      have hstep : IsInexactModelStep G M ε (η k) x d := ⟨hd.1, by rwa [hd.2]⟩
      exact ⟨x + d, mem_ball_of_half_step hx (hcontract x hx M hM _ (hη k).2 _ hstep),
        M, hM, d, hstep, rfl⟩)
    exact ⟨x, hstart, hiter⟩
  · intro x hx
    have hhalf (k : ℕ) (hk : x k ∈ ball a δ) :
        ‖x (k + 1) - a‖ ≤ 1 / 2 * ‖x k - a‖ := by
      obtain ⟨M, hM, d, hd, he⟩ := hx.2 k
      rw [he]
      exact hcontract (x k) hk M hM _ (hη k).2 d hd
    have hball (k : ℕ) : x k ∈ ball a δ := by
      induction k with
      | zero => simpa only [hx.1] using hx₀
      | succ k ih => exact mem_ball_of_half_step ih (hhalf k ih)
    exact ⟨fun k ↦ ⟨hball k, hhalf k (hball k)⟩,
      rates_of_localModelTrajectory ha hA hN hερ hLip (fun k ↦ (hη k).1) hx
        (fun k ↦ hhalf k (hball k))⟩

/-- Local convergence of the inexact nonlinear model iteration. The same neighborhood works for
all choices of models and admissible directions. -/
theorem exists_inexactModelTrajectory_and_convergence (ha : G a = 0) (hG : ContinuousAt G a)
    (hA : ApproximationAt G A a) (hN : NonsingularAt A a ρ K)
    {L : ℝ} (hL : 0 < L) (hLip : ∀ᶠ x in 𝓝 a, ‖G x‖ ≤ L * ‖x - a‖) :
    ∃ ηbar > 0, ∀ ε > 0, ε ≤ ρ → ∃ δ > 0, ∀ (η : ℕ → ℝ),
      (∀ k, 0 ≤ η k ∧ η k ≤ ηbar) → ∀ x₀ ∈ ball a δ,
        (∃ x, IsInexactModelTrajectory G A ε η x₀ x) ∧
        (∀ x, IsInexactModelTrajectory G A ε η x₀ x →
          (∀ k, x k ∈ ball a δ ∧ ‖x (k + 1) - a‖ ≤ 1 / 2 * ‖x k - a‖) ∧
          ConvergesWithOrder x a 1 ∧
          (Tendsto η atTop (𝓝 0) → ConvergesSuperlinearly x a) ∧
          (StrongApproximationAt G A a → (∃ C > 0, ∀ k, η k ≤ C * ‖G (x k)‖) →
            ConvergesWithOrder x a 2)) := by
  obtain ⟨ηbar, hηbar, hlocal⟩ := exists_localModelSteps ha hG hA hN hL hLip
  refine ⟨ηbar, hηbar, fun ε hε hερ ↦ ?_⟩
  obtain ⟨δ, hδ, hne, hsolve, hcontract⟩ := hlocal ε hε hερ
  exact ⟨δ, hδ, fun η hη x₀ hx₀ ↦
    localInexactModelTrajectories ha hA hN hερ hLip hne hsolve hcontract hη hx₀⟩

/-- Prescribing a model at each step and point gives a unique exact trajectory. Its convergence
is superlinear and becomes quadratic when the Newton approximation is strong. -/
theorem existsUnique_exactModelTrajectory_and_convergence (ha : G a = 0) (hG : ContinuousAt G a)
    (hA : ApproximationAt G A a) (hN : NonsingularAt A a ρ K)
    {L : ℝ} (hL : 0 < L) (hLip : ∀ᶠ x in 𝓝 a, ‖G x‖ ≤ L * ‖x - a‖)
    (hε : 0 < ε) (hερ : ε ≤ ρ) :
    ∃ δ > 0,
      (∀ x₀ ∈ ball a δ,
        (∃ x, IsInexactModelTrajectory G A ε (fun _ ↦ 0) x₀ x) ∧
        (∀ x, IsInexactModelTrajectory G A ε (fun _ ↦ 0) x₀ x →
          ConvergesSuperlinearly x a ∧ (StrongApproximationAt G A a → ConvergesWithOrder x a 2))) ∧
      (∀ S : ℕ → E → E → F, (∀ k x, x ∈ ball a δ → S k x ∈ A x) →
        ∀ x₀ ∈ ball a δ, ∃! x, IsExactModelTrajectory G S ε x₀ x) := by
  obtain ⟨ηbar, hηbar, hlocal⟩ := exists_localModelSteps ha hG hA hN hL hLip
  obtain ⟨δ, hδ, hne, hsolve, hcontract⟩ := hlocal ε hε hερ
  refine ⟨δ, hδ, ?_, fun S hS x₀ hx₀ ↦ ?_⟩
  · intro x₀ hx₀
    obtain ⟨hex, hrate⟩ := localInexactModelTrajectories ha hA hN hερ hLip hne hsolve
      hcontract (η := fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, hηbar.le⟩) hx₀
    refine ⟨hex, fun x hx ↦ ?_⟩
    obtain ⟨_, _, hsuper, hquad⟩ := hrate x hx
    exact ⟨hsuper tendsto_const_nhds, fun h ↦ hquad h ⟨1, one_pos, by simp⟩⟩
  · let R (k : ℕ) (x y : E) := ∃ d ∈ ball 0 ε, G x + S k x d = 0 ∧ y = x + d
    have hzero (x : E) : ‖(0 : F)‖ ≤ (0 : ℝ) * ‖G x‖ := by simp
    have hstep (k : ℕ) (x : E) (hx : x ∈ ball a δ) :=
      hsolve x hx (S k x) (hS k x hx) 0 hηbar.le 0 (hzero x)
    have hhalfstep {k : ℕ} {x y : E} (hx : x ∈ ball a δ) (hR : R k x y) :
        ‖y - a‖ ≤ 1 / 2 * ‖x - a‖ := by
      obtain ⟨d, hd, he, rfl⟩ := hR
      exact hcontract x hx (S k x) (hS k x hx) 0 hηbar.le d ⟨hd, by simp [he]⟩
    obtain ⟨x, hstart, hball, hiter⟩ := exists_trajectory (R := R) hx₀ (by
      intro k x hx
      obtain ⟨d, hd, _⟩ := hstep k x hx
      have hr : R k x (x + d) := ⟨d, hd.1, hd.2, rfl⟩
      exact ⟨x + d, mem_ball_of_half_step hx (hhalfstep hx hr), hr⟩)
    have huniq (y : ℕ → E) (hy : IsExactModelTrajectory G S ε x₀ y) : y = x := by
      funext k
      induction k with
      | zero => exact hy.1.trans hstart.symm
      | succ k ih =>
        obtain ⟨d, hd, he, hdy⟩ := hy.2 k
        obtain ⟨e, he₁, he₂, hex⟩ := hiter k
        have hde : d = e :=
          (hstep k (x k) (hball k)).unique ⟨hd, by simpa only [ih] using he⟩ ⟨he₁, he₂⟩
        rw [hdy, hex, ih, hde]
    exact ⟨x, ⟨hstart, hiter⟩, huniq⟩

end Newton
