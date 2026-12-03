/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Operator.Banach
import Numlib.Nonlinear.Newton.Model
import Numlib.Nonlinear.Order

/-!
# Exact Newton trajectories with linear models

An invertible linear model has a unique solution on the entire direction
space. A family of such models with uniform inverse bounds gives local
convergence without a direction cutoff.
-/

open Set Filter Metric Topology

namespace Newton

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : E → F} {A : E → Set (E →L[ℝ] F)} {a : E}

/-- An exact iteration that may choose any admissible linear model at each step. -/
def IsLinearModelTrajectory (G : E → F) (A : E → Set (E →L[ℝ] F))
    (x₀ : E) (x : ℕ → E) : Prop :=
  x 0 = x₀ ∧ ∀ k, ∃ M ∈ A (x k), G (x k) + M (x (k + 1) - x k) = 0

/-- An exact iteration with a prescribed choice of model at each iterate and step. -/
def IsLinearModelTrajectoryFor (G : E → F) (S : ℕ → E → E →L[ℝ] F)
    (x₀ : E) (x : ℕ → E) : Prop :=
  x 0 = x₀ ∧ ∀ k, G (x k) + S k (x k) (x (k + 1) - x k) = 0

/-- An exact linear-model step converts the model error at the target into a distance estimate. -/
theorem norm_next_sub_le_of_linearModelStep {x y : E} {M : E →L[ℝ] F}
    (e : E ≃L[ℝ] F) (he : (e : E →L[ℝ] F) = M)
    (hstep : G x + M (y - x) = 0) :
    ‖y - a‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖G x + M (a - x)‖ := by
  have h : M (y - a) = -(G x + M (a - x)) := by
    rw [show y - a = (y - x) - (a - x) by abel, map_sub]
    have hM : M (y - x) = -G x := eq_neg_of_add_eq_zero_right hstep
    rw [hM]
    abel
  have ha' : ‖e (y - a)‖ = ‖G x + M (a - x)‖ := by
    change ‖(e : E →L[ℝ] F) (y - a)‖ = _
    rw [he, h, norm_neg]
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, ha'] using
    (e.symm : F →L[ℝ] E).le_opNorm (e (y - a))

private theorem next_unique_of_equiv {x y z : E} {M : E →L[ℝ] F}
    (e : E ≃L[ℝ] F) (he : (e : E →L[ℝ] F) = M)
    (hy : G x + M (y - x) = 0) (hz : G x + M (z - x) = 0) : y = z := by
  have hh : M (y - x) = M (z - x) := add_left_cancel (hy.trans hz.symm)
  rw [← he] at hh
  exact sub_left_injective (e.injective hh)

omit [NormedSpace ℝ E] in
private theorem mem_ball_of_half_step {x y : E} {δ : ℝ} (hx : x ∈ ball a δ)
    (h : ‖y - a‖ ≤ 1 / 2 * ‖x - a‖) : y ∈ ball a δ := by
  rw [mem_ball, dist_eq_norm] at hx ⊢
  exact (h.trans (by linarith [norm_nonneg (x - a)])).trans_lt hx

/-- A linear Newton approximation with uniformly bounded inverses gives local trajectories.
Every admissible trajectory contracts to the zero and converges superlinearly.
A strong approximation gives quadratic convergence. Fixing the choices gives uniqueness. -/
theorem exists_linearModelTrajectory_and_convergence
    (ha : G a = 0) (hA : ApproximationAt G (fun x ↦ (fun M : E →L[ℝ] F ↦ ⇑M) '' A x) a)
    {V : Set E} (hV : V ∈ 𝓝 a) {K : ℝ} (hK : 0 < K)
    (hreg : ∀ᶠ x in 𝓝 a, ∀ M ∈ A x, ∃ e : E ≃L[ℝ] F,
      (e : E →L[ℝ] F) = M ∧ ‖(e.symm : F →L[ℝ] E)‖ ≤ K) :
    ∃ δ > 0, ball a δ ⊆ V ∧
      (∀ x₀ ∈ ball a δ, (∃ x, IsLinearModelTrajectory G A x₀ x) ∧
        (∀ x, IsLinearModelTrajectory G A x₀ x → (∀ k, x k ∈ ball a δ) ∧
          ConvergesSuperlinearly x a ∧
          (StrongApproximationAt G (fun x ↦ (fun M : E →L[ℝ] F ↦ ⇑M) '' A x) a →
            ConvergesWithOrder x a 2))) ∧
      (∀ S : ℕ → E → E →L[ℝ] F, (∀ k x, x ∈ ball a δ → S k x ∈ A x) →
        ∀ x₀ ∈ ball a δ, ∃! x, IsLinearModelTrajectoryFor G S x₀ x) := by
  classical
  obtain ⟨Δ, hΔ, hΔ0, hΔpos, happ⟩ := hA
  have hc : ContinuousAt (fun x : E ↦ Δ ‖x - a‖) a := by
    have hn : ContinuousAt (fun x : E ↦ ‖x - a‖) a :=
      (continuous_id.sub continuous_const).norm.continuousAt
    exact ContinuousAt.comp (by simpa only [sub_self, norm_zero] using hΔ) hn
  have hlimΔ : Tendsto (fun x : E ↦ K * Δ ‖x - a‖) (𝓝 a) (𝓝 0) := by
    have hc' : ContinuousAt (fun x : E ↦ K * Δ ‖x - a‖) a := continuousAt_const.mul hc
    simpa only [sub_self, norm_zero, hΔ0, mul_zero] using hc'.tendsto
  have hV' : ∀ᶠ x in 𝓝 a, x ∈ V := hV
  obtain ⟨δ, hδ, hlocal'⟩ := Metric.eventually_nhds_iff.mp
    (hV'.and (happ.and (hreg.and
      (hlimΔ.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))))
  have hlocal {x : E} (hx : x ∈ ball a δ) := (hlocal' hx).2
  have hrate (x y : E) (hx : x ∈ ball a δ) (M : E →L[ℝ] F) (hM : M ∈ A x)
      (hstep : G x + M (y - x) = 0) :
      ‖y - a‖ ≤ (K * Δ ‖x - a‖) * ‖x - a‖ := by
    obtain ⟨happx, hregx, _⟩ := hlocal hx
    obtain ⟨e, he, hnorm⟩ := hregx M hM
    have hb := (happx.2 M (mem_image_of_mem _ hM)).2
    rw [ha, sub_zero] at hb
    calc
      _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖G x + M (a - x)‖ :=
        norm_next_sub_le_of_linearModelStep e he hstep
      _ ≤ K * (Δ ‖x - a‖ * ‖x - a‖) := mul_le_mul hnorm hb (norm_nonneg _) hK.le
      _ = _ := by ring
  have hhalf (x y : E) (hx : x ∈ ball a δ) (M : E →L[ℝ] F) (hM : M ∈ A x)
      (hstep : G x + M (y - x) = 0) :
      ‖y - a‖ ≤ 1 / 2 * ‖x - a‖ :=
    (hrate x y hx M hM hstep).trans
      (mul_le_mul_of_nonneg_right (hlocal hx).2.2.le (norm_nonneg _))
  have hexact (S : ℕ → E → E →L[ℝ] F) (hS : ∀ k x, x ∈ ball a δ → S k x ∈ A x)
      (x₀ : E) (hx₀ : x₀ ∈ ball a δ) :
      ∃ x, IsLinearModelTrajectoryFor G S x₀ x ∧ ∀ k, x k ∈ ball a δ := by
    let B := ball a δ
    have hnext (k : ℕ) (x : B) : ∃ y : B, G (x : E) + S k x ((y : E) - x) = 0 := by
      obtain ⟨e, he, _⟩ := (hlocal x.2).2.1 (S k x) (hS k x x.2)
      let y := (x : E) - e.symm (G x)
      have hy : G (x : E) + S k x (y - x) = 0 := by
        rw [show y - (x : E) = -e.symm (G x) by dsimp [y]; abel, ← he]
        simp
      exact ⟨⟨y, mem_ball_of_half_step x.2 (hhalf x y x.2 _ (hS k x x.2) hy)⟩, hy⟩
    let iter : ℕ → B := Nat.rec ⟨x₀, hx₀⟩ fun k x ↦ (hnext k x).choose
    let x (k : ℕ) : E := (iter k).val
    refine ⟨x, ⟨rfl, fun k ↦ ?_⟩, fun k ↦ (iter k).property⟩
    change G (iter k).val + S k (iter k).val (((hnext k (iter k)).choose).val - (iter k).val) = 0
    exact (hnext k (iter k)).choose_spec
  refine ⟨δ, hδ, fun _ hx ↦ (hlocal' hx).1, ?_, ?_⟩
  · intro x₀ hx₀
    have hne (x : E) (hx : x ∈ ball a δ) : (A x).Nonempty := by
      obtain ⟨_, M, hM, _⟩ := (hlocal hx).1.1
      exact ⟨M, hM⟩
    let S (_ : ℕ) (x : E) : E →L[ℝ] F := if hx : x ∈ ball a δ then (hne x hx).choose else 0
    have hS (k : ℕ) (x : E) (hx : x ∈ ball a δ) : S k x ∈ A x := by
      simpa only [S, dite_eq_left hx] using (hne x hx).choose_spec
    obtain ⟨x, hx, hxb⟩ := hexact S hS x₀ hx₀
    refine ⟨⟨x, hx.1, fun k ↦ ⟨S k (x k), hS k _ (hxb k), hx.2 k⟩⟩, fun y hy ↦ ?_⟩
    have hhalf' (k : ℕ) (hk : y k ∈ ball a δ) :
        ‖y (k + 1) - a‖ ≤ 1 / 2 * ‖y k - a‖ := by
      obtain ⟨M, hM, hstep⟩ := hy.2 k
      exact hhalf (y k) _ hk M hM hstep
    have hball (k : ℕ) : y k ∈ ball a δ := by
      induction k with
      | zero => simpa only [hy.1] using hx₀
      | succ k ih => exact mem_ball_of_half_step ih (hhalf' k ih)
    have hlim := tendsto_of_eventually_norm_sub_succ_le (C := 1 / 2) (by norm_num)
      (Eventually.of_forall fun k ↦ hhalf' k (hball k))
    refine ⟨hball, ⟨fun k ↦ K * Δ ‖y k - a‖, hlimΔ.comp hlim, ?_⟩, ?_⟩
    · intro k
      obtain ⟨M, hM, hstep⟩ := hy.2 k
      exact hrate (y k) _ (hball k) M hM hstep
    · rintro ⟨C, hC, hstrong⟩
      refine ⟨hlim, K * C, mul_pos hK hC, ?_⟩
      filter_upwards [hlim.eventually hstrong] with k hk
      obtain ⟨M, hM, hstep⟩ := hy.2 k
      obtain ⟨e, he, hnorm⟩ := (hlocal (hball k)).2.1 M hM
      have hb := (hk.2 M (mem_image_of_mem _ hM)).2
      rw [ha, sub_zero] at hb
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      calc
        _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖G (y k) + M (a - y k)‖ :=
          norm_next_sub_le_of_linearModelStep e he hstep
        _ ≤ K * (C * ‖y k - a‖ ^ 2) := mul_le_mul hnorm hb (norm_nonneg _) hK.le
        _ = _ := by ring
  · intro S hS x₀ hx₀
    obtain ⟨x, hx, hball⟩ := hexact S hS x₀ hx₀
    refine ⟨x, hx, fun y hy ↦ ?_⟩
    funext k
    induction k with
    | zero => exact hy.1.trans hx.1.symm
    | succ k ih =>
      obtain ⟨e, he, _⟩ := (hlocal (hball k)).2.1 (S k (x k)) (hS k _ (hball k))
      exact next_unique_of_equiv e he (by simpa only [ih] using hy.2 k) (hx.2 k)

end Newton
