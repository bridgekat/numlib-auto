/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.LinearApproximation
import Numlib.Optimization.ModelBased.TrustRegion.SmoothConvergence
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.Regularity
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.TrustRegion

/-!
# Global convergence of Fischer–Burmeister trust-region runs

Source: [facchinei2003finite], Volume II, §9.1.7, pp. 841–843.
The argument uses the Cauchy decrease and radius update directly.
-/

open Complementarity Filter InnerProductSpace Metric Optimization Subproblem Set Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "θ" => fischerBurmeisterMerit
local notation "R" => fischerBurmeisterResidual

private theorem predicted_eq_neg_quad (F : E → E) (x : E) (B : E →L[ℝ] E) (d : E) :
    directionalPredictedDecrease (fderiv ℝ (θ F) x) B d =
      -quadModel (gradient (θ F) x) B d := by
  rw [directionalPredictedDecrease, quadModel_def, inner_gradient_left,
    real_inner_comm d (B d)]
  ring

/-- The subspace version of the FB trust-region method selects a linear subspace containing
the negative gradient and finds a global quadratic minimizer in the restricted ball. -/
structure SubspaceFischerBurmeisterTrustRegionRun (F : E → E)
    (T : E → Set (E →L[ℝ] E)) (γ₁ γ₂ Δmin : ℝ) (H : ℕ → E →L[ℝ] E)
    (x d : ℕ → E) (Δ : ℕ → ℝ) (V : ℕ → Submodule ℝ E) : Prop where
  acceptance_parameters : γ₁ ∈ Ioo 0 γ₂ ∧ γ₂ < 1
  radius_floor : 0 < Δmin
  radius_pos (k : ℕ) : 0 < Δ k
  model (k : ℕ) : H k ∈ T (x k)
  neg_gradient_mem (k : ℕ) : -gradient (θ F) (x k) ∈ V k
  direction (k : ℕ) : d k ∈ V k ∧ ‖d k‖ ≤ Δ k ∧
    ∀ w ∈ V k, ‖w‖ ≤ Δ k → quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) (d k) ≤
      quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) w
  predicted_pos (k : ℕ) :
    0 < -quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) (d k)
  update (k : ℕ) :
    let s := -quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) (d k)
    let actual := θ F (x k + d k) - θ F (x k)
    if actual ≤ -γ₁ * s then
      x (k + 1) = x k + d k ∧
        Δ (k + 1) = if actual ≤ -γ₂ * s then max (2 * Δ k) Δmin else max (Δ k) Δmin
    else x (k + 1) = x k ∧ Δ (k + 1) = Δ k / 2

variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {T : EuclideanSpace ℝ (Fin n) →
    Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))} {γ₁ γ₂ Δmin ρ : ℝ}
  {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {x d : ℕ → EuclideanSpace ℝ (Fin n)} {Δ : ℕ → ℝ}

/-- The predicted decrease of a full-space run attains the prescribed fraction
of the predicted decrease of every trial in the current ball. -/
theorem algorithm_9_1_35_compare (h : algorithm_9_1_35 F T γ₁ γ₂ Δmin ρ H x d Δ)
    (k : ℕ) (w : E) (hw : ‖w‖ ≤ Δ k) :
    ρ * (-quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) w) ≤
      -quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) (d k) := by
  let A := (H k).adjoint * H k
  let m := directionalPredictedDecrease (fderiv ℝ (θ F) (x k)) A
  have hcont : Continuous m := by
    rw [show m = (fun v ↦ -quadModel (gradient (θ F) (x k)) A v) from
      funext (predicted_eq_neg_quad F (x k) A)]
    exact (continuous_quadModel _ _).neg
  have hs : feasibleSteps (univ : Set E) (x k) = univ := by
    ext z
    simp [mem_feasibleSteps]
  have hbd : BddAbove (m '' (closedBall 0 (Δ k) ∩ feasibleSteps univ (x k))) := by
    rw [hs, inter_univ]
    exact ((isCompact_closedBall _ _).image hcont).bddAbove
  have hfeas : w ∈ closedBall (0 : E) (Δ k) ∩ feasibleSteps univ (x k) := by
    rwa [hs, inter_univ, mem_closedBall_zero_iff]
  have hq := le_decrementMeasure hbd hfeas
  have hd := (mul_le_mul_of_nonneg_left hq h.2.fraction.1.le).trans (h.2.direction k).2
  simpa only [m, A, predicted_eq_neg_quad] using hd

/-- The full-space FB trust-region run satisfies the Cauchy-ray decrease condition. -/
theorem algorithm_9_1_35_cauchy (h : algorithm_9_1_35 F T γ₁ γ₂ Δmin ρ H x d Δ) :
    CauchyTrustRegionRun (θ F) γ₁ ρ Δmin (fun k ↦ (H k).adjoint * H k) x d Δ := by
  refine ⟨⟨h.2.acceptance_parameters.1.1, h.2.acceptance_parameters.1.2.trans
    h.2.acceptance_parameters.2⟩, h.2.fraction.1, h.2.radius_floor, h.2.radius_pos,
    fun k ↦ (h.2.direction k).norm_le, ?_, ?_, ?_, ?_⟩
  · intro k t ht htd
    apply algorithm_9_1_35_compare h
    rwa [norm_neg, norm_smul, Real.norm_of_nonneg ht]
  · intro k
    simpa only [predicted_eq_neg_quad] using h.2.predicted_pos k
  · intro k hk
    have hu := h.2.update k
    dsimp only at hu
    simp only [predicted_eq_neg_quad] at hu
    have ht : θ F (x k + d k) - θ F (x k) ≤
        -γ₁ * -quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) (d k) := by
      linarith only [hk]
    rw [ite_eq_left ht] at hu
    refine ⟨hu.1, ?_⟩
    rw [hu.2]
    split <;> exact le_max_right _ _
  · intro k hk
    have hu := h.2.update k
    dsimp only at hu
    simp only [predicted_eq_neg_quad] at hu
    have hn : ¬ θ F (x k + d k) - θ F (x k) ≤
        -γ₁ * -quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) (d k) :=
      fun he ↦ hk (by linarith only [he])
    rw [ite_eq_right hn] at hu
    exact hu

/-- An exact subspace minimizer competes with the entire negative gradient ray. -/
theorem SubspaceFischerBurmeisterTrustRegionRun.cauchy {V : ℕ → Submodule ℝ E}
    (h : SubspaceFischerBurmeisterTrustRegionRun F T γ₁ γ₂ Δmin H x d Δ V) :
    CauchyTrustRegionRun (θ F) γ₁ 1 Δmin (fun k ↦ (H k).adjoint * H k) x d Δ := by
  refine ⟨⟨h.acceptance_parameters.1.1, h.acceptance_parameters.1.2.trans
      h.acceptance_parameters.2⟩, one_pos, h.radius_floor, h.radius_pos,
    fun k ↦ (h.direction k).2.1, ?_, h.predicted_pos, ?_, ?_⟩
  · intro k t ht htd
    have hV : -(t • gradient (θ F) (x k)) ∈ V k := by
      simpa only [smul_neg] using (V k).smul_mem t (h.neg_gradient_mem k)
    have hnorm : ‖-(t • gradient (θ F) (x k))‖ ≤ Δ k := by
      rwa [norm_neg, norm_smul, Real.norm_of_nonneg ht]
    rw [one_mul]
    exact neg_le_neg ((h.direction k).2.2 _ hV hnorm)
  · intro k hk
    have hu := h.update k
    dsimp only at hu
    have ht : θ F (x k + d k) - θ F (x k) ≤
        -γ₁ * -quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) (d k) := by
      linarith only [hk]
    rw [ite_eq_left ht] at hu
    refine ⟨hu.1, ?_⟩
    rw [hu.2]
    split <;> exact le_max_right _ _
  · intro k hk
    have hu := h.update k
    dsimp only at hu
    have hn : ¬ θ F (x k + d k) - θ F (x k) ≤
        -γ₁ * -quadModel (gradient (θ F) (x k)) ((H k).adjoint * H k) (d k) :=
      fun he ↦ hk (by linarith only [he])
    rw [ite_eq_right hn] at hu
    exact hu

private theorem stationary_of_fb_cauchy_run (hF : ContDiff ℝ 1 F)
    (hC : CauchyTrustRegionRun (θ F) γ₁ ρ Δmin (fun k ↦ (H k).adjoint * H k) x d Δ)
    (hH : ∀ k, H k ∈ T (x k)) {a : E} (ha : MapClusterPt a atTop x)
    (hT : Newton.IsLinearApproximationAt (R F) T a) :
    gradient (θ F) a = 0 := by
  refine hC.gradient_eq_zero_of_mapClusterPt ⟨0, by
    rintro _ ⟨k, rfl⟩
    change 0 ≤ ‖R F (x k)‖ ^ 2 / 2
    positivity⟩ ha (contDiffAt_fischerBurmeisterMerit hF.contDiffAt) ?_
  obtain ⟨B, hB, hBnd⟩ := hT.eventually_norm_le_models
  obtain ⟨r, hr, hBr⟩ := Metric.eventually_nhds_iff_ball.mp hBnd
  refine ⟨B ^ 2, by positivity, r, hr, fun k hk ↦ ?_⟩
  change ‖(H k).adjoint.comp (H k)‖ ≤ B ^ 2
  rw [ContinuousLinearMap.norm_adjoint_comp_self, pow_two]
  exact mul_self_le_mul_self (norm_nonneg _) (hBr _ hk _ (hH k))

/-- Theorem 9.1.36(a). An accumulation point of Algorithm 9.1.35 is stationary
for the FB merit and, if FB regular, solves the NCP. -/
theorem theorem_9_1_36_a
    (hF : ContDiff ℝ 1 F) (h : algorithm_9_1_35 F T γ₁ γ₂ Δmin ρ H x d Δ)
    {a : E} (ha : MapClusterPt a atTop x)
    (hT : Newton.IsLinearApproximationAt (R F) T a) :
    gradient (θ F) a = 0 ∧ (definition_9_1_13 F a → Chapter01.definition_1_1_5 F a) := by
  have hs := stationary_of_fb_cauchy_run hF (algorithm_9_1_35_cauchy h) h.1 ha hT
  exact ⟨hs, (theorem_9_1_14 hF hs).mpr⟩

/-- Theorem 9.1.37(a). A subspace trust-region run still gives stationary
accumulation points because the subproblem contains the negative gradient ray. -/
theorem theorem_9_1_37_a {V : ℕ → Submodule ℝ E}
    (hF : ContDiff ℝ 1 F) (h : SubspaceFischerBurmeisterTrustRegionRun F T γ₁ γ₂ Δmin H x d Δ V)
    {a : E} (ha : MapClusterPt a atTop x)
    (hT : Newton.IsLinearApproximationAt (R F) T a) :
    gradient (θ F) a = 0 ∧ (definition_9_1_13 F a → Chapter01.definition_1_1_5 F a) := by
  have hs := stationary_of_fb_cauchy_run hF h.cauchy h.model ha hT
  exact ⟨hs, (theorem_9_1_14 hF hs).mpr⟩

end FacchineiPang.Chapter09
