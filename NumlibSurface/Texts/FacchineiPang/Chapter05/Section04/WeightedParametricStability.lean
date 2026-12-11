/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.MovingSetLipschitz
import Numlib.Analysis.Variational.Inequality.Sensitivity.DirectionalCriticalModel
import Numlib.Analysis.Variational.Inequality.Sensitivity.NormalResidualStability

/-!
# Parametric stability from a weighted critical model

The weighted representation of a nonlinear projector and its Lipschitz
parameter estimate are explicit. These are the projector properties
used by the conclusions in Sections 4.4, 4.5 and 4.7.
-/

open AffineVI Bornology Filter Metric Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter05

variable {n m : ℕ} {ι : Type*}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)

private theorem normal_index_one_and_trivial_kernel (d : BrouwerDegree E)
    {K : Set E} {J : E → E} {x : E} (hc : IsClosed K) (hcv : Convex ℝ K) (hJ : Continuous J)
    (hx : IsVariationalInequalitySolution J 0 0 K x)
    {C : PointedCone ℝ E} (hC : IsClosed (C : Set E))
    {A : E →ₗ[ℝ] E} {Q : E → E} {G : ι → E →ₗ[ℝ] E}
    (hQ0 : Q 0 = 0) (hQc : Continuous Q)
    (hB : HasBouligandDerivativeAt (variationalInequalityNormalMap K J)
      (directionalNormalModel A Q) (x - J x))
    (hRep : ∀ τ ≥ (0 : ℝ), ∀ v, ∃ i,
      IsVariationalInequalitySolution (G i) 0 v (C : Set E) (Q v) ∧
      IsRZero (C : Set E) (A + G i - 1 + τ • G i)) :
    d.index (variationalInequalityNormalMap K J) (x - J x) = 1 ∧
      ∀ v, directionalNormalModel A Q v = 0 → v = 0 := by
  have hne : K.Nonempty := ⟨x, hx.1⟩
  have hP := (lipschitzWith_bestApprox hne hc hcv).continuous
  have hNc : Continuous (variationalInequalityNormalMap K J) :=
    ((hJ.comp hP).add continuous_id).sub hP
  obtain ⟨z, hz, hz0⟩ := (isVariationalInequalitySolution_iff_exists_normalMap_eq_zero
    hne hc hcv).mp hx
  have he := ((variationalInequalityNormalMap_eq_zero_iff hne hc hcv).mp hz0).2
  rw [← hz] at he
  rw [he] at hz0
  obtain ⟨hk, hi⟩ := directionalNormalModel_index_eq_one d hC hQ0 hQc hRep (x - J x)
  have hker v := (hk v).mp
  exact ⟨(d.index_eq_of_hasBouligandDerivativeAt_of_kernel hNc hB hz0 hker).trans hi, hker⟩

/-- The existence and attraction conclusions in **Theorem 5.4.4**
of [facchinei2003finite]. The directional weighted projector
representation and set convergence are given explicitly. -/
theorem theorem_5_4_4_existence_of_weighted_projection (d : BrouwerDegree E)
    {K : P → Set E} {F : E × P → E} {x : E} {p₀ : P}
    (hcl : ∀ p, IsClosed (K p)) (hcv : ∀ p, Convex ℝ (K p)) (hF : Continuous F)
    (hlim : Multifunction.innerLimit K p₀ = K p₀ ∧ Multifunction.outerLimit K p₀ = K p₀)
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K p₀) x)
    {C : PointedCone ℝ E} (hC : IsClosed (C : Set E))
    {A : E →ₗ[ℝ] E} {Q : E → E} {G : ι → E →ₗ[ℝ] E}
    (hQ0 : Q 0 = 0) (hQc : Continuous Q)
    (hB : HasBouligandDerivativeAt (variationalInequalityNormalMap (K p₀) (fun y => F (y, p₀)))
      (directionalNormalModel A Q) (x - F (x, p₀)))
    (hRep : ∀ τ ≥ (0 : ℝ), ∀ v, ∃ i,
      IsVariationalInequalitySolution (G i) 0 v (C : Set E) (Q v) ∧
      IsRZero (C : Set E) (A + G i - 1 + τ • G i)) :
    ∃ N ∈ 𝓝 x, let S (p : P) :=
      {y | IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y} ∩ N
    (∀ᶠ p in 𝓝 p₀, (S p).Nonempty) ∧
      Tendsto (fun p => sSup ((fun y => ‖y - x‖) '' S p)) (𝓝 p₀) (𝓝 0) := by
  let J (y : E) := F (y, p₀)
  have hJ : Continuous J := hF.comp (continuous_id.prodMk continuous_const)
  obtain ⟨hi, hk⟩ :=
    normal_index_one_and_trivial_kernel d (hcl p₀) (hcv p₀) hJ hx hC hQ0 hQc hB hRep
  have hIndex : d.index (variationalInequalityNormalMap (K p₀) J) (x - J x) ≠ 0 :=
    hi.symm ▸ one_ne_zero
  have hs := hB.isVIStableSolution_of_normalMap_index_ne_zero d (hcl p₀) (hcv p₀) hJ hx hk
    (by
      obtain ⟨_, hi'⟩ := directionalNormalModel_index_eq_one d hC hQ0 hQc hRep (x - J x)
      exact hi'.symm ▸ one_ne_zero)
  have hr := (isVISemistableSolution_iff_isVISemiregularSolution hJ).mp hs.1
  obtain ⟨r, hr, hIso⟩ := Metric.eventually_nhds_iff_ball.mp
    hr.eventually_eq_of_isVariationalInequalitySolution
  let N := ball x (r / 2)
  have hN : N ∈ 𝓝 x := ball_mem_nhds x (half_pos hr)
  have hb : IsBounded N := isBounded_ball
  have huniq : {y | IsVariationalInequalitySolution J 0 0 (K p₀) y} ∩ closure N ⊆ {x} := by
    intro y hy
    apply mem_singleton_iff.mpr
    exact hIso y
      (closedBall_subset_ball (half_lt_self hr) (closure_ball_subset_closedBall hy.2)) hy.1
  have hex := eventually_exists_isVariationalInequalitySolution_of_movingSet_index_ne_zero
    d hcl hcv hF hlim hx hIndex hN
  exact ⟨N, hN, hex.mono (fun p ⟨y, hy, h⟩ => ⟨y, h, hy⟩),
    tendsto_sSup_norm_sub_movingSet_solutions hcl hcv hF hlim hx hb huniq hex⟩

/-- The displacement bound in **Theorem 5.4.5** of [facchinei2003finite].
The common weighted directional representation and Lipschitz parameter
estimate for the projector, used in the source under CRCQ, are explicit. -/
theorem theorem_5_4_5_of_local_weighted_projection (d : BrouwerDegree E)
    {K : P → Set E} {F : E × P → E} {x : E} {p₀ : P}
    (hcl : ∀ p, IsClosed (K p)) (hcv : ∀ p, Convex ℝ (K p)) (hF : Continuous F)
    (hnear : ∀ᶠ p in 𝓝 p₀, (K p).Nonempty)
    (hP : ∀ᶠ z in 𝓝 (x - F (x, p₀)),
      ContinuousAt (fun q : P × E => bestApprox (K q.1) q.2) (p₀, z))
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K p₀) x)
    {C : PointedCone ℝ E} (hC : IsClosed (C : Set E))
    {A M : E →ₗ[ℝ] E} {Q : E → E} (hQ0 : Q 0 = 0) (hQc : Continuous Q)
    (hB : HasBouligandDerivativeAt (variationalInequalityNormalMap (K p₀) (fun y => F (y, p₀)))
      (directionalNormalModel A Q) (x - F (x, p₀)))
    (hRep : ∀ v, IsVariationalInequalitySolution M 0 v (C : Set E) (Q v))
    (hR : ∀ τ ≥ (0 : ℝ), IsRZero (C : Set E) (A + M - 1 + τ • M))
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) {L : ℝ≥0}
    (hL : LipschitzOnWith L (fun y : E => F (y, p₀)) (ball x δ))
    {L₁ L₂ : ℝ} (h₁ : 0 ≤ L₁) (h₂ : 0 ≤ L₂)
    (hFpar : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K p ∩ ball x δ,
      ‖F (y, p) - F (y, p₀)‖ ≤ L₁ * ‖p - p₀‖)
    (hPpar : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ ball (x - F (x, p₀)) ρ,
      ‖bestApprox (K p) z - bestApprox (K p₀) z‖ ≤ L₂ * ‖p - p₀‖) :
    ∃ c > (0 : ℝ), ∃ N ∈ 𝓝 x, ∀ᶠ p in 𝓝 p₀,
      (∃ y ∈ N, IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y) ∧
      ∀ y ∈ N, IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y →
        ‖y - x‖ ≤ c * ‖p - p₀‖ := by
  let J (y : E) := F (y, p₀)
  have hJ : Continuous J := hF.comp (continuous_id.prodMk continuous_const)
  obtain ⟨hi, hk⟩ := normal_index_one_and_trivial_kernel (ι := Unit) d
    (hcl p₀) (hcv p₀) hJ hx hC hQ0 hQc hB
    (G := fun _ => M) (fun τ hτ v => ⟨(), hRep v, hR τ hτ⟩)
  have hne : (K p₀).Nonempty := ⟨x, hx.1⟩
  obtain ⟨z, hz, hz0⟩ := (isVariationalInequalitySolution_iff_exists_normalMap_eq_zero
    hne (hcl p₀) (hcv p₀)).mp hx
  have he := ((variationalInequalityNormalMap_eq_zero_iff hne (hcl p₀) (hcv p₀)).mp hz0).2
  rw [← hz] at he
  rw [he] at hz0
  have hr := hB.eventually_norm_sub_le_mul_norm_sub_of_kernel hk
  simpa only [dist_eq_norm] using
    exists_eventually_vi_solutions_norm_sub_le_mul_dist_of_local_projection
      d hcl hcv hF hnear hP hx (hi.symm ▸ one_ne_zero) (by simpa only [hz0, sub_zero] using hr)
      hδ hρ hL h₁ h₂ (by simpa only [dist_eq_norm] using hFpar)
      (by simpa only [dist_eq_norm] using hPpar)

/-- The displacement bound with the weighted representation and set
convergence made explicit. -/
theorem theorem_5_4_5_of_weighted_projection (d : BrouwerDegree E)
    {K : P → Set E} {F : E × P → E} {x : E} {p₀ : P}
    (hcl : ∀ p, IsClosed (K p)) (hcv : ∀ p, Convex ℝ (K p)) (hF : Continuous F)
    (hlim : Multifunction.innerLimit K p₀ = K p₀ ∧ Multifunction.outerLimit K p₀ = K p₀)
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K p₀) x)
    {C : PointedCone ℝ E} (hC : IsClosed (C : Set E))
    {A M : E →ₗ[ℝ] E} {Q : E → E} (hQ0 : Q 0 = 0) (hQc : Continuous Q)
    (hB : HasBouligandDerivativeAt (variationalInequalityNormalMap (K p₀) (fun y => F (y, p₀)))
      (directionalNormalModel A Q) (x - F (x, p₀)))
    (hRep : ∀ v, IsVariationalInequalitySolution M 0 v (C : Set E) (Q v))
    (hR : ∀ τ ≥ (0 : ℝ), IsRZero (C : Set E) (A + M - 1 + τ • M))
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) {L : ℝ≥0}
    (hL : LipschitzOnWith L (fun y : E => F (y, p₀)) (ball x δ))
    {L₁ L₂ : ℝ} (h₁ : 0 ≤ L₁) (h₂ : 0 ≤ L₂)
    (hFpar : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K p ∩ ball x δ,
      ‖F (y, p) - F (y, p₀)‖ ≤ L₁ * ‖p - p₀‖)
    (hPpar : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ ball (x - F (x, p₀)) ρ,
      ‖bestApprox (K p) z - bestApprox (K p₀) z‖ ≤ L₂ * ‖p - p₀‖) :
    ∃ c > (0 : ℝ), ∃ N ∈ 𝓝 x, ∀ᶠ p in 𝓝 p₀,
      (∃ y ∈ N, IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y) ∧
      ∀ y ∈ N, IsVariationalInequalitySolution (fun w => F (w, p)) 0 0 (K p) y →
        ‖y - x‖ ≤ c * ‖p - p₀‖ := by
  obtain ⟨hnear, hP⟩ :=
    (eventually_nonempty_and_continuousAt_bestApprox_iff_setLimits hcl hcv ⟨x, hx.1⟩).mpr hlim
  exact theorem_5_4_5_of_local_weighted_projection d hcl hcv hF hnear (Eventually.of_forall hP)
    hx hC hQ0 hQc hB hRep hR hδ hρ hL h₁ h₂ hFpar hPpar

end FacchineiPang.Chapter05
