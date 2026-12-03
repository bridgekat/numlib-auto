/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Numlib.Analysis.Variational.Inequality.Gap.GradientNewtonPositivity
import Numlib.Analysis.Variational.Inequality.Gap.NewtonLineSearch

/-!
# Local convergence and Newton directions in D-gap line search
-/

open Constrained Filter LineSearch Set Topology

namespace DGap

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Finite κ]
  {g : κ → E → ℝ} {F : E → E} {a b μ ρ p γ : ℝ}
  {x d : ℕ → E} {i η : ℕ → ℕ} {y : E}
  (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
  (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b)

local notation "K" => inequalityFeasible g
local notation "θ" => value (inequalityFeasible g) LinearMap.id F a b

include hF ha hab in
omit [Finite κ] in
/-- A strict Rayleigh bound at the reference point gives uniform positive
coercivity of all nearby difference models. -/
theorem exists_eventually_coercive_gradientNewtonModels
    (hμ : a + b⁻¹ * ‖fderiv ℝ F y‖ ^ 2 < μ)
    (hD : let D := fderiv ℝ F y; ((D + D.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E).IsCoerciveWith μ) :
    ∃ m > 0, ∀ᶠ z in 𝓝 y, ∀ H ∈ gradientNewtonModels hg hcv F a b z,
      (H : E →ₗ[ℝ] E).IsCoerciveWith m := by
  let D := fderiv ℝ F
  let s (z : E) := a + b⁻¹ * ‖D z‖ ^ 2
  let m := (μ - s y) / 3
  have hm : 0 < m := div_pos (sub_pos.mpr hμ) (by norm_num)
  have hDcont := hF.continuous_fderiv one_ne_zero
  have hq : Continuous s := continuous_const.add (continuous_const.mul (hDcont.norm.pow 2))
  have hs := (hq.continuousAt (x := y)).tendsto.eventually_lt_const (lt_add_of_pos_right _ hm)
  have hDv : ∀ᶠ z in 𝓝 y, ‖D z - D y‖ < m / 2 := by
    have hc : ContinuousAt (fun z => D z - D y) y := hDcont.continuousAt.sub continuousAt_const
    exact hc.norm.tendsto.eventually_lt_const (by simpa using half_pos hm)
  refine ⟨m, hm, ?_⟩
  filter_upwards [hs, hDv] with z hz hDz
  rintro H ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
  have hloc : ((D z + (D z).adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E).IsCoerciveWith (μ - m) := by
    intro v
    have hbound := ((D z - D y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hDz.le (norm_nonneg _))
    have hneg : inner ℝ (-((D z - D y) v)) v ≤ m / 2 * ‖v‖ * ‖v‖ :=
      (real_inner_le_norm _ _).trans (by
        simpa only [norm_neg] using mul_le_mul_of_nonneg_right hbound (norm_nonneg v))
    simp only [inner_neg_left, sub_apply, inner_sub_left] at hneg
    have hbase := hD v
    change μ * ‖v‖ ^ 2 ≤ inner ℝ ((D y + (D y).adjoint) v) v at hbase
    change (μ - m) * ‖v‖ ^ 2 ≤ inner ℝ ((D z + (D z).adjoint) v) v
    simp only [add_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left] at hbase ⊢
    nlinarith only [hbase, hneg, real_inner_comm v (D y v), real_inner_comm v (D z v)]
  have hBp := projectionNewtonOperators_properties hg hcv _ hB
  have hQ := sub_regularizedGradientNewtonModel_isCoerciveWith ha hab
    (projectionNewtonOperators_properties hg hcv _ hA).1 hBp.2.1 hloc
  intro v
  have he : m ≤ μ - m - s z := by dsimp only [m] at hz ⊢; linarith only [hz]
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans (hQ v)

include ha hab in
omit [Finite κ] in
private theorem gradient_zero_at_solution
    (hcl : IsClosed K) (hconv : Convex ℝ K) (hy : IsVariationalInequalitySolution F 0 0 K y) :
    gradient θ y = 0 := by
  have hne : (K).Nonempty := ⟨y, hy.1⟩
  have hI := isSymmetricCoercive_id (E := E)
  have hzero := (value_eq_zero_iff hne hcl hconv hI.isCoercive hI.isSymmetric ha hab F y).mpr hy
  have hmin : IsLocalMin θ y := IsMinOn.isLocalMin (s := univ)
    (fun z _ => hzero.trans_le (value_nonneg hne hcl hconv hI.isCoercive hI.isSymmetric ha hab F z))
    univ_mem
  rw [gradient, hmin.fderiv_eq_zero, map_zero]

include hF ha hab in
omit [Finite κ] in
private theorem continuous_gradient_dgap
    (hne : (K).Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) : Continuous (gradient θ) := by
  have hI := isSymmetricCoercive_id (E := E)
  have hf := contDiffOn_univ.mp (contDiffOn_value hne hcl hconv hI.isCoercive hI.isSymmetric
    ha (ha.trans hab) hF.contDiffOn)
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

include hF ha hab in
/-- A subsequential limit satisfying the strict Rayleigh bound and CRCQ
at a solution attracts the entire D-gap Newton line-search run. -/
theorem NewtonLineSearchRun.tendsto_of_spectral_bound
    (hrun : NewtonLineSearchRun hg hcv F a b ρ p γ x d i)
    (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hsol : IsVariationalInequalitySolution F 0 0 K y) (hCRCQ : IsInequalityCRCQPoint g y)
    (hμ : a + b⁻¹ * ‖fderiv ℝ F y‖ ^ 2 < μ)
    (hD : let D := fderiv ℝ F y; ((D + D.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E).IsCoerciveWith μ) :
    Tendsto x atTop (𝓝 y) := by
  have hne : (K).Nonempty := ⟨y, hsol.1⟩
  have hcrit := gradient_zero_at_solution ha hab hcl hconv hsol
  obtain ⟨m, hm, hcoer⟩ := exists_eventually_coercive_gradientNewtonModels hg hcv hF ha hab hμ hD
  have happ := gradientNewtonModels_eventually_first_order hg hcv hF ha hab hsol hCRCQ (half_pos hm)
  have hbd : ∀ᶠ z in 𝓝 y, ∀ H ∈ gradientNewtonModels hg hcv F a b z,
      m / 2 * ‖z - y‖ ≤ ‖gradient θ z‖ := by
    filter_upwards [hcoer, happ] with z hco hp
    intro H hH
    have hh := (hco H hH).norm_le_norm_apply (z - y)
    have he := hp H hH
    rw [hcrit, sub_zero, ← neg_sub z y, map_neg, ← sub_eq_add_neg] at he
    have ht := norm_sub_le (gradient θ z) (gradient θ z - H (z - y))
    rw [sub_sub_cancel] at ht
    change m * ‖z - y‖ ≤ ‖H (z - y)‖ at hh
    linarith only [he, hh, ht]
  obtain ⟨r, hr, hbr⟩ := Metric.eventually_nhds_iff.mp hbd
  refine tendsto_of_isolated_NewtonLineSearch_subseqLimit hg hcv hne hF ha hab hρ hp hγ hrun hη hy
    ⟨r, hr, fun z hz ⟨σ, hσ, hlim⟩ => ?_⟩
  have hzcrit := gradient_eq_zero_of_NewtonLineSearch_subseq
    hg hcv hne hF ha hab hρ hp hγ hrun hσ hlim
  have hnear : ∀ᶠ k in atTop, dist (x (σ k)) y < r :=
    hlim.eventually (Metric.isOpen_ball.mem_nhds hz)
  have hle : ∀ᶠ k in atTop, m / 2 * ‖x (σ k) - y‖ ≤ ‖gradient θ (x (σ k))‖ := by
    filter_upwards [hnear] with k hk
    obtain ⟨H, hH, _⟩ := hrun.direction (σ k)
    exact hbr hk H hH
  have h₁ : Tendsto (fun k => m / 2 * ‖x (σ k) - y‖) atTop (𝓝 (m / 2 * ‖z - y‖)) :=
    ((hlim.sub tendsto_const_nhds).norm).const_mul (m / 2)
  have hcont := continuous_gradient_dgap hF ha hab hne hcl hconv
  have h₂ := (hcont.continuousAt.tendsto.comp hlim).norm
  have he := le_of_tendsto_of_tendsto h₁ h₂ hle
  rw [hzcrit, norm_zero] at he
  apply sub_eq_zero.mp
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right he (half_pos hm)) (norm_nonneg _))

include hF ha hab in
/-- On convergence to a solution with CRCQ and the strict spectral bound, the
Newton equation eventually gives the actual safeguarded direction. Its full
trial point has a vanishing relative error. -/
theorem NewtonLineSearchRun.eventually_eq_newton_and_trial_error_le
    (hrun : NewtonLineSearchRun hg hcv F a b ρ p γ x d i)
    (hcl : IsClosed K) (hconv : Convex ℝ K) (hρ : 0 < ρ) (hp : 2 < p)
    (hy : Tendsto x atTop (𝓝 y))
    (hsol : IsVariationalInequalitySolution F 0 0 K y) (hCRCQ : IsInequalityCRCQPoint g y)
    (hμ : a + b⁻¹ * ‖fderiv ℝ F y‖ ^ 2 < μ)
    (hD : let D := fderiv ℝ F y; ((D + D.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E).IsCoerciveWith μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop,
      (∃ H ∈ gradientNewtonModels hg hcv F a b (x k), gradient θ (x k) + H (d k) = 0) ∧
      ‖x k + d k - y‖ ≤ δ * ‖x k - y‖ := by
  have hne : (K).Nonempty := ⟨y, hsol.1⟩
  have hcrit := gradient_zero_at_solution ha hab hcl hconv hsol
  obtain ⟨m, hm, hcoer⟩ := exists_eventually_coercive_gradientNewtonModels hg hcv hF ha hab hμ hD
  have happ := gradientNewtonModels_eventually_first_order hg hcv hF ha hab hsol hCRCQ
    (mul_pos hm hδ)
  have hGlim : Tendsto (fun k => ‖gradient θ (x k)‖ / m) atTop (𝓝 0) := by
    have hlim := (continuous_gradient_dgap hF ha hab hne hcl hconv).continuousAt.tendsto.comp hy
    simpa only [Function.comp_apply, hcrit, norm_zero, zero_div] using hlim.norm.div_const m
  have hlim : Tendsto (fun k => ρ * (‖gradient θ (x k)‖ / m) ^ (p - 2)) atTop (𝓝 0) := by
    have hcont := Real.continuousAt_rpow_const (0 : ℝ) (p - 2) (Or.inr (sub_nonneg.mpr hp.le))
    simpa only [Real.zero_rpow (sub_ne_zero.mpr hp.ne'), mul_zero, Function.comp_apply] using
      (hcont.tendsto.comp hGlim).const_mul ρ
  filter_upwards [hy.eventually hcoer, hy.eventually happ, hlim.eventually_lt_const hm]
    with k hco hE hsmall
  obtain ⟨H, hH, hstep⟩ := hrun.direction k
  have hpos := hco H hH
  have hinj := (show (H : E →ₗ[ℝ] E).IsCoercive from ⟨m, hm, hpos⟩).injective
  have hsur := LinearMap.injective_iff_surjective.mp hinj
  have hpass (v : E) (hv : gradient θ (x k) + H v = 0) :
      satisfiesNewtonDescent θ ρ p (x k) v := by
    have hG : gradient θ (x k) = -(H v) := eq_neg_of_add_eq_zero_left hv
    have hnorm := hpos.norm_le_norm_apply v
    have hb : ‖v‖ ≤ ‖gradient θ (x k)‖ / m := by
      rw [hG, norm_neg, le_div_iff₀ hm, mul_comm]
      exact hnorm
    have hpower := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hb (sub_nonneg.mpr hp.le)) hρ.le).trans hsmall.le
    rcases eq_or_ne v 0 with rfl | hv0
    · simp [satisfiesNewtonDescent, Real.zero_rpow (zero_lt_two.trans hp).ne']
    rw [satisfiesNewtonDescent, ← inner_gradient_left, hG, inner_neg_left, neg_neg,
      show p = (p - 2) + 2 by ring, Real.rpow_add (norm_pos_iff.mpr hv0), Real.rpow_two,
      ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hpower (sq_nonneg _)).trans (hpos v)
  have hN : gradient θ (x k) + H (d k) = 0 := by
    rcases hstep with ⟨hn, _⟩ | ⟨v, hv, ⟨_, rfl⟩ | ⟨hn, _⟩⟩
    · obtain ⟨v, hv⟩ := hsur (-gradient θ (x k))
      exact (hn ⟨v, by rw [show H v = _ from hv, add_neg_cancel]⟩).elim
    · exact hv
    · exact (hn (hpass v hv)).elim
  refine ⟨⟨H, hH, hN⟩, ?_⟩
  have hh := hpos.norm_le_norm_apply (x k + d k - y)
  have he := hE H hH
  have hG : gradient θ (x k) = -(H (d k)) := eq_neg_of_add_eq_zero_left hN
  rw [hcrit, sub_zero, hG, ← map_neg, ← map_add] at he
  have hh' : H (x k + d k - y) = -(H (-d k + (y - x k))) := by rw [← map_neg]; congr 1; abel
  change m * ‖x k + d k - y‖ ≤ ‖H (x k + d k - y)‖ at hh
  rw [hh', norm_neg] at hh
  have hle := hh.trans he
  exact le_of_mul_le_mul_left (by simpa only [mul_assoc] using hle) hm

end DGap
