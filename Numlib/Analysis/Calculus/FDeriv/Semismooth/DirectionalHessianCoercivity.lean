/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.ClarkeChain
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Existence
import Numlib.Analysis.Calculus.FDeriv.Semismooth.DirectionalHessian

/-!
# Quadratic growth from directional generalized Hessians
-/

open Filter Metric Set Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → ℝ} {a : E}

local notation "Hessian" => E →L[ℝ] (E →L[ℝ] ℝ)

/-- Strict positivity of every directional generalized Hessian on its
approach direction gives a uniform quadratic bound on nearby Clarke
Hessians in the corresponding radial directions. -/
theorem exists_eventually_radial_clarkeHessian_lower_bound
    (h : IsSemismoothDifferentiableAt f a)
    (hpos : ∀ d : E, ‖d‖ = 1 → ∀ H ∈ directionalGeneralizedHessianWithin f univ a d, 0 < H d d) :
    ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, ∀ H ∈ clarkeJacobianWithin (fderiv ℝ f) univ x,
      c * ‖x - a‖ ^ 2 ≤ H (x - a) (x - a) := by
  let J := fderiv ℝ f
  obtain ⟨K, V, hV, hK⟩ := h.2.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨r, hr, hVr⟩ := Metric.mem_nhds_iff.mp hV
  have hKr := hK.mono hVr
  by_contra hneg
  push Not at hneg
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp only [ε]; positivity
  have hseq (k : ℕ) : ∃ x ∈ ball a (min r (ε k)), ∃ H : Hessian,
      H ∈ clarkeJacobianWithin J univ x ∧ H (x - a) (x - a) < ε k * ‖x - a‖ ^ 2 := by
    have hnear := ball_mem_nhds a (lt_min hr (hε k))
    obtain ⟨x, ⟨H, hH, hlt⟩, hx⟩ := ((hneg _ (hε k)).and_eventually hnear).exists
    exact ⟨x, hx, H, hH, hlt⟩
  choose x hx H hH hh using hseq
  have hxne (k : ℕ) : x k ≠ a := by
    intro he
    have hlt := hh k
    simp [he] at hlt
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hxlim : Tendsto x atTop (𝓝 a) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (mem_ball.mp (hx k)).le.trans (min_le_right _ _)) hεlim
  let e (k : ℕ) := x k - a
  let d (k : ℕ) := ‖e k‖⁻¹ • e k
  have he (k : ℕ) : 0 < ‖e k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hxne k))
  have hd (k : ℕ) : d k ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖‖e k‖⁻¹ • e k‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (he k).le), inv_mul_cancel₀ (he k).ne']
  have hHC (k : ℕ) : H k ∈ closedBall (0 : Hessian) K := by
    have hxr := ball_subset_ball (min_le_left _ _) (hx k)
    exact convexHull_min
      (limitingJacobianWithin_subset_closedBall isOpen_ball hxr hKr) (convex_closedBall _ _) (hH k)
  let : ProperSpace Hessian := FiniteDimensional.proper_rclike ℝ Hessian
  obtain ⟨p, hp, φ, hφ, hlim⟩ :=
    ((isCompact_sphere (0 : E) 1).prod (isCompact_closedBall (0 : Hessian) K)).tendsto_subseq
      (x := fun k ↦ (d k, H k)) (fun k ↦ ⟨hd k, hHC k⟩)
  have hlim' : Tendsto (fun k ↦ (d (φ k), H (φ k))) atTop (𝓝 p) := hlim
  have hdl : Tendsto (d ∘ φ) atTop (𝓝 p.1) :=
    ((continuous_fst : Continuous (Prod.fst : E × Hessian → E)).tendsto p).comp hlim'
  have hHl : Tendsto (H ∘ φ) atTop (𝓝 p.2) :=
    ((continuous_snd : Continuous (Prod.snd : E × Hessian → Hessian)).tendsto p).comp hlim'
  have hxl := hxlim.comp hφ.tendsto_atTop
  have hHa : p.2 ∈ clarkeJacobianWithin J univ a :=
    (upperHemicontinuousAt_clarkeJacobianWithin_of_lipschitzOnWith hV hK).mem_of_tendsto
      (isCompact_clarkeJacobianWithin_of_lipschitzOnWith hV hK).isClosed hxl
      (Eventually.of_forall (fun k ↦ hH (φ k))).frequently hHl
  have hDir : p.2 ∈ directionalGeneralizedHessianWithin f univ a p.1 := by
    exact ⟨hHa, x ∘ φ, H ∘ φ, Eventually.of_forall (fun k ↦ hxne (φ k)), hxl, hdl,
      fun k ↦ hH (φ k), hHl⟩
  have hscale (k : ℕ) : H k (d k) (d k) * ‖e k‖ ^ 2 = H k (e k) (e k) := by
    change H k (‖e k‖⁻¹ • e k) (‖e k‖⁻¹ • e k) * ‖e k‖ ^ 2 = _
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp [(he k).ne']
  have henergy (k : ℕ) : H k (d k) (d k) ≤ ε k := by
    have hb : H k (d k) (d k) * ‖e k‖ ^ 2 ≤ ε k * ‖e k‖ ^ 2 := (hscale k).trans_le (hh k).le
    exact le_of_mul_le_mul_right hb (sq_pos_of_pos (he k))
  have hcont : Continuous (fun p : E × Hessian ↦ p.2 p.1 p.1) :=
    (continuous_snd.clm_apply continuous_fst).clm_apply continuous_fst
  have hEl : Tendsto (fun k ↦ H (φ k) (d (φ k)) (d (φ k))) atTop (𝓝 (p.2 p.1 p.1)) :=
    hcont.continuousAt.tendsto.comp hlim
  have hle := le_of_tendsto_of_tendsto hEl (hεlim.comp hφ.tendsto_atTop)
    (Eventually.of_forall (fun k ↦ henergy (φ k)))
  exact (hpos p.1 (mem_sphere_zero_iff_norm.mp hp.1) p.2 hDir).not_ge hle

/-- At an SC¹ stationary point, positivity of the directional generalized
Hessian gives strong local quadratic growth of the objective. -/
theorem IsSemismoothDifferentiableAt.eventually_quadraticGrowth
    (h : IsSemismoothDifferentiableAt f a) (hgrad : fderiv ℝ f a = 0)
    (hpos : ∀ d : E, ‖d‖ = 1 → ∀ H ∈ directionalGeneralizedHessianWithin f univ a d, 0 < H d d) :
    ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, f a + c * ‖x - a‖ ^ 2 ≤ f x := by
  obtain ⟨c, hc, hbound⟩ := exists_eventually_radial_clarkeHessian_lower_bound h hpos
  obtain ⟨K, V, hV, hK⟩ := h.2.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨W, hWV, hW, haW⟩ := _root_.mem_nhds_iff.mp hV
  refine ⟨c / 4, by positivity, ?_⟩
  filter_upwards [hbound, h.eventually_secondOrder_clarke_le (U := univ)
    (show 0 < c / 4 by positivity), hW.mem_nhds haW] with x hx he hxW
  obtain ⟨H, hH⟩ := limitingJacobianWithin_nonempty_of_lipschitzOnWith
    isOpen_univ (mem_univ x) (hW.mem_nhds hxW) (hK.mono hWV)
  have hH' := limitingJacobianWithin_subset_clarkeJacobianWithin hH
  have hT := he H hH'
  rw [hgrad, zero_apply, sub_zero, Real.norm_eq_abs] at hT
  have hle := (neg_le_abs _).trans hT
  linarith only [hle, hx H hH']
