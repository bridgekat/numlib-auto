/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PlaneSlopeBlowup
import Numlib.Analysis.Analytic.RadialFactor

/-!
# Simple tangents of analytic plane curves
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

/-- The homogeneous Taylor term of degree `m`, evaluated at the normalized
slope direction in the chosen chart. -/
def planeAnalyticTangent (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ)
    (m : ℕ) (vertical : Bool) (s : ℝ) : ℝ :=
  p m (fun _ ↦ planeSlopeAxes vertical (1, s))

/-- An accumulating punctured semianalytic germ carried by a real analytic
plane equation admits an analytic arc when all real tangent roots in the
normalized slope charts are simple. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_analytic_simple_tangents
    {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S) (hcl : (0, 0) ∈ closure S)
    (hmiss : (0, 0) ∉ S) {f : ℝ × ℝ → ℝ} {p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ}
    {m : ℕ} (hf : HasFPowerSeriesAt f p (0, 0))
    (horder : ∀ n < m, ∀ x : ℝ × ℝ, p n (fun _ ↦ x) = 0)
    (hzero : ∀ᶠ y in 𝓝[S] ((0, 0) : ℝ × ℝ), f y = 0)
    (hsimple : ∀ (vertical : Bool) (s : ℝ), |s| ≤ 1 → planeAnalyticTangent p m vertical s = 0 →
      deriv (planeAnalyticTangent p m vertical) s ≠ 0) :
    HasAnalyticArcWithinAt S (0, 0) := by
  obtain ⟨vertical, s, hs, hscl⟩ := exists_mem_closure_planeSlopeLift_of_mem_closure hcl hmiss
  obtain ⟨r, hr⟩ := hf
  let A := planeSlopeAxes vertical ⁻¹' S
  have hAxes := analyticOnNhd_planeSlopeAxes vertical
  have ha : IsSemianalytic A := hS.preimage hAxes
  have hzeroAxes : planeSlopeAxes vertical (0, 0) = (0, 0) := by cases vertical <;> rfl
  have hlim : Tendsto (planeSlopeAxes vertical) (𝓝[A] ((0, 0) : ℝ × ℝ)) (𝓝[S] (0, 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, self_mem_nhdsWithin⟩
    have hc := (hAxes (0, 0) (mem_univ _)).continuousAt.tendsto
    rw [hzeroAxes] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  let v (t : ℝ) := planeSlopeAxes vertical (1, t)
  have hv₀ : AnalyticAt ℝ (fun t : ℝ ↦ ((1 : ℝ), t)) s := analyticAt_const.prod analyticAt_id
  have hv : AnalyticAt ℝ v s := (hAxes (1, s) (mem_univ _)).fun_comp_of_eq hv₀ rfl
  obtain ⟨H, hH, hfactor, hlead⟩ :=
    p.exists_analytic_radial_factor_of_diagonal_zero hr.radius_pos m horder hv
  have heq : f =ᶠ[𝓝 ((0, 0) : ℝ × ℝ)] p.sum := by
    filter_upwards [eball_mem_nhds ((0, 0) : ℝ × ℝ) hr.r_pos] with x hx
    have he := hr.sum hx
    change f ((0 : ℝ × ℝ) + x) = p.sum x at he
    simpa only [zero_add] using he
  have hv₂ : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ v z.2) (0, s) :=
    hv.fun_comp_of_eq analyticAt_snd rfl
  have hradial : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ z.1 • v z.2) (0, s) :=
    analyticAt_fst.smul hv₂
  have hradialLim : Tendsto (fun z : ℝ × ℝ ↦ z.1 • v z.2) (𝓝 (0, s)) (𝓝 (0, 0)) := by
    change Tendsto (fun z : ℝ × ℝ ↦ z.1 • v z.2) (𝓝 (0, s)) (𝓝 (0 : ℝ × ℝ))
    simpa only [zero_smul] using hradial.continuousAt.tendsto
  have hchart (z : ℝ × ℝ) : z.1 • v z.2 = planeSlopeAxes vertical (planeSlopeBlowup z) := by
    cases vertical <;> simp [v, planeSlopeAxes, planeSlopeBlowup, Prod.smul_mk, smul_eq_mul]
  have hfactor' : ∀ᶠ z in 𝓝 ((0, s) : ℝ × ℝ),
      f (planeSlopeAxes vertical (planeSlopeBlowup z)) = z.1 ^ m * H z := by
    filter_upwards [hradialLim.eventually heq, hfactor] with z hz hfact
    rw [← hchart, hz, hfact, smul_eq_mul]
  have hlead' : (fun t ↦ H (0, t)) = planeAnalyticTangent p m vertical := funext hlead
  have hsimple' : H (0, s) = 0 → deriv (fun t ↦ H (0, t)) s ≠ 0 := by
    have hlead₀ : H (0, s) = planeAnalyticTangent p m vertical s := hlead s
    rw [hlead₀, hlead']
    exact hsimple vertical s hs
  have hArc := ha.hasAnalyticArcWithinAt_of_slope_factor hscl (hlim.eventually hzero)
    m hfactor' hH hsimple'
  rw [← hzeroAxes]
  exact hArc.mapsTo hAxes (fun y hy ↦ hy.1)

end RealAnalyticGeometry
