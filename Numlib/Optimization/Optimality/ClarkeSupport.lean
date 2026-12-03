/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Semicontinuity.Basic
import Numlib.Optimization.Optimality.Clarke

/-!
# Attained supports and stationarity for Clarke derivatives
-/

open ConvexAnalysis Filter Metric Set
open scoped RealInnerProductSpace Topology NNReal

namespace Optimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {x d : E} {U : Set E} {L : NNReal}

/-- The Clarke directional derivative is jointly upper semicontinuous in the
base point and direction if the function is locally Lipschitz at the base. -/
theorem upperSemicontinuousAt_clarkeDerivative (hU : U ∈ 𝓝 x) (hL : LipschitzOnWith L f U) :
    UpperSemicontinuousAt (fun p : E × E => clarkeDerivative f p.1 p.2) (x, d) := by
  intro b hb
  obtain ⟨c, hc, hcb⟩ := exists_between hb
  let r := (b - c) / ((L : ℝ) + 1)
  have hr : 0 < r := div_pos (sub_pos.mpr hcb) (by positivity)
  obtain ⟨V, hVU, hV, hxV⟩ := _root_.mem_nhds_iff.mp hU
  have hbase := eventually_clarkeDerivative_le_of_lt hU hL hc
  have hdir : ∀ᶠ p : E × E in 𝓝 (x, d), p.2 ∈ ball d r :=
    (continuous_snd.tendsto (x, d)).eventually (ball_mem_nhds d hr)
  filter_upwards [(continuous_fst.tendsto (x, d)).eventually hbase,
    (continuous_fst.tendsto (x, d)).eventually (hV.mem_nhds hxV), hdir] with p hp hpV hpdir
  have hnear : U ∈ 𝓝 p.1 := mem_of_superset (hV.mem_nhds hpV) hVU
  have hbound := (lipschitzWith_clarkeDerivative hnear hL).dist_le_mul p.2 d
  rw [Real.dist_eq, dist_eq_norm] at hbound
  have hp' := mem_ball.mp hpdir
  rw [dist_eq_norm] at hp'
  have hlt := (lt_div_iff₀ (show 0 < (L : ℝ) + 1 by positivity)).mp hp'
  have hlt' : (L : ℝ) * ‖p.2 - d‖ < b - c := by
    nlinarith only [hlt, norm_nonneg (p.2 - d)]
  linarith only [hp, hlt', (le_abs_self _).trans hbound]

/-- A locally Lipschitz function has a Clarke subgradient that realizes its
directional support value in every direction. -/
theorem exists_clarkeSubgradient_support [FiniteDimensional ℝ E]
    (hU : U ∈ 𝓝 x) (hL : LipschitzOnWith L f U) (d : E) :
    ∃ v ∈ clarkeSubgradient f x, ⟪v, d⟫ = clarkeDerivative f x d := by
  have hs := hasClarkeSupport_of_lipschitzOnWith hU hL
  have hpair : Continuous (fun v : E => ⟪v, d⟫) := continuous_id.inner continuous_const
  obtain ⟨v, hv, hmax⟩ := (isCompact_clarkeSubgradient hU hL).exists_isMaxOn hs.nonempty
    hpair.continuousOn
  refine ⟨v, hv, le_antisymm (hv d) ?_⟩
  have hσ : supportFn (innerₗ E) (clarkeSubgradient f x) d ≤ ((⟪v, d⟫ : ℝ) : EReal) :=
    supportFn_le_coe_iff.mpr (fun w hw => (isMaxOn_iff.mp hmax w hw))
  rw [hs d] at hσ
  exact EReal.coe_le_coe_iff.mp hσ

/-- Clarke stationarity at an unconstrained local minimum. -/
theorem zero_mem_clarkeSubgradient_of_isLocalMin
    (hU : U ∈ 𝓝 x) (hL : LipschitzOnWith L f U) (hx : IsLocalMin f x) :
    (0 : E) ∈ clarkeSubgradient f x := by
  intro d
  rw [inner_zero_left]
  apply le_clarkeDerivative_of_eventually_base_quotient_ge hU hL
  have hpath : Continuous (fun t : ℝ => x + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hlim : Tendsto (fun t : ℝ => x + t • d) (𝓝[>] 0) (𝓝 x) := by
    have hp := (hpath.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [zero_smul, add_zero] using hp
  filter_upwards [hlim.eventually hx, (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with t ht hp
  exact div_nonneg (sub_nonneg.mpr ht) hp.le

/-- For a finite convex objective, zero in the Clarke subdifferential
is equivalent to global minimality. -/
theorem zero_mem_clarkeSubgradient_iff_isMinOn_of_convexOn [FiniteDimensional ℝ E]
    (hconv : ConvexOn ℝ univ f) :
    (0 : E) ∈ clarkeSubgradient f x ↔ IsMinOn f univ x := by
  obtain ⟨K, V, hV, hK⟩ := (hconv.locallyLipschitzOn isOpen_univ) (mem_univ x)
  rw [nhdsWithin_univ] at hV
  have hcont : Continuous f := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  refine ⟨fun h => ?_, fun h => zero_mem_clarkeSubgradient_of_isLocalMin hV hK
    (isLocalMinOn_univ_iff.mp h.isLocalMinOn)⟩
  have hs := clarkeSubgradient_subset_subdifferential hconv hcont hV hK h
  intro z _
  have hh := hs z
  change (f x : EReal) + (⟪z - x, (0 : E)⟫ : EReal) ≤ (f z : EReal) at hh
  exact EReal.coe_le_coe_iff.mp
    (by simpa only [inner_zero_right, EReal.coe_zero, add_zero] using hh)

end Optimization
