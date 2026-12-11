/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.BoundaryLayerCompatibility

/-!
# Elman, Silvester and Wathen, Chapter 6: Gaussian heat model for characteristic convection layers

This module accompanies Chapter 6 of [elman2014finite]. The integrated Gaussian profile for a
characteristic heat layer.
-/

open MeasureTheory Set
open scoped Interval

namespace ElmanSilvesterWathen.Chapter06

noncomputable section

/-- The integrated Gaussian profile for a characteristic heat layer. -/
def characteristicHeatProfile (z : ℝ) : ℝ :=
  ∫ t in 0..z, Real.exp (-(t ^ 2))

/-- Downstream heat evolution with unit advective speed. The scaled
transverse coordinate uses the usual Gaussian variance $2\epsilon x$. -/
def characteristicHeatLayer (ε x y : ℝ) : ℝ :=
  characteristicHeatProfile (y / Real.sqrt (4 * ε * x))

/-- The profile's derivative is the positive Gaussian density. -/
theorem characteristicHeatProfile_hasDerivAt (z : ℝ) :
    HasDerivAt characteristicHeatProfile (Real.exp (-(z ^ 2))) z := by
  have hc : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) :=
    Real.continuous_exp.comp ((continuous_id.pow 2).neg)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The Gaussian profile is strictly increasing, so each level has a
unique transverse location. -/
theorem characteristicHeatProfile_strictMono : StrictMono characteristicHeatProfile :=
  strictMono_of_deriv_pos fun z => (characteristicHeatProfile_hasDerivAt z).deriv ▸ Real.exp_pos _

set_option maxHeartbeats 850000 in
-- The derivative in the downstream coordinate differentiates the scale.
private theorem characteristicHeatLayer_x {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) (y : ℝ) :
    let s := Real.sqrt (4 * ε * x)
    HasDerivAt (fun z => characteristicHeatLayer ε z y)
      (Real.exp (-(y / s) ^ 2) * (-y * (4 * ε) / (2 * s ^ 3))) x := by
  let s := Real.sqrt (4 * ε * x)
  have hpos : 0 < 4 * ε * x := by positivity
  have hs : s ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsd := ((hasDerivAt_id x).const_mul (4 * ε)).sqrt (by simpa using hpos.ne')
  have hη : HasDerivAt (fun z => y / Real.sqrt (4 * ε * z))
      (-y * (4 * ε) / (2 * s ^ 3)) x := by
    convert (hasDerivAt_const x y).div hsd hs using 1
    · rfl
    · change _ = (0 * s - y * (4 * ε * 1 / (2 * s))) / s ^ 2
      field_simp [hs]
      ring
  exact (characteristicHeatProfile_hasDerivAt (y / s)).comp x hη

set_option maxHeartbeats 1000000 in
-- Both transverse derivatives are evaluated with the physical scale fixed.
private theorem characteristicHeatLayer_y {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) (y : ℝ) :
    let s := Real.sqrt (4 * ε * x)
    HasDerivAt (fun z => characteristicHeatLayer ε x z)
      (Real.exp (-(y / s) ^ 2) / s) y ∧
    HasDerivAt (fun z => deriv (characteristicHeatLayer ε x) z)
      (-2 * (y / s) * Real.exp (-(y / s) ^ 2) / s ^ 2) y := by
  let s := Real.sqrt (4 * ε * x)
  have hs : s ≠ 0 := (Real.sqrt_pos.2 (show 0 < 4 * ε * x by positivity)).ne'
  have h1 (z : ℝ) : HasDerivAt (fun t => characteristicHeatLayer ε x t)
      (Real.exp (-(z / s) ^ 2) / s) z := by
    have h := (characteristicHeatProfile_hasDerivAt (z / s)).comp z
      ((hasDerivAt_id z).div_const s)
    simpa only [characteristicHeatLayer, s, Function.comp_def, id_eq, div_eq_mul_inv, one_mul]
      using h
  refine ⟨h1 y, ?_⟩
  have hfun : deriv (characteristicHeatLayer ε x) = fun z => Real.exp (-(z / s) ^ 2) / s :=
    funext fun z => (h1 z).deriv
  rw [hfun]
  have h := ((((hasDerivAt_id y).div_const s).pow 2).neg.exp).div_const s
  convert h using 1
  · rfl
  · change _ = Real.exp (-(y / s) ^ 2) * (-(2 * (y / s) ^ (2 - 1) * (1 / s))) / s
    norm_num
    field_simp [hs]
    ring

/-- The characteristic Gaussian layer solves the downstream heat
equation obtained by retaining transverse diffusion. -/
theorem characteristicHeatLayer_equation {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) (y : ℝ) :
    deriv (fun z => characteristicHeatLayer ε z y) x =
      ε * deriv (deriv (characteristicHeatLayer ε x)) y := by
  rw [(characteristicHeatLayer_x hε hx y).deriv, (characteristicHeatLayer_y hε hx y).2.deriv]
  have hs : Real.sqrt (4 * ε * x) ≠ 0 :=
    (Real.sqrt_pos.2 (show 0 < 4 * ε * x by positivity)).ne'
  field_simp [hs]
  ring

/-- **Examples 6.1.2–6.1.3** of [elman2014finite]. In the downstream heat
model, the wall strip up to any fixed profile level has an exact
square-root diffusion width. -/
theorem characteristicHeatLayer_levelStrip {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) (r : ℝ) :
    {y : ℝ | 0 ≤ y ∧ characteristicHeatLayer ε x y ≤ characteristicHeatProfile r} =
      Icc 0 (r * Real.sqrt (4 * x) * Real.sqrt ε) := by
  have hs : 0 < Real.sqrt (4 * ε * x) := Real.sqrt_pos.2 (by positivity)
  have he : Real.sqrt (4 * ε * x) = Real.sqrt (4 * x) * Real.sqrt ε := by
    rw [show 4 * ε * x = (4 * x) * ε by ring, Real.sqrt_mul (by positivity)]
  ext y
  change (0 ≤ y ∧ characteristicHeatProfile (y / Real.sqrt (4 * ε * x)) ≤
    characteristicHeatProfile r) ↔ 0 ≤ y ∧ y ≤ r * Real.sqrt (4 * x) * Real.sqrt ε
  rw [characteristicHeatProfile_strictMono.le_iff_le, div_le_iff₀ hs, he, mul_assoc]

end
end ElmanSilvesterWathen.Chapter06
