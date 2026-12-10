/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Asymptotics.Ring
import Numlib.Analysis.Calculus.FDeriv.Smoothing.PlusModel

/-!
# Positive-part smoothing by a density

This file formalizes the construction and properties in §11.8.2 of
[facchinei2003finite].
-/

open Filter MeasureTheory Set Smoothing
open scoped Asymptotics Topology

namespace FacchineiPang.Chapter11

/-- Equation (11.8.25) in [facchinei2003finite]. The absolute first moment
of a nonnegative density is finite. -/
abbrev equation_11_8_25 (ρ : ℝ → ℝ) : Prop :=
  Integrable (fun t => |t| * ρ t)

/-- The two integral formulas for the smoothed positive part in
[facchinei2003finite], Equation (11.8.26) and the preceding display. -/
theorem equation_11_8_26 (ρ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    plus ρ ε x = ε⁻¹ * (∫ t : ℝ, max (x - t) 0 * ρ (t / ε)) ∧
      plus ρ ε x = ∫ t in Iic (x / ε), (x - ε * t) * ρ t :=
  ⟨plus_eq_scaledIntegral hε x, plus_eq_setIntegral hε x⟩

variable {ρ : ℝ → ℝ} (hρ : IsPlusSmoothingDensity ρ)

include hρ

/-- Proposition 11.8.10(a) in [facchinei2003finite]. Integrable densities
give a continuously differentiable nonexpansive smoothing. A continuous
density gives the stated second derivative and twice continuous differentiability. -/
theorem proposition_11_8_10_a {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (plus ρ ε) ∧
      (∀ x, HasDerivAt (plus ρ ε) (∫ t in Iic (x / ε), ρ t) x ∧
        deriv (plus ρ ε) x ∈ Icc (0 : ℝ) 1) ∧
      LipschitzWith 1 (plus ρ ε) ∧
      (Continuous ρ → ContDiff ℝ 2 (plus ρ ε) ∧
        ∀ x, HasDerivAt (deriv (plus ρ ε)) (ε⁻¹ * ρ (x / ε)) x) := by
  refine ⟨contDiff_one_plus hρ hε, fun x => ?_, lipschitzWith_plus hρ hε, fun hc =>
    ⟨contDiff_two_plus hρ hc hε, hasDerivAt_deriv_plus hρ hc hε⟩⟩
  rw [(hasDerivAt_plus hρ hε x).deriv]
  exact ⟨hasDerivAt_plus hρ hε x, densityCDF_mem_Icc hρ (x / ε)⟩

/-- Proposition 11.8.10(b) in [facchinei2003finite], with the same two
asymmetric constants as in the text. -/
theorem proposition_11_8_10_b {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    -max (∫ t : ℝ, t * ρ t) 0 * ε ≤ plus ρ ε x - max x 0 ∧
      plus ρ ε x - max x 0 ≤ (∫ t in Iic 0, |t| * ρ t) * ε :=
  plus_error_bounds hρ hε.le x

/-- Proposition 11.8.10(c) in [facchinei2003finite]. The parameter error
can be chosen proportional to the absolute first moment. -/
theorem proposition_11_8_10_c (a : ℝ) :
    ∃ δ > (0 : ℝ), ∃ εbar > (0 : ℝ), ∃ Δ : ℝ → ℝ,
      (∀ ε ∈ Ioc 0 εbar, 0 ≤ Δ ε) ∧ Δ =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ => ε) ∧
      ∀ x ε : ℝ, |x - a| ≤ δ → 0 < ε → ε ≤ εbar →
        |plus ρ ε x + deriv (plus ρ ε) x * (a - x) - max a 0| ≤ Δ ε := by
  let δ : ℝ := if a = 0 then 1 else |a| / 2
  have hδ : 0 < δ := by
    by_cases ha : a = 0
    · simp [δ, ha]
    · simp [δ, ha]
  refine ⟨δ, hδ, 1, one_pos, fun ε => (3 * absoluteMean ρ) * ε, ?_,
    Asymptotics.isBigO_const_mul_self _ _ _, ?_⟩
  · exact fun ε hε => mul_nonneg (mul_nonneg (by norm_num) (absoluteMean_nonneg hρ)) hε.1.le
  · intro x ε hx hε _
    have hlocal : a = 0 ∨ |x - a| ≤ |a| / 2 := by
      by_cases ha : a = 0
      · exact Or.inl ha
      · exact Or.inr (by simpa [δ, ha] using hx)
    exact (abs_linearized_plus_error_le hρ hε hlocal).trans_eq (by ring)

/-- The quadratic smoothing assertion in Proposition 11.8.10(c) of
[facchinei2003finite], expressed with the smoothing and model definitions
of §11.8. -/
theorem proposition_11_8_10_c_quadratic (a : ℝ) :
    IsSmoothingOn (plus ρ) (fun x => max x 0) (Ici 0) univ ∧
      HasQuadraticSmoothingModelAt (plus ρ) (fun x => max x 0) (Ici 0) univ a :=
  ⟨isSmoothingOn_plus hρ, hasQuadraticSmoothingModelAt_plus hρ a⟩

/-- Proposition 11.8.10(d) in [facchinei2003finite]. -/
theorem proposition_11_8_10_d (ε : ℝ) :
    Monotone (plus ρ ε) ∧ ConvexOn ℝ univ (plus ρ ε) :=
  ⟨monotone_plus hρ ε, convexOn_plus hρ ε⟩

/-- Proposition 11.8.10(e) in [facchinei2003finite]. -/
theorem proposition_11_8_10_e (hpos : ∀ t, 0 < ρ t) {ε : ℝ} (hε : 0 < ε) :
    (StrictMono (plus ρ ε) ∧ StrictConvexOn ℝ univ (plus ρ ε)) ∧
      ∀ x, deriv (plus ρ ε) x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨strictMono_and_strictConvexOn_plus hρ hpos hε, fun x => ?_⟩
  rw [(hasDerivAt_plus hρ hε x).deriv]
  exact densityCDF_mem_Ioo hρ hpos (x / ε)

/-- Proposition 11.8.10(f) in [facchinei2003finite]. The derivative
converges to zero at negative limiting arguments. -/
theorem proposition_11_8_10_f {ε u : ℕ → ℝ} {a : ℝ} (hε : ∀ k, 0 < ε k)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 a)) :
    (0 < a → Tendsto (fun k => deriv (plus ρ (ε k)) (u k)) atTop (𝓝 1)) ∧
      (a < 0 → Tendsto (fun k => deriv (plus ρ (ε k)) (u k)) atTop (𝓝 0)) :=
  ⟨tendsto_deriv_plus_of_pos hρ hε hε0 hu, tendsto_deriv_plus_of_neg hρ hε hε0 hu⟩

/-- Equation (11.8.27) in [facchinei2003finite]. The smoothing satisfies
the positive-part difference identity for even densities. -/
theorem equation_11_8_27 (hEven : Function.Even ρ) (ε x : ℝ) :
    x = plus ρ ε x - plus ρ ε (-x) :=
  (plus_sub_plus_neg hρ hEven ε x).symm

end FacchineiPang.Chapter11
