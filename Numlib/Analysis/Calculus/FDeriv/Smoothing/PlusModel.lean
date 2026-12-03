/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Asymptotics.Ring
import Numlib.Analysis.Calculus.FDeriv.Smoothing.Basic
import Numlib.Analysis.Calculus.FDeriv.Smoothing.PlusTail

/-!
# Scale dependence and quadratic model for the positive-part smoothing
-/

open Filter MeasureTheory Set
open scoped Asymptotics Topology

namespace Smoothing

variable {ρ : ℝ → ℝ}

/-- At zero scale the smoothing is the scalar positive part. -/
theorem plus_zero (hρ : IsPlusSmoothingDensity ρ) (x : ℝ) :
    plus ρ 0 x = max x 0 := by
  simp only [plus, zero_mul, sub_zero, integral_const_mul, hρ.mass, mul_one]

/-- The absolute first moment gives an explicit Lipschitz bound in the scale
variable. The Lipschitz constant in the argument is one. -/
theorem abs_plus_sub_plus_le (hρ : IsPlusSmoothingDensity ρ) (ε η x y : ℝ) :
    |plus ρ ε x - plus ρ η y| ≤ |x - y| + |ε - η| * absoluteMean ρ := by
  rw [plus, plus, ← integral_sub (hρ.integrable_plus ε x) (hρ.integrable_plus η y)]
  have h := norm_integral_le_integral_norm (μ := volume) (fun t : ℝ =>
    max (x - ε * t) 0 * ρ t - max (y - η * t) 0 * ρ t)
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [← mul_one |x - y|, ← hρ.mass, absoluteMean,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hρ.integrable.const_mul _) (hρ.firstMoment.const_mul _)]
  refine integral_mono ((hρ.integrable_plus ε x).sub (hρ.integrable_plus η y)).norm
    ((hρ.integrable.const_mul _).add (hρ.firstMoment.const_mul _)) fun t => ?_
  simp only [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hρ.nonneg t)]
  rw [← mul_assoc |ε - η|, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hρ.nonneg t)
  have he : x - ε * t - (y - η * t) = (x - y) - (ε - η) * t := by ring
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [he, ← abs_mul]
  exact abs_sub _ _

/-- The smoothing is jointly continuous in scale and argument, including
at the zero scale. -/
theorem continuous_plus (hρ : IsPlusSmoothingDensity ρ) :
    Continuous (fun p : ℝ × ℝ => plus ρ p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have h : Continuous (fun q : ℝ × ℝ =>
      |q.2 - p.2| + |q.1 - p.1| * absoluteMean ρ) := by fun_prop
  have ht : Tendsto (fun q : ℝ × ℝ => |q.2 - p.2| + |q.1 - p.1| * absoluteMean ρ)
      (𝓝 p) (𝓝 (0 : ℝ)) := by
    exact (by
      have hp := h.continuousAt (x := p)
      simpa only [sub_self, abs_zero, zero_mul, add_zero] using hp.tendsto)
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg) ?_ ht)
  exact Eventually.of_forall fun q => by
    rw [Real.dist_eq]
    exact abs_plus_sub_plus_le hρ q.1 p.1 q.2 p.2

/-- The density construction is a smoothing family of the positive part. -/
theorem isSmoothingOn_plus (hρ : IsPlusSmoothingDensity ρ) :
    IsSmoothingOn (plus ρ) (fun x => max x 0) (Ici 0) univ := by
  refine ⟨mem_Ici.mpr le_rfl, ?_, fun {ε} hε hne =>
    (contDiff_one_plus hρ (lt_of_le_of_ne hε hne.symm)).contDiffOn,
    (continuous_plus hρ).continuousOn, fun x _ => plus_zero hρ x⟩
  refine ⟨fun k : ℕ => 1 / ((k : ℝ) + 1), ?_, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  intro k
  have h : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
  exact ⟨h.le, h.ne'⟩

/-- The density construction gives a quadratic smoothing model at every
point, with a zero coefficient on the point error also possible. -/
theorem hasQuadraticSmoothingModelAt_plus (hρ : IsPlusSmoothingDensity ρ) (a : ℝ) :
    HasQuadraticSmoothingModelAt (plus ρ) (fun x => max x 0) (Ici 0) univ a := by
  let δ : ℝ := if a = 0 then 1 else |a| / 2
  have hδ : 0 < δ := by
    by_cases ha : a = 0
    · simp [δ, ha]
    · simp [δ, ha]
  let C : ℝ := 4 * absoluteMean ρ
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (absoluteMean_nonneg hρ)
  refine ⟨1, one_pos, fun t => C * |t|, fun t => mul_nonneg hC (abs_nonneg t), ?_,
    Metric.closedBall a δ, Metric.closedBall_mem_nhds _ hδ, subset_univ _, ?_⟩
  · exact Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (abs_nonneg t))])
  · intro x hx ε hε hne
    have hεpos : 0 < ε := lt_of_le_of_ne hε hne.symm
    have hlocal : a = 0 ∨ |x - a| ≤ |a| / 2 := by
      by_cases ha : a = 0
      · exact Or.inl ha
      · exact Or.inr (by simpa [Metric.mem_closedBall, Real.dist_eq, δ, ha] using hx)
    have hlin := abs_linearized_plus_error_le hρ hεpos hlocal
    have happ := abs_plus_sub_plus_le hρ 0 ε x x
    rw [plus_zero hρ, sub_self, abs_zero, zero_add, zero_sub, abs_neg, abs_of_pos hεpos] at happ
    rw [(hasDerivAt_plus hρ hεpos x).hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_of_pos hεpos, one_mul]
    rw [← (hasDerivAt_plus hρ hεpos x).deriv]
    rw [show max x 0 + (a - x) * deriv (plus ρ ε) x - max a 0 =
      (max x 0 - plus ρ ε x) + (plus ρ ε x + deriv (plus ρ ε) x * (a - x) - max a 0)
      by ring]
    exact (abs_add_le _ _).trans (by
      dsimp [C]
      nlinarith only [hlin, happ, sq_nonneg |x - a|])

/-- Even densities preserve the difference identity for the scalar positive
part. -/
theorem plus_sub_plus_neg (hρ : IsPlusSmoothingDensity ρ) (hEven : Function.Even ρ)
    (ε x : ℝ) : plus ρ ε x - plus ρ ε (-x) = x := by
  have reflect (g : ℝ → ℝ) : (∫ t, g (-t)) = ∫ t, g t := by
    simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] using
      Measure.integral_comp_mul_left g (-1)
  have hmean : (∫ t, t * ρ t) = 0 := by
    have h := reflect (fun t => t * ρ t)
    simp only [(show ∀ t, ρ (-t) = ρ t from hEven), neg_mul, integral_neg] at h
    linarith only [h]
  have hneg : plus ρ ε (-x) = ∫ t, max (-(x - ε * t)) 0 * ρ t := by
    unfold plus
    rw [← reflect (fun t => max (-x - ε * t) 0 * ρ t)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change max (-x - ε * -t) 0 * ρ (-t) = max (-(x - ε * t)) 0 * ρ t
    rw [hEven t, show -x - ε * -t = -(x - ε * t) by ring]
  rw [plus, hneg]
  have hi : Integrable (fun t => max (-(x - ε * t)) 0 * ρ t) := by
    convert hρ.integrable_plus (-ε) (-x) using 1
    ext t
    congr 2
    ring
  rw [← integral_sub (hρ.integrable_plus ε x) hi]
  calc
    _ = ∫ t, x * ρ t - ε * (t * ρ t) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      have h : max (x - ε * t) 0 - max (-(x - ε * t)) 0 = x - ε * t := by
        rcases le_total 0 (x - ε * t) with ht | ht
        · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), sub_zero]
        · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_sub, neg_neg]
      change max (x - ε * t) 0 * ρ t - max (-(x - ε * t)) 0 * ρ t = x * ρ t - ε * (t * ρ t)
      rw [← sub_mul, h]
      ring
    _ = x := by
      rw [integral_sub (hρ.integrable.const_mul x) (hρ.integrable_mul_id.const_mul ε),
        integral_const_mul, integral_const_mul, hρ.mass, hmean, mul_one, mul_zero, sub_zero]

end Smoothing
