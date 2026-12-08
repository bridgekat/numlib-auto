import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The real arcsine series

On the open unit interval the arcsine is the sum of its odd powers with
nonnegative coefficients. This follows from the binomial expansion of its
derivative and its zero value at the origin.
-/

open Filter Set

namespace Real

private noncomputable def arcsinDerivativeCoeff (n : ℕ) : ℝ :=
  Ring.choose ((1 / 2 : ℝ) + n - 1) n

private theorem arcsinDerivativeCoeff_nonneg (n : ℕ) : 0 ≤ arcsinDerivativeCoeff n := by
  have hp : ∀ k : ℕ, 0 ≤ (ascPochhammer ℝ k).eval (1 / 2 : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k hk =>
      rw [ascPochhammer_succ_eval]
      exact mul_nonneg hk (by positivity)
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) n
  rw [Ring.multichoose_eq, nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have hn : 0 < (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  exact nonneg_of_mul_nonneg_right (h.symm ▸ hp n) hn

/-- The coefficient of $x^{2n+1}$ in the real arcsine expansion. -/
noncomputable def arcsinTaylorCoeff (n : ℕ) : ℝ :=
  arcsinDerivativeCoeff n / ((2 : ℝ) * n + 1)

/-- The linear coefficient of the arcsine series is one. -/
@[simp]
theorem arcsinTaylorCoeff_zero : arcsinTaylorCoeff 0 = 1 := by
  simp [arcsinTaylorCoeff, arcsinDerivativeCoeff]

/-- Every coefficient in the real arcsine series is nonnegative. -/
theorem arcsinTaylorCoeff_nonneg (n : ℕ) : 0 ≤ arcsinTaylorCoeff n :=
  div_nonneg (arcsinDerivativeCoeff_nonneg n) (by positivity)

private theorem hasSum_arcsinDerivative (t : ℝ) (ht : |t| < 1) :
    HasSum (fun n ↦ arcsinDerivativeCoeff n * (t ^ 2) ^ n) (1 / √(1 - t ^ 2)) := by
  have ht₂ : t ^ 2 < 1 := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp ht
    nlinarith only [mul_pos (sub_pos.mpr hhi) (show 0 < 1 + t by linarith)]
  have hb : t ^ 2 ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, enorm_eq_nnnorm, ← ENNReal.coe_one,
      ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one, norm_eq_abs,
      abs_of_nonneg (sq_nonneg t)]
    exact ht₂
  have h := (one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum hb
  simpa only [zero_add, ← sqrt_eq_rpow, FormalMultilinearSeries.ofScalars_apply_eq,
    arcsinDerivativeCoeff, smul_eq_mul] using h

private theorem hasDerivAt_arcsinTaylorTerm (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x ↦ arcsinTaylorCoeff n * x ^ (2 * n + 1))
      (arcsinDerivativeCoeff n * (t ^ 2) ^ n) t := by
  have h := (hasDerivAt_pow (2 * n + 1) t).const_mul (arcsinTaylorCoeff n)
  convert h using 1
  simp only [arcsinTaylorCoeff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.add_sub_cancel]
  rw [← pow_mul]
  have hn : (2 : ℝ) * n + 1 ≠ 0 := by positivity
  field_simp

/-- On $(-1,1)$ the odd Taylor series with coefficients
`Real.arcsinTaylorCoeff` sums to the real arcsine. -/
theorem hasSum_arcsinTaylor {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n ↦ arcsinTaylorCoeff n * x ^ (2 * n + 1)) (arcsin x) := by
  obtain ⟨r, hxr, hr⟩ := exists_between hx
  let s := Ioo (-r) r
  have hs₀ : 0 ∈ s := by
    have hr₀ := (abs_nonneg x).trans_lt hxr
    exact ⟨neg_lt_zero.mpr hr₀, hr₀⟩
  have hxs : x ∈ s := abs_lt.mp hxr
  let g (n : ℕ) (t : ℝ) := arcsinTaylorCoeff n * t ^ (2 * n + 1)
  let g' (n : ℕ) (t : ℝ) := arcsinDerivativeCoeff n * (t ^ 2) ^ n
  let u (n : ℕ) := g' n r
  have hru : |r| < 1 := by
    rw [abs_of_pos ((abs_nonneg x).trans_lt hxr)]
    exact hr
  have hu : Summable u := (hasSum_arcsinDerivative r hru).summable
  have hderiv (n : ℕ) (t : ℝ) (_ : t ∈ s) : HasDerivAt (g n) (g' n t) t :=
    hasDerivAt_arcsinTaylorTerm n t
  have hbound (n : ℕ) (t : ℝ) (ht : t ∈ s) : ‖g' n t‖ ≤ u n := by
    have habs : |t| < r := abs_lt.mpr ht
    have hsq : t ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg t) habs.le _
    simp only [g', u, norm_eq_abs,
      abs_of_nonneg (mul_nonneg (arcsinDerivativeCoeff_nonneg n) (pow_nonneg (sq_nonneg t) _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg t) hsq _)
      (arcsinDerivativeCoeff_nonneg n)
  have hg₀ (n : ℕ) : g n 0 = 0 := by
    simp [g]
  have hg0 : Summable (g · 0) := by
    simp only [hg₀]
    exact summable_zero
  let F (t : ℝ) := ∑' n, g n t
  have hderivF (t : ℝ) (ht : t ∈ s) : HasDerivAt F (1 / √(1 - t ^ 2)) t := by
    have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo _ _).isPreconnected
      hderiv hbound hs₀ hg0 ht
    rwa [(hasSum_arcsinDerivative t ((abs_lt.mpr ht).trans hr)).tsum_eq] at h
  have hderivA (t : ℝ) (ht : t ∈ s) : HasDerivAt arcsin (1 / √(1 - t ^ 2)) t := by
    have h := abs_lt.mp ((abs_lt.mpr ht).trans hr)
    exact hasDerivAt_arcsin h.1.ne' h.2.ne
  have hEq : s.EqOn F arcsin :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
      (fun t ht ↦ (hderivF t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hderivA t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hderivF t ht).deriv.trans (hderivA t ht).deriv.symm) hs₀
      (by simp [F, hg₀])
  have hs := summable_of_summable_hasDerivAt_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo _ _).isPreconnected hderiv hbound hs₀ hg0 hxs
  exact hEq hxs ▸ hs.hasSum

end Real
