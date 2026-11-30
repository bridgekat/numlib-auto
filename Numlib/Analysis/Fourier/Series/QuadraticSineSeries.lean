/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Fourier.Series.SineBasis
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Half-range sine expansion of a quadratic

The function $2x(\pi-x)/\pi^2$ on $[0,\pi]$ has sine coefficients
$16/(\pi^3 k^3)$ for odd positive $k$ and zero coefficients for even $k$.
The expansion converges in the norm of continuous functions.
-/

open MeasureTheory Set
open scoped Real

noncomputable section

private def quadratic (x : ℝ) : ℝ := 2 * (x * (π - x)) / π ^ 2

private def quadraticMap : C(Icc (0 : ℝ) π, ℝ) :=
  ⟨fun x => quadratic x, by unfold quadratic; fun_prop⟩

/-- The coefficient at frequency $n+1$ of the quadratic half-range sine series. -/
def quadraticSineCoefficient (n : ℕ) : ℝ :=
  if Odd (n + 1) then (16 / π ^ 3) / ((n + 1 : ℕ) : ℝ) ^ 3 else 0

/-- Every coefficient of the quadratic sine series is nonnegative. -/
theorem quadraticSineCoefficient_nonneg (n : ℕ) : 0 ≤ quadraticSineCoefficient n := by
  unfold quadraticSineCoefficient
  split_ifs <;> positivity

/-- The quadratic sine coefficients are summable by comparison with a cubic series. -/
theorem quadraticSineCoefficient_summable : Summable quadraticSineCoefficient := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
  have hs : Summable (fun n : ℕ => (16 / π ^ 3) / ((n + 1 : ℕ) : ℝ) ^ 3) := by
    exact (h.mul_left (16 / π ^ 3)).congr fun n => by ring
  refine Summable.of_nonneg_of_le quadraticSineCoefficient_nonneg (fun n => ?_) hs
  unfold quadraticSineCoefficient
  split_ifs
  · exact le_rfl
  · positivity

private theorem integral_quadratic_mul_sin (k : ℕ) (hk : k ≠ 0) :
    (∫ x in (0 : ℝ)..π, quadratic x * Real.sin ((k : ℝ) * x)) =
      4 * (1 - (-1 : ℝ) ^ k) / (π ^ 2 * (k : ℝ) ^ 3) := by
  let a : ℝ := k
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr hk
  let F (x : ℝ) := (2 / π ^ 2) *
    (-(x * (π - x)) * Real.cos (a * x) / a +
      (π - 2 * x) * Real.sin (a * x) / a ^ 2 - 2 * Real.cos (a * x) / a ^ 3)
  have hF (x : ℝ) : HasDerivAt F (quadratic x * Real.sin (a * x)) x := by
    have hX := hasDerivAt_id x
    have hT := hX.const_mul a
    have hcos := hT.cos
    have hsin := hT.sin
    have hp := (hX.mul (hX.const_sub π)).neg
    have hq := (hX.const_mul 2).const_sub π
    convert (((hp.mul hcos).div_const a).add ((hq.mul hsin).div_const (a ^ 2)) |>.sub
      ((hcos.const_mul 2).div_const (a ^ 3))).const_mul (2 / π ^ 2) using 1
    · ext y
      simp only [F, Pi.neg_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id_eq, neg_mul]
    · simp only [id_eq, neg_mul, Pi.mul_apply, Pi.neg_apply]
      unfold quadratic
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)]
  · simp only [F, a, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, mul_zero, Real.sin_zero,
      Real.cos_zero, sub_self, neg_zero, zero_div, zero_add, zero_mul, mul_one, zero_sub]
    field_simp
    ring
  · unfold quadratic
    exact (by fun_prop : Continuous (fun x : ℝ =>
      2 * (x * (π - x)) / π ^ 2 * Real.sin ((k : ℝ) * x))).intervalIntegrable _ _

private theorem halfRange_isOpenPosMeasure : halfRangeMeasure.IsOpenPosMeasure := by
  constructor
  intro U hU hUne
  obtain ⟨s, hs, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x, hx⟩ := hUne
  have hxcl : (x : ℝ) ∈ closure (Ioo (0 : ℝ) π) := by
    rw [closure_Ioo Real.pi_pos.ne]
    exact x.property
  obtain ⟨y, hys, hy⟩ := mem_closure_iff.mp hxcl s hs hx
  have hpos : 0 < (volume : Measure ℝ) (s ∩ Ioo 0 π) :=
    (hs.inter isOpen_Ioo).measure_pos volume ⟨y, hys, hy⟩
  have hsub : s ∩ Ioo (0 : ℝ) π ⊆ Subtype.val '' ((Subtype.val : Icc (0 : ℝ) π → ℝ) ⁻¹' s) :=
    fun x hx => ⟨⟨x, Ioo_subset_Icc_self hx.2⟩, hx.1, rfl⟩
  rw [halfRangeMeasure, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  exact (hpos.trans_le (measure_mono hsub)).ne'

private theorem quadratic_sinBasis_repr (n : ℕ) :
    sinBasis.repr (ContinuousMap.toLp 2 halfRangeMeasure ℝ quadraticMap) n *
      Real.sqrt (2 / π) = quadraticSineCoefficient n := by
  let k : ℕ := n + 1
  have hn : sinBasis n = sinLp n := congrFun coe_sinBasis n
  rw [HilbertBasis.repr_apply_apply, hn, sinLp, ContinuousMap.inner_toLp]
  change (∫ x : Icc (0 : ℝ) π, quadraticMap x * sinFun n x ∂halfRangeMeasure) *
    Real.sqrt (2 / π) = _
  have hI : (∫ x : Icc (0 : ℝ) π, quadraticMap x * sinFun n x ∂halfRangeMeasure) =
      Real.sqrt (2 / π) * (∫ x in (0 : ℝ)..π, quadratic x * Real.sin ((k : ℝ) * x)) := by
    rw [← integral_halfRangeMeasure, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [sinFun_apply]
    change quadratic x * (Real.sqrt (2 / π) * Real.sin ((↑n + 1) * x)) = _
    simp only [k, Nat.cast_add, Nat.cast_one]
    ring
  rw [hI, integral_quadratic_mul_sin k (by omega)]
  rw [mul_comm (Real.sqrt (2 / π)), mul_assoc, Real.mul_self_sqrt (by positivity : 0 ≤ 2 / π)]
  by_cases h : Odd k
  · simp only [quadraticSineCoefficient, show Odd (n + 1) from h, ite_true, h.neg_one_pow, k]
    field_simp
    ring
  · have he : Even k := Nat.not_odd_iff_even.mp h
    simp [quadraticSineCoefficient, show ¬ Odd (n + 1) from h, he.neg_one_pow]

/-- The half-range sine series of the quadratic $2x(\pi-x)/\pi^2$
sums to the quadratic at every point of $[0,\pi]$. The index $n$
represents frequency $n+1$. -/
theorem hasSum_quadratic_sine_series (x : ℝ) (hx : x ∈ Icc 0 π) :
    HasSum (fun n : ℕ => quadraticSineCoefficient n *
      Real.sin (((n + 1 : ℕ) : ℝ) * x)) (2 * (x * (π - x)) / π ^ 2) := by
  let : halfRangeMeasure.IsOpenPosMeasure := halfRange_isOpenPosMeasure
  let T := ContinuousMap.toLp (E := ℝ) 2 halfRangeMeasure ℝ
  let f (n : ℕ) : C(Icc (0 : ℝ) π, ℝ) := quadraticSineCoefficient n • sinMap n
  have hf : Summable f := by
    refine quadraticSineCoefficient_summable.of_norm_bounded fun n => ?_
    have hsin : ‖sinMap n‖ ≤ 1 :=
      (ContinuousMap.norm_le _ zero_le_one).mpr fun x => by
        simpa only [sinMap_apply, Real.norm_eq_abs] using Real.abs_sin_le_one (((n : ℝ) + 1) * x)
    rw [show f n = quadraticSineCoefficient n • sinMap n from rfl, norm_smul,
      Real.norm_of_nonneg (quadraticSineCoefficient_nonneg n)]
    exact mul_le_of_le_one_right (quadraticSineCoefficient_nonneg n) hsin
  have he (n : ℕ) : sinBasis.repr (T quadraticMap) n • sinBasis n = T (f n) := by
    rw [congrFun coe_sinBasis n, sinLp_eq_smul, smul_smul, quadratic_sinBasis_repr]
    exact (T.map_smul (quadraticSineCoefficient n) (sinMap n)).symm
  have hL : HasSum (T ∘ f) (T quadraticMap) := by
    rw [show (T ∘ f) = _ from funext fun n => (he n).symm]
    exact sinBasis.hasSum_repr (T quadraticMap)
  have hC : HasSum f quadraticMap := ContinuousMap.hasSum_of_hasSum_Lp hf hL
  have hx' := (ContinuousMap.evalCLM ℝ ⟨x, hx⟩).hasSum hC
  convert hx' using 1
  · ext n
    simp only [ContinuousMap.evalCLM_apply, f, ContinuousMap.smul_apply, smul_eq_mul,
      sinMap_apply, Nat.cast_add, Nat.cast_one]
  · rfl

end
