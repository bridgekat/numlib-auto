/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter04.Section02
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# MINRES residual tolerances on two spectral intervals

Section 4.2.4 of [elman2014finite] gives a Chebyshev residual bound on two
intervals of equal length. The logarithmic budget counts pairs of steps.
The same bound applies at the next odd step by residual minimization.
These estimates apply to the iterates of Algorithm 4.1 by its residual
minimization theorem.

## Deviations from the source

* **Equation (4.55)** (correction). If the inner endpoints satisfy
  $b\asymp\sqrt{\delta}$ and $c\asymp\delta$ and the outer endpoint product
  is bounded above and away from zero, the gap in the per-pair factor is
  of order $\delta^{3/4}$. The sufficient pair budget has order at most
  $\delta^{-3/4}\log(2/\varepsilon)$, up to rounding.
-/

open Matrix
open scoped Matrix

namespace ElmanSilvesterWathen.Chapter04

/-- The square root of the ratio of the inner and outer endpoint products. -/
noncomputable def minresIntervalGap (a b c d : ℝ) : ℝ :=
  Real.sqrt (b * c / (a * d))

private theorem minresIntervalGap_pos_lt_one {a b c d : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hcd : c < d) :
    0 < minresIntervalGap a b c d ∧ minresIntervalGap a b c d < 1 := by
  have had : 0 < a * d := mul_pos (hb.trans hba) (hc.trans hcd)
  have hp : b * c < a * d :=
    (mul_lt_mul_of_pos_right hba hc).trans
      (mul_lt_mul_of_pos_left hcd (hb.trans hba))
  exact ⟨Real.sqrt_pos.mpr (div_pos (mul_pos hb hc) had),
    (Real.sqrt_lt' zero_lt_one).2 (by simpa using (div_lt_one had).2 hp)⟩

private theorem interval_contraction_eq {a b c d : ℝ} (hbc : 0 ≤ b * c) (had : 0 < a * d) :
    (Real.sqrt (a * d) - Real.sqrt (b * c)) /
        (Real.sqrt (a * d) + Real.sqrt (b * c)) =
      (1 - minresIntervalGap a b c d) / (1 + minresIntervalGap a b c d) := by
  have hA : 0 < Real.sqrt (a * d) := Real.sqrt_pos.mpr had
  have hsum : 0 < Real.sqrt (a * d) + Real.sqrt (b * c) :=
    add_pos_of_pos_of_nonneg hA (Real.sqrt_nonneg _)
  unfold minresIntervalGap
  rw [Real.sqrt_div hbc]
  field_simp [hA.ne', hsum.ne']

/-- The real threshold on the number of MINRES pairs from (4.54). -/
noncomputable def minresLogPairThreshold (s ε : ℝ) : ℝ :=
  Real.log (2 / ε) / Real.log ((1 + s) / (1 - s))

/-- The natural ceiling of the logarithmic pair threshold for fixed intervals. -/
noncomputable def minresIntervalPairBudget (a b c d ε : ℝ) : ℕ :=
  ⌈minresLogPairThreshold (minresIntervalGap a b c d) ε⌉₊

/-- The logarithmic threshold is equivalent to the tolerance for the
geometric upper bound in (4.54). -/
theorem minres_logPairThreshold_iff {s ε : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hε : 0 < ε) (k : ℕ) :
    minresLogPairThreshold s ε ≤ k ↔ 2 * ((1 - s) / (1 + s)) ^ k ≤ ε := by
  let q := (1 + s) / (1 - s)
  have hq : 1 < q := (one_lt_div (sub_pos.mpr hs₁)).2 (by linarith)
  change Real.log (2 / ε) / Real.log q ≤ (k : ℝ) ↔ _
  rw [div_le_iff₀ (Real.log_pos hq), ← Real.log_pow,
    Real.log_le_log_iff (by positivity) (pow_pos (zero_lt_one.trans hq) k)]
  rw [show (1 - s) / (1 + s) = q⁻¹ by rw [inv_div], inv_pow, ← div_eq_mul_inv]
  rw [div_le_iff₀ (pow_pos (zero_lt_one.trans hq) k), div_le_iff₀ hε, mul_comm ε]

private theorem log_ratio_ge_twice_gap {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) :
    2 * s ≤ Real.log ((1 + s) / (1 - s)) := by
  have h := Real.sum_range_le_log_div hs hs₁ 1
  simp at h
  linarith only [h]

private theorem gap_lower_le_threshold_upper {g s ε : ℝ} (hg : 0 < g)
    (hgs : g ≤ s) (hs₁ : s < 1) (hε : 0 < ε) (hε₂ : ε ≤ 2) :
    minresLogPairThreshold s ε ≤ Real.log (2 / ε) / (2 * g) := by
  unfold minresLogPairThreshold
  have hlog : 2 * g ≤ Real.log ((1 + s) / (1 - s)) :=
    (mul_le_mul_of_nonneg_left hgs (by norm_num)).trans
      (log_ratio_ge_twice_gap (hg.le.trans hgs) hs₁)
  exact div_le_div_of_nonneg_left (Real.log_nonneg ((one_le_div hε).2 hε₂))
    (by positivity) hlog

private theorem sqrt_sqrt_mul {δ : ℝ} (hδ : 0 < δ) :
    Real.sqrt (Real.sqrt δ * δ) = δ ^ (3 / 4 : ℝ) := by
  calc
    Real.sqrt (Real.sqrt δ * δ) = Real.sqrt (δ ^ (1 / 2 + 1 : ℝ)) := by
      rw [Real.rpow_add hδ, Real.rpow_one, ← Real.sqrt_eq_rpow]
    _ = δ ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le]
      norm_num

private theorem minres_intervalGap_lower {a b c d δ A B C : ℝ}
    (hδ : 0 < δ) (had : 0 < a * d) (hA : a * d ≤ A) (hB₀ : 0 < B) (hC₀ : 0 < C)
    (hB : B * Real.sqrt δ ≤ b) (hC : C * δ ≤ c) :
    Real.sqrt (B * C / A) * δ ^ (3 / 4 : ℝ) ≤ minresIntervalGap a b c d := by
  have hA₀ := had.trans_le hA
  have hb : 0 ≤ b := (by positivity : 0 ≤ B * Real.sqrt δ).trans hB
  have hc : 0 ≤ c := (by positivity : 0 ≤ C * δ).trans hC
  have hprod : (B * C) * (Real.sqrt δ * δ) ≤ b * c := by
    rw [show (B * C) * (Real.sqrt δ * δ) = (B * Real.sqrt δ) * (C * δ) by ring]
    exact mul_le_mul hB hC (by positivity) hb
  have h : (B * C / A) * (Real.sqrt δ * δ) ≤ b * c / (a * d) := by
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hprod hA₀.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hb hc) had hA)
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by positivity : 0 ≤ B * C / A), sqrt_sqrt_mul hδ] at hs
  exact hs

/-- Lower and upper endpoint comparisons give the $\delta^{3/4}$ scale
of the gap parameter, with explicit constants. Bounding $ad$ suffices for
the outer endpoints. -/
theorem minres_intervalGap_comparable {a b c d δ A₀ A₁ B₀ B₁ C₀ C₁ : ℝ}
    (hδ : 0 < δ) (hA₀ : 0 < A₀) (hA : A₀ ≤ a * d ∧ a * d ≤ A₁)
    (hB₀ : 0 < B₀) (hC₀ : 0 < C₀)
    (hB : B₀ * Real.sqrt δ ≤ b ∧ b ≤ B₁ * Real.sqrt δ)
    (hC : C₀ * δ ≤ c ∧ c ≤ C₁ * δ) :
    Real.sqrt (B₀ * C₀ / A₁) * δ ^ (3 / 4 : ℝ) ≤ minresIntervalGap a b c d ∧
      minresIntervalGap a b c d ≤ Real.sqrt (B₁ * C₁ / A₀) * δ ^ (3 / 4 : ℝ) := by
  have had : 0 < a * d := hA₀.trans_le hA.1
  have hb : 0 < b := (mul_pos hB₀ (Real.sqrt_pos.mpr hδ)).trans_le hB.1
  have hc : 0 < c := (mul_pos hC₀ hδ).trans_le hC.1
  have hbu : b * c ≤ (B₁ * C₁) * (Real.sqrt δ * δ) := by
    rw [show (B₁ * C₁) * (Real.sqrt δ * δ) = (B₁ * Real.sqrt δ) * (C₁ * δ) by ring]
    exact mul_le_mul hB.2 hC.2 hc.le (hb.le.trans hB.2)
  have hhi : b * c / (a * d) ≤ (B₁ * C₁ / A₀) * (Real.sqrt δ * δ) := by
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_left (mul_nonneg hb.le hc.le) hA₀ hA.1).trans
      (div_le_div_of_nonneg_right hbu hA₀.le)
  have hB₁ : 0 ≤ B₁ := nonneg_of_mul_nonneg_left (hb.le.trans hB.2) (Real.sqrt_pos.mpr hδ)
  have hC₁ : 0 ≤ C₁ := nonneg_of_mul_nonneg_left (hc.le.trans hC.2) hδ
  have hhi' := Real.sqrt_le_sqrt hhi
  rw [Real.sqrt_mul (by positivity : 0 ≤ B₁ * C₁ / A₀), sqrt_sqrt_mul hδ] at hhi'
  exact ⟨minres_intervalGap_lower hδ had hA.2 hB₀ hC₀ hB.1 hC.1, hhi'⟩

/-- **Equation (4.54)** of [elman2014finite]. Explicit two-sided
$\delta^{3/4}$ bounds for the gap from one of the per-pair geometric factor. -/
theorem minres_contractionGap_comparable {a b c d δ A₀ A₁ B₀ B₁ C₀ C₁ : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hcd : c < d)
    (hδ : 0 < δ) (hA₀ : 0 < A₀) (hA : A₀ ≤ a * d ∧ a * d ≤ A₁)
    (hB₀ : 0 < B₀) (hC₀ : 0 < C₀)
    (hB : B₀ * Real.sqrt δ ≤ b ∧ b ≤ B₁ * Real.sqrt δ)
    (hC : C₀ * δ ≤ c ∧ c ≤ C₁ * δ) :
    let ρ := (Real.sqrt (a * d) - Real.sqrt (b * c)) /
      (Real.sqrt (a * d) + Real.sqrt (b * c))
    Real.sqrt (B₀ * C₀ / A₁) * δ ^ (3 / 4 : ℝ) ≤ 1 - ρ ∧
      1 - ρ ≤ 2 * Real.sqrt (B₁ * C₁ / A₀) * δ ^ (3 / 4 : ℝ) := by
  dsimp only
  rw [interval_contraction_eq (mul_nonneg hb.le hc.le) (hA₀.trans_le hA.1)]
  let s := minresIntervalGap a b c d
  change _ ≤ 1 - (1 - s) / (1 + s) ∧ 1 - (1 - s) / (1 + s) ≤ _
  obtain ⟨hs, hs₁⟩ := minresIntervalGap_pos_lt_one hb hba hc hcd
  have hspos : 0 < 1 + s := by positivity
  have hgap : 1 - (1 - s) / (1 + s) = 2 * s / (1 + s) := by
    field_simp [hspos.ne']
    ring
  have hlo : s ≤ 2 * s / (1 + s) := by
    refine (le_div_iff₀ hspos).2 ?_
    nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs₁.le)]
  have hhi : 2 * s / (1 + s) ≤ 2 * s := div_le_self (by positivity) (by linarith)
  obtain ⟨hl, hu⟩ := minres_intervalGap_comparable hδ hA₀ hA hB₀ hC₀ hB hC
  rw [hgap, mul_assoc]
  exact ⟨hl.trans hlo, hhi.trans (mul_le_mul_of_nonneg_left hu (by norm_num))⟩

/-- The logarithmic cutoff for the geometric majorant has two-sided
$\delta^{-3/4}\log(2/\varepsilon)$ bounds for sufficiently small endpoint
gaps. The bounds describe this cutoff for the interval estimate. -/
theorem minres_logPairThreshold_comparable {a b c d δ ε A₀ A₁ B₀ B₁ C₀ C₁ : ℝ}
    (hδ : 0 < δ) (hA₀ : 0 < A₀) (hA : A₀ ≤ a * d ∧ a * d ≤ A₁)
    (hB₀ : 0 < B₀) (hC₀ : 0 < C₀)
    (hB : B₀ * Real.sqrt δ ≤ b ∧ b ≤ B₁ * Real.sqrt δ)
    (hC : C₀ * δ ≤ c ∧ c ≤ C₁ * δ)
    (hε : 0 < ε) (hε₂ : ε ≤ 2)
    (hsmall : Real.sqrt (B₁ * C₁ / A₀) * δ ^ (3 / 4 : ℝ) ≤ 1 / 2) :
    Real.log (2 / ε) / (4 * (Real.sqrt (B₁ * C₁ / A₀) * δ ^ (3 / 4 : ℝ))) ≤
      minresLogPairThreshold (minresIntervalGap a b c d) ε ∧
    minresLogPairThreshold (minresIntervalGap a b c d) ε ≤
      Real.log (2 / ε) / (2 * (Real.sqrt (B₀ * C₀ / A₁) * δ ^ (3 / 4 : ℝ))) := by
  let s := minresIntervalGap a b c d
  obtain ⟨hl, hu⟩ := minres_intervalGap_comparable hδ hA₀ hA hB₀ hC₀ hB hC
  have hA₁ := hA₀.trans_le (hA.1.trans hA.2)
  have hl₀ : 0 < Real.sqrt (B₀ * C₀ / A₁) * δ ^ (3 / 4 : ℝ) := by positivity
  have hs : 0 < s := hl₀.trans_le hl
  have hsHalf : s ≤ 1 / 2 := hu.trans hsmall
  have hs₁ : s < 1 := hsHalf.trans_lt (by norm_num)
  refine ⟨?_, gap_lower_le_threshold_upper hl₀ hl hs₁ hε hε₂⟩
  have hlog : 1 / 2 * Real.log ((1 + s) / (1 - s)) ≤ s / (1 - s ^ 2) := by
    simpa only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_one] using
      Real.log_div_le_sum_range_add hs.le hs₁ 0
  have hsq := mul_le_mul_of_nonneg_left hsHalf hs.le
  have hd : 0 < 1 - s ^ 2 := by nlinarith only [hsq, hsHalf]
  have hdiv : s / (1 - s ^ 2) ≤ 2 * s := by
    apply (div_le_iff₀ hd).2
    have hh : 0 ≤ 2 * (1 - s ^ 2) - 1 := by nlinarith only [hsq, hsHalf]
    nlinarith only [mul_nonneg hs.le hh]
  have hlog' : Real.log ((1 + s) / (1 - s)) ≤ 4 * s := by
    linarith only [hlog.trans hdiv]
  change _ ≤ Real.log (2 / ε) / Real.log ((1 + s) / (1 - s))
  exact div_le_div_of_nonneg_left (Real.log_nonneg ((one_le_div hε).2 hε₂))
    (lt_of_lt_of_le (by positivity : 0 < 2 * s) (log_ratio_ge_twice_gap hs.le hs₁))
    (hlog'.trans (mul_le_mul_of_nonneg_left hu (by norm_num)))

section WeightedResidual

variable {i : Type*} [Fintype i] [DecidableEq i]

local notation "L" => Matrix.toEuclideanLin

/-- Residual norms are nonincreasing as the weighted MINRES search space
grows. In particular the next odd step inherits the even-step bound. -/
theorem stokesMinRes_residual_antitone {K M : Matrix i i ℝ} (hM : M.PosDef)
    {rhs x₀ x y : EuclideanSpace ℝ i} {j k : ℕ} (hjk : j ≤ k)
    (hx : preconditionedStokesMinRes K hM rhs x₀ j x)
    (hy : preconditionedStokesMinRes K hM rhs x₀ k y) :
    energyNorm (L M) (L M⁻¹ (rhs - L K y)) ≤ energyNorm (L M) (L M⁻¹ (rhs - L K x)) := by
  have hx' := (preconditionedStokesMinRes_iff K hM rhs x₀ j x).1 hx
  have hy' := (preconditionedStokesMinRes_iff K hM rhs x₀ k y).1 hy
  exact hy'.2 x (Krylov.subspace_mono _ _ hjk hx'.1)

/-- A step with degree budget at least $2k$ meets the relative weighted
residual tolerance whenever $k$ clears the logarithmic pair threshold.
The estimate includes consistent singular systems and a zero initial residual. -/
theorem stokesMinRes_le_of_logPairThreshold {K M : Matrix i i ℝ}
    (hK : K.IsHermitian) (hM : M.PosDef) {a b c d ε : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hcd : c < d) (hlen : a - b = d - c)
    (hspec : ∀ μ ∈ pencilSpectrum K M, μ ≠ 0 → μ ∈ Set.Icc (-a) (-b) ∪ Set.Icc c d)
    (hε : 0 < ε) {k j : ℕ} (hk : minresLogPairThreshold (minresIntervalGap a b c d) ε ≤ k)
    (hkj : 2 * k ≤ j) {rhs x₀ x : EuclideanSpace ℝ i}
    (hcons : 0 ∈ pencilSpectrum K M → ∃ y, L K y = rhs)
    (hx : preconditionedStokesMinRes K hM rhs x₀ j x) :
    energyNorm (L M) (L M⁻¹ (rhs - L K x)) ≤
      ε * energyNorm (L M) (L M⁻¹ (rhs - L K x₀)) := by
  obtain ⟨hs, hs₁⟩ := minresIntervalGap_pos_lt_one hb hba hc hcd
  let s := minresIntervalGap a b c d
  let ρ := (1 - s) / (1 + s)
  have hρ : 0 ≤ ρ := div_nonneg (sub_nonneg.mpr hs₁.le) (by positivity)
  have htol : 2 * ρ ^ k ≤ ε := (minres_logPairThreshold_iff hs hs₁ hε k).1 hk
  have hrate : 2 * ρ ^ k / (1 + ρ ^ (2 * k)) ≤ ε :=
    (div_le_self (by positivity) (le_add_of_nonneg_right (pow_nonneg hρ _))).trans htol
  have hbound := stokesMinRes_twoInterval_exactBound hK hM hb hba hc hcd hlen hspec hkj hcons hx
  dsimp only at hbound
  rw [interval_contraction_eq (mul_nonneg hb.le hc.le) (mul_pos (hb.trans hba) (hc.trans hcd))]
    at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right hrate (energyNorm_nonneg _ _))

/-- Fixed spectral endpoints yield one budget for all matrix dimensions and
all initial data subject to the spectral enclosure and consistency. -/
theorem stokesMinRes_fixedIntervalBudget {K M : Matrix i i ℝ}
    (hK : K.IsHermitian) (hM : M.PosDef) {a b c d ε : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hcd : c < d) (hlen : a - b = d - c)
    (hspec : ∀ μ ∈ pencilSpectrum K M, μ ≠ 0 → μ ∈ Set.Icc (-a) (-b) ∪ Set.Icc c d)
    (hε : 0 < ε) {j : ℕ} (hj : 2 * minresIntervalPairBudget a b c d ε ≤ j)
    {rhs x₀ x : EuclideanSpace ℝ i}
    (hcons : 0 ∈ pencilSpectrum K M → ∃ y, L K y = rhs)
    (hx : preconditionedStokesMinRes K hM rhs x₀ j x) :
    energyNorm (L M) (L M⁻¹ (rhs - L K x)) ≤
      ε * energyNorm (L M) (L M⁻¹ (rhs - L K x₀)) :=
  stokesMinRes_le_of_logPairThreshold hK hM hb hba hc hcd hlen hspec hε
    (Nat.le_ceil _) hj hcons hx

/-- **Equation (4.55)** of [elman2014finite], corrected. If
$A_1\ge ad$, $b\ge B_0\sqrt{\delta}$ and $c\ge C_0\delta$, one may
take the ceiling of $\log(2/\varepsilon)/(2\sqrt{B_0 C_0/A_1}\,\delta^{3/4})$
pairs. The ceiling adds at most one pair. With the companion two-sided
gap comparison, this identifies the corrected sufficient iteration scale. -/
theorem stokesMinRes_iterationScaling {K M : Matrix i i ℝ}
    (hK : K.IsHermitian) (hM : M.PosDef) {a b c d δ ε A₁ B₀ C₀ : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hcd : c < d) (hlen : a - b = d - c)
    (hspec : ∀ μ ∈ pencilSpectrum K M, μ ≠ 0 → μ ∈ Set.Icc (-a) (-b) ∪ Set.Icc c d)
    (hδ : 0 < δ) (hA : a * d ≤ A₁) (hB : B₀ * Real.sqrt δ ≤ b) (hC : C₀ * δ ≤ c)
    (hB₀ : 0 < B₀) (hC₀ : 0 < C₀) (hε : 0 < ε) (hε₂ : ε ≤ 2)
    {rhs x₀ : EuclideanSpace ℝ i} (hcons : 0 ∈ pencilSpectrum K M → ∃ y, L K y = rhs) :
    let z := Real.log (2 / ε) / (2 * (Real.sqrt (B₀ * C₀ / A₁) * δ ^ (3 / 4 : ℝ)))
    let k := ⌈z⌉₊
    (k : ℝ) ≤ z + 1 ∧
      ∀ {j : ℕ} {x : EuclideanSpace ℝ i}, 2 * k ≤ j →
        preconditionedStokesMinRes K hM rhs x₀ j x →
        energyNorm (L M) (L M⁻¹ (rhs - L K x)) ≤
          ε * energyNorm (L M) (L M⁻¹ (rhs - L K x₀)) := by
  intro z k
  have had : 0 < a * d := mul_pos (hb.trans hba) (hc.trans hcd)
  have hA₁ := had.trans_le hA
  have hg := minres_intervalGap_lower hδ had hA hB₀ hC₀ hB hC
  have hg₀ : 0 < Real.sqrt (B₀ * C₀ / A₁) * δ ^ (3 / 4 : ℝ) := by positivity
  have hs := (minresIntervalGap_pos_lt_one hb hba hc hcd).2
  have hz : 0 ≤ z := div_nonneg (Real.log_nonneg ((one_le_div hε).2 hε₂)) (by positivity)
  refine ⟨(Nat.ceil_lt_add_one hz).le, fun hj hx => ?_⟩
  exact stokesMinRes_le_of_logPairThreshold hK hM hb hba hc hcd hlen hspec hε
    ((gap_lower_le_threshold_upper hg₀ hg hs hε hε₂).trans (Nat.le_ceil z)) hj hcons hx

end WeightedResidual

end ElmanSilvesterWathen.Chapter04
