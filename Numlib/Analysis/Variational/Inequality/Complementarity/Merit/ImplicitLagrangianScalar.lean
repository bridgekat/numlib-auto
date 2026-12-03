/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Numlib.Analysis.Variational.Inequality.Complementarity.Function

/-!
# The scalar implicit Lagrangian

The scalar regularized gap on the nonnegative ray can be expressed in terms
of a scaled natural residual. Comparing two weights identifies the zeros
and the signs of the two partial derivatives of the implicit Lagrangian.
-/

open Filter Set
open scoped Topology

namespace Complementarity.ImplicitLagrangian

variable {a b c u v : ℝ}

/-- The scalar natural residual on the nonnegative ray. -/
noncomputable def scaledResidual (c u v : ℝ) : ℝ := min u (v / c)

/-- The regularized scalar gap on the nonnegative ray. -/
noncomputable def regularizedScalar (c u v : ℝ) : ℝ :=
  (v ^ 2 - (max 0 (v - c * u)) ^ 2) / (2 * c)

/-- The scalar implicit Lagrangian is the difference of the two regularized gaps. -/
noncomputable def scalar (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  regularizedScalar a p.1 p.2 - regularizedScalar b p.1 p.2

/-- The primal partial derivative of the scalar implicit Lagrangian. -/
noncomputable def partialPrimal (a b u v : ℝ) : ℝ :=
  b * scaledResidual b u v - a * scaledResidual a u v

/-- The dual partial derivative of the scalar implicit Lagrangian. -/
noncomputable def partialDual (a b u v : ℝ) : ℝ :=
  scaledResidual a u v - scaledResidual b u v

private theorem mul_scaledResidual_eq_min (hc : 0 < c) :
    c * scaledResidual c u v = min (c * u) v := by
  unfold scaledResidual
  rcases le_total u (v / c) with h | h
  · rw [min_eq_left h, min_eq_left (by
      rw [mul_comm c u]
      exact (le_div_iff₀ hc).mp h)]
  · rw [min_eq_right h, min_eq_right (by
      rw [mul_comm c u]
      exact (div_le_iff₀ hc).mp h), mul_div_cancel₀ _ hc.ne']

private theorem mul_scaledResidual_eq_sub_max (hc : 0 < c) :
    c * scaledResidual c u v = v - max 0 (v - c * u) := by
  rw [mul_scaledResidual_eq_min hc]
  rcases le_total (c * u) v with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_zero]

private theorem max_eq_sub_mul_scaledResidual (hc : 0 < c) :
    max 0 (v - c * u) = v - c * scaledResidual c u v := by
  rw [mul_scaledResidual_eq_sub_max hc, sub_sub_cancel]

/-- The regularized scalar value is the quadratic objective at the scaled residual. -/
theorem regularizedScalar_eq_residual (hc : 0 < c) :
    regularizedScalar c u v = v * scaledResidual c u v - c / 2 * scaledResidual c u v ^ 2 := by
  rw [regularizedScalar, max_eq_sub_mul_scaledResidual hc]
  field_simp
  ring

private theorem quad_le_regularizedScalar (hc : 0 < c) {r : ℝ} (hr : r ≤ u) :
    v * r - c / 2 * r ^ 2 ≤ regularizedScalar c u v := by
  let y := scaledResidual c u v
  have hsign : (v - c * y) * (r - y) ≤ 0 := by
    rcases le_total u (v / c) with h | h
    · have hcu : c * u ≤ v := by rw [mul_comm c u]; exact (le_div_iff₀ hc).mp h
      have he : y = u := min_eq_left h
      rw [he]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcu) (sub_nonpos.mpr hr)
    · have he : y = v / c := min_eq_right h
      rw [he, mul_div_cancel₀ _ hc.ne', sub_self, zero_mul]
  have hs := mul_nonneg (show 0 ≤ c / 2 by positivity) (sq_nonneg (r - y))
  rw [regularizedScalar_eq_residual hc]
  change v * r - c / 2 * r ^ 2 ≤ v * y - c / 2 * y ^ 2
  nlinarith only [hsign, hs]

private theorem scaledResidual_eq_zero_iff (hc : 0 < c) :
    scaledResidual c u v = 0 ↔ 0 ≤ u ∧ 0 ≤ v ∧ u * v = 0 := by
  rw [scaledResidual, min_eq_iff]
  constructor
  · rintro (⟨rfl, hv⟩ | ⟨hv, hu⟩)
    · have h := (le_div_iff₀ hc).mp hv
      exact ⟨le_rfl, by simpa only [zero_mul] using h, zero_mul _⟩
    · have hv' : v = 0 := (div_eq_zero_iff.mp hv).resolve_right hc.ne'
      subst v
      exact ⟨by simpa only [zero_div] using hu, le_rfl, mul_zero _⟩
  · rintro ⟨hu, hv, hzero⟩
    rcases mul_eq_zero.mp hzero with rfl | rfl
    · exact Or.inl ⟨rfl, (le_div_iff₀ hc).mpr (by simpa only [zero_mul] using hv)⟩
    · exact Or.inr ⟨zero_div _, by simpa only [zero_div] using hu⟩

/-- The scalar implicit Lagrangian vanishes exactly at complementary pairs. -/
theorem isComplementarityFunction_scalar (ha : 0 < a) (hab : a < b) :
    IsComplementarityFunction (scalar a b) := by
  intro u v
  have hb := ha.trans hab
  constructor
  · intro h
    have hbnd := quad_le_regularizedScalar (c := a) (u := u) (v := v) ha
      (min_le_left u (v / b))
    have hval := regularizedScalar_eq_residual (c := b) (u := u) (v := v) hb
    change v * scaledResidual b u v - a / 2 * scaledResidual b u v ^ 2 ≤
      regularizedScalar a u v at hbnd
    have hzero : scaledResidual b u v = 0 := by
      by_contra hn
      have hpos := mul_pos (show 0 < (b - a) / 2 by linarith) (sq_pos_of_ne_zero hn)
      change regularizedScalar a u v - regularizedScalar b u v = 0 at h
      nlinarith only [hbnd, hval, h, hpos]
    exact (scaledResidual_eq_zero_iff hb).mp hzero
  · intro h
    have hₐ := (scaledResidual_eq_zero_iff ha).mpr h
    have hᵦ := (scaledResidual_eq_zero_iff hb).mpr h
    simp only [scalar, regularizedScalar_eq_residual ha, regularizedScalar_eq_residual hb, hₐ, hᵦ,
      mul_zero, zero_pow two_ne_zero, sub_self]

/-- The two partial derivatives vanish together exactly at a zero of the scalar merit. -/
theorem scalar_eq_zero_iff_partials_eq_zero (ha : 0 < a) (hab : a < b) :
    scalar a b (u, v) = 0 ↔ partialPrimal a b u v = 0 ∧ partialDual a b u v = 0 := by
  have hb := ha.trans hab
  rw [isComplementarityFunction_scalar ha hab, ← scaledResidual_eq_zero_iff hb]
  constructor
  · intro h
    have h' := (scaledResidual_eq_zero_iff ha).mpr ((scaledResidual_eq_zero_iff hb).mp h)
    simp [partialPrimal, partialDual, h', h]
  · rintro ⟨hp, hd⟩
    have he := sub_eq_zero.mp hd
    change b * scaledResidual b u v - a * scaledResidual a u v = 0 at hp
    rw [he, ← sub_mul] at hp
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hab.ne')

private theorem min_lt_min_fixed_iff {p q : ℝ} (hpq : p < q) :
    min u p < min u q ↔ p < u := by
  by_cases hu : u ≤ p
  · rw [min_eq_left hu, min_eq_left (hu.trans hpq.le)]
    simp [not_lt_of_ge hu]
  · have hu' : p < u := lt_of_not_ge hu
    rw [min_eq_right hu'.le]
    exact ⟨fun _ => hu', fun _ => lt_min hu' hpq⟩

private theorem div_rev_lt_of_pos (ha : 0 < a) (hab : a < b) (hv : 0 < v) :
    v / b < v / a := by
  have hb := ha.trans hab
  exact (div_lt_div_iff₀ hb ha).mpr (by nlinarith only [mul_pos hv (sub_pos.mpr hab)])

private theorem div_lt_rev_of_neg (ha : 0 < a) (hab : a < b) (hv : v < 0) :
    v / a < v / b := by
  have h := div_rev_lt_of_pos ha hab (neg_pos.mpr hv)
  rwa [neg_div, neg_div, neg_lt_neg_iff] at h

/-- The dual partial is positive precisely in the stated positive-field region. -/
theorem partialDual_pos_iff (ha : 0 < a) (hab : a < b) :
    0 < partialDual a b u v ↔ 0 < v ∧ v < b * u := by
  rw [partialDual, sub_pos, scaledResidual, scaledResidual]
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have h := min_le_min_left u (div_lt_rev_of_neg ha hab hv).le
    simp [not_lt_of_ge h, not_lt_of_ge hv.le]
  · simp
  · rw [min_lt_min_fixed_iff (div_rev_lt_of_pos ha hab hv), div_lt_iff₀ (ha.trans hab)]
    simp [hv, mul_comm]

/-- The dual partial is negative precisely in the stated negative-field region. -/
theorem partialDual_neg_iff (ha : 0 < a) (hab : a < b) :
    partialDual a b u v < 0 ↔ v < 0 ∧ v < max (a * u) (b * u) := by
  rw [partialDual, sub_neg, scaledResidual, scaledResidual]
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [min_lt_min_fixed_iff (div_lt_rev_of_neg ha hab hv), div_lt_iff₀ ha]
    by_cases hu : 0 ≤ u
    · have hₐ : v < u * a := hv.trans_le (mul_nonneg hu ha.le)
      have hᵦ : v < max (a * u) (b * u) :=
        hv.trans_le ((mul_nonneg ha.le hu).trans (le_max_left _ _))
      simp [hv, hₐ, hᵦ]
    · rw [max_eq_left (mul_le_mul_of_nonpos_right hab.le (le_of_not_ge hu)), mul_comm a u]
      simp [hv]
  · simp
  · have h := min_le_min_left u (div_rev_lt_of_pos ha hab hv).le
    simp [not_lt_of_ge h, not_lt_of_ge hv.le]

/-- The primal and dual partials have a nonnegative product. -/
theorem partialPrimal_mul_partialDual_nonneg (ha : 0 < a) (hab : a < b) :
    0 ≤ partialPrimal a b u v * partialDual a b u v := by
  have hb := ha.trans hab
  have hp : partialPrimal a b u v = min (b * u) v - min (a * u) v := by
    rw [partialPrimal, mul_scaledResidual_eq_min ha, mul_scaledResidual_eq_min hb]
  rcases lt_trichotomy (partialDual a b u v) 0 with hd | hd | hd
  · have hv := ((partialDual_neg_iff ha hab).mp hd).1
    have hnonpos : partialPrimal a b u v ≤ 0 := by
      rw [hp, sub_nonpos]
      by_cases hu : 0 ≤ u
      · rw [min_eq_right (hv.le.trans (mul_nonneg ha.le hu))]
        exact min_le_right _ _
      · exact min_le_min_right v (mul_le_mul_of_nonpos_right hab.le (le_of_not_ge hu))
    exact mul_nonneg_of_nonpos_of_nonpos hnonpos hd.le
  · rw [hd, mul_zero]
  · have ⟨hv, hbu⟩ := (partialDual_pos_iff ha hab).mp hd
    have hu : 0 ≤ u := nonneg_of_mul_nonneg_right (hv.le.trans hbu.le) hb
    rw [hp]
    exact mul_nonneg (sub_nonneg.mpr (min_le_min_right v
      (mul_le_mul_of_nonneg_right hab.le hu))) hd.le

/-- A nonnegative field value gives a nonnegative dual partial. -/
theorem partialDual_nonneg_of_dual_nonneg (ha : 0 < a) (hab : a < b) (hv : 0 ≤ v) :
    0 ≤ partialDual a b u v :=
  le_of_not_gt fun h => (not_lt_of_ge hv) ((partialDual_neg_iff ha hab).mp h).1

/-- At zero primal argument the primal partial is zero and the dual partial is nonpositive. -/
theorem partials_at_primal_zero (ha : 0 < a) (hab : a < b) (v : ℝ) :
    partialPrimal a b 0 v = 0 ∧ partialDual a b 0 v ≤ 0 := by
  refine ⟨?_, le_of_not_gt fun h => ?_⟩
  · simp only [partialPrimal, mul_scaledResidual_eq_min ha,
      mul_scaledResidual_eq_min (ha.trans hab), mul_zero, sub_self]
  · have hh := ((partialDual_pos_iff ha hab).mp h).2
    rw [mul_zero] at hh
    exact (not_lt_of_gt ((partialDual_pos_iff ha hab).mp h).1) hh

private theorem hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ => (max 0 s) ^ 2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_left ht.le, mul_zero]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds ht] with s hs
    simp [max_eq_left hs.le]
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
    have hn : ‖s‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using hs
    simp only [zero_add, max_self, zero_pow two_ne_zero, smul_zero, sub_zero]
    have hm : ‖max 0 s‖ ≤ ‖s‖ := by
      rcases le_total 0 s with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, norm_zero]
        exact norm_nonneg _
    rw [norm_pow]
    exact ((pow_le_pow_left₀ (norm_nonneg _) hm 2).trans (by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)))
  · rw [max_eq_right ht.le]
    apply ((hasDerivAt_pow 2 t).congr_deriv (by simp)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with s hs
    simp [max_eq_right hs.le]

private theorem hasFDerivAt_regularizedScalar (hc : 0 < c) :
    HasFDerivAt (fun p : ℝ × ℝ => regularizedScalar c p.1 p.2)
      (max 0 (v - c * u) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        scaledResidual c u v • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
  let p : ℝ × ℝ := (u, v)
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  let m := max 0 (v - c * u)
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ => z.2) B p := hasFDerivAt_snd
  have hfst : HasFDerivAt (fun z : ℝ × ℝ => z.1) A p := hasFDerivAt_fst
  have h₁ : HasFDerivAt (fun z : ℝ × ℝ => z.2 ^ 2) ((2 * v) • B) p := by
    have hq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * v) p.2 := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 v
    exact hq.comp_hasFDerivAt p hsnd
  have hw : HasFDerivAt (fun z : ℝ × ℝ => z.2 - c * z.1) (B - c • A) p :=
    hsnd.sub (hfst.const_mul c)
  have h₂ : HasFDerivAt (fun z : ℝ × ℝ => (max 0 (z.2 - c * z.1)) ^ 2)
      ((2 * m) • (B - c • A)) p := by
    have hq : HasDerivAt (fun t : ℝ => (max 0 t) ^ 2) (2 * m) (p.2 - c * p.1) :=
      hasDerivAt_max_zero_sq _
    exact hq.comp_hasFDerivAt p hw
  have h := (h₁.sub h₂).const_mul (2 * c)⁻¹
  change HasFDerivAt (fun z : ℝ × ℝ => (z.2 ^ 2 - (max 0 (z.2 - c * z.1)) ^ 2) / (2 * c))
    (m • A + scaledResidual c u v • B) p
  simp_rw [div_eq_inv_mul]
  convert h using 1
  apply ContinuousLinearMap.ext
  intro z
  change m * z.1 + scaledResidual c u v * z.2 =
    (2 * c)⁻¹ * ((2 * v) * z.2 - (2 * m) * (z.2 - c * z.1))
  have he : m = v - c * scaledResidual c u v := max_eq_sub_mul_scaledResidual hc
  rw [he]
  field_simp
  ring

/-- The derivative of the scalar merit has the stated primal and dual partials. -/
theorem derivative_scalar (ha : 0 < a) (hab : a < b) :
    HasFDerivAt (scalar a b)
      (partialPrimal a b u v • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialDual a b u v • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
  have hb := ha.trans hab
  have h := (hasFDerivAt_regularizedScalar (u := u) (v := v) ha).sub
    (hasFDerivAt_regularizedScalar (u := u) (v := v) hb)
  have he : (partialPrimal a b u v • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialDual a b u v • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      (max 0 (v - a * u) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        scaledResidual a u v • ContinuousLinearMap.snd ℝ ℝ ℝ) -
      (max 0 (v - b * u) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        scaledResidual b u v • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    apply ContinuousLinearMap.ext
    intro d
    change partialPrimal a b u v * d.1 + partialDual a b u v * d.2 =
      (max 0 (v - a * u) * d.1 + scaledResidual a u v * d.2) -
        (max 0 (v - b * u) * d.1 + scaledResidual b u v * d.2)
    rw [partialPrimal, partialDual, max_eq_sub_mul_scaledResidual ha,
      max_eq_sub_mul_scaledResidual hb]
    ring
  rw [he]
  exact h

/-- The primal partial is the derivative of the primal scalar slice. -/
theorem hasDerivAt_primal (ha : 0 < a) (hab : a < b) :
    HasDerivAt (fun t => scalar a b (t, v)) (partialPrimal a b u v) u := by
  have h : HasDerivAt (fun t : ℝ => (t, v)) (1, 0) u := by
    simpa only [id_eq] using (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
  have hd := (derivative_scalar (u := u) (v := v) ha hab).comp_hasDerivAt u h
  change HasDerivAt (fun t => scalar a b (t, v))
    (partialPrimal a b u v * 1 + partialDual a b u v * 0) u at hd
  simpa only [mul_one, mul_zero, add_zero] using hd

/-- The dual partial is the derivative of the dual scalar slice. -/
theorem hasDerivAt_dual (ha : 0 < a) (hab : a < b) :
    HasDerivAt (fun t => scalar a b (u, t)) (partialDual a b u v) v := by
  have h : HasDerivAt (fun t : ℝ => (u, t)) (0, 1) v := by
    simpa only [id_eq] using (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
  have hd := (derivative_scalar (u := u) (v := v) ha hab).comp_hasDerivAt v h
  change HasDerivAt (fun t => scalar a b (u, t))
    (partialPrimal a b u v * 0 + partialDual a b u v * 1) v at hd
  simpa only [mul_zero, mul_one, zero_add] using hd

/-- A zero scalar merit is equivalent to a zero derivative. -/
theorem scalar_eq_zero_iff_fderiv_eq_zero (ha : 0 < a) (hab : a < b) :
    scalar a b (u, v) = 0 ↔ fderiv ℝ (scalar a b) (u, v) = 0 := by
  rw [scalar_eq_zero_iff_partials_eq_zero ha hab, (derivative_scalar ha hab).fderiv]
  constructor
  · rintro ⟨hu, hv⟩
    simp [hu, hv]
  · intro h
    have h₁ := congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D (1, 0)) h
    have h₂ := congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D (0, 1)) h
    change partialPrimal a b u v * 1 + partialDual a b u v * 0 = 0 at h₁
    change partialPrimal a b u v * 0 + partialDual a b u v * 1 = 0 at h₂
    simpa only [mul_one, mul_zero, add_zero, zero_add] using And.intro h₁ h₂

end Complementarity.ImplicitLagrangian
