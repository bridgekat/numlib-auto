/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Numlib.Analysis.InnerProductSpace.Monotonicity

/-!
# Derivative criteria for monotonicity

For differentiable vector fields on open convex sets, monotonicity and strong monotonicity
are characterized by bounds on the quadratic forms of the derivative. Positive definiteness
implies strict monotonicity. The forms are defined without a symmetry assumption.
-/

open Set Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : Set V} {F : V → V}

private theorem hasDerivAt_pairing_along_line {x v : V} {t : ℝ}
    (hF : DifferentiableAt ℝ F (x + t • v)) :
    HasDerivAt (fun s : ℝ => inner ℝ (F (x + s • v)) v)
      (inner ℝ (fderiv ℝ F (x + t • v) v) v) t := by
  have hz : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  let L : V →L[ℝ] ℝ := innerSL ℝ v
  have hL (w : V) : L w = inner ℝ w v := real_inner_comm w v
  have h := L.hasFDerivAt.comp_hasDerivAt t (hF.hasFDerivAt.comp_hasDerivAt t hz)
  change HasDerivAt (fun s => L (F (x + s • v))) (L (fderiv ℝ F (x + t • v) v)) t at h
  simp only [hL] at h
  exact h

private theorem exists_fderiv_pairing_eq (ho : IsOpen U) (hc : Convex ℝ U)
    (hF : DifferentiableOn ℝ F U) {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ z ∈ U, inner ℝ (fderiv ℝ F z (x - y)) (x - y) =
      inner ℝ (F x - F y) (x - y) := by
  let v := x - y
  let z (t : ℝ) := y + t • v
  have hz : MapsTo z (Icc 0 1) U := fun _ ht => hc.add_smul_sub_mem hy hx ht
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (fun s => inner ℝ (F (z s)) v) (inner ℝ (fderiv ℝ F (z t) v) v) t :=
    hasDerivAt_pairing_along_line (hF.differentiableAt (ho.mem_nhds (hz ht)))
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope _ _ (zero_lt_one' ℝ)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  refine ⟨z t, hz (Ioo_subset_Icc_self ht), ?_⟩
  rw [show z 1 = x by simp [z, v], show z 0 = y by simp [z], sub_zero, div_one,
    ← inner_sub_left] at heq
  exact heq

private theorem fderiv_pairing_lower_bound (ho : IsOpen U) (hF : DifferentiableOn ℝ F U)
    {c : ℝ} (hb : ∀ x ∈ U, ∀ y ∈ U, c * ‖x - y‖ ^ 2 ≤ inner ℝ (F x - F y) (x - y))
    {x : V} (hx : x ∈ U) (v : V) :
    c * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ F x v) v := by
  let z (t : ℝ) := x + t • v
  have hz0 : z 0 = x := by simp [z]
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hzlim : Tendsto z (𝓝 (0 : ℝ)) (𝓝 x) := hz0 ▸ hz.continuousAt.tendsto
  have hD : HasDerivAt (fun t => inner ℝ (F (z t)) v)
      (inner ℝ (fderiv ℝ F x v) v) 0 := by
    simpa only [zero_smul, add_zero, z] using hasDerivAt_pairing_along_line (v := v) (t := 0)
      (by simpa only [zero_smul, add_zero] using hF.differentiableAt (ho.mem_nhds hx))
  apply ge_of_tendsto hD.tendsto_slope_zero_right
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (hzlim.mono_left nhdsWithin_le_nhds).eventually (ho.mem_nhds hx)] with t ht hzU
  have ht0 : 0 < t := ht
  have hdiff : z t - x = t • v := by simp only [z, add_sub_cancel_left]
  have h := hb (z t) hzU x hx
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow, real_inner_smul_right,
    inner_sub_left] at h
  have h' := (mul_le_mul_iff_right₀ ht0).1 (show
    t * (t * (c * ‖v‖ ^ 2)) ≤ t * (inner ℝ (F (z t)) v - inner ℝ (F x) v) by
      rw [show t * (t * (c * ‖v‖ ^ 2)) = c * (t ^ 2 * ‖v‖ ^ 2) by ring]
      exact h)
  simpa only [zero_add, hz0, smul_eq_mul, le_inv_mul_iff₀ ht0] using h'

/-- Monotonicity of a differentiable field on an open convex set is equivalent to
nonnegativity of its derivative's quadratic form at every point of the set. -/
theorem isMonotoneOperatorOn_iff_fderiv_nonneg (ho : IsOpen U) (hc : Convex ℝ U)
    (hF : DifferentiableOn ℝ F U) :
    IsMonotoneOperatorOn F U ↔ ∀ x ∈ U, ∀ v : V, 0 ≤ inner ℝ (fderiv ℝ F x v) v := by
  rw [isMonotoneOperatorOn_iff]
  exact ⟨fun h x hx v => by
    simpa only [zero_mul] using fderiv_pairing_lower_bound ho hF (c := 0)
      (fun x hx y hy => by simpa only [zero_mul] using h hx hy) hx v,
    fun h x hx y hy => by
      obtain ⟨z, hz, hEq⟩ := exists_fderiv_pairing_eq ho hc hF hx hy
      exact hEq ▸ h z hz (x - y)⟩

/-- Pointwise positive definiteness of every derivative quadratic form implies
strict monotonicity on the open convex domain. -/
theorem isStrictlyMonotoneOn_of_fderiv_pos (ho : IsOpen U) (hc : Convex ℝ U)
    (hF : DifferentiableOn ℝ F U)
    (h : ∀ x ∈ U, ∀ v : V, v ≠ 0 → 0 < inner ℝ (fderiv ℝ F x v) v) :
    IsStrictlyMonotoneOn F U := by
  intro x hx y hy hxy
  obtain ⟨z, hz, he⟩ := exists_fderiv_pairing_eq ho hc hF hx hy
  exact he ▸ h z hz (x - y) (sub_ne_zero.mpr hxy)

/-- Strong monotonicity on an open convex set is equivalent to a uniform positive lower
bound on the derivative quadratic forms. -/
theorem isStronglyMonotoneOn_iff_fderiv_lower_bound (ho : IsOpen U) (hc : Convex ℝ U)
    (hF : DifferentiableOn ℝ F U) :
    IsStronglyMonotoneOn F U ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, ∀ v : V, c * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ F x v) v := by
  simp only [IsStronglyMonotoneOn, IsPowerMonotoneOn, Real.rpow_two,
    show (1 : ℝ) < 2 by norm_num, true_and]
  constructor
  · rintro ⟨c, hc', h⟩
    exact ⟨c, hc', fun x hx v => fderiv_pairing_lower_bound ho hF (fun _ hy _ hz => h hy hz) hx v⟩
  · rintro ⟨c, hc', h⟩
    refine ⟨c, hc', fun x hx y hy => ?_⟩
    obtain ⟨z, hz, he⟩ := exists_fderiv_pairing_eq ho hc hF hx hy
    exact he ▸ h z hz (x - y)
