/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Elman, Silvester and Wathen, Chapter 8: Derivative scaling in the Blasius similarity model

The transverse coordinate at distance $x$ from the leading edge is $y/\sqrt{\nu x}$. The scale
appears in each transverse derivative and also in the arclength element when integrating over a
scaled interval. This material accompanies Chapter 8 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter08

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

/-- The thickness scale for the Blasius similarity coordinate. -/
def blasiusLayerScale (ν x : ℝ) : ℝ := Real.sqrt (ν * x)

/-- Streamwise velocity represented by a profile in the transverse similarity coordinate. -/
def blasiusSimilarityHorizontal (g : ℝ → ℝ) (ν x y : ℝ) : ℝ :=
  g ((blasiusLayerScale ν x)⁻¹ * y)

/-- After transverse rescaling by $\sqrt\nu$, the streamwise dependence
at fixed rescaled height is independent of viscosity. -/
theorem blasiusSimilarityHorizontal_rescaled {g : ℝ → ℝ} {ν : ℝ}
    (hν : 0 < ν) (x y : ℝ) :
    blasiusSimilarityHorizontal g ν x (Real.sqrt ν * y) =
      blasiusSimilarityHorizontal g 1 x y := by
  unfold blasiusSimilarityHorizontal blasiusLayerScale
  rw [Real.sqrt_mul hν.le, one_mul, mul_inv_rev]
  have hs : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.2 hν).ne'
  congr 1
  calc
    _ = (Real.sqrt x)⁻¹ * ((Real.sqrt ν)⁻¹ * Real.sqrt ν) * y := by ring
    _ = _ := by rw [inv_mul_cancel₀ hs, mul_one]

/-- The model's partial derivatives in the streamwise coordinate, evaluated
at heights rescaled by $\sqrt\nu$, are independent of viscosity. -/
theorem iteratedDeriv_streamwise_blasiusSimilarityHorizontal_rescaled
    {g : ℝ → ℝ} {ν : ℝ} (hν : 0 < ν) (n : ℕ) (x y : ℝ) :
    iteratedDeriv n (fun t => blasiusSimilarityHorizontal g ν t (Real.sqrt ν * y)) x =
      iteratedDeriv n (fun t => blasiusSimilarityHorizontal g 1 t y) x :=
  congrArg (fun f => iteratedDeriv n f x)
    (funext fun t => blasiusSimilarityHorizontal_rescaled hν t y)

/-- Each transverse derivative in the similarity model introduces one inverse thickness factor. -/
theorem iteratedDeriv_blasiusSimilarityHorizontal {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ n g) (ν x y : ℝ) :
    iteratedDeriv n (blasiusSimilarityHorizontal g ν x) y =
      (blasiusLayerScale ν x)⁻¹ ^ n *
        iteratedDeriv n g ((blasiusLayerScale ν x)⁻¹ * y) := by
  change iteratedDeriv n (fun t => g ((blasiusLayerScale ν x)⁻¹ * t)) y = _
  exact congrFun (iteratedDeriv_comp_const_mul hg (blasiusLayerScale ν x)⁻¹) y

/-- The squared transverse derivative integrates over a scaled band with
one thickness factor from arclength and inverse factors from differentiation. -/
theorem integral_sq_iteratedDeriv_blasiusSimilarityHorizontal {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ n g) {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) (a b : ℝ) :
    let s := blasiusLayerScale ν x
    (∫ y in s * a..s * b, (iteratedDeriv n (blasiusSimilarityHorizontal g ν x) y) ^ 2) =
      (s⁻¹ ^ n) ^ 2 * s * ∫ η in a..b, (iteratedDeriv n g η) ^ 2 := by
  let s := blasiusLayerScale ν x
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hν hx)
  let f : ℝ → ℝ := fun η => (iteratedDeriv n g η) ^ 2
  have he (y : ℝ) : (iteratedDeriv n (blasiusSimilarityHorizontal g ν x) y) ^ 2 =
      (s⁻¹ ^ n) ^ 2 * f (s⁻¹ * y) := by
    rw [iteratedDeriv_blasiusSimilarityHorizontal hg, mul_pow]
  change (∫ y in s * a..s * b, (iteratedDeriv n (blasiusSimilarityHorizontal g ν x) y) ^ 2) =
    (s⁻¹ ^ n) ^ 2 * s * ∫ η in a..b, f η
  simp only [he, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_left f (inv_ne_zero hs.ne')]
  simp only [inv_inv, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, smul_eq_mul]

/-- **Remark 8.7** of [elman2014finite], Blasius similarity model.
The squared third transverse derivative integrated over the layer has
viscosity exponent $-5/2$ at fixed distance from the leading edge. -/
theorem integral_sq_thirdDeriv_blasiusSimilarityHorizontal {g : ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) (a b : ℝ) :
    let s := blasiusLayerScale ν x
    (∫ y in s * a..s * b, (iteratedDeriv 3 (blasiusSimilarityHorizontal g ν x) y) ^ 2) =
      (ν * x) ^ (-(5 / 2) : ℝ) * ∫ η in a..b, (iteratedDeriv 3 g η) ^ 2 := by
  dsimp only
  rw [integral_sq_iteratedDeriv_blasiusSimilarityHorizontal hg hν hx a b]
  let s := blasiusLayerScale ν x
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hν hx)
  change (s⁻¹ ^ 3) ^ 2 * s * (∫ η in a..b, (iteratedDeriv 3 g η) ^ 2) = _
  congr 1
  calc
    _ = (s ^ 5)⁻¹ := by field_simp [hs.ne']
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hs.le]
      dsimp [s, blasiusLayerScale]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hν.le hx.le)]
      norm_num

/-- A nonzero normalized third derivative on the chosen similarity interval
forces the transverse squared $L^2$ norm there to diverge as viscosity vanishes. -/
theorem tendsto_thirdDeriv_blasiusSimilarityHorizontal_layerEnergy {g : ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) {x a b : ℝ} (hx : 0 < x)
    (hprofile : 0 < ∫ η in a..b, (iteratedDeriv 3 g η) ^ 2) :
    Tendsto (fun ν : ℝ =>
      ∫ y in blasiusLayerScale ν x * a..blasiusLayerScale ν x * b,
        (iteratedDeriv 3 (blasiusSimilarityHorizontal g ν x) y) ^ 2) (𝓝[>] 0) atTop := by
  let A := ∫ η in a..b, (iteratedDeriv 3 g η) ^ 2
  have hA : 0 < x ^ (-(5 / 2) : ℝ) * A := by positivity
  have h := Tendsto.atTop_mul_const hA
    (tendsto_rpow_neg_nhdsGT_zero (show (-(5 / 2) : ℝ) < 0 by norm_num))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  change 0 < ν at hν
  rw [integral_sq_thirdDeriv_blasiusSimilarityHorizontal hg hν hx a b,
    Real.mul_rpow hν.le hx.le, mul_assoc]

private theorem exists_iteratedDeriv_three_ne_zero_of_profile {g : ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) (hwall : g 0 = 0) (hfree : Tendsto g atTop (𝓝 1)) :
    ∃ t : ℝ, 0 < t ∧ iteratedDeriv 3 g t ≠ 0 := by
  by_contra! hz
  let I : Set ℝ := Ioi 0
  let a := iteratedDeriv 2 g 1
  let b := deriv g 1
  let c := g 1
  have hI : IsOpen I := isOpen_Ioi
  have hIc : IsPreconnected I := (convex_Ioi (0 : ℝ)).isPreconnected
  have h₁ : (1 : ℝ) ∈ I := by norm_num [I]
  have hg₂ : Differentiable ℝ (iteratedDeriv 2 g) := hg.differentiable_iteratedDeriv' 2
  have hg₁ : Differentiable ℝ (deriv g) := by
    simpa only [iteratedDeriv_one] using
      (hg.of_le (by decide : (2 : ℕ∞ω) ≤ 3)).differentiable_iteratedDeriv' 1
  have h₂_eq (y : ℝ) (hy : y ∈ I) : iteratedDeriv 2 g y = a := by
    refine hI.is_const_of_deriv_eq_zero hIc hg₂.differentiableOn ?_ hy h₁
    intro t ht
    rw [← iteratedDeriv_succ]
    exact hz t ht
  let l : ℝ → ℝ := fun t => b + a * (t - 1)
  have hl (t : ℝ) : HasDerivAt l a t := by
    simpa only [l, id_eq, mul_one] using (((hasDerivAt_id t).sub_const 1).const_mul a).const_add b
  have h₁_eq : EqOn (deriv g) l I := by
    refine hI.eqOn_of_deriv_eq hIc hg₁.differentiableOn
      (fun t _ => (hl t).differentiableAt.differentiableWithinAt) ?_ h₁ (by simp [l, b])
    intro t ht
    rw [(hl t).deriv]
    have hD : deriv (deriv g) t = iteratedDeriv 2 g t := by
      simpa only [iteratedDeriv_one] using
        (congrFun (iteratedDeriv_succ (n := 1) (f := g)) t).symm
    exact hD.trans (h₂_eq t ht)
  let q : ℝ → ℝ := fun t => c + b * (t - 1) + (a / 2) * (t - 1) ^ 2
  have hq (t : ℝ) : HasDerivAt q (l t) t := by
    let ht := (hasDerivAt_id t).sub_const 1
    have h := (((ht.const_mul b).const_add c).add ((ht.pow 2).const_mul (a / 2)))
    convert h using 1
    · rfl
    · simp only [l, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
      ring
  have hgq : EqOn g q I := by
    refine hI.eqOn_of_deriv_eq hIc (hg.differentiable (by decide)).differentiableOn
      (fun t _ => (hq t).differentiableAt.differentiableWithinAt) ?_ h₁ (by simp [q, c])
    intro t ht
    rw [(hq t).deriv]
    exact h₁_eq ht
  let P := Polynomial.C c + Polynomial.C b * (Polynomial.X - 1) +
    Polynomial.C (a / 2) * (Polynomial.X - 1) ^ 2
  have hP : EqOn g P.eval I := by
    intro t ht
    simpa [P, q] using hgq ht
  have hP_atTop : Tendsto P.eval atTop (𝓝 1) :=
    hfree.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => hP ht)
  have hd : P.degree ≤ 0 := by
    rw [Polynomial.tendsto_atTop_nhds_iff.mp hP_atTop]
    exact Polynomial.degree_C_le
  have hcP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_degree_le_zero hd
  have hconst (t : ℝ) (ht : t ∈ I) : g t = P.coeff 0 := by
    rw [hP ht]
    exact (congrArg (Polynomial.eval t) hcP).trans Polynomial.eval_C
  have hconst_atTop : Tendsto g atTop (𝓝 (P.coeff 0)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => (hconst t ht).symm)
  have hconst₀ : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (P.coeff 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hconst t ht).symm
  have hleft := tendsto_nhds_unique
    (hg.continuous.continuousAt.continuousWithinAt : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)))
    hconst₀
  have hright := tendsto_nhds_unique hfree hconst_atTop
  linarith

/-- A smooth similarity profile that rises from zero on the plate to one in
the free stream has a positive squared third-derivative integral on some band. -/
theorem exists_blasiusSimilarity_thirdDeriv_band {g : ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) (hwall : g 0 = 0) (hfree : Tendsto g atTop (𝓝 1)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ 0 < ∫ η in a..b, (iteratedDeriv 3 g η) ^ 2 := by
  obtain ⟨t, ht, hd⟩ := exists_iteratedDeriv_three_ne_zero_of_profile hg hwall hfree
  let f : ℝ → ℝ := fun s => (iteratedDeriv 3 g s) ^ 2
  have hfc : Continuous f := (hg.continuous_iteratedDeriv' 3).pow 2
  have ho : IsOpen {s : ℝ | 0 < f s} := isOpen_lt continuous_const hfc
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho t (sq_pos_of_ne_zero hd)
  let δ := min (r / 2) (t / 2)
  have hd₀ : 0 < δ := lt_min (by positivity) (by positivity)
  have hdt : δ ≤ t / 2 := min_le_right _ _
  have hdr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨t - δ, t + δ, by linarith, by linarith,
    intervalIntegral.intervalIntegral_pos_of_pos_on (hfc.intervalIntegrable _ _) ?_ (by linarith)⟩
  intro s hs
  apply hsub
  rw [Metric.mem_ball, Real.dist_eq]
  exact (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans hdr

/-- The integrated squared third transverse derivative over the part of the
similarity band between two distances from the leading edge. -/
def blasiusSimilarityThirdLayerEnergy (g : ℝ → ℝ) (ν x₀ x₁ a b : ℝ) : ℝ :=
  ∫ x in x₀..x₁, ∫ y in blasiusLayerScale ν x * a..blasiusLayerScale ν x * b,
    (iteratedDeriv 3 (blasiusSimilarityHorizontal g ν x) y) ^ 2

/-- The squared energy over a similarity band on a positive streamwise interval
factors into a viscosity power, a streamwise integral and a profile integral. -/
theorem blasiusSimilarityThirdLayerEnergy_eq {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    {ν x₀ x₁ : ℝ} (hν : 0 < ν) (hx₀ : 0 < x₀) (hx : x₀ ≤ x₁) (a b : ℝ) :
    blasiusSimilarityThirdLayerEnergy g ν x₀ x₁ a b =
      ν ^ (-(5 / 2) : ℝ) *
        ((∫ x in x₀..x₁, x ^ (-(5 / 2) : ℝ)) * ∫ η in a..b, (iteratedDeriv 3 g η) ^ 2) := by
  unfold blasiusSimilarityThirdLayerEnergy
  let A := ∫ η in a..b, (iteratedDeriv 3 g η) ^ 2
  have he : EqOn (fun x : ℝ =>
      ∫ y in blasiusLayerScale ν x * a..blasiusLayerScale ν x * b,
        (iteratedDeriv 3 (blasiusSimilarityHorizontal g ν x) y) ^ 2)
      (fun x => ν ^ (-(5 / 2) : ℝ) * (x ^ (-(5 / 2) : ℝ) * A)) (uIcc x₀ x₁) := by
    intro x h
    rw [uIcc_of_le hx] at h
    have hx' : 0 < x := hx₀.trans_le h.1
    dsimp only
    rw [integral_sq_thirdDeriv_blasiusSimilarityHorizontal hg hν hx' a b,
      Real.mul_rpow hν.le hx'.le, mul_assoc]
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]

/-- A smooth profile with the plate and free-stream values has a similarity
band of diverging third transverse derivative energy on every positive
streamwise interval, as the viscosity tends to zero. -/
theorem exists_tendsto_blasiusSimilarityThirdLayerEnergy {g : ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) (hwall : g 0 = 0) (hfree : Tendsto g atTop (𝓝 1))
    {x₀ x₁ : ℝ} (hx₀ : 0 < x₀) (hx : x₀ < x₁) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      Tendsto (fun ν => blasiusSimilarityThirdLayerEnergy g ν x₀ x₁ a b) (𝓝[>] 0) atTop := by
  obtain ⟨a, b, ha, hab, hA⟩ := exists_blasiusSimilarity_thirdDeriv_band hg hwall hfree
  refine ⟨a, b, ha, hab, ?_⟩
  have hC : ContinuousOn (fun x : ℝ => x ^ (-(5 / 2) : ℝ)) (uIcc x₀ x₁) := by
    apply continuousOn_id.rpow_const
    intro x hx'
    rw [uIcc_of_le hx.le] at hx'
    exact Or.inl (hx₀.trans_le hx'.1).ne'
  have hB : 0 < ∫ x in x₀..x₁, x ^ (-(5 / 2) : ℝ) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hC.intervalIntegrable
      (fun x hx' => Real.rpow_pos_of_pos (hx₀.trans hx'.1) _) hx
  refine (Tendsto.atTop_mul_const (mul_pos hB hA)
    (tendsto_rpow_neg_nhdsGT_zero (show (-(5 / 2) : ℝ) < 0 by norm_num))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  change 0 < ν at hν
  rw [blasiusSimilarityThirdLayerEnergy_eq hg hν hx₀ hx.le a b]

end

end ElmanSilvesterWathen.Chapter08
