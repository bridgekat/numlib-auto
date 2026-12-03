/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Order.Rolle
import Numlib.Optimization.Optimality.ClarkeSupport

/-!
# Scalar Clarke mean value theorem

Subtract the secant from the restriction to a line segment. At an interior
extremum the two opposite Clarke directional derivatives bound the secant.
At a local maximum the perturbed quotients start on either side of the
extremum and end at it. The intervening pairing is in the support interval
of the convex subdifferential.
-/

open Filter Metric Set
open scoped RealInnerProductSpace Topology NNReal

namespace Optimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → ℝ} {z d : E} {U : Set E} {L : NNReal}

/-- Every value between the negative support in the opposite direction and the
support in the given direction is realized by a Clarke subgradient pairing. -/
theorem exists_clarkeSubgradient_pair_eq_of_bounds (hU : U ∈ 𝓝 z) (hL : LipschitzOnWith L f U)
    {s : ℝ} (hl : -clarkeDerivative f z (-d) ≤ s) (hu : s ≤ clarkeDerivative f z d) :
    ∃ ξ ∈ clarkeSubgradient f z, ⟪ξ, d⟫ = s := by
  obtain ⟨v, hv, hveq⟩ := exists_clarkeSubgradient_support hU hL (-d)
  obtain ⟨w, hw, hweq⟩ := exists_clarkeSubgradient_support hU hL d
  have hv' : ⟪v, d⟫ ≤ s := by rw [inner_neg_right] at hveq; linarith
  have hw' : s ≤ ⟪w, d⟫ := hu.trans_eq hweq.symm
  let φ : E →ₗ[ℝ] ℝ := (innerₗ E).flip d
  have hconv := (convex_clarkeSubgradient f z).linear_image φ
  have hs := hconv.segment_subset (mem_image_of_mem φ hv) (mem_image_of_mem φ hw)
  change segment ℝ ⟪v, d⟫ ⟪w, d⟫ ⊆ φ '' clarkeSubgradient f z at hs
  rw [segment_eq_Icc (hv'.trans hw')] at hs
  exact hs ⟨hv', hw'⟩

/-- A locally Lipschitz scalar function has an exact mean-value formula
with a Clarke subgradient at a point in the open segment. -/
theorem exists_clarkeSubgradient_meanValue {x y : E}
    (hU : IsOpen U) (hseg : segment ℝ x y ⊆ U) (hL : LocallyLipschitzOn U f) :
    ∃ z ∈ openSegment ℝ x y, ∃ ξ ∈ clarkeSubgradient f z, f y = f x + ⟪ξ, y - x⟫ := by
  let d := y - x
  let p (t : ℝ) := x + t • d
  let s := f y - f x
  let q (t : ℝ) := f (p t) - t * s
  have hp : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  have hmap : MapsTo p (Icc 0 1) U := by
    have himage := segment_eq_image' ℝ x y
    rw [himage] at hseg
    exact fun t ht => hseg (mem_image_of_mem p ht)
  have hq : ContinuousOn q (Icc 0 1) :=
    (hL.continuousOn.comp hp.continuousOn hmap).sub
      (continuous_id.mul continuous_const).continuousOn
  have hends : q 0 = q 1 := by
    simp only [q, p, d, s, zero_smul, add_zero, zero_mul, sub_zero,
      one_smul, add_sub_cancel, one_mul, sub_sub_cancel]
  obtain ⟨t, ht, htq⟩ := exists_isLocalExtr_Ioo zero_lt_one hq hends
  let z := p t
  have hz : z ∈ openSegment ℝ x y := by
    rw [openSegment_eq_image']
    exact mem_image_of_mem p ht
  obtain ⟨K, V, hV, hK⟩ := hL (hmap (Ioo_subset_Icc_self ht))
  rw [hU.nhdsWithin_eq (hmap (Ioo_subset_Icc_self ht))] at hV
  have hparam (r : ℝ) : Tendsto (fun u : ℝ => t + u * r) (𝓝[>] 0) (𝓝 t) := by
    have hcont : Continuous (fun u : ℝ => t + u * r) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [zero_mul, add_zero] using hlim
  have hpath (u r : ℝ) : z + u • (r • d) = p (t + u * r) := by
    simp only [z, p, add_smul, smul_smul, add_assoc]
  have hreverse (u r : ℝ) : p (t + u * (-r)) + u • (r • d) = z := by
    simp only [p, z, add_assoc, ← add_smul, smul_smul]
    rw [show t + (u * -r + u * r) = t by ring]
  have hbound (r : ℝ) : s * r ≤ clarkeDerivative f z (r • d) := by
    rcases htq with hmin | hmax
    · apply le_clarkeDerivative_of_eventually_base_quotient_ge hV hK
      filter_upwards [(hparam r).eventually hmin,
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with u hq' hu
      rw [le_div_iff₀ hu, hpath u r]
      change q t ≤ q (t + u * r) at hq'
      dsimp only [q] at hq'
      change s * r * u ≤ f (p (t + u * r)) - f (p t)
      nlinarith only [hq']
    · have hpathlim : Tendsto (fun u : ℝ => p (t + u * (-r))) (𝓝[>] 0) (𝓝 z) :=
        (hp.tendsto t).comp (hparam (-r))
      apply le_clarkeDerivative_of_eventually_path_quotient_ge hV hK hpathlim
      filter_upwards [(hparam (-r)).eventually hmax,
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with u hq' hu
      rw [le_div_iff₀ hu, hreverse u r]
      change q (t + u * (-r)) ≤ q t at hq'
      dsimp only [q] at hq'
      change s * r * u ≤ f (p t) - f (p (t + u * (-r)))
      nlinarith only [hq']
  have hplus : s ≤ clarkeDerivative f z d := by simpa using hbound 1
  have hminus : -clarkeDerivative f z (-d) ≤ s := by
    have hn : -s ≤ clarkeDerivative f z (-d) := by simpa using hbound (-1)
    linarith
  obtain ⟨ξ, hξ, hval⟩ := exists_clarkeSubgradient_pair_eq_of_bounds hV hK hminus hplus
  exact ⟨z, hz, ξ, hξ, by dsimp only [s, d] at hval; linarith⟩

end Optimization
