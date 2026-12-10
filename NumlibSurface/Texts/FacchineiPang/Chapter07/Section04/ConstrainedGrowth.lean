/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Semismooth.ConstrainedGrowth

/-!
# Second-order sufficient conditions for convex constraints
-/

open ConvexAnalysis Filter Set
open scoped RealInnerProductSpace Topology

namespace FacchineiPang.Chapter07

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Hessian" => E →L[ℝ] (E →L[ℝ] ℝ)

/-- **Proposition 7.4.12** of [facchinei2003finite]. Strict copositivity
of the limiting Hessians implies strict directional curvature, which
implies strong local minimality. For a polyhedral feasible set, strong
local minimality gives strict directional curvature. -/
theorem proposition_7_4_12 {f : E → ℝ} {X : Set E} {a : E}
    (hf : IsSemismoothDifferentiableAt f a) (hX : Convex ℝ X) (ha : a ∈ X)
    (hstat : ∀ x ∈ X, 0 ≤ fderiv ℝ f a (x - a)) :
    let C := criticalConeAt X a (-(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f a))
    let p := ∀ H ∈ limitingJacobianWithin (fderiv ℝ f) univ a,
      ∀ d ∈ C, d ≠ 0 → 0 < H d d
    let q := ∀ d ∈ C, ‖d‖ = 1 →
      ∀ H ∈ directionalGeneralizedHessianWithin f univ a d, 0 < H d d
    let r := ∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, x ∈ X → f a + c * ‖x - a‖ ^ 2 ≤ f x
    (p → q) ∧ (q → r) ∧ (Polyhedral X → (q ↔ r)) := by
  let C := criticalConeAt X a (-(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f a))
  have hC (d : E) : d ∈ C ↔ d ∈ posTangentConeAt X a ∧ fderiv ℝ f a d = 0 := by
    change d ∈ criticalConeAt X a (-(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f a)) ↔ _
    rw [mem_criticalConeAt, inner_neg_right, neg_eq_zero, real_inner_comm,
      ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro hlim d hd hnd H hH
    have hne : d ≠ 0 := by
      intro he
      simp [he] at hnd
    let L := (ContinuousLinearMap.apply ℝ ℝ d).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) d)
    have hcv : Convex ℝ (L ⁻¹' Ioi (0 : ℝ)) :=
      (convex_Ioi _).linear_preimage L.toLinearMap
    have hsub : limitingJacobianWithin (fderiv ℝ f) univ a ⊆ L ⁻¹' Ioi 0 :=
      fun A hA => hlim A hA d hd hne
    exact convexHull_min hsub hcv hH.1
  · intro hpos
    exact hf.eventually_quadraticGrowth_on hX ha hstat fun d hd hD =>
      hpos d ((hC d).mpr ⟨hd, hD⟩)
  · intro hpoly
    constructor
    · intro hpos
      exact hf.eventually_quadraticGrowth_on hX ha hstat fun d hd hD =>
        hpos d ((hC d).mpr ⟨hd, hD⟩)
    · rintro ⟨c, hc, hg⟩ d hd hnd H hH
      obtain ⟨hTan, hCrit⟩ := (hC d).mp hd
      exact hc.trans_le (hf.quadraticGrowth_le_directionalHessian_on_ray hnd hCrit
        ((hpoly.mem_posTangentConeAt_iff_eventually_ray ha).mp hTan) hc hg hH)

end FacchineiPang.Chapter07
