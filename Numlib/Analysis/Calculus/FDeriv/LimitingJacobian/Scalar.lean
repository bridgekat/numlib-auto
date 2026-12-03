/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.ClarkeChain
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.LinearMap
import Numlib.Optimization.Optimality.ClarkeMeanValue
import Numlib.Optimization.Optimality.Clarke
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The Clarke subdifferential and generalized Jacobian of a scalar function
-/

open Filter Metric NormedSpace Optimization Set
open scoped Topology NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {f : E → ℝ} {a : E} {U W : Set E} {K : NNReal}

/-- Upper bounds along a projection of the nearby classical Jacobians bound
the Clarke directional derivative of the projected map. -/
theorem clarkeDerivative_linear_comp_le_of_eventually_fderiv_apply_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : E → F} {d : E} {c : ℝ} (L : F →L[ℝ] ℝ)
    (hW : W ∈ 𝓝 a) (hLip : LipschitzOnWith K G W)
    (hb : ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ G y → L (fderiv ℝ G y d) ≤ c) :
    clarkeDerivative (L ∘ G) a d ≤ c := by
  obtain ⟨ρ, hρ, hsec⟩ := exists_uniform_rightLineSlope_le_of_eventually_fderiv_apply_le hW hLip hb
  apply clarkeDerivative_le_of_eventually_quotient_le hW (L.lipschitzWith.comp_lipschitzOnWith hLip)
  refine eventually_prod_iff.mpr ⟨(· ∈ ball a ρ), ball_mem_nhds a hρ,
    (· ∈ Ioo 0 ρ), Ioo_mem_nhdsGT hρ, ?_⟩
  intro y hy t ht
  simpa only [Function.comp_apply, rightLineSlope, map_smul, map_sub, smul_eq_mul,
    ← div_eq_inv_mul] using hsec y hy t ht

/-- A common bound on a direction projected from the Clarke Jacobian also
bounds the Clarke directional derivative of that scalar projection. -/
theorem clarkeDerivative_linear_comp_le_of_forall_clarkeJacobian_apply_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : E → F} {d : E} {c : ℝ} (L : F →L[ℝ] ℝ)
    (hU : IsOpen U) (ha : a ∈ U) (hW : W ∈ 𝓝 a) (hLip : LipschitzOnWith K G W)
    (hb : ∀ A ∈ clarkeJacobianWithin G U a, L (A d) ≤ c) :
    clarkeDerivative (L ∘ G) a d ≤ c := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb' => ?_
  let S := {A : E →L[ℝ] F | L (A d) < b}
  have hS : IsOpen S :=
    isOpen_lt (L.continuous.comp (ContinuousLinearMap.apply ℝ F d).continuous) continuous_const
  have hsub : limitingJacobianWithin G U a ⊆ S :=
    fun A hA => (hb A (limitingJacobianWithin_subset_clarkeJacobianWithin hA)).trans_lt hb'
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW
  have hJ := limitingJacobianWithin_eventually_subset_of_isOpen
    isOpen_ball (mem_ball_self hr) (hLip.mono hball) hS hsub
  apply clarkeDerivative_linear_comp_le_of_eventually_fderiv_apply_le L hW hLip
  filter_upwards [hJ, hU.mem_nhds ha] with y hy hyU hyf
  have hM : fderiv ℝ G y ∈ limitingJacobianWithin G U y :=
    ⟨fun _ => y, fun _ => ⟨hyU, hyf⟩, tendsto_const_nhds, tendsto_const_nhds⟩
  exact (show L (fderiv ℝ G y d) < b from hy hM).le

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_apply_le_clarkeDerivative {A : E →L[ℝ] ℝ}
    (hA : HasFDerivAt f A a) (hW : W ∈ 𝓝 a) (hLip : LipschitzOnWith K f W) (d : E) :
    A d ≤ clarkeDerivative f a d := by
  have hT : Tendsto (fun t : ℝ => (f (a + t • d) - f a) / t) (𝓝[>] 0) (𝓝 (A d)) := by
    simpa only [rightLineSlope, smul_eq_mul, ← div_eq_inv_mul] using
      hasRightLineDerivAt_iff_tendsto.mp (hA.hasRightLineDerivAt d)
  by_contra! hn
  obtain ⟨c, hc, hc'⟩ := exists_between hn
  exact hc.not_ge (le_clarkeDerivative_of_eventually_base_quotient_ge hW hLip
    ((hT.eventually (lt_mem_nhds hc')).mono fun _ ht => ht.le))

/-- For a scalar function, the Clarke generalized Jacobian consists of the
linear forms dominated by the Clarke directional derivative. -/
theorem mem_clarkeJacobianWithin_iff_forall_le_clarkeDerivative {A : E →L[ℝ] ℝ}
    (hU : IsOpen U) (ha : a ∈ U) (hW : W ∈ 𝓝 a) (hLip : LipschitzOnWith K f W) :
    A ∈ clarkeJacobianWithin f U a ↔ ∀ d, A d ≤ clarkeDerivative f a d := by
  constructor
  · intro hA d
    let ev := ContinuousLinearMap.apply ℝ ℝ d
    have hsub : limitingJacobianWithin f U a ⊆ ev ⁻¹' Iic (clarkeDerivative f a d) := by
      rintro B ⟨y, hy, hya, hB⟩
      change B d ≤ clarkeDerivative f a d
      refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
      obtain ⟨V, hVW, hVo, haV⟩ := _root_.mem_nhds_iff.mp hW
      have hby := hya.eventually (eventually_clarkeDerivative_le_of_lt hW hLip hc)
      have hVy := hya.eventually (hVo.mem_nhds haV)
      have hbound : ∀ᶠ n in atTop, fderiv ℝ f (y n) d ≤ c := by
        filter_upwards [hby, hVy] with n hn hnV
        exact (hasFDerivAt_apply_le_clarkeDerivative (hy n).2.hasFDerivAt
          (mem_of_superset (hVo.mem_nhds hnV) hVW) hLip d).trans hn
      exact le_of_tendsto (ev.continuous.tendsto _ |>.comp hB) hbound
    exact (convexHull_min hsub ((convex_Iic _).linear_preimage ev.toLinearMap)) hA
  · intro hA
    by_contra hn
    obtain ⟨L, c, hL, hsep⟩ := geometric_hahn_banach_closed_point convex_clarkeJacobianWithin
      (isCompact_clarkeJacobianWithin_of_lipschitzOnWith hW hLip).isClosed hn
    obtain ⟨d, hdL⟩ := surjective_inclusionInDoubleDual (𝕜 := ℝ) (V := E) L
    have hEval (B : E →L[ℝ] ℝ) : B d = L B :=
      congrArg (fun J : (E →L[ℝ] ℝ) →L[ℝ] ℝ => J B) hdL
    have hC : clarkeDerivative f a d ≤ c := by
      change clarkeDerivative ((ContinuousLinearMap.id ℝ ℝ) ∘ f) a d ≤ c
      apply clarkeDerivative_linear_comp_le_of_forall_clarkeJacobian_apply_le
        (ContinuousLinearMap.id ℝ ℝ) hU ha hW hLip
      intro B hB
      exact (show B d < c by rw [hEval]; exact hL B hB).le
    rw [← hEval] at hsep
    exact hsep.not_ge ((hA d).trans hC)

/-- Riesz representation identifies the scalar generalized Jacobian with
the Clarke subdifferential. -/
theorem clarkeJacobianWithin_eq_toDual_image_clarkeSubgradient
    (hU : IsOpen U) (ha : a ∈ U) (hW : W ∈ 𝓝 a) (hLip : LipschitzOnWith K f W) :
    clarkeJacobianWithin f U a = (InnerProductSpace.toDual ℝ E) '' clarkeSubgradient f a := by
  ext A
  rw [mem_clarkeJacobianWithin_iff_forall_le_clarkeDerivative hU ha hW hLip]
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective A
  constructor
  · intro hv
    exact ⟨v, hv, rfl⟩
  · rintro ⟨w, hw, heq⟩
    have h := (InnerProductSpace.toDual ℝ E).injective heq
    subst w
    exact hw


/-- For a scalar linear projection of a locally Lipschitz vector function,
the generalized Jacobian is the linear image of the vector Jacobian. -/
theorem clarkeJacobianWithin_linear_comp_eq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : E → F} (L : F →L[ℝ] ℝ)
    (hU : IsOpen U) (ha : a ∈ U) (hW : W ∈ 𝓝 a) (hLip : LipschitzOnWith K G W) :
    clarkeJacobianWithin (L ∘ G) U a = (fun A => L.comp A) '' clarkeJacobianWithin G U a := by
  let P := ContinuousLinearMap.compL ℝ E F ℝ L
  let C := P '' clarkeJacobianWithin G U a
  have hC : IsCompact C :=
    (isCompact_clarkeJacobianWithin_of_lipschitzOnWith (U := U) hW hLip).image P.continuous
  have hCv : Convex ℝ C := convex_clarkeJacobianWithin.linear_image P.toLinearMap
  change clarkeJacobianWithin (L ∘ G) U a = C
  apply le_antisymm
  · intro A hA
    by_contra hn
    obtain ⟨D, c, hD, hsep⟩ := geometric_hahn_banach_closed_point hCv hC.isClosed hn
    obtain ⟨d, hdD⟩ := surjective_inclusionInDoubleDual (𝕜 := ℝ) (V := E) D
    have hEval (B : E →L[ℝ] ℝ) : B d = D B :=
      congrArg (fun J : (E →L[ℝ] ℝ) →L[ℝ] ℝ => J B) hdD
    have hbound : clarkeDerivative (L ∘ G) a d ≤ c := by
      apply clarkeDerivative_linear_comp_le_of_forall_clarkeJacobian_apply_le L hU ha hW hLip
      intro B hB
      change P B d ≤ c
      rw [hEval]
      exact (hD (P B) (mem_image_of_mem P hB)).le
    have hm := (mem_clarkeJacobianWithin_iff_forall_le_clarkeDerivative hU ha hW
      (L.lipschitzWith.comp_lipschitzOnWith hLip)).mp hA d
    rw [← hEval] at hsep
    exact hsep.not_ge (hm.trans hbound)
  · rintro _ ⟨A, hA, rfl⟩
    exact L.comp_mem_clarkeJacobianWithin hA
