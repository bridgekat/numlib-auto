/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.ClarkeChain
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Existence

/-!
# Directional derivatives and generalized Jacobians along a line
-/

open Filter Metric Set Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : E → F} {U : Set E}

/-- An existing right derivative along one line is realized by a Clarke
Jacobian, even when the other directional derivatives need not exist. -/
theorem hasRightLineDerivAt_mem_clarkeJacobian_apply {x d : E} {v : F}
    (hU : IsOpen U) (hx : x ∈ U) (hG : LocallyLipschitzOn U G) (hv : HasRightLineDerivAt G v x d) :
    v ∈ (fun A : E →L[ℝ] F => A d) '' clarkeJacobianWithin G U x := by
  obtain ⟨K, W, hW, hLip⟩ := hG hx
  rw [hU.nhdsWithin_eq hx] at hW
  let P := ContinuousLinearMap.apply ℝ F d
  let C := P '' clarkeJacobianWithin G U x
  have hC : IsCompact C := (isCompact_clarkeJacobianWithin_of_lipschitzOnWith hW hLip).image
    P.continuous
  have hc : Convex ℝ C := convex_clarkeJacobianWithin.linear_image P.toLinearMap
  by_contra hno
  obtain ⟨L, c, hL, hval⟩ := geometric_hahn_banach_closed_point hc hC.isClosed hno
  let O := {A : E →L[ℝ] F | L (P A) < c}
  have hO : IsOpen O := isOpen_lt (L.continuous.comp P.continuous) continuous_const
  have hsub : clarkeJacobianWithin G U x ⊆ O := fun A hA => hL _ (mem_image_of_mem _ hA)
  have hh := upperHemicontinuousAt_clarkeJacobianWithin_of_lipschitzOnWith (U := U) hW hLip
  have hnear := (upperHemicontinuousAt_iff.mp hh) O (hO.mem_nhdsSet.mpr hsub)
  have hb : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G y → L (fderiv ℝ G y d) ≤ c := by
    filter_upwards [hnear, hU.mem_nhds hx] with y hy hyU hyd
    have hJ : fderiv ℝ G y ∈ limitingJacobianWithin G U y :=
      ⟨fun _ => y, fun _ => ⟨hyU, hyd⟩, tendsto_const_nhds, tendsto_const_nhds⟩
    exact (show L (fderiv ℝ G y d) < c from
      subset_of_mem_nhdsSet hy (limitingJacobianWithin_subset_clarkeJacobianWithin hJ)).le
  obtain ⟨ρ, hρ, hbound⟩ :=
    exists_uniform_rightLineSlope_le_of_eventually_fderiv_apply_le hW hLip hb
  have hlim : Tendsto (fun t => L (rightLineSlope G x t d)) (𝓝[>] (0 : ℝ)) (𝓝 (L v)) :=
    L.continuous.continuousAt.tendsto.comp (hasRightLineDerivAt_iff_tendsto.mp hv)
  apply hval.not_ge
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hρ] with t ht
  exact hbound x (mem_ball_self hρ) t ht

private theorem isPreconnected_union_of_upperHemicontinuousAt
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {T : Set X} {J : X → Set Y}
    (hT : IsPreconnected T) (hJ : ∀ x ∈ T, IsConnected (J x))
    (hUpper : ∀ x ∈ T, UpperHemicontinuousAt J x) : IsPreconnected (⋃ x ∈ T, J x) := by
  intro A B hA hB hcover h₁ h₂
  by_contra hnone
  let A₀ := interior {x | J x ⊆ A}
  let B₀ := interior {x | J x ⊆ B}
  have hAf {x : X} (hx : x ∈ T) (h : J x ⊆ A) : x ∈ A₀ := by
    apply mem_interior_iff_mem_nhds.mpr
    exact ((upperHemicontinuousAt_iff.mp (hUpper x hx)) A (hA.mem_nhdsSet.mpr h)).mono
      fun _ hy => subset_of_mem_nhdsSet hy
  have hBf {x : X} (hx : x ∈ T) (h : J x ⊆ B) : x ∈ B₀ := by
    apply mem_interior_iff_mem_nhds.mpr
    exact ((upperHemicontinuousAt_iff.mp (hUpper x hx)) B (hB.mem_nhdsSet.mpr h)).mono
      fun _ hy => subset_of_mem_nhdsSet hy
  have hcoverJ {x : X} (hx : x ∈ T) : J x ⊆ A ∪ B :=
    fun y hy => hcover (mem_iUnion₂.mpr ⟨x, hx, hy⟩)
  have hside {x : X} (hx : x ∈ T)
      (hyA : (J x ∩ A).Nonempty) (hyB : (J x ∩ B).Nonempty) : False := by
    obtain ⟨y, hyJ, hyAB⟩ := (hJ x hx).2 A B hA hB (hcoverJ hx) hyA hyB
    exact hnone ⟨y, mem_iUnion₂.mpr ⟨x, hx, hyJ⟩, hyAB⟩
  have hcover₀ : T ⊆ A₀ ∪ B₀ := by
    intro x hx
    by_cases h : (J x ∩ A).Nonempty
    · refine Or.inl (hAf hx fun y hy => (hcoverJ hx hy).resolve_right fun hyB => ?_)
      exact hside hx h ⟨y, hy, hyB⟩
    · refine Or.inr (hBf hx fun y hy => (hcoverJ hx hy).resolve_left fun hyA => ?_)
      exact h ⟨y, hy, hyA⟩
  obtain ⟨y, hy, hyA⟩ := h₁
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
  have hxA₀ : x ∈ A₀ := hAf hx fun w hw => (hcoverJ hx hw).resolve_right fun hwB =>
    hside hx ⟨y, hyx, hyA⟩ ⟨w, hw, hwB⟩
  obtain ⟨z, hz, hzB⟩ := h₂
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp hz
  have hwB₀ : w ∈ B₀ := hBf hw fun t ht => (hcoverJ hw ht).resolve_left fun htA =>
    hside hw ⟨t, ht, htA⟩ ⟨z, hzw, hzB⟩
  obtain ⟨v, hvT, hvA, hvB⟩ := hT A₀ B₀ isOpen_interior isOpen_interior hcover₀
    ⟨x, hx, hxA₀⟩ ⟨w, hw, hwB₀⟩
  obtain ⟨v', hv'⟩ := (hJ v hvT).1
  exact hnone ⟨v', mem_iUnion₂.mpr ⟨v, hvT, hv'⟩,
    interior_subset hvA hv', interior_subset hvB hv'⟩

/-- The union of the directional images of the Clarke Jacobians over a
preconnected set is itself preconnected. -/
theorem isPreconnected_clarkeJacobianWithin_apply_union {T : Set E} (hT : IsPreconnected T)
    (hTU : T ⊆ U) (hU : IsOpen U) (hG : LocallyLipschitzOn U G) (d : E) :
    IsPreconnected (⋃ z ∈ T, (fun A : E →L[ℝ] F => A d) '' clarkeJacobianWithin G U z) := by
  have hlocal (z : E) (hz : z ∈ T) :
      ∃ (K : NNReal) (W : Set E), W ∈ 𝓝 z ∧ LipschitzOnWith K G W := by
    obtain ⟨K, W, hW, hLip⟩ := hG (hTU hz)
    rw [hU.nhdsWithin_eq (hTU hz)] at hW
    exact ⟨K, W, hW, hLip⟩
  have hJ (z : E) (hz : z ∈ T) : IsConnected (clarkeJacobianWithin G U z) := by
    obtain ⟨K, W, hW, hLip⟩ := hlocal z hz
    rw [clarkeJacobianWithin]
    exact (convex_convexHull ℝ _).isConnected ((limitingJacobianWithin_nonempty_of_lipschitzOnWith
      hU (hTU hz) hW hLip).mono (subset_convexHull ℝ _))
  have hUpper (z : E) (hz : z ∈ T) : UpperHemicontinuousAt (clarkeJacobianWithin G U) z := by
    obtain ⟨K, W, hW, hLip⟩ := hlocal z hz
    exact upperHemicontinuousAt_clarkeJacobianWithin_of_lipschitzOnWith hW hLip
  simp only [← image_iUnion]
  exact (isPreconnected_union_of_upperHemicontinuousAt hT hJ hUpper).image _
    (ContinuousLinearMap.apply ℝ F d).continuous.continuousOn
