/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Operations
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Directional
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Clarke
import Numlib.Analysis.Convex.Set.Caratheodory
import Numlib.Analysis.Normed.Module.Reflexive
import Numlib.Topology.Semicontinuity.CompactModels
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Scalar Clarke chain rule for a smooth inner map
-/

open Filter Metric NormedSpace Set Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  {f : E → F} {U : Set E}

/-- A local Lipschitz bound gives compact Clarke Jacobian fibers. -/
theorem isCompact_clarkeJacobianWithin_of_lipschitzOnWith {x : E}
    {K : NNReal} {V : Set E} (hV : V ∈ 𝓝 x) (hLip : LipschitzOnWith K f V) :
    IsCompact (clarkeJacobianWithin f U x) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  exact (isCompact_limitingJacobianWithin isOpen_ball (mem_ball_self hr)
    (hLip.mono hball) (U := U)).convexHull

/-- A locally Lipschitz map in finite dimensions has compact Clarke Jacobian fibers. -/
theorem isCompact_clarkeJacobianWithin (h : LocallyLipschitz f) (x : E) :
    IsCompact (clarkeJacobianWithin f U x) := by
  obtain ⟨K, V, hV, hLip⟩ := h x
  exact isCompact_clarkeJacobianWithin_of_lipschitzOnWith hV hLip

set_option maxHeartbeats 800000 in
-- The proof uses metric thickenings in the space of continuous linear maps.
/-- A Lipschitz bound near a point gives upper hemicontinuity of the
Clarke Jacobian at that point. -/
theorem upperHemicontinuousAt_clarkeJacobianWithin_of_lipschitzOnWith {x : E}
    {K : NNReal} {V : Set E} (hV : V ∈ 𝓝 x) (hLip : LipschitzOnWith K f V) :
    UpperHemicontinuousAt (clarkeJacobianWithin f U) x := by
  rw [upperHemicontinuousAt_iff]
  intro S hS
  obtain ⟨O, hO, hCO, hOS⟩ := mem_nhdsSet_iff_exists.mp hS
  have hCompact := isCompact_clarkeJacobianWithin_of_lipschitzOnWith (U := U) hV hLip
  obtain ⟨δ, hδ, hδO⟩ := hCompact.exists_thickening_subset_open hO hCO
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hsub : limitingJacobianWithin f U x ⊆ thickening δ (clarkeJacobianWithin f U x) :=
    limitingJacobianWithin_subset_clarkeJacobianWithin.trans (self_subset_thickening hδ _)
  have he : ∀ᶠ y in 𝓝 x, limitingJacobianWithin f U y ⊆
      thickening δ (clarkeJacobianWithin f U x) :=
    limitingJacobianWithin_eventually_subset_of_isOpen
      isOpen_ball (mem_ball_self hr) (hLip.mono hball) isOpen_thickening hsub
  have hconv : Convex ℝ (thickening δ (clarkeJacobianWithin f U x)) :=
    (convex_clarkeJacobianWithin (f := f) (U := U) (a := x)).thickening δ
  filter_upwards [he] with y hy
  have hIncl : clarkeJacobianWithin f U y ⊆ thickening δ (clarkeJacobianWithin f U x) :=
    convexHull_min hy hconv
  exact mem_of_superset (hO.mem_nhdsSet.mpr (hIncl.trans hδO)) hOS

/-- The Clarke Jacobian of a locally Lipschitz finite-dimensional map is
upper hemicontinuous. -/
theorem upperHemicontinuous_clarkeJacobianWithin (h : LocallyLipschitz f) :
    UpperHemicontinuous (clarkeJacobianWithin f U) := by
  rw [upperHemicontinuous_iff]
  intro x
  obtain ⟨K, V, hV, hLip⟩ := h x
  exact upperHemicontinuousAt_clarkeJacobianWithin_of_lipschitzOnWith hV hLip

/-- Every directional derivative of a Bouligand differentiable map on an open
domain is realized by a Clarke Jacobian. -/
theorem bouligandDerivative_mem_clarkeJacobian_apply {a : E} (hU : IsOpen U) (ha : a ∈ U)
    (hB : BouligandDifferentiableAt f a) (d : E) :
    bouligandDerivative f a d ∈ (fun A : E →L[ℝ] F ↦ A d) '' clarkeJacobianWithin f U a := by
  let L := ContinuousLinearMap.apply ℝ F d
  obtain ⟨K, V, hV, hLip⟩ := hB.hasBouligandDerivativeAt.1
  have h := bouligandDerivative_mem_closure_convexHull_limitingJacobian_apply hU ha hB d
  change bouligandDerivative f a d ∈ closure (convexHull ℝ
    ((L.toLinearMap : (E →L[ℝ] F) → F) '' limitingJacobianWithin f U a)) at h
  rw [← LinearMap.image_convexHull] at h
  have hC := (isCompact_clarkeJacobianWithin_of_lipschitzOnWith (U := U) hV hLip).image L.continuous
  exact hC.isClosed.closure_eq ▸ h

private theorem fderiv_comp_mem_clarke_image
    {g : F → ℝ} {x : E} (hF : ContDiffAt ℝ 1 f x) (hG : LocallyLipschitz g)
    (hB : BouligandDifferentiableAt g (f x)) (hd : DifferentiableAt ℝ (g ∘ f) x) :
    fderiv ℝ (g ∘ f) x ∈
      (fun A : F →L[ℝ] ℝ ↦ A.comp (fderiv ℝ f x)) '' clarkeJacobianWithin g univ (f x) := by
  let P := (ContinuousLinearMap.compL ℝ E F ℝ).flip (fderiv ℝ f x)
  let C := P '' clarkeJacobianWithin g univ (f x)
  have hC : IsCompact C :=
    (isCompact_clarkeJacobianWithin (U := univ) hG (f x)).image P.continuous
  have hCv : Convex ℝ C := convex_clarkeJacobianWithin.linear_image P.toLinearMap
  change fderiv ℝ (g ∘ f) x ∈ C
  by_contra hn
  obtain ⟨L, c, hL, hsep⟩ := geometric_hahn_banach_closed_point hCv hC.isClosed hn
  obtain ⟨d, hdL⟩ := surjective_inclusionInDoubleDual (𝕜 := ℝ) (V := E) L
  have hEval (B : E →L[ℝ] ℝ) : B d = L B :=
    congrArg (fun J : (E →L[ℝ] ℝ) →L[ℝ] ℝ ↦ J B) hdL
  have hfB := (hF.hasStrictFDerivAt_fderiv one_ne_zero).hasStrongBouligandDerivativeAt.1
  have hEq : fderiv ℝ (g ∘ f) x d =
      bouligandDerivative g (f x) (fderiv ℝ f x d) := by
    have hA := (hd.hasFDerivAt.hasRightLineDerivAt d).bouligandDerivative_eq
    have hB' := ((hB.hasBouligandDerivativeAt.comp hfB).2 d).bouligandDerivative_eq
    exact hA.symm.trans hB'
  obtain ⟨B, hBmem, hB'⟩ :=
    bouligandDerivative_mem_clarkeJacobian_apply isOpen_univ (mem_univ _) hB (fderiv ℝ f x d)
  have hrepr : L (P B) = L (fderiv ℝ (g ∘ f) x) := by
    rw [← hEval, ← hEval, hEq]
    exact hB'
  exact (hL _ ⟨B, hBmem, rfl⟩).not_ge (hrepr.symm ▸ hsep.le)

/-- The Clarke Jacobian of a scalar composition is contained in the
pullback of the outer Clarke derivatives by the ordinary inner derivative.
The proof uses directional selections at nearby differentiability points. -/
theorem clarkeJacobianWithin_comp_subset_of_bouligandDifferentiable
    {g : F → ℝ} {x : E} (hF : ContDiff ℝ 1 f) (hG : LocallyLipschitz g)
    (hB : ∀ y, BouligandDifferentiableAt g y) :
    clarkeJacobianWithin (g ∘ f) U x ⊆
      (fun A : F →L[ℝ] ℝ ↦ A.comp (fderiv ℝ f x)) '' clarkeJacobianWithin g univ (f x) := by
  classical
  apply convexHull_min
  · rintro A ⟨y, hy, hyt, hA⟩
    choose J hJ hJeq using fun n ↦ fderiv_comp_mem_clarke_image
      (hF.contDiffAt (x := y n)) hG (hB (f (y n))) (hy n).2
    have hC := isCompact_clarkeJacobianWithin (U := univ) hG (f x)
    have hUHC : UpperHemicontinuousAt (clarkeJacobianWithin g univ) (f x) :=
      (upperHemicontinuous_iff.mp (upperHemicontinuous_clarkeJacobianWithin hG)) _
    obtain ⟨K, hK, hKmem⟩ := hC.isBounded.exists_pos_norm_le
    have hbound : clarkeJacobianWithin g univ (f x) ⊆ ball 0 (K + 1) :=
      fun J hJ ↦ mem_ball_zero_iff.mpr ((hKmem J hJ).trans_lt (by linarith))
    have hCL := (upperHemicontinuousAt_iff.mp hUHC) _
      (isOpen_ball.mem_nhdsSet.mpr hbound)
    have hyF := hF.continuous.continuousAt.tendsto.comp hyt
    have hlimit : ∀ᶠ n in atTop, J n ∈ closedBall 0 (K + 1) := by
      filter_upwards [hyF.eventually hCL] with n hn
      exact ball_subset_closedBall
        (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hn _ (hJ n)))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hlimit
    obtain ⟨B, -, k, hk, hJlim⟩ := (isCompact_closedBall _ _).tendsto_subseq
      (fun n ↦ hN (n + N) (Nat.le_add_left N n))
    have hs := (tendsto_add_atTop_nat N).comp hk.tendsto_atTop
    have hlim : Tendsto (fun n ↦ J (k n + N)) atTop (𝓝 B) := hJlim
    have hBmem := hUHC.mem_of_tendsto hC.isClosed (hyF.comp hs)
      (Frequently.of_forall fun n ↦ hJ (k n + N)) hlim
    have hfder := (hF.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp (hyt.comp hs)
    have hcomp : Tendsto (fun n ↦ (J (k n + N)).comp (fderiv ℝ f (y (k n + N))))
        atTop (𝓝 (B.comp (fderiv ℝ f x))) :=
      (ContinuousLinearMap.compL ℝ E F ℝ).continuous₂.continuousAt.tendsto.comp
        (hlim.prodMk_nhds hfder)
    have hEq := tendsto_nhds_unique
      ((hA.comp hs).congr fun n ↦ (hJeq (k n + N)).symm) hcomp
    exact ⟨B, hBmem, hEq.symm⟩
  · exact convex_clarkeJacobianWithin.linear_image
      ((ContinuousLinearMap.compL ℝ E F ℝ).flip (fderiv ℝ f x)).toLinearMap
