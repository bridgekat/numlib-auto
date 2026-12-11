/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.ActiveRays
import Numlib.Analysis.Calculus.PiecewiseAffine.CoherentComposition
import Numlib.Analysis.Variational.Inequality.Sensitivity.WeightedCriticalInvertibility
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongStabilityOn
import Numlib.Analysis.Variational.Inequality.Sensitivity.Equation
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section02.InjectiveOrientation
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section03.NormalInjective
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section06.CoherentSmoothEquivalence
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section02.RegularityDegree
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.NormalEquationStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCWeightedModel

/-!
# Strong stability of smooth convex inequality variational inequalities

The directional inverse in Theorem 5.3.24 gives the full local inverse
when the actual limiting normal-map Jacobians have a common strict sign.
This condition does not assume the printed projector Jacobian inclusion.
-/

open AffineVI Constrained ConvexAnalysis Filter Metric Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter05

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => EuclideanSpace ℝ (Fin m)

private theorem inequalityFeasible_closed_convex {g : Fin m → E → ℝ}
    (hg : ∀ i, Continuous (g i)) (hcv : ∀ i, ConvexOn ℝ univ (g i)) :
    IsClosed (inequalityFeasible g) ∧ Convex ℝ (inequalityFeasible g) := by
  have he : inequalityFeasible g = ⋂ i, {y | g i y ≤ 0} := by
    ext y
    simp [inequalityFeasible]
  rw [he]
  exact ⟨isClosed_iInter fun i => isClosed_le (hg i) continuous_const,
    convex_iInter fun i => by simpa using (hcv i).convex_le 0⟩

private theorem exists_piecewiseC1_normalMap_of_mfcq_crcq
    {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hFc : ContinuousOn F (inequalityFeasible g)) (hF : ContDiffAt ℝ 1 F x)
    (hgc : ∀ i, Continuous (g i)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x) :
    let K := inequalityFeasible g
    let z := x - F x
    let N := variationalInequalityNormalMap K F
    Continuous N ∧ N z = 0 ∧ ∃ (k : ℕ) (U : Set E) (r : Fin k → E → E),
      IsOpen U ∧ z ∈ U ∧ IsPiecewiseC1WithOn N r U := by
  classical
  dsimp only
  let K := inequalityFeasible g
  let z := x - F x
  let P := bestApprox K
  let N := variationalInequalityNormalMap K F
  obtain ⟨hKcl, hKcv⟩ := inequalityFeasible_closed_convex hgc hcv
  have hne : K.Nonempty := ⟨x, hx.1⟩
  have hp : P z = x := (sub_eq_zero.mp ((isVariationalInequalitySolution_iff_naturalMap_eq_zero
    hne hKcl hKcv).mp hx)).symm
  have hpC := (lipschitzWith_bestApprox hne hKcl hKcv).continuous
  have hfCp : Continuous (F ∘ P) := continuousOn_univ.mp
    (hFc.comp hpC.continuousOn (fun y _ => bestApprox_mem hne hKcl hKcv y))
  have hNc : Continuous N := (hfCp.add continuous_id).sub hpC
  have hNz : N z = 0 := by
    change F (P z) + z - P z = 0
    rw [hp]
    dsimp only [z]
    abel
  have hM' : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) g (P z) := by
    rw [hp, show (fun (i : Fin 0) (_ : E) => i.elim0 : Fin 0 → E → ℝ) = fun _ _ => 0
      from funext fun i => i.elim0]
    exact hM
  have hg' (i : Fin m) : ContDiffAt ℝ 2 (g i) (P z) := hp.symm ▸ hg i
  have hCRC' : IsInequalityCRCQPoint g (P z) := hp.symm ▸ hCRC
  obtain ⟨_, q, ⟨_, hq⟩, hselect⟩ :=
    exists_supportedProjectionSelection_with_derivative_of_local_c2 hgc hcv hg' hM' hCRC'
  let I := supportedProjectionBlocks g z
  let r (j : I) (y : E) := F (q j y) + y - q j y
  have hr (j : I) : ContDiffAt ℝ 1 (r j) z := by
    have hb : q j z = x := (hq j).2.1.trans hp
    have hf : ContDiffAt ℝ 1 F (q j z) := hb.symm ▸ hF
    exact ((hf.comp z (hq j).1).add contDiffAt_id).sub (hq j).1
  have hnear : ∀ᶠ y in 𝓝 z, ∀ j : I, ContDiffAt ℝ 1 (r j) y :=
    eventually_all.mpr fun j => (hr j).eventually (by decide)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hnear.and hselect)
  let e := Fintype.equivFin I
  refine ⟨hNc, hNz, _, ball z δ, fun j => r (e.symm j), isOpen_ball, mem_ball_self hδ,
    ⟨⟨hNc.continuousOn, fun y hy => ?_⟩, fun j y hy => ((hball hy).1 _).contDiffWithinAt⟩⟩
  obtain ⟨j, hj⟩ := (hball hy).2
  refine ⟨e j, ?_⟩
  change N y = r (e.symm (e j)) y
  rw [e.symm_apply_apply]
  exact congrArg (fun p => F p + y - p) hj

private theorem isLocallyLipschitzHomeomorphAtOn_iff_model_and_sign
    (d : BrouwerDegree E) {k : ℕ} {N : E → E} {U : Set E} {r : Fin k → E → E} {z : E}
    (hU : IsOpen U) (hz : z ∈ U) (hPC : IsPiecewiseC1WithOn N r U) :
    IsLocallyLipschitzHomeomorphAtOn univ N z ↔
      Function.Injective (bouligandDerivative N z) ∧
        ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ A ∈ limitingJacobianWithin N univ z,
          0 < (σ : ℝ) * A.toLinearMap.det := by
  classical
  let D := bouligandDerivative N z
  have hLoc : IsLocallyLipschitzHomeomorphAtOn univ N z ↔
      IsLocallyLipschitzHomeomorphAtOn U N z :=
    (isLocallyLipschitzHomeomorphAtOn_iff isOpen_univ (mem_univ z)).trans
      (isLocallyLipschitzHomeomorphAtOn_iff hU hz).symm
  rw [hLoc, ← limitingJacobianWithin_eq_univ_of_mem_nhds (hU.mem_nhds hz)]
  constructor
  · intro hI
    exact ⟨(Chapter04.theorem_4_6_5_a_injective_and_nonsingular hPC hU hz hI).1,
      (Chapter04.theorem_4_6_5_a_iff_b d hPC hU hz).mp hI |>.1⟩
  · rintro ⟨hI, σ, hσ, hS⟩
    have hUnit (A : E →L[ℝ] E) (hA : A ∈ Chapter04.definition_4_6_2 U N z) : IsUnit A := by
      have hne := right_ne_zero_of_mul (hS A hA).ne'
      have hinj := LinearMap.ker_eq_bot.mp
        (not_not.mp fun h => hne (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h))
      exact ContinuousLinearMap.isUnit_iff_bijective.mpr
        ⟨hinj, A.toLinearMap.injective_iff_surjective.mp hinj⟩
    have hix := Chapter04.theorem_4_6_5_index_eq d hPC hU hz hUnit
    obtain ⟨hDc, S, hS₁⟩ := (Chapter04.lemma_4_6_1 hPC hU hz).2.1
    have hPA : IsPiecewiseAffine D :=
      ⟨hDc, S.image ContinuousLinearMap.toContinuousAffineMap, fun x => by
        obtain ⟨A, hA, hx⟩ := hS₁ x
        exact ⟨_, Finset.mem_image_of_mem _ hA, hx⟩⟩
    obtain ⟨τ, hτ, hτ'⟩ := hPA.exists_index_eq_unit_of_injective_of_degree hI d
    have hunit : d.index N z = 1 ∨ d.index N z = -1 := by
      rw [hix, hτ' 0]
      exact hτ
    exact (Chapter04.theorem_4_6_5_a_iff_b d hPC hU hz).mpr ⟨⟨σ, hσ, hS⟩, hunit⟩

/-- An actual strongly stable solution of a smooth convex inequality VI
is equivalent to a strongly stable normal-map zero and a local Lipschitz
inverse. Under MFCQ and feasible-relative CRCQ the exact directional test
also requires a common strict sign of the actual limiting Jacobians.
This gives a local inverse criterion for **Theorem 5.3.24** of
[facchinei2003finite] using the actual limiting Jacobians. -/
theorem theorem_5_3_24_of_mfcq_crcq
    (d : BrouwerDegree E) {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hFc : ContinuousOn F (inequalityFeasible g)) (hF : ContDiffAt ℝ 1 F x)
    (hgc : ∀ i, Continuous (g i)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x) :
    let K := inequalityFeasible g
    let z := x - F x
    let N := variationalInequalityNormalMap K F
    let a := IsVIStronglyStableSolution K F x
    let b := IsEquationStronglyStableZero univ N z
    let c := IsLocallyLipschitzHomeomorphAtOn univ N z
    let s := ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ A ∈ limitingJacobianWithin N univ z,
      0 < (σ : ℝ) * A.toLinearMap.det
    (a ↔ b) ∧ (b ↔ c) ∧ (c ↔ Function.Injective (bouligandDerivative N z) ∧ s) := by
  dsimp only
  let K := inequalityFeasible g
  let z := x - F x
  let N := variationalInequalityNormalMap K F
  obtain ⟨hKcl, hKcv⟩ := inequalityFeasible_closed_convex hgc hcv
  obtain ⟨hNc, hNz, k, U, r, hU, hz, hPC⟩ :=
    exists_piecewiseC1_normalMap_of_mfcq_crcq hFc hF hgc hg hcv hx hM hCRC
  obtain ⟨L, V, hV, hFV⟩ := hF.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hN : ∃ L : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith L N U := by
    obtain ⟨K', W, hW, hK'⟩ := ((Chapter04.lemma_4_6_1 hPC hU hz).1 z hz).1
    exact ⟨K', W, hW, hK'⟩
  have hVI := isVIStronglyStableSolution_iff_normalMap_of_continuousOn
    hKcl hKcv hFc hx hδ (hFV.mono hball)
  exact ⟨hVI.trans (isVIStronglyStableSolution_univ_iff_isEquationStronglyStableZero hNc),
    ⟨theorem_5_2_8_c hNc.continuousOn hN, theorem_5_2_8_b d hNc.continuousOn hNz⟩,
    isLocallyLipschitzHomeomorphAtOn_iff_model_and_sign d hU hz hPC⟩


/-- The critical models in **Theorem 5.3.24(d)–(h)** of [facchinei2003finite]
are equivalent under MFCQ and feasible-relative CRCQ. The weighted projector
is the unique solution of the critical-cone VI for each multiplier. The
four inverse and orientation tests also agree with unique solvability
of every affine critical-cone perturbation. -/
theorem theorem_5_3_24_critical_models_of_mfcq_crcq
    (d : BrouwerDegree E) {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hF : ContDiffAt ℝ 1 F x)
    (hgc : ∀ i, Continuous (g i)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x) :
    let K := inequalityFeasible g
    let z := x - F x
    let C := criticalConeAt K x (-F x)
    let N := variationalInequalityNormalMap K F
    let D := bouligandDerivative N z
    let P := bouligandDerivative (bestApprox K) z
    let A := (fderiv ℝ F x).toLinearMap
    let Λ := inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x)
    HasBouligandDerivativeAt N D z ∧ Λ.Nonempty ∧
      (Function.Injective D ↔ Function.Bijective D) ∧
      (Function.Injective D ↔ IsGloballyLipschitzHomeomorphism D) ∧
      (Function.Injective D ↔ IsCoherentlyOriented D) ∧
      ∀ ell ∈ Λ,
        let G := projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 (fun i => ell i))
        let L := (fixedInequalityLagrangianJacobian F g x ell).toEuclideanLin
        let H := variationalInequalityNormalMap C L
        G.IsCoercive ∧ (∀ v, IsVariationalInequalitySolution G 0 v C (P v)) ∧
          D = directionalNormalModel A P ∧
          (Function.Injective D ↔ Function.Injective H) ∧
          (Function.Bijective D ↔ Function.Bijective H) ∧
          (IsGloballyLipschitzHomeomorphism D ↔ IsGloballyLipschitzHomeomorphism H) ∧
          (IsCoherentlyOriented D ↔ IsCoherentlyOriented H) ∧
          (Function.Injective D ↔ ∀ q : E, ∃! y, IsVariationalInequalitySolution
            (fun v => q + L v) 0 0 C y) := by
  classical
  dsimp only
  let K := inequalityFeasible g
  let z := x - F x
  let N := variationalInequalityNormalMap K F
  let D := bouligandDerivative N z
  let P := bouligandDerivative (bestApprox K) z
  let A := (fderiv ℝ F x).toLinearMap
  let Λ := inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x)
  obtain ⟨C, hC, hpoly, _, hN, hNonempty, hModel⟩ :=
    theorem_5_4_12_weighted_directional_model_of_local_c2 hF hgc hg hcv hx hM hCRC
  have hI : ((Finset.univ.filter fun i => g i x = 0 : Finset (Fin m)) : Set (Fin m)) =
      activeSet g x := by
    ext i
    simp [mem_activeSet]
  rw [hI] at hNonempty hModel
  have hD : D = directionalNormalModel A P := hN.bouligandDerivative_eq
  have hDDeriv : HasBouligandDerivativeAt N D z := hD.symm ▸ hN
  have hne : (C : Set E).Nonempty := ⟨0, C.zero_mem⟩
  have hm (ell : M) (hell : ell ∈ Λ) :
      let G := projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 (fun i => ell i))
      let L := (fixedInequalityLagrangianJacobian F g x ell).toEuclideanLin
      let H := variationalInequalityNormalMap (C : Set E) L
      G.IsCoercive ∧ (∀ v, IsVariationalInequalitySolution G 0 v (C : Set E) (P v)) ∧
        (Function.Injective D ↔ Function.Injective H) ∧
        (Function.Bijective D ↔ Function.Bijective H) ∧
        (IsGloballyLipschitzHomeomorphism D ↔ IsGloballyLipschitzHomeomorphism H) ∧
        (IsCoherentlyOriented D ↔ IsCoherentlyOriented H) ∧
        (Function.Injective D ↔ ∀ q : E, ∃! y, IsVariationalInequalitySolution
          (fun v => q + L v) 0 0 (C : Set E) y) ∧
        (Function.Injective D ↔ Function.Bijective D) ∧
        (Function.Injective D ↔ IsGloballyLipschitzHomeomorphism D) ∧
        (Function.Injective D ↔ IsCoherentlyOriented D) := by
    dsimp only
    let G := projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 (fun i => ell i))
    let L := (fixedInequalityLagrangianJacobian F g x ell).toEuclideanLin
    let H := variationalInequalityNormalMap (C : Set E) L
    obtain ⟨hG, hP, hL⟩ := hModel ell hell
    have hα := directionalNormalModel_invertibility_iff (A := A) hpoly hG hP
    dsimp only at hα
    rw [← hD, ← hL] at hα
    have hPA : IsPiecewiseAffine H := isPiecewiseAffine_normalMap L hpoly hne
    have hH : Function.Injective H ↔ IsCoherentlyOriented H :=
      ⟨fun hi => hPA.isCoherentlyOriented_of_injective_of_degree hi d,
        fun hs => AffineVI.injective_normalMap_of_isOpenMap hpoly hne L (hs.isOpenMap_of_degree d)⟩
    have hH₂ : Function.Injective H ↔ Function.Bijective H :=
      ⟨fun hi => hPA.bijective_of_injective_of_degree hi d, Function.Bijective.injective⟩
    obtain ⟨e, he, hInv, _, _, _⟩ :=
      normalMap_coercive_homeomorph hne hpoly.isClosed hpoly.convex hG
    let S := variationalInequalityNormalMap (C : Set E) G
    have heS : (e : E → E) = S := he
    have hSP : IsPiecewiseAffine S := isPiecewiseAffine_normalMap G hpoly hne
    have hSI : Function.Injective S := heS ▸ e.injective
    have hSB : Function.Bijective S := heS ▸ e.bijective
    have hSO := hSP.isCoherentlyOriented_of_injective_of_degree hSI d
    obtain ⟨Q, hQ, hLeft, _⟩ := hSP.exists_inverse_of_bijective hSB
    have hQe : Q = (e.symm : E → E) := by
      funext v
      have hv := hLeft (e.symm v)
      change Q (S (e.symm v)) = e.symm v at hv
      rwa [← heS, e.apply_symm_apply] at hv
    have hOinv : IsCoherentlyOriented (e.symm : E → E) :=
      (hQe ▸ hQ).isCoherentlyOriented_of_injective_of_degree e.symm.injective d
    have hEqP (v : E) :
        P v = coerciveProjection hne hpoly.isClosed hpoly.convex hG v := by
      obtain ⟨c, hc, hm⟩ := hG
      exact IsVariationalInequalitySolution.unique hc hm.isStronglyMonotoneWith (hP v)
        (coerciveProjection_spec hne hpoly.isClosed hpoly.convex ⟨c, hc, hm⟩ v)
    have hDComp : D = H ∘ e.symm := by
      funext v
      rw [hD]
      change directionalNormalModel A P v = H (e.symm v)
      rw [show e.symm v = _ from congrFun hInv v, ← hEqP]
      simpa only [H, L, hL] using
        directionalNormalModel_eq_normalMap_comp (A := A) hpoly.isClosed (hP v)
    have hComp : H = D ∘ e := by
      funext v
      simp only [hDComp, Function.comp_apply, e.symm_apply_apply]
    have hOr : IsCoherentlyOriented D ↔ IsCoherentlyOriented H :=
      ⟨fun hs => hComp.symm ▸ hs.comp (heS.symm ▸ hSO), fun hs => hDComp.symm ▸ hs.comp hOinv⟩
    have hBij : Function.Injective D ↔ Function.Bijective D :=
      hα.1.trans (hH₂.trans hα.2.1.symm)
    have hAVI := variationalInequalityNormalMap_bijective_iff (F := L)
      hne hpoly.isClosed hpoly.convex
    exact ⟨hG, hP, hα.1, hα.2.1, hα.2.2.1, hOr,
      hBij.trans (hα.2.1.trans hAVI), hBij,
      hBij.trans hα.2.2.2.symm, hα.1.trans (hH.trans hOr.symm)⟩
  obtain ⟨ell, hell⟩ := hNonempty
  obtain ⟨_, _, _, _, _, _, _, hBij, hHomeo, hOrient⟩ := hm ell hell
  refine ⟨hDDeriv, ⟨ell, hell⟩, hBij, hHomeo, hOrient, fun ell hell => ?_⟩
  obtain ⟨hG, hP, hi, hb, hh, ho, hu, _, _, _⟩ := hm ell hell
  rw [← hC]
  exact ⟨hG, hP, hD, hi, hb, hh, ho, hu⟩


/-- The implication from the directional inverse to strong stability in
**Theorem 5.3.24** follows under the normal-map limiting-Jacobian inclusion
used in the printed proof. -/
theorem theorem_5_3_24_a_iff_d_of_normalJacobian_subset
    (d : BrouwerDegree E) {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hFc : ContinuousOn F (inequalityFeasible g)) (hF : ContDiffAt ℝ 1 F x)
    (hgc : ∀ i, Continuous (g i)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x)
    (hSub : let N := variationalInequalityNormalMap (inequalityFeasible g) F
      limitingJacobianWithin N univ (x - F x) ⊆
        limitingJacobianWithin (bouligandDerivative N (x - F x)) univ 0) :
    IsVIStronglyStableSolution (inequalityFeasible g) F x ↔ Function.Injective
      (bouligandDerivative (variationalInequalityNormalMap (inequalityFeasible g) F)
        (x - F x)) := by
  have h := theorem_5_3_24_of_mfcq_crcq d hFc hF hgc hg hcv hx hM hCRC
  dsimp only at h
  let P := IsLocallyLipschitzHomeomorphAtOn univ
    (variationalInequalityNormalMap (inequalityFeasible g) F) (x - F x)
  have he : IsVIStronglyStableSolution (inequalityFeasible g) F x ↔ P := h.1.trans h.2.1
  refine ⟨fun hs => (h.2.2.mp (he.mp hs)).1, fun hi => he.mpr ?_⟩
  obtain ⟨_, _, _, U, r, hU, hz, hPC⟩ :=
    exists_piecewiseC1_normalMap_of_mfcq_crcq hFc hF hgc hg hcv hx hM hCRC
  have hHomeo := (Chapter04.theorem_4_6_5_c_iff_d hPC hU hz).mpr
    ((Chapter04.theorem_4_6_5_d_iff_e d hPC hU hz).mpr hi)
  have hSub' : limitingJacobianWithin (variationalInequalityNormalMap (inequalityFeasible g) F)
      U (x - F x) ⊆ limitingJacobianWithin
        (bouligandDerivative (variationalInequalityNormalMap (inequalityFeasible g) F) (x - F x))
        univ 0 := by
    rw [limitingJacobianWithin_eq_univ_of_mem_nhds (hU.mem_nhds hz)]
    exact hSub
  have hLoc := Chapter04.theorem_4_6_5_c_implies_a_of_limitingJacobian_subset
    d hPC hU hz hSub' hHomeo
  exact (isLocallyLipschitzHomeomorphAtOn_iff isOpen_univ (mem_univ _)).mpr
    ((isLocallyLipschitzHomeomorphAtOn_iff hU hz).mp hLoc)

end FacchineiPang.Chapter05
