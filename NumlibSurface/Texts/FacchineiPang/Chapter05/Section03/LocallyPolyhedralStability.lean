/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.Homeomorphism
import Numlib.Analysis.Calculus.PiecewiseAffine.InjectiveDegree
import Numlib.Analysis.InnerProductSpace.Projection.CriticalConeGeometry
import Numlib.Analysis.InnerProductSpace.Projection.LocalAgreement
import Numlib.Analysis.Variational.Inequality.Sensitivity.Equation
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongStabilityOn
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section02.StrongBouligandStability

/-!
# Exact directional stability for locally polyhedral feasible sets
-/

open ConvexAnalysis Filter Metric Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The equivalence of strong VI stability and injectivity of the exact
directional normal map in **Theorem 5.3.24(a),(d)** of [facchinei2003finite]
holds for a locally polyhedral feasible set. The local polyhedron can have
dependent active normals, and its inequality representation is immaterial. -/
theorem theorem_5_3_24_a_iff_d_of_locally_polyhedral (d : BrouwerDegree E)
    {K Q : Set E} {F : E → E} {x : E} (hKcl : IsClosed K) (hKcv : Convex ℝ K)
    (hQ : Polyhedral Q) (hlocal : ∀ᶠ y in 𝓝 x, y ∈ K ↔ y ∈ Q)
    (hFc : ContinuousOn F K) (hF : ContDiffAt ℝ 1 F x)
    (hx : IsVariationalInequalitySolution F 0 0 K x) :
    IsVIStronglyStableSolution K F x ↔ Function.Injective
      (bouligandDerivative (variationalInequalityNormalMap K F) (x - F x)) := by
  classical
  let z := x - F x
  let N := variationalInequalityNormalMap K F
  have hKne : K.Nonempty := ⟨x, hx.1⟩
  have hPx : bestApprox K z = x := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hKne hKcl hKcv).mp hx)).symm
  have hnear : ∀ᶠ y in 𝓝 (bestApprox K z), y ∈ K ↔ y ∈ Q := hPx.symm ▸ hlocal
  have hQne : Q.Nonempty := ⟨x, hlocal.self_of_nhds.mp hx.1⟩
  have hP := bestApprox_eventuallyEq_of_eventually_mem_iff hKne hKcl hKcv
    hQ.isClosed hQ.convex hnear
  let C := projectionCriticalCone Q z
  let D := bestApprox C
  have hQlin := hQ.eventuallyEq_bestApprox_add_criticalCone hQne z
  have hlocalP : bestApprox K =ᶠ[𝓝 z] fun y => bestApprox K z + D (y - z) := by
    rw [hP.self_of_nhds]
    exact hP.trans hQlin
  obtain ⟨cone, he, hcone⟩ := hQ.exists_closed_projectionCriticalCone hQne z
  have hD : IsPiecewiseLinear D := by
    change IsPiecewiseLinear (bestApprox (projectionCriticalCone Q z))
    rw [he]
    exact (he ▸ hQ.polyhedral_projectionCriticalCone hQne z).isPiecewiseLinear_bestApprox_of_isCone
      (isCone_coe_pointedCone cone) cone.zero_mem
  have hDl : LipschitzWith 1 D := by
    change LipschitzWith 1 (bestApprox (projectionCriticalCone Q z))
    rw [he]
    exact lipschitzWith_bestApprox ⟨0, cone.zero_mem⟩ hcone cone.convex
  have hDh (t : ℝ) (ht : 0 ≤ t) (v : E) : D (t • v) = t • D v := by
    change bestApprox (projectionCriticalCone Q z) (t • v) =
      t • bestApprox (projectionCriticalCone Q z) v
    rw [he, bestApprox_pointedCone_nonneg_smul cone hcone t ht]
  have hDP := hDl.hasStrongBouligandDerivativeAt_of_eventuallyEq hDh hlocalP
  let G (y : E) := F y - y
  let A := fderiv ℝ F x - ContinuousLinearMap.id ℝ E
  have hG : HasStrictFDerivAt G A (bestApprox K z) := by
    rw [hPx]
    exact (hF.hasStrictFDerivAt_fderiv one_ne_zero).sub
      (ContinuousLinearMap.id ℝ E).hasStrictFDerivAt
  have hGD := hDP.comp_hasStrictFDerivAt hG
  let B (v : E) := A (D v) + v
  have hN₀ : N z = 0 := by
    change F (bestApprox K z) + z - bestApprox K z = 0
    rw [hPx]
    dsimp only [z]
    abel
  have hB : HasStrongBouligandDerivativeAt N B z := by
    refine ⟨?_, ?_⟩
    · have hid : HasBouligandDerivativeAt (fun y : E => -y) (fun y : E => -y) z :=
        (-(ContinuousLinearMap.id ℝ E)).hasStrictFDerivAt.hasStrongBouligandDerivativeAt.1
      convert hGD.1.sub hid using 1
      · funext y
        simp only [N, variationalInequalityNormalMap, Function.comp_apply, G, sub_neg_eq_add]
        abel
      · funext v
        simp only [B, Function.comp_apply, sub_neg_eq_add]
    · convert hGD.2 using 1
      funext y
      simp only [B, N, variationalInequalityNormalMap, Function.comp_apply, G]
      abel
  have hPL := lipschitzWith_bestApprox hKne hKcl hKcv
  have hFP : Continuous (F ∘ bestApprox K) := continuousOn_univ.mp
    (hFc.comp hPL.continuous.continuousOn fun y _ => bestApprox_mem hKne hKcl hKcv y)
  have hNcont : Continuous N := (hFP.add continuous_id).sub hPL.continuous
  obtain ⟨L, V, hV, hLV⟩ := hF.exists_lipschitzOnWith
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  have hL := hLV.mono hrV
  have hV := isVIStronglyStableSolution_iff_normalMap_of_continuousOn
    hKcl hKcv hFc hx hr hL
  have hEq := isVIStronglyStableSolution_univ_iff_isEquationStronglyStableZero (a := z) hNcont
  have hStable := (theorem_5_2_14 isOpen_univ (mem_univ z) hNcont.continuousOn hN₀
    ⟨B, hB⟩).2.1.symm
  have hPA : IsPiecewiseLinear B := by
    obtain ⟨hDc, S, hS⟩ := hD
    let T (P : E →L[ℝ] E) := A.comp P + ContinuousLinearMap.id ℝ E
    refine ⟨(A.continuous.comp hDc).add continuous_id, S.image T, fun y => ?_⟩
    obtain ⟨P, hP, hy⟩ := hS y
    exact ⟨T P, Finset.mem_image_of_mem T hP, by simp [B, T, hy]⟩
  have hInv := hPA.isGloballyLipschitzHomeomorphism_iff_bijective
  change IsVIStronglyStableSolution K F x ↔ Function.Injective (bouligandDerivative N z)
  rw [hB.1.bouligandDerivative_eq] at hStable ⊢
  exact (hV.trans (hEq.trans (hStable.trans hInv))).trans
    ⟨fun h => h.1, fun hi => ⟨hi, hPA.surjective_of_injective_of_degree hi d⟩⟩

end FacchineiPang.Chapter05
