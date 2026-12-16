/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.DirectionalCriticalModel
import Numlib.Analysis.Variational.Inequality.Sensitivity.NormalResidualStability
import Numlib.Analysis.Variational.Inequality.Sensitivity.PolyhedralLinearization

/-!
# Stability from a polyhedral critical cone
-/

open AffineVI Metric Set

namespace ConvexAnalysis.Polyhedral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {F : E → E} {a : E}

/-- The canonical lift of a VI solution to normal coordinates gives
the corresponding critical cone of the projector. -/
theorem projectionCriticalCone_eq_criticalConeAt_of_isSolution (hK : Polyhedral K)
    (ha : IsVariationalInequalitySolution F 0 0 K a) :
    projectionCriticalCone K (a - F a) = ConvexAnalysis.criticalConeAt K a (-F a) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hne : K.Nonempty := ⟨a, ha.1⟩
  have hp : bestApprox K (a - F a) = a := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK.isClosed hK.convex).mp ha)).symm
  simp only [projectionCriticalCone, hp, sub_sub_cancel_left]

private theorem hasBouligandDerivativeAt_critical (hK : Polyhedral K)
    (ha : IsVariationalInequalitySolution F 0 0 K a) (hFd : ContDiffAt ℝ 1 F a) :
    HasBouligandDerivativeAt (variationalInequalityNormalMap K F)
      (variationalInequalityNormalMap (ConvexAnalysis.criticalConeAt K a (-F a))
        (fderiv ℝ F a)) (a - F a) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hne : K.Nonempty := ⟨a, ha.1⟩
  have hp : bestApprox K (a - F a) = a := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK.isClosed hK.convex).mp ha)).symm
  simpa only [hp, hK.projectionCriticalCone_eq_criticalConeAt_of_isSolution ha] using
    (hK.hasStrongBouligandDerivativeAt_normalMap hne (a - F a)
      (show ContDiffAt ℝ 1 F (bestApprox K (a - F a)) by rwa [hp])).1

/-- Stability of a polyhedral VI follows when all nonnegative identity
regularizations of its critical linear map have trivial kernels. -/
theorem isVIStableSolution_of_isRZero_regularized (d : BrouwerDegree E) (hK : Polyhedral K)
    (hF : Continuous F) (ha : IsVariationalInequalitySolution F 0 0 K a)
    (hFd : ContDiffAt ℝ 1 F a)
    (hR : ∀ τ ≥ (0 : ℝ), IsRZero (ConvexAnalysis.criticalConeAt K a (-F a))
      ((fderiv ℝ F a).toLinearMap + τ • LinearMap.id)) :
    IsVIStableSolution K F a := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let A := (fderiv ℝ F a).toLinearMap
  let z := a - F a
  have hZa := hK.projectionCriticalCone_eq_criticalConeAt_of_isSolution ha
  obtain ⟨C, hC, hcl⟩ := hK.exists_closed_projectionCriticalCone ⟨a, ha.1⟩ z
  rw [hZa] at hC
  have hcv : Convex ℝ (C : Set E) := (C : ConvexCone ℝ E).convex
  have hne : (C : Set E).Nonempty := ⟨0, C.zero_mem⟩
  let P := bestApprox (C : Set E)
  have hP0 : P 0 = 0 := bestApprox_eq_self_of_mem hcv C.zero_mem
  have hPc : Continuous P := (lipschitzWith_bestApprox hne hcl hcv).continuous
  let G : Unit → E →ₗ[ℝ] E := fun _ => LinearMap.id
  have hRep (τ : ℝ) (hτ : 0 ≤ τ) (v : E) :
      ∃ i, IsVariationalInequalitySolution (G i) 0 v (C : Set E) (P v) ∧
        IsRZero (C : Set E) (A + G i - 1 + τ • G i) := by
    refine ⟨(), ?_, ?_⟩
    · have hP := (bestApprox_eq_iff hne hcl hcv).mp (show bestApprox (C : Set E) v = P v from rfl)
      refine ⟨hP.1, fun y hy => ?_⟩
      have h := hP.2 y hy
      rw [inner_sub_left, sub_nonpos] at h
      simpa only [G, LinearMap.id_apply, Pi.zero_apply, add_zero, sub_zero] using h
    · change IsRZero (C : Set E) (A + 1 - 1 + τ • LinearMap.id)
      rw [add_sub_cancel_right, ← hC]
      exact hR τ hτ
  obtain ⟨hker, hi⟩ := directionalNormalModel_index_eq_one d hcl hP0 hPc hRep z
  have hB := hasBouligandDerivativeAt_critical hK ha hFd
  rw [hC] at hB
  exact hB.isVIStableSolution_of_normalMap_index_ne_zero d hK.isClosed hK.convex hF ha
    (fun v => (hker v).mp) (hi.symm ▸ one_ne_zero)

/-- A semistable polyhedral VI has an R₀ critical model. -/
theorem isRZero_of_isVISemistableSolution (hK : Polyhedral K)
    (hF : Continuous F) (hFd : ContDiffAt ℝ 1 F a)
    (hs : IsVISemistableSolution K F a) :
    IsRZero (ConvexAnalysis.criticalConeAt K a (-F a)) (fderiv ℝ F a).toLinearMap := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let A := (fderiv ℝ F a).toLinearMap
  let z := a - F a
  have ha := hs.1
  have hZa := hK.projectionCriticalCone_eq_criticalConeAt_of_isSolution ha
  obtain ⟨C, hC, hcl⟩ := hK.exists_closed_projectionCriticalCone ⟨a, ha.1⟩ z
  rw [hZa] at hC
  have hcv : Convex ℝ (C : Set E) := (C : ConvexCone ℝ E).convex
  have hne : (C : Set E).Nonempty := ⟨0, C.zero_mem⟩
  obtain ⟨L, U, hU, hL⟩ := hFd.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
  have hB := hasBouligandDerivativeAt_critical hK ha hFd
  rw [hC] at hB
  have hker := hs.bouligandDerivative_normalMap_kernel_eq_zero hK.isClosed hK.convex
    hF hδ (hL.mono hδU) hB
  rw [hC, IsRZero, kernel, rayDirections_coe_pointedCone C hcl]
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨isVariationalInequalitySolution_zero_zero_iff.mpr ⟨C.zero_mem, fun y _ => by simp⟩,
    fun u hu => ?_⟩
  obtain ⟨v, huv, hv⟩ :=
    (isVariationalInequalitySolution_iff_exists_normalMap_eq_zero hne hcl hcv).mp hu
  have hzero : v = 0 := hker v hv
  rw [huv, hzero]
  exact bestApprox_eq_self_of_mem hcv C.zero_mem

end ConvexAnalysis.Polyhedral
