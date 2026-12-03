/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.Inverse
import Numlib.Analysis.Variational.Inequality.AffineUniqueSolvability
import Numlib.Analysis.Variational.Inequality.Sensitivity.DirectionalCriticalModel

/-!
# Invertibility of the weighted normal model
-/

open ConvexAnalysis Set

namespace AffineVI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {C : PointedCone ℝ E} {A G : E →ₗ[ℝ] E} {P : E → E}

/-- A metric change by the weighted projection preserves injectivity and
bijectivity. For a polyhedral critical cone it preserves the global
bi-Lipschitz homeomorphism criterion as well. -/
theorem directionalNormalModel_invertibility_iff (hC : Polyhedral (C : Set E))
    (hG : G.IsCoercive) (hP : ∀ v, IsVariationalInequalitySolution G 0 v (C : Set E) (P v)) :
    let N := variationalInequalityNormalMap (C : Set E) ((A + G - 1 : E →ₗ[ℝ] E) : E → E)
    let B := directionalNormalModel A P
    (Function.Injective B ↔ Function.Injective N) ∧
      (Function.Bijective B ↔ Function.Bijective N) ∧
      (IsGloballyLipschitzHomeomorphism B ↔ IsGloballyLipschitzHomeomorphism N) ∧
      (IsGloballyLipschitzHomeomorphism B ↔ Function.Bijective B) := by
  let N := variationalInequalityNormalMap (C : Set E) ((A + G - 1 : E →ₗ[ℝ] E) : E → E)
  let B := directionalNormalModel A P
  have hne : (C : Set E).Nonempty := ⟨0, C.zero_mem⟩
  let Q := coerciveProjection hne hC.isClosed hC.convex hG
  let M := variationalInequalityNormalMap (C : Set E) G
  have hPQ : P = Q := by
    funext v
    obtain ⟨c, hc, hm⟩ := hG
    exact IsVariationalInequalitySolution.unique hc hm.isStronglyMonotoneWith (hP v)
      (coerciveProjection_spec hne hC.isClosed hC.convex ⟨c, hc, hm⟩ v)
  obtain ⟨e, he, hI, _, _, _⟩ := normalMap_coercive_homeomorph hne hC.isClosed hC.convex hG
  change (e : E → E) = M at he
  have hBE : B = N ∘ e.symm := by
    funext v
    change directionalNormalModel A P v = N (e.symm v)
    rw [show e.symm v = Q v - G (Q v) + v from congrFun hI v, ← hPQ]
    exact directionalNormalModel_eq_normalMap_comp hC.isClosed (hP v)
  have hPN : IsPiecewiseAffine N := isPiecewiseAffine_normalMap _ hC hne
  have hPM : IsPiecewiseAffine M := isPiecewiseAffine_normalMap G hC hne
  have hbM : Function.Bijective M := he ▸ e.bijective
  obtain ⟨g, hg, hLeft, _⟩ := hPM.exists_inverse_of_bijective hbM
  have hge : g = (e.symm : E → E) := by
    funext v
    have h := hLeft (e.symm v)
    change g (M (e.symm v)) = e.symm v at h
    rwa [← he, e.apply_symm_apply] at h
  have hPB : IsPiecewiseAffine B := hBE ▸ hPN.comp (hge ▸ hg)
  have hinj : Function.Injective B ↔ Function.Injective N := by
    rw [hBE]
    refine ⟨fun h x y hxy => ?_, fun h => h.comp e.symm.injective⟩
    have hz : (N ∘ e.symm) (e x) = (N ∘ e.symm) (e y) := by
      simpa only [Function.comp_apply, e.symm_apply_apply] using hxy
    exact e.injective (h hz)
  have hsurj : Function.Surjective B ↔ Function.Surjective N := by
    rw [hBE]
    exact ⟨fun h => Function.Surjective.of_comp h, fun h => h.comp e.symm.surjective⟩
  have hbij : Function.Bijective B ↔ Function.Bijective N := and_congr hinj hsurj
  have hBH := hPB.isGloballyLipschitzHomeomorphism_iff_bijective
  have hNH := hPN.isGloballyLipschitzHomeomorphism_iff_bijective
  exact ⟨hinj, hbij, hBH.trans (hbij.trans hNH.symm), hBH⟩

end AffineVI
