/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.InjectiveDegree
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.WeightedStrongStability

/-!
# Injectivity of the weighted critical normal model
-/

open AffineVI ConvexAnalysis Metric Set
open scoped NNReal

namespace FacchineiPang.Chapter05

variable {n : ℕ} {ι : Type*} [Nonempty ι]
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem isPiecewiseLinear_normalMap_conic {C : PointedCone ℝ E}
    (hC : Polyhedral (C : Set E)) (A : E →ₗ[ℝ] E) :
    IsPiecewiseLinear (variationalInequalityNormalMap (C : Set E) A) := by
  classical
  obtain ⟨hPc, S, hS⟩ := hC.isPiecewiseLinear_bestApprox_of_isCone
    (isCone_coe_pointedCone C) C.zero_mem
  let T (P : E →L[ℝ] E) := A.toContinuousLinearMap.comp P + ContinuousLinearMap.id ℝ E - P
  refine ⟨((A.continuous_of_finiteDimensional.comp hPc).add continuous_id).sub hPc,
    S.image T, fun v => ?_⟩
  obtain ⟨P, hP, hv⟩ := hS v
  exact ⟨T P, Finset.mem_image_of_mem T hP, by
    simp only [T, variationalInequalityNormalMap, ContinuousLinearMap.comp_apply,
      sub_apply, add_apply, ContinuousLinearMap.id_apply, hv]
    rfl⟩

/-- The injective-model alternative in **Theorem 5.3.24** of
[facchinei2003finite], with the common weighted representation and strong
Bouligand model as hypotheses. The conic linear normal map is proper and
its degree gives surjectivity. -/
theorem theorem_5_3_24_of_weighted_projection_injective (d : BrouwerDegree E)
    {K : Set E} {F : E → E} {a : E}
    (hK : IsClosed K) (hc : Convex ℝ K) (hF : Continuous F)
    (ha : IsVariationalInequalitySolution F 0 0 K a)
    {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0} (hL : LipschitzOnWith L F (ball a δ))
    {C : PointedCone ℝ E} (hC : Polyhedral (C : Set E))
    {A : E →ₗ[ℝ] E} {P : E → E} {G : ι → E →ₗ[ℝ] E}
    (hG : ∀ i, (G i).IsCoercive)
    (hP : ∀ i v, IsVariationalInequalitySolution (G i) 0 v (C : Set E) (P v))
    (hB : HasStrongBouligandDerivativeAt (variationalInequalityNormalMap K F)
      (directionalNormalModel A P) (a - F a)) :
    IsVIStronglyStableSolution K F a ↔ Function.Injective (directionalNormalModel A P) := by
  let B := directionalNormalModel A P
  obtain ⟨i⟩ := ‹Nonempty ι›
  let M := A + G i - 1
  let N := variationalInequalityNormalMap (C : Set E) M
  have hLinear : IsPiecewiseLinear N := isPiecewiseLinear_normalMap_conic hC M
  have hN := directionalNormalModel_invertibility_iff (A := A) hC (hG i) (hP i)
  have h := theorem_5_3_24_of_weighted_projection d hK hc hF ha hδ hL hC hG hP hB
  have hs : IsVIStronglyStableSolution K F a ↔ Function.Bijective B :=
    h.1.trans (h.2.2.1.trans h.2.2.2.1)
  refine ⟨fun ht => (hs.mp ht).1, fun hb => hs.mpr (hN.2.1.mpr ?_)⟩
  have hi : Function.Injective N := hN.1.mp hb
  exact ⟨hi, hLinear.surjective_of_injective_of_degree hi d⟩

end FacchineiPang.Chapter05
