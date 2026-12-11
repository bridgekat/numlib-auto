/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.WeightedCriticalInvertibility
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section02.RegularityDegree
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section02.StrongBouligandStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.NormalEquationStability

/-!
# Strong stability and the common critical model

The nonlinear projector representation and strong Bouligand
differentiability are explicit hypotheses. The weighted linear model is
transported through the metric normal map. Coherent orientation needs the
additional polyhedral orientation results.
-/

open AffineVI ConvexAnalysis Metric Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter05

variable {n : ℕ} {ι : Type*} [Nonempty ι]
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The strong stability, local inverse, and weighted affine inverse
equivalences in **Theorem 5.3.24(a)–(h)** of [facchinei2003finite] from the
common weighted strong Bouligand model. Injectivity also transfers between
weighted representations. -/
theorem theorem_5_3_24_of_weighted_projection (d : BrouwerDegree E)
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
    let z := a - F a
    let N := variationalInequalityNormalMap K F
    let B := directionalNormalModel A P
    let M (i : ι) := variationalInequalityNormalMap (C : Set E)
      ((A + G i - 1 : E →ₗ[ℝ] E) : E → E)
    (IsVIStronglyStableSolution K F a ↔ IsEquationStronglyStableZero univ N z) ∧
      (IsEquationStronglyStableZero univ N z ↔ IsLocallyLipschitzHomeomorphAtOn univ N z) ∧
      (IsEquationStronglyStableZero univ N z ↔ IsGloballyLipschitzHomeomorphism B) ∧
      (IsGloballyLipschitzHomeomorphism B ↔ Function.Bijective B) ∧
      (∀ i, (Function.Injective B ↔ Function.Injective (M i)) ∧
        (Function.Bijective B ↔ Function.Bijective (M i)) ∧
        (IsGloballyLipschitzHomeomorphism B ↔ IsGloballyLipschitzHomeomorphism (M i))) := by
  let z := a - F a
  let N := variationalInequalityNormalMap K F
  let B := directionalNormalModel A P
  have hne : K.Nonempty := ⟨a, ha.1⟩
  have hPc := (lipschitzWith_bestApprox hne hK hc).continuous
  have hNc : Continuous N := ((hF.comp hPc).add continuous_id).sub hPc
  obtain ⟨y, hy, hNy⟩ :=
    (isVariationalInequalitySolution_iff_exists_normalMap_eq_zero hne hK hc).mp ha
  have he := ((variationalInequalityNormalMap_eq_zero_iff hne hK hc).mp hNy).2
  rw [← hy] at he
  rw [he] at hNy
  have hll := hB.1.1
  have hS := theorem_5_2_14 isOpen_univ (mem_univ z) hNc.continuousOn hNy
    (show StronglyBouligandDifferentiableAt N z from ⟨B, hB⟩)
  dsimp only at hS
  rw [hB.1.bouligandDerivative_eq] at hS
  have hnorm i := directionalNormalModel_invertibility_iff (A := A) hC (hG i) (hP i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨proposition_5_3_6 hK hc hF ha hδ hL,
    ⟨theorem_5_2_8_c hNc.continuousOn hll, theorem_5_2_8_b d hNc.continuousOn hNy⟩,
    hS.2.1.symm, (hnorm i₀).2.2.2, fun i => ⟨(hnorm i).1, (hnorm i).2.1, (hnorm i).2.2.1⟩⟩

end FacchineiPang.Chapter05
