/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCNormalMap
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.WeightedStrongStability

/-!
# Strong stability from strong coherent orientation
-/

open AffineVI Constrained ConvexAnalysis Metric Set
open scoped NNReal

namespace FacchineiPang.Chapter05

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => EuclideanSpace ℝ ι

/-- The fixed-parameter strong stability conclusion of **Theorem 5.4.12(a)**
of [facchinei2003finite]. The weighted strong Bouligand model, Brouwer degree
data, and injectivity criterion for a coherently oriented polyhedral normal
map are explicit. -/
theorem theorem_5_4_12_strongly_stable_of_scoc (d : BrouwerDegree E)
    {K : Set E} {F : E → E} {x : E} (hK : IsClosed K) (hc : Convex ℝ K)
    (hF : Continuous F) (hx : IsVariationalInequalitySolution F 0 0 K x)
    {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0} (hL : LipschitzOnWith L F (ball x δ))
    (I : Finset ι) (a : ι → E) (B : M → Matrix (Fin n) (Fin n) ℝ) (ell : M)
    (hext : ell ∈ extremePoints ℝ (inequalityMultiplierSet I a (F x)))
    (hscoc : HasStrongCoherentOrientation I a (F x) B)
    (hTan : posTangentConeAt K x = directionalLinearizedFeasible I a (fun _ => 0))
    {C : PointedCone ℝ E} (hC : Polyhedral (C : Set E))
    (hcrit : (C : Set E) = criticalConeAt K x (-F x))
    {Q G : E →ₗ[ℝ] E} {P : E → E}
    (hG : G.IsCoercive)
    (hP : ∀ v, IsVariationalInequalitySolution G 0 v (C : Set E) (P v))
    (hB : HasStrongBouligandDerivativeAt (variationalInequalityNormalMap K F)
      (directionalNormalModel Q P) (x - F x))
    (hMatrix : (B ell).toEuclideanLin = Q + G - 1)
    (hInj : IsCoherentlyOriented
      (variationalInequalityNormalMap (C : Set E) (B ell).toEuclideanLin) →
      Function.Injective (variationalInequalityNormalMap (C : Set E) (B ell).toEuclideanLin)) :
    IsVIStronglyStableSolution K F x := by
  have hor := theorem_5_4_12_base_critical_cone_orientation I a (F x) B ell hext hscoc hTan
  rw [← hcrit] at hor
  have hBij : Function.Bijective
      (variationalInequalityNormalMap (C : Set E) ((Q + G - 1 : E →ₗ[ℝ] E) : E → E)) := by
    rw [← hMatrix]
    exact ⟨hInj hor, hor.surjective_of_degree d⟩
  have hs := theorem_5_3_24_of_weighted_projection d hK hc hF hx hδ hL hC
    (G := fun _ : Unit => G) (fun _ => hG) (fun _ => hP) hB
  exact hs.1.mpr (hs.2.2.1.mpr (hs.2.2.2.1.mpr ((hs.2.2.2.2 ()).2.1.mpr hBij)))

/-- The fixed-parameter strong stability in **Theorem 5.4.12(a)** of
[facchinei2003finite] follows from SCOC and the weighted Bouligand model.
The ambient Brouwer degree is explicit. -/
theorem theorem_5_4_12_strongly_stable_of_scoc_of_weighted_projection
    (d : BrouwerDegree E)
    {K : Set E} {F : E → E} {x : E} (hK : IsClosed K) (hc : Convex ℝ K)
    (hF : Continuous F) (hx : IsVariationalInequalitySolution F 0 0 K x)
    {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0} (hL : LipschitzOnWith L F (ball x δ))
    (I : Finset ι) (a : ι → E) (B : M → Matrix (Fin n) (Fin n) ℝ) (ell : M)
    (hext : ell ∈ extremePoints ℝ (inequalityMultiplierSet I a (F x)))
    (hscoc : HasStrongCoherentOrientation I a (F x) B)
    (hTan : posTangentConeAt K x = directionalLinearizedFeasible I a (fun _ => 0))
    {C : PointedCone ℝ E} (hC : Polyhedral (C : Set E))
    (hcrit : (C : Set E) = criticalConeAt K x (-F x))
    {Q G : E →ₗ[ℝ] E} {P : E → E}
    (hG : G.IsCoercive)
    (hP : ∀ v, IsVariationalInequalitySolution G 0 v (C : Set E) (P v))
    (hB : HasStrongBouligandDerivativeAt (variationalInequalityNormalMap K F)
      (directionalNormalModel Q P) (x - F x))
    (hMatrix : (B ell).toEuclideanLin = Q + G - 1) :
    IsVIStronglyStableSolution K F x :=
  theorem_5_4_12_strongly_stable_of_scoc d hK hc hF hx hδ hL I a B ell hext hscoc hTan
    hC hcrit hG hP hB hMatrix (Chapter04.theorem_4_3_1 d hC ⟨0, C.zero_mem⟩ (B ell))

end FacchineiPang.Chapter05
