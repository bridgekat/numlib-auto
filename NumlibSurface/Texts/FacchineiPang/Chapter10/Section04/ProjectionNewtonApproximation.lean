/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.StrongNewtonApproximation
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section02.Model

/-!
# Newton approximation by the projection Newton models
-/

open Asymptotics Constrained Filter Optimization Set Topology

namespace FacchineiPang.Chapter10

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem projector_lipschitzWith {g : Fin m → E → ℝ}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    {x : E} (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x)) :
    LipschitzWith 1 (bestApprox (inequalityFeasible g)) := by
  have hK : inequalityFeasible g = ⋂ j, {p | g j p ≤ 0} := by
    ext p
    simp [inequalityFeasible]
  refine lipschitzWith_bestApprox ⟨_, hc.1⟩ ?_ ?_
  · rw [hK]
    exact isClosed_iInter fun j => isClosed_le (hg j).continuous continuous_const
  · rw [hK]
    exact convex_iInter fun j => by simpa using (hcv j).convex_le 0

/-- The uniform first-order estimate in **Proposition 10.4.2** of [facchinei2003finite].
The printed feasible-neighborhood CRCQ guarantees this estimate on all existing
models. Existence of models requires a multiplier existence condition, as the
singleton constraint in this section shows. -/
theorem proposition_10_4_2_first_order {n m : ℕ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    {x : EuclideanSpace ℝ (Fin n)}
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    {ε : ℝ} (hε : 0 < ε) :
    let P := bestApprox (inequalityFeasible g)
    ∀ᶠ y in 𝓝 x, ∀ A ∈ projectionNewtonOperators hg hcv y,
      ‖P y + A (x - y) - P x‖ ≤ ε * ‖y - x‖ :=
  projectionNewtonOperators_eventually_first_order hg hcv hc hε

/-- The first-order Newton scheme in **Proposition 10.4.2** of
[facchinei2003finite], with local existence of projection multipliers stated
explicitly. The models are the Schur-complement operators from (10.4.3). -/
theorem proposition_10_4_2_of_eventually_hasProjectionMultiplier
    {n m : ℕ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    {x : EuclideanSpace ℝ (Fin n)}
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    (hM : ∀ᶠ y in 𝓝 x, HasProjectionMultiplier g y) :
    Newton.ApproximationAt (bestApprox (inequalityFeasible g))
      (fun y => (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
        (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) ''
          projectionNewtonOperators hg hcv y) x :=
  projectionNewtonOperators_approximationAt_of_eventually_hasProjectionMultiplier hg hcv hc hM

/-- The linear scheme of **Proposition 10.4.2** of [facchinei2003finite]
satisfies Definition 7.2.2 when projection multipliers exist near the base input. -/
theorem proposition_10_4_2_scheme_of_eventually_hasProjectionMultiplier
    {g : Fin m → E → ℝ} (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) {x : E}
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    (hM : ∀ᶠ y in 𝓝 x, HasProjectionMultiplier g y) :
    Chapter07.definition_7_2_2 (bestApprox (inequalityFeasible g))
      (fun y => (fun A : E →L[ℝ] E => (A : E → E)) '' projectionNewtonOperators hg hcv y) x :=
  ⟨⟨univ, univ_mem, 1, (projector_lipschitzWith hg hcv hc).lipschitzOnWith⟩,
    proposition_10_4_2_of_eventually_hasProjectionMultiplier hg hcv hc hM⟩

/-- The strong scheme of **Proposition 10.4.2** of [facchinei2003finite],
with locally Lipschitz constraint Hessians and nearby projection multipliers. -/
theorem proposition_10_4_2_strong_of_eventually_hasProjectionMultiplier
    {g : Fin m → E → ℝ} (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) {x : E}
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    (hM : ∀ᶠ y in 𝓝 x, HasProjectionMultiplier g y)
    (hH : ∀ j, ∃ V ∈ 𝓝 (bestApprox (inequalityFeasible g) x),
      ∃ L : NNReal, LipschitzOnWith L (hessianOperator (g j)) V) :
    Chapter07.definition_7_2_2_strong (bestApprox (inequalityFeasible g))
      (fun y => (fun A : E →L[ℝ] E => (A : E → E)) '' projectionNewtonOperators hg hcv y) x := by
  refine ⟨⟨univ, univ_mem, 1, (projector_lipschitzWith hg hcv hc).lipschitzOnWith⟩, ?_⟩
  apply projectionNewtonOperators_strongApproximationAt_of_eventually_hasProjectionMultiplier
    hg hcv hc _ hM
  intro j
  dsimp only
  obtain ⟨V, hV, L, hL⟩ := hH j
  refine isBigO_iff.mpr ⟨L, ?_⟩
  filter_upwards [hV] with p hp
  simpa only [dist_eq_norm] using hL.dist_le_mul p hp _ (mem_of_mem_nhds hV)

end FacchineiPang.Chapter10
