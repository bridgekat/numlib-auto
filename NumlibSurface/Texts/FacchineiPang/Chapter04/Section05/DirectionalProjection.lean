/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.PiecewiseSmooth
import Numlib.Analysis.InnerProductSpace.Projection.RelaxedMultiplierContinuity
import Numlib.Analysis.InnerProductSpace.Projection.RelaxedMultiplierSelection
import Numlib.Analysis.InnerProductSpace.Projection.WeightedDirectional
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section05.WeightedDifferentiability

/-!
# Directional and Fréchet differentiability under feasible-neighborhood CRCQ
-/

open Constrained ConvexAnalysis Filter InnerProductSpace Set Topology

namespace FacchineiPang.Chapter04

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 4.5.3** of [facchinei2003finite] assuming nearby original
projection multipliers exist. For each base multiplier, the weighted projection
VI on the critical cone has the directional derivative as its unique solution. -/
theorem theorem_4_5_3_of_eventually_hasProjectionMultiplier
    {g : Fin m → E → ℝ} (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (x : E)
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    (hm : ∀ᶠ y in 𝓝 x, HasProjectionMultiplier g y) :
    let K := inequalityFeasible g
    let P := bestApprox K
    let D := bouligandDerivative P x
    HasBouligandDerivativeAt P D x ∧
      ∀ l ∈ projectionMultiplierSet g x,
        let M := projectionNewtonMetric g Finset.univ (P x) (WithLp.toLp 2 fun j ↦ l j)
        ∀ d u, IsVariationalInequalitySolution
          (fun v ↦ M v - d) 0 0 (projectionCriticalCone K x) u ↔ u = D d := by
  let K := inequalityFeasible g
  let P := bestApprox K
  obtain ⟨_, U, hU, hxU, k, _, f, hf⟩ :=
    exists_piecewiseC1WithOn_bestApprox_of_eventually_hasProjectionMultiplier hg hcv hc hm
  have hfx (j : Fin k) : HasFDerivAt (f j) (fderiv ℝ (f j) x) x :=
    ((hf.2 j x hxU).contDiffAt (hU.mem_nhds hxU)).differentiableAt_one.hasFDerivAt
  have hB := (hf.hasBouligandDerivativeAt
    (J := fun j y ↦ fderiv ℝ (f j) y) hU hxU hfx).1
  refine ⟨hB, fun l hl d u ↦ ?_⟩
  let M := projectionNewtonMetric g Finset.univ (P x) (WithLp.toLp 2 fun j ↦ l j)
  have hnear := eventually_nonempty_relaxedProjectionMultiplierSet g x hm
  have hdist := tendsto_infDist_relaxedProjectionMultiplierSet hg hcv hc hm hl
  obtain ⟨w, hw, hwl⟩ := exists_tendsto_relaxedProjectionMultiplier hnear hdist
  have hray : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have h : ContinuousAt (fun t : ℝ ↦ x + t • d) 0 := by fun_prop
    simpa only [zero_smul, add_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hsol := isVariationalInequalitySolution_weightedProjection_of_tendsto_multipliers
    hg hcv ⟨P x, hc.1⟩ (hB.2 d) hl (hray.eventually hw) (hwl.comp hray)
  have hM : M.IsCoerciveWith 1 :=
    projectionNewtonMetric_isCoerciveWith_one hg hcv _ _ _ fun j ↦ hl.1 j
  have hmono : IsStronglyMonotoneWith ℝ (fun v ↦ M v - d) 1 := by
    intro a b
    change 1 * ‖a - b‖ ^ 2 ≤ inner ℝ ((M a - d) - (M b - d)) (a - b)
    rw [sub_sub_sub_cancel_right, ← map_sub]
    exact hM (a - b)
  exact ⟨fun hu ↦ IsVariationalInequalitySolution.unique one_pos hmono hu hsol,
    fun hu ↦ hu.symm ▸ hsol⟩

/-- **Corollary 4.5.5** of [facchinei2003finite] assuming nearby original
projection multipliers exist. -/
theorem corollary_4_5_5_of_eventually_hasProjectionMultiplier
    {g : Fin m → E → ℝ} (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (x : E)
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    (hm : ∀ᶠ y in 𝓝 x, HasProjectionMultiplier g y) :
    let K := inequalityFeasible g
    let Diff := DifferentiableAt ℝ (bestApprox K) x
    (Diff ↔ ∃ S : Submodule ℝ E, projectionCriticalCone K x = (S : Set E)) ∧
      (Diff ↔ IsNondegenerateVISolution K (fun y ↦ y - x) (bestApprox K x)) ∧
      (x ∈ K →
        (Diff ↔ ∃ S : Submodule ℝ E, posTangentConeAt K x = (S : Set E)) ∧
        (Diff ↔ (0 : E) ∈ intrinsicInterior ℝ (normalCone (innerₗ E) K x))) := by
  let K := inequalityFeasible g
  have hK : K = ⋂ j, {q | g j q ≤ 0} := by ext q; simp [K, inequalityFeasible]
  have hKcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun j ↦ isClosed_le (hg j).continuous continuous_const
  have hKcv : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j ↦ by simpa using (hcv j).convex_le 0
  obtain ⟨l, hl⟩ := (projectionMultiplierSet_nonempty_iff g x).mpr (mem_of_mem_nhds hm)
  obtain ⟨hB, hVI⟩ := theorem_4_5_3_of_eventually_hasProjectionMultiplier hg hcv x hc hm
  exact corollary_4_5_5_of_weightedVI hKcl hKcv ⟨_, hc.1⟩ x hB (hVI l hl)

end FacchineiPang.Chapter04
