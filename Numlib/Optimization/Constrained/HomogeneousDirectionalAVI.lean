/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Continuous
import Numlib.Analysis.InnerProductSpace.Projection.FeasibleDerivative
import Numlib.Optimization.Constrained.DirectionalMultiplierInvariance
import Numlib.Optimization.Constrained.FixedConstraintCriticalSet

/-!
# Homogeneous critical AVIs under fixed-slice CRCQ
-/

open ContinuousLinearMap ConvexAnalysis Filter InnerProductSpace Optimization Set Topology

namespace Constrained

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "E" => EuclideanSpace ℝ κ
local notation "Q" => E × ℝ
local notation "M" => EuclideanSpace ℝ ι

set_option maxHeartbeats 1200000 in
-- Compare the derivative fields along a feasible curve realizing the critical direction.
/-- Under fixed-slice CRCQ and MFCQ for a locally C² convex inequality
system, the homogeneous AVI on the critical cone has the same solution
set for every base multiplier. -/
theorem isVariationalInequalitySolution_homogeneousAVI_iff_of_crcq
    {g : ι → E → ℝ} {F : E → E} {x w : E} {l μ : M}
    (hcv : ∀ i, ConvexOn ℝ univ (g i)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hF : DifferentiableAt ℝ F x)
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x) (hC : IsInequalityCRCQPoint g x)
    (hl : l ∈ inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x))
    (hμ : μ ∈ inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x)) :
    let C := criticalConeAt (inequalityFeasible g) x (-F x)
    let L (l : M) (y : E) := F y + ∑ i, l i • gradient (g i) y
    IsVariationalInequalitySolution (fderiv ℝ (L l) x) 0 0 C w ↔
      IsVariationalInequalitySolution (fderiv ℝ (L μ) x) 0 0 C w := by
  classical
  dsimp only
  let K := inequalityFeasible g
  let C := criticalConeAt K x (-F x)
  let I := activeSet g x
  let a (i : ι) (w : Q) := gradient (g i) w.1
  let F' (q : Q) := F q.1
  let L (l : M) (y : E) := F y + ∑ i, l i • gradient (g i) y
  by_cases hw : w ∈ C
  · have hK : K = ⋂ i, {y | g i y ≤ 0} := by ext y; simp [K, inequalityFeasible]
    have hKcl : IsClosed K := by
      rw [hK]
      exact isClosed_iInter fun i =>
        isClosed_le (hcv i).locallyLipschitz.continuous continuous_const
    have hKcv : Convex ℝ K := by
      rw [hK]
      exact convex_iInter fun i => by simpa using (hcv i).convex_le 0
    have hT : w ∈ posTangentConeAt K x := hw.1
    obtain ⟨T, _, hTe⟩ := exists_isClosed_pointedCone_eq_posTangentConeAt hKcv hx.1
    have hTc : Convex ℝ (posTangentConeAt K x) := hTe ▸ T.convex
    let y (t : ℝ) := bestApprox K (x + t • w)
    let q (t : ℝ) : Q := (y t, 0)
    let q₀ : Q := (x, 0)
    have hqy : HasDerivWithinAt y w (Ici 0) 0 := by
      have h := (hasBouligandDerivativeAt_bestApprox_of_mem hKcl hKcv hx.1).2 w
      rw [bestApprox_eq_self_of_mem hTc hT] at h
      exact h
    have hq : HasDerivWithinAt q (w, 0) (Ici 0) 0 :=
      hqy.prodMk (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ))
    have hy₀ : y 0 = x := by
      simpa only [y, zero_smul, add_zero] using bestApprox_eq_self_of_mem hKcv hx.1
    have hq₀ : q 0 = q₀ := Prod.ext hy₀ rfl
    have hyt : Tendsto y (𝓝[≥] 0) (𝓝[K] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hy₀ ▸ hqy.continuousWithinAt.tendsto, ?_⟩
      exact Eventually.of_forall fun t => bestApprox_mem ⟨x, hx.1⟩ hKcl hKcv (x + t • w)
    have hF' : DifferentiableAt ℝ F' q₀ := hF.comp q₀ differentiableAt_fst
    have ha' (i : ι) : DifferentiableAt ℝ (a i) q₀ := by
      change DifferentiableAt ℝ (gradient (g i) ∘ Prod.fst) q₀
      exact (hasFDerivAt_gradient_hessianOperator (hg i)).differentiableAt.comp q₀
        differentiableAt_fst
    have hl' : l ∈ directionalCriticalMultipliers I (fun i => a i q₀) (fun _ => 0) (F' q₀) := by
      refine ⟨hl, ?_⟩
      intro ν _
      change ∑ i, ν i * (0 : ℝ) ≤ ∑ i, l i * (0 : ℝ)
      simp
    have hμ' : μ ∈ directionalCriticalMultipliers I (fun i => a i q₀) (fun _ => 0) (F' q₀) := by
      refine ⟨hμ, ?_⟩
      intro ν _
      change ∑ i, ν i * (0 : ℝ) ≤ ∑ i, μ i * (0 : ℝ)
      simp
    let B : Set ι := {i | 0 < l i ∨ 0 < μ i}
    have hB : B ⊆ I := by
      intro i hi
      by_contra hn
      rcases hi with hi | hi
      · exact hi.ne' (hl.2.1 i hn)
      · exact hi.ne' (hμ.2.1 i hn)
    have he : (B.toFinset : Set ι) = B := Set.coe_toFinset B
    have hRank : ∀ᶠ y in 𝓝[K] x,
        Module.finrank ℝ (Submodule.span ℝ (range fun i : B => gradient (g i) y)) =
        Module.finrank ℝ (Submodule.span ℝ (range fun i : B => gradient (g i) x)) := by
      filter_upwards [hC.2] with y hy
      have hB' : (B.toFinset : Set ι) ⊆ I := by rwa [he]
      have hy' := hy B.toFinset hB'
      change Module.finrank ℝ
        (Submodule.span ℝ (range fun i : (B.toFinset : Set ι) => gradient (g i) y)) =
          Module.finrank ℝ
            (Submodule.span ℝ (range fun i : (B.toFinset : Set ι) => gradient (g i) x)) at hy'
      rwa [he] at hy'
    obtain ⟨J, hJ, hind, hspan⟩ := exists_persistentGradientBasis_of_eventually_finrank_eq
      (l := 𝓝[K] x) nhdsWithin_le_nhds
      (fun i _ => (hasFDerivAt_gradient_hessianOperator (hg i)).continuousAt) hRank
    have hCompare := isDirectionalAVI_iff_of_persistentGradientBasis_along_curve hF' ha' hl' hμ'
      hq₀ hq ⟨J, hJ, hind, hyt.eventually hspan⟩
    have hPrimal := directionalCriticalPrimalSet_zero_eq_criticalConeAt
      (fun i => (hg i).differentiableAt (by decide)) hM hx
    have hL (ell : M) :
        (fun v : E => fderiv ℝ (fun q : Q => F' q + ∑ i, ell i • a i q) q₀ (v, 0)) =
          fderiv ℝ (L ell) x := by
      have hLd : DifferentiableAt ℝ (L ell) x := hF.add
        (DifferentiableAt.fun_sum fun i _ =>
          (hasFDerivAt_gradient_hessianOperator (hg i)).differentiableAt.const_smul (ell i))
      have hderiv : HasFDerivAt (fun q : Q => F' q + ∑ i, ell i • a i q)
          ((fderiv ℝ (L ell) x).comp (fst ℝ E ℝ)) q₀ := by
        change HasFDerivAt (L ell ∘ Prod.fst) _ q₀
        exact hLd.hasFDerivAt.comp q₀ hasFDerivAt_fst
      funext v
      rw [hderiv.fderiv]
      rfl
    change IsVariationalInequalitySolution (fun v =>
        fderiv ℝ (fun q : Q => F' q + ∑ i, l i • a i q) q₀ (v, 0)) 0 0
          (directionalCriticalPrimalSet I (fun i => a i q₀) (fun _ => 0) (F' q₀)) w ↔
      IsVariationalInequalitySolution (fun v =>
        fderiv ℝ (fun q : Q => F' q + ∑ i, μ i • a i q) q₀ (v, 0)) 0 0
          (directionalCriticalPrimalSet I (fun i => a i q₀) (fun _ => 0) (F' q₀)) w at hCompare
    change directionalCriticalPrimalSet I (fun i => a i q₀) (fun _ => 0) (F' q₀) = C at hPrimal
    rwa [hL l, hL μ, hPrimal] at hCompare
  · exact ⟨fun h => (hw h.1).elim, fun h => (hw h.1).elim⟩

end Constrained
