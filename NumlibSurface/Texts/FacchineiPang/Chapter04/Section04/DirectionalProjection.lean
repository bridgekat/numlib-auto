/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Convex
import Numlib.Analysis.InnerProductSpace.Projection.Curvature
import Numlib.Optimization.Optimality.Approximate

/-!
# Critical-cone characterization of limiting projection directions
-/

open Bornology Constrained Filter InnerProductSpace Metric Optimization Set
open scoped Topology

namespace FacchineiPang.Chapter04

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]
variable {h : ι → E →ᵃ[ℝ] ℝ} {g : κ → E → ℝ}

local notation "M" => ((ι → ℝ) × (κ → ℝ))
local notation "hh" => (fun i => (h i : E → ℝ))
local notation "K" => feasible hh g

/-- The sequential qualification used for a projector requires bounded multiplier
choices as the input to the projection varies. -/
def HasProjectionSBCQAt (h : ι → E →ᵃ[ℝ] ℝ) (g : κ → E → ℝ) (z : E) : Prop :=
  ∀ q : ℕ → E, Tendsto q atTop (𝓝 z) →
    ∃ p : ℕ → M, IsBounded (range p) ∧ ∀ᶠ k in atTop,
      IsVIKKTPoint (fun y => y - q k) (fun i => (h i : E → ℝ)) g
        (bestApprox (feasible (fun i => (h i : E → ℝ)) g) (q k)) (p k).1 (p k).2

/-- The weighted directional Hessian of the Euclidean projector, with the
identity contributed by the squared Euclidean distance. -/
noncomputable def projectionDirectionalHessian (g : κ → E → ℝ) (x : E)
    (lam : κ → ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + ∑ j, lam j • hessianOperator (g j) x

local notation "P" => bestApprox K
local notation "C" z => ConvexAnalysis.criticalConeAt K (P z) (z - P z)
local notation "Hess[" z "," a "]" => projectionDirectionalHessian g (P z) a.2
/-- The multiplier set associated with a projection input and its best approximation. -/
def projectionMultipliers (h : ι → E →ᵃ[ℝ] ℝ) (g : κ → E → ℝ) (z : E) : Set M :=
  {a | IsVIKKTPoint (fun y => y - z) (fun i => (h i : E → ℝ)) g
    (bestApprox (feasible (fun i => (h i : E → ℝ)) g) z) a.1 a.2}

local notation "B" z => projectionMultipliers h g z

private theorem fderiv_gradient_affine (l : E →ᵃ[ℝ] ℝ) (x : E) :
    fderiv ℝ (gradient l) x = 0 := by
  have he : gradient (fun y => l y) =
      fun _ => (toDual ℝ E).symm (l.linear.toContinuousLinearMap) := by
    funext y
    unfold gradient
    rw [(l.hasFDerivAt_of_finiteDimensional y).fderiv]
  rw [← show gradient (fun y => l y) = gradient l from rfl, he, fderiv_const_apply]

set_option maxHeartbeats 700000 in
-- The limit proof identifies both the operator on the critical cone and its maximizing weight.
/-- **Lemma 4.4.3** of [facchinei2003finite]. A limit of normalized projection
displacements solves a weighted critical-cone problem. Its multiplier
simultaneously maximizes the directional second variation. -/
theorem lemma_4_4_3 {z d v : E} (hne : (K : Set E).Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hq : HasProjectionSBCQAt h g z)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (P z))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ k, 0 < r k)
    (hv : Tendsto (fun k => (r k)⁻¹ • (P (z + r k • d) - P z)) atTop (𝓝 v)) :
    ∃ a ∈ B z, Complementarity.IsSolution (C z) (fun w => Hess[z, a] w - d) v ∧
      ∀ b ∈ B z, (∑ j, b.2 j * (iteratedFDeriv ℝ 2 (g j) (P z) (fun _ => v) / 2)) ≤
        ∑ j, a.2 j * (iteratedFDeriv ℝ 2 (g j) (P z) (fun _ => v) / 2) := by
  let u (k : ℕ) := P (z + r k • d)
  let F (y : E) := y - z
  let f (k : ℕ) (y : E) := F y - r k • d
  have hz : Tendsto (fun k => z + r k • d) atTop (𝓝 z) := by
    simpa only [zero_smul, add_zero] using
      (hr.smul (tendsto_const_nhds (x := d))).const_add z
  have hP := lipschitzWith_bestApprox hne hcl hcv
  have hu : Tendsto u atTop (𝓝 (P z)) := hP.continuous.continuousAt.tendsto.comp hz
  have hPx : P z ∈ K := bestApprox_mem hne hcl hcv _
  have hF : DifferentiableAt ℝ F (P z) :=
    ((hasFDerivAt_id (P z)).sub_const z).differentiableAt
  have haff (i : ι) : ContDiffAt ℝ 2 (hh i) (P z) := by
    have heq : (hh i) = fun y => (h i).linear.toContinuousLinearMap y + h i 0 := by
      funext y
      change h i y = (h i).linear y + h i 0
      simpa only [vadd_eq_add, add_zero] using (h i).map_vadd (0 : E) y
    rw [heq]
    exact ((h i).linear.toContinuousLinearMap.contDiff.add contDiff_const).contDiffAt
  obtain ⟨p, hb, hK⟩ := hq _ hz
  obtain ⟨L, hL⟩ := (Metric.isBounded_iff_subset_closedBall (0 : M)).mp hb
  obtain ⟨a, _, φ, hφ, ha⟩ := (isCompact_closedBall (0 : M) L).tendsto_subseq
    (fun k => hL (mem_range_self k))
  have hsub := hφ.tendsto_atTop
  have hK' : ∀ᶠ k in atTop, IsVIKKTPoint (f (φ k)) hh g (u (φ k))
      (p (φ k)).1 (p (φ k)).2 := by
    simpa only [f, F, u, sub_add_eq_sub_sub] using hsub.eventually hK
  have he : Tendsto (fun k => r (φ k) • d) atTop (𝓝 (0 : E)) := by
    simpa only [zero_smul, Function.comp_apply] using
      (hr.comp hsub).smul (tendsto_const_nhds (x := d))
  have hbase : a ∈ B z := isVIKKTPoint_of_tendsto_constant_perturbation hPx
    (hu.comp hsub) ha he hF.continuousAt
    (fun i => (haff i).of_le (by norm_num)) (fun j => (hg j).of_le (by norm_num)) hK'
  refine ⟨a, hbase, ?_, fun b hb => ?_⟩
  · have hlim := critical_direction_of_tendsto_kkt_perturbation hPx
      (hu.comp hsub) ha (hr.comp hsub) (fun k => hp (φ k)) (hv.comp hsub) hK' hF haff hg
    have hD : fderiv ℝ (fun y => vectorLagrangian F hh g y a.1 a.2) (P z) = Hess[z, a] := by
      rw [(hasFDerivAt_vectorLagrangian hF haff hg a).fderiv]
      have hDF : fderiv ℝ F (P z) = ContinuousLinearMap.id ℝ E :=
        ((hasFDerivAt_id (P z)).sub_const z).fderiv
      simp only [hDF, fderiv_gradient_affine, smul_zero, Finset.sum_const_zero,
        add_zero, projectionDirectionalHessian, hessianOperator]
    rw [hD] at hlim
    simpa only [F, neg_sub] using hlim
  · exact kktMultiplier_maximizes_secondVariation_of_tendsto (hu.comp hsub) ha
      (fun k => hp (φ k)) (hv.comp hsub) hK' hbase hb hg

/-- The same weight characterization holds at every subsequential accumulation
point of the normalized displacements. -/
theorem lemma_4_4_3_clusterPoint {z d v : E} (hne : (K : Set E).Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hq : HasProjectionSBCQAt h g z)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (P z))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ k, 0 < r k)
    (hv : MapClusterPt v atTop (fun k => (r k)⁻¹ • (P (z + r k • d) - P z))) :
    ∃ a ∈ B z, Complementarity.IsSolution (C z) (fun w => Hess[z, a] w - d) v ∧
      ∀ b ∈ B z, (∑ j, b.2 j * (iteratedFDeriv ℝ 2 (g j) (P z) (fun _ => v) / 2)) ≤
        ∑ j, a.2 j * (iteratedFDeriv ℝ 2 (g j) (P z) (fun _ => v) / 2) := by
  obtain ⟨φ, hφ, hlim⟩ := hv.tendsto_subseq
  exact lemma_4_4_3 hne hcl hcv hq hg (hr.comp hφ.tendsto_atTop)
    (fun k => hp (φ k)) hlim

end FacchineiPang.Chapter04
