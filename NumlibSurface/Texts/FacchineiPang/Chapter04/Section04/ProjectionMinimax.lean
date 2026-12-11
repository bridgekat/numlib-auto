/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Basic
import Numlib.Analysis.Calculus.FDeriv.Bouligand.LowerBound
import Numlib.Analysis.InnerProductSpace.Energy
import Numlib.Analysis.InnerProductSpace.Projection.WeightedCurvature
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section04.DirectionalProjection

/-!
# Directional differentiability of a finitely represented convex projector
-/

open Constrained Filter InnerProductSpace Metric Optimization Set
open scoped Asymptotics Topology

namespace FacchineiPang.Chapter04

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]
variable {h : ι → E →ᵃ[ℝ] ℝ} {g : κ → E → ℝ}

local notation "M" => ((ι → ℝ) × (κ → ℝ))
local notation "K" => feasible (fun i => (h i : E → ℝ)) g
local notation "P" => bestApprox K
local notation "Cone[" z "]" => ConvexAnalysis.criticalConeAt K (P z) (z - P z)
local notation "Mult[" z "]" => projectionMultipliers h g z
local notation "Hess[" z "," a "]" => projectionDirectionalHessian g (P z) a.2

private noncomputable def projectionWeightedCost (g : κ → E → ℝ)
    (x d : E) (a : M) (v : E) : ℝ :=
  ‖v - d‖ ^ 2 / 2 + ∑ j, a.2 j * (iteratedFDeriv ℝ 2 (g j) x (fun _ => v) / 2)

/-- The objective in (4.4.1) is the supremum of the multiplier-weighted quadratics.
An extended-real supremum also covers unbounded multiplier sets. -/
noncomputable def projectionDirectionalObjective (h : ι → E →ᵃ[ℝ] ℝ) (g : κ → E → ℝ)
    (z d v : E) : EReal :=
  ⨆ a : projectionMultipliers h g z,
    (projectionWeightedCost g (bestApprox (feasible (fun i => (h i : E → ℝ)) g) z) d a.1 v : EReal)

omit [Fintype ι] in
private theorem projection_weightedCost_eq_energy {z d v : E} (a : M)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (P z)) :
    projectionWeightedCost g (P z) d a v =
      energyFunctional (Hess[z,a] : E →ₗ[ℝ] E) d v + ‖d‖ ^ 2 / 2 := by
  have hq (j : κ) :
      inner ℝ (hessianOperator (g j) (P z) v) v =
        iteratedFDeriv ℝ 2 (g j) (P z) (fun _ => v) := by
    have he := inner_hessianOperator_apply (hg j) v v
    have hin : (![v, v] : Fin 2 → E) = (fun _ => v) := by ext i; fin_cases i <;> rfl
    rw [hin] at he
    rw [real_inner_comm, he]
  simp only [projectionWeightedCost, energyFunctional, projectionDirectionalHessian,
    ContinuousLinearMap.coe_coe, add_apply, sum_apply, smul_apply,
    ContinuousLinearMap.id_apply, RCLike.re_to_real, inner_add_left, sum_inner,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hq, norm_sub_sq_real]
  rw [real_inner_comm v d]
  simp only [← mul_div_assoc, ← Finset.sum_div]
  ring

private theorem projection_directionalHessian_symmCoercive {z : E} {a : M} (ha : a ∈ Mult[z])
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (P z)) (hgc : ∀ j, ConvexOn ℝ univ (g j)) :
    (Hess[z,a] : E →ₗ[ℝ] E).IsSymmetricCoercive := by
  change IsVIKKTPoint (fun y => y - z) (fun i => (h i : E → ℝ)) g (P z) a.1 a.2 at ha
  constructor
  · intro u v
    simp only [projectionDirectionalHessian, ContinuousLinearMap.coe_coe, add_apply, sum_apply,
      smul_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_add_right, sum_inner,
      inner_sum, real_inner_smul_left, real_inner_smul_right]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      have he : inner ℝ (hessianOperator (g j) (P z) u) v =
          inner ℝ u (hessianOperator (g j) (P z) v) := hessianOperator_isSymmetric (hg j) u v
      rw [he]
  · refine ⟨1, zero_lt_one, fun v => ?_⟩
    simp only [projectionDirectionalHessian, ContinuousLinearMap.coe_coe,
      add_apply, sum_apply, smul_apply, ContinuousLinearMap.id_apply, RCLike.re_to_real,
      inner_add_left, sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq,
      one_mul]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => mul_nonneg (ha.nonneg j)
      (by rw [real_inner_comm]; exact inner_hessianOperator_nonneg_of_convexOn (hgc j) (hg j) v))

private theorem projection_strict_minimum_of_weight {z d v : E} {a : M} (ha : a ∈ Mult[z])
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (P z)) (hgc : ∀ j, ConvexOn ℝ univ (g j))
    (hc : Complementarity.IsSolution (Cone[z]) (fun w => Hess[z,a] w - d) v)
    (hm : ∀ b ∈ Mult[z], (∑ j, b.2 j * (iteratedFDeriv ℝ 2 (g j) (P z) (fun _ => v) / 2)) ≤
      ∑ j, a.2 j * (iteratedFDeriv ℝ 2 (g j) (P z) (fun _ => v) / 2)) :
    v ∈ Cone[z] ∧ ∀ w ∈ Cone[z], w ≠ v →
      projectionDirectionalObjective h g z d v < projectionDirectionalObjective h g z d w := by
  obtain ⟨hvc, hd, ho⟩ := Complementarity.isSolution_iff.mp hc
  refine ⟨hvc, fun w hw hn => ?_⟩
  have haL := projection_directionalHessian_symmCoercive ha hg hgc
  have hsup : projectionDirectionalObjective h g z d v =
      (projectionWeightedCost g (P z) d a v : EReal) := by
    unfold projectionDirectionalObjective
    apply le_antisymm
    · apply iSup_le
      intro b
      exact EReal.coe_le_coe_iff.mpr (add_le_add_right (hm b.1 b.2) _)
    · exact le_iSup (fun a : Mult[z] => (projectionWeightedCost g (P z) d a.1 v : EReal)) ⟨a, ha⟩
  rw [hsup]
  refine (EReal.coe_lt_coe_iff.mpr ?_).trans_le
    (le_iSup (fun a : Mult[z] => (projectionWeightedCost g (P z) d a.1 w : EReal)) ⟨a, ha⟩)
  rw [projection_weightedCost_eq_energy a hg, projection_weightedCost_eq_energy a hg]
  apply add_lt_add_left
  let A : E →ₗ[ℝ] E := Hess[z,a]
  change energyFunctional A d v < energyFunctional A d w
  have hnd : 0 < RCLike.re (inner ℝ (A (w - v)) (w - v)) :=
    haL.isCoercive.inner_self_pos (sub_ne_zero.mpr hn)
  have hnonneg : 0 ≤ RCLike.re (inner ℝ (A v - d) (w - v)) := by
    have hp : 0 ≤ inner ℝ w (A v - d) := PointedCone.mem_dual.mp hd hw
    have hzero : inner ℝ v (A v - d) = 0 := ho
    change 0 ≤ inner ℝ (A v - d) (w - v)
    rw [real_inner_comm (w - v) (A v - d), inner_sub_left, hzero, sub_zero]
    exact hp
  have he := (show A.IsSymmetricCoercive from haL).isSymmetric.energyFunctional_add d v (w - v)
  rw [add_sub_cancel] at he
  linarith only [he, hnonneg, hnd]

/-- The primal part of a saddle point of the weighted projection problem
is its unique minimizer. The dual weight can be any maximizing multiplier
that also satisfies the primal variational inequality. -/
theorem proposition_4_4_4_saddle_primal {z d v : E} {a : M} (ha : a ∈ Mult[z])
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (P z)) (hgc : ∀ j, ConvexOn ℝ univ (g j))
    (hc : Complementarity.IsSolution (Cone[z]) (fun w => Hess[z,a] w - d) v)
    (hm : ∀ b ∈ Mult[z], (∑ j, b.2 j * (iteratedFDeriv ℝ 2 (g j) (P z) (fun _ => v) / 2)) ≤
      ∑ j, a.2 j * (iteratedFDeriv ℝ 2 (g j) (P z) (fun _ => v) / 2)) :
    v ∈ Cone[z] ∧ ∀ w ∈ Cone[z], w ≠ v →
      projectionDirectionalObjective h g z d v < projectionDirectionalObjective h g z d w :=
  projection_strict_minimum_of_weight ha hg hgc hc hm

private theorem exists_projection_directional_limit {z : E} (hne : (K : Set E).Nonempty)
    (hcl : IsClosed K) (hcv : Convex ℝ K) (hq : HasProjectionSBCQAt h g z)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (P z)) (hgc : ∀ j, ConvexOn ℝ univ (g j)) (d : E) :
    ∃ v, HasRightLineDerivAt P v z d ∧ v ∈ Cone[z] ∧
      ∀ w ∈ Cone[z], w ≠ v →
        projectionDirectionalObjective h g z d v < projectionDirectionalObjective h g z d w := by
  have hb (r : ℝ) (hr : 0 < r) : rightLineSlope P z r d ∈ closedBall (0 : E) ‖d‖ := by
    rw [mem_closedBall, dist_zero_right, rightLineSlope, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hr]
    have hLip := norm_bestApprox_sub_bestApprox_le hne hcl hcv (z + r • d) z
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le] at hLip
    exact (inv_mul_le_iff₀ hr).mpr hLip
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr0 (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  obtain ⟨v, _, φ, hφ, hv⟩ := (isCompact_closedBall (0 : E) ‖d‖).tendsto_subseq
    (fun k => hb (r k) (hr0 k))
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨a, ha, he, hm⟩ := lemma_4_4_3 hne hcl hcv hq hg (hr.comp hφ.tendsto_atTop)
    (fun k => hr0 (φ k)) hv
  have hvm := projection_strict_minimum_of_weight ha hg hgc he hm
  refine ⟨v, hasRightLineDerivAt_iff_tendsto.mpr ?_, hvm⟩
  apply tendsto_iff_seq_tendsto.mpr
  intro s hs
  have hs0 := tendsto_nhdsWithin_iff.mp hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs0.2
  apply (tendsto_add_atTop_iff_nat N).mp
  let t (k : ℕ) := s (k + N)
  have ht : Tendsto t atTop (𝓝 0) := hs0.1.comp (tendsto_add_atTop_nat N)
  have ht0 (k : ℕ) : 0 < t k := hN (k + N) (by omega)
  apply (isCompact_closedBall (0 : E) ‖d‖).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun k => hb (t k) (ht0 k))
  intro w hw hwcl
  obtain ⟨b, hb', hbVI, hbMax⟩ := lemma_4_4_3_clusterPoint hne hcl hcv hq hg ht ht0
    hwcl
  have hwm := projection_strict_minimum_of_weight hb' hg hgc hbVI hbMax
  by_contra hne'
  exact (hwm.2 v hvm.1 (Ne.symm hne')).not_gt (hvm.2 w hwm.1 hne')

/-- **Theorem 4.4.1** of [facchinei2003finite]. The finitely represented convex
projector is Bouligand differentiable under the projection SBCQ. For each load
direction the derivative uniquely minimizes the supremum of the weighted
quadratics on the critical cone. -/
theorem theorem_4_4_1 {z : E} (hne : (K : Set E).Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hq : HasProjectionSBCQAt h g z)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (P z)) (hgc : ∀ j, ConvexOn ℝ univ (g j)) :
    ∃ D, HasBouligandDerivativeAt P D z ∧
      (∀ d, D d ∈ Cone[z] ∧ ∀ w ∈ Cone[z], w ≠ D d →
        projectionDirectionalObjective h g z d (D d) < projectionDirectionalObjective h g z d w) ∧
      (fun y => P y - P z - D (y - z)) =o[𝓝 z] (fun y => y - z) := by
  choose D hD hmin using exists_projection_directional_limit hne hcl hcv hq hg hgc
  have hB : HasBouligandDerivativeAt P D z :=
    ⟨⟨1, univ, univ_mem, (lipschitzWith_bestApprox hne hcl hcv).lipschitzOnWith⟩, hD⟩
  exact ⟨D, hB, hmin, hB.isLittleO_error⟩

/-- **Proposition 4.4.4** with the entire multiplier set. A direction
is the projector derivative exactly when a base multiplier witnesses the
primal critical-cone condition and the dual curvature maximum. -/
theorem proposition_4_4_4_corrected {z d v : E} (hne : (K : Set E).Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hq : HasProjectionSBCQAt h g z)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (P z)) (hgc : ∀ j, ConvexOn ℝ univ (g j)) :
    HasRightLineDerivAt P v z d ↔
      ∃ a ∈ Mult[z], Complementarity.IsSolution (Cone[z]) (fun w => Hess[z,a] w - d) v ∧
        ∀ b ∈ Mult[z], (∑ j, b.2 j * (iteratedFDeriv ℝ 2 (g j) (P z) (fun _ => v) / 2)) ≤
          ∑ j, a.2 j * (iteratedFDeriv ℝ 2 (g j) (P z) (fun _ => v) / 2) := by
  constructor
  · intro hv
    let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
    have h0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
    have ht : Tendsto r atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨h0, Eventually.of_forall hr⟩
    exact lemma_4_4_3 hne hcl hcv hq hg h0 hr
      ((hasRightLineDerivAt_iff_tendsto.mp hv).comp ht)
  · rintro ⟨a, ha, hc, hm⟩
    obtain ⟨w, hw, hwmin⟩ := exists_projection_directional_limit hne hcl hcv hq hg hgc d
    have hvmin := projection_strict_minimum_of_weight ha hg hgc hc hm
    have he : w = v := by
      by_contra hn
      exact (hwmin.2 v hvmin.1 (Ne.symm hn)).not_gt (hvmin.2 w hwmin.1 hn)
    simpa only [he] using hw

end FacchineiPang.Chapter04
