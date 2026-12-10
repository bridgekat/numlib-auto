/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section04.ProjectionMinimax
import Mathlib.Analysis.Calculus.TangentCone.Seq
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section04.ProjectionQualification

/-!
# Failure of the extreme multiplier criterion for a projection derivative
-/

open Constrained Filter InnerProductSpace Optimization Set
open scoped NNReal Topology

namespace FacchineiPang.Chapter04

private abbrev Ambient := EuclideanSpace ℝ (Fin 3)
private abbrev Weight := (Fin 0 → ℝ) × (Fin 2 → ℝ)
private noncomputable def coord (i : Fin 3) : Ambient →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 => ℝ) i

private noncomputable def axis (i : Fin 3) : Ambient := EuclideanSpace.single i 1
private def noEqualities (i : Fin 0) : Ambient →ᵃ[ℝ] ℝ := Fin.elim0 i
private noncomputable def crossingGraph (i : Fin 2) (y : Ambient) : ℝ :=
  y i.castSucc ^ 2 - y 2

local notation "G" => crossingGraph
local notation "H" => noEqualities
local notation "K" => feasible (fun i => (H i : Ambient → ℝ)) G
private noncomputable def originInput : Ambient := -axis 2
private noncomputable def primalDirection : Ambient := axis 0 + axis 1
private noncomputable def loadDirection : Ambient := 2 • primalDirection

private theorem inner_axis (i : Fin 3) (w : Ambient) : inner ℝ (axis i) w = w i := by
  rw [axis, real_inner_comm, EuclideanSpace.inner_single_right]
  simp

private theorem crossingGraph_contDiff (i : Fin 2) : ContDiff ℝ 2 (G i) := by
  have hi := (coord i.castSucc).contDiff (n := 2)
  have h₂ := (coord 2).contDiff (n := 2)
  exact (hi.pow 2).sub h₂

private theorem crossingGraph_convex (i : Fin 2) : ConvexOn ℝ univ (G i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hs => ?_⟩
  simp only [crossingGraph, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have he : (a * x i.castSucc + b * y i.castSucc)^2 +
      (a*b) * (x i.castSucc - y i.castSucc)^2 =
      (a+b) * (a * x i.castSucc ^ 2 + b * y i.castSucc ^ 2) := by ring
  rw [hs, one_mul] at he
  linarith only [he, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i.castSucc - y i.castSucc))]

private theorem crossingGraph_feasible_iff {w : Ambient} : w ∈ K ↔ ∀ j, G j w ≤ 0 := by
  rw [mem_feasible]
  simp

private theorem crossingGraph_zero_feasible : (0 : Ambient) ∈ K := by
  apply crossingGraph_feasible_iff.mpr
  simp [crossingGraph]

private theorem crossingGraph_closed : IsClosed K := by
  have he : K = ⋂ j, {w : Ambient | G j w ≤ 0} := by
    ext w
    simp only [crossingGraph_feasible_iff, mem_iInter, mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter fun j => isClosed_le (crossingGraph_contDiff j).continuous continuous_const

private theorem crossingGraph_feasible_convex : Convex ℝ K := by
  have he : K = ⋂ j, {w : Ambient | G j w ≤ 0} := by
    ext w
    simp only [crossingGraph_feasible_iff, mem_iInter, mem_ofPred_eq]
  rw [he]
  exact convex_iInter fun j => by simpa using (crossingGraph_convex j).convex_le 0

private theorem crossingGraph_projected_origin : bestApprox K originInput = 0 := by
  refine (bestApprox_eq_iff ⟨0, crossingGraph_zero_feasible⟩ crossingGraph_closed
    crossingGraph_feasible_convex).mpr ⟨crossingGraph_zero_feasible, fun w hw => ?_⟩
  simp only [originInput, sub_zero, inner_neg_left, inner_axis, neg_nonpos]
  have he := crossingGraph_feasible_iff.mp hw (0 : Fin 2)
  exact (sq_nonneg _).trans (sub_nonpos.mp he)

private theorem crossingGraph_hasFDerivAt (j : Fin 2) (y : Ambient) :
    HasFDerivAt (G j) ((2 * y j.castSucc) • coord j.castSucc - coord 2) y := by
  have h₁ := (coord j.castSucc).hasFDerivAt (x := y)
  have h₂ := (coord 2).hasFDerivAt (x := y)
  have h := (h₁.pow 2).sub h₂
  change HasFDerivAt (fun x : Ambient => x j.castSucc ^ 2 - x 2) _ y at h ⊢
  simpa only [coord, PiLp.proj_apply, Nat.reduceSub, pow_one, two_nsmul, two_mul] using h

private theorem crossingGraph_gradient (j : Fin 2) (y : Ambient) :
    gradient (G j) y = (2 * y j.castSucc) • axis j.castSucc - axis 2 := by
  apply (toDual ℝ Ambient).injective
  ext w
  rw [toDual_gradient, (crossingGraph_hasFDerivAt j y).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul, coord, PiLp.proj_apply,
    toDual_apply_apply, inner_sub_left, real_inner_smul_left, inner_axis]

private theorem crossingGraph_hessian (j : Fin 2) (w : Ambient) :
    hessianOperator (G j) 0 w = (2 * w j.castSucc) • axis j.castSucc := by
  let L := (coord j.castSucc).smulRight (axis j.castSucc)
  have heq : gradient (G j) = fun y => ((2 : ℝ) • L) y - axis 2 := by
    funext y
    rw [crossingGraph_gradient]
    simp only [L, smul_apply, ContinuousLinearMap.smulRight_apply, coord, PiLp.proj_apply,
      smul_smul]
  rw [hessianOperator, heq, (((2 : ℝ) • L).hasFDerivAt.sub_const (axis 2)).fderiv]
  simp only [L, smul_apply, ContinuousLinearMap.smulRight_apply, coord, PiLp.proj_apply, smul_smul]

private theorem crossingGraph_mfcq :
    IsMFCQPoint (fun i => (H i : Ambient → ℝ)) G (0 : Ambient) := by
  apply isMFCQPoint_iff_direction.mpr
  refine ⟨crossingGraph_zero_feasible, linearIndependent_empty_type, axis 2,
    fun i => Fin.elim0 i, fun j hj => ?_⟩
  rw [(crossingGraph_hasFDerivAt j 0).fderiv]
  simp [axis, coord]

private theorem crossingGraph_base_weight_iff (q : Weight) :
    q ∈ projectionMultipliers H G originInput ↔
      (∀ j, 0 ≤ q.2 j) ∧ q.2 0 + q.2 1 = 1 := by
  change IsVIKKTPoint (fun w => w - originInput) (fun i => (H i : Ambient → ℝ)) G
    (bestApprox K originInput) q.1 q.2 ↔ _
  rw [crossingGraph_projected_origin, isVIKKTPoint_iff]
  have hL : vectorLagrangian (fun w => w - originInput) (fun i => (H i : Ambient → ℝ)) G
      0 q.1 q.2 = (1 - (q.2 0 + q.2 1)) • axis 2 := by
    simp only [vectorLagrangian, originInput, sub_neg_eq_add, zero_add,
      Finset.univ_eq_empty, Finset.sum_empty, Fin.sum_univ_two, crossingGraph_gradient,
      WithLp.ofLp_zero, Pi.zero_apply, mul_zero, zero_smul, zero_sub, smul_neg]
    rw [sub_smul, one_smul, add_smul]
    abel
  have haxis : axis (2 : Fin 3) ≠ 0 := by
    intro he
    have hp := congrArg (fun w : Ambient => w 2) he
    simp [axis] at hp
  rw [hL, and_iff_right crossingGraph_zero_feasible]
  constructor
  · rintro ⟨he, hn, _⟩
    exact ⟨hn, (sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right haxis)).symm⟩
  · rintro ⟨hn, he⟩
    refine ⟨by rw [he, sub_self, zero_smul], hn, fun _ => ?_⟩
    simp [crossingGraph]

private theorem crossingGraph_critical_of_horizontal {w : Ambient} (hw : w 2 = 0) :
    w ∈ ConvexAnalysis.criticalConeAt K 0 originInput := by
  refine ConvexAnalysis.mem_criticalConeAt.mpr ⟨?_, ?_⟩
  · let m := max (w 0 ^ 2) (w 1 ^ 2)
    let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
    let y (k : ℕ) := r k • w + (r k ^ 2 * m) • axis 2
    have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
    have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hy : Tendsto y atTop (𝓝 (0 : Ambient)) := by
      have h₁ := hlim.smul (tendsto_const_nhds (x := w))
      have h₂ := ((hlim.pow 2).mul_const m).smul (tendsto_const_nhds (x := axis 2))
      simpa only [y, zero_smul, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
        using h₁.add h₂
    have hfeas (k : ℕ) : y k ∈ K := by
      apply crossingGraph_feasible_iff.mpr
      intro j
      have hj : w j.castSucc ^ 2 ≤ m := by
        fin_cases j
        · exact le_max_left _ _
        · exact le_max_right _ _
      have ht : r k ^ 2 * w j.castSucc ^ 2 ≤ r k ^ 2 * m :=
        mul_le_mul_of_nonneg_left hj (sq_nonneg _)
      apply sub_nonpos.mpr
      simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, axis]
      have hne : j.castSucc ≠ (2 : Fin 3) := by fin_cases j <;> decide
      rw [PiLp.single_eq_of_ne 2 hne, PiLp.single_eq_same, hw]
      simpa only [mul_zero, add_zero, zero_add, mul_one, mul_pow] using ht
    have hdir : Tendsto (fun k => (r k)⁻¹ • y k) atTop (𝓝 w) := by
      have ht := (hlim.mul_const m).smul (tendsto_const_nhds (x := axis 2))
      have he := (tendsto_const_nhds (x := w)).add ht
      simp only [zero_mul, zero_smul, add_zero] at he
      apply he.congr'
      exact Eventually.of_forall fun k => by
        change w + (r k * m) • axis 2 = (r k)⁻¹ • y k
        dsimp only [y]
        rw [smul_add, inv_smul_smul₀ (hr k).ne', smul_smul]
        congr 2
        field_simp
    exact mem_tangentConeAt_of_seq atTop
      (fun k => (⟨(r k)⁻¹, inv_nonneg.mpr (hr k).le⟩ : ℝ≥0)) y hy
      (Eventually.of_forall fun k => by rw [zero_add]; exact hfeas k) hdir
  · rw [originInput, inner_neg_right, real_inner_comm, inner_axis, hw, neg_zero]

private theorem crossingGraph_residual_coord (q : Weight) (i : Fin 2) :
    (projectionDirectionalHessian G 0 q.2 primalDirection - loadDirection) i.castSucc =
      2 * q.2 i - 1 := by
  have hv (j : Fin 2) : primalDirection j.castSucc = 1 := by
    fin_cases j <;> simp [primalDirection, axis]
  simp only [projectionDirectionalHessian, add_apply, Fin.sum_univ_two, smul_apply,
    ContinuousLinearMap.id_apply, crossingGraph_hessian, hv, mul_one,
    loadDirection, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [axis, sub_eq_add_neg] <;> ring

private theorem crossingGraph_curvature_one (i : Fin 2) :
    iteratedFDeriv ℝ 2 (G i) 0 (fun _ => primalDirection) / 2 = 1 := by
  have htup : (![primalDirection, primalDirection] : Fin 2 → Ambient) =
      (fun _ => primalDirection) := by ext j; fin_cases j <;> rfl
  have he := Optimization.inner_hessianOperator_apply (x := (0 : Ambient))
    (crossingGraph_contDiff i).contDiffAt
    primalDirection primalDirection
  have hi : primalDirection i.castSucc = 1 := by fin_cases i <;> simp [primalDirection, axis]
  rw [htup, crossingGraph_hessian, real_inner_smul_right,
    real_inner_comm (axis i.castSucc) primalDirection,
    inner_axis, hi] at he
  linarith

set_option maxHeartbeats 750000 in
-- The example identifies the critical-cone equations and the dependent multiplier support.
/-- A smooth convex system satisfying Mangasarian–Fromovitz can have a
projection derivative whose saddle multiplier requires dependent active gradients. -/
theorem counterexample_4_4_4_extreme_multiplier :
    ∃ (g : Fin 2 → Ambient → ℝ) (z d v : Ambient),
      (∀ i, ContDiff ℝ 2 (g i) ∧ ConvexOn ℝ univ (g i)) ∧
      HasProjectionSBCQAt H g z ∧
      HasRightLineDerivAt (bestApprox (feasible (fun i => (H i : Ambient → ℝ)) g)) v z d ∧
      ∀ q ∈ projectionMultipliers H g z,
        LinearIndependent ℝ (fun j : {j : Fin 2 // q.2 j ≠ 0} =>
          gradient (g j) (bestApprox (feasible (fun i => (H i : Ambient → ℝ)) g) z)) →
        ¬ Complementarity.IsSolution
          (ConvexAnalysis.criticalConeAt (feasible (fun i => (H i : Ambient → ℝ)) g)
            (bestApprox (feasible (fun i => (H i : Ambient → ℝ)) g) z)
            (z - bestApprox (feasible (fun i => (H i : Ambient → ℝ)) g) z))
          (fun w => projectionDirectionalHessian g
            (bestApprox (feasible (fun i => (H i : Ambient → ℝ)) g) z) q.2 w - d) v := by
  let z := originInput
  let d := loadDirection
  let v := primalDirection
  have hne : (K : Set Ambient).Nonempty := ⟨0, crossingGraph_zero_feasible⟩
  have hz : bestApprox K z = 0 := crossingGraph_projected_origin
  have hq : HasProjectionSBCQAt H G z := by
    apply hasProjectionSBCQAt_of_mfcq hne crossingGraph_closed crossingGraph_feasible_convex
    · rw [hz]
      exact crossingGraph_mfcq
    · exact fun i => Fin.elim0 i
    · exact fun i => ((crossingGraph_contDiff i).of_le (by norm_num)).contDiffAt
  refine ⟨G, z, d, v, fun i => ⟨crossingGraph_contDiff i, crossingGraph_convex i⟩,
    hq, ?_, ?_⟩
  · apply (proposition_4_4_4_corrected hne crossingGraph_closed crossingGraph_feasible_convex
      hq (fun i => (crossingGraph_contDiff i).contDiffAt) crossingGraph_convex).mpr
    let q : Weight := (fun i => Fin.elim0 i, fun _ => 1 / 2)
    have hqb : q ∈ projectionMultipliers H G z :=
      (crossingGraph_base_weight_iff q).mpr ⟨fun _ => by dsimp [q]; norm_num, by norm_num [q]⟩
    refine ⟨q, hqb, ?_, ?_⟩
    · rw [hz, sub_zero, Complementarity.isSolution_iff]
      have hC : v ∈ ConvexAnalysis.criticalConeAt K 0 z :=
        crossingGraph_critical_of_horizontal (by simp [v, primalDirection, axis])
      have he : projectionDirectionalHessian G 0 q.2 v - d = 0 := by
        ext i
        fin_cases i
        · exact (crossingGraph_residual_coord q 0).trans (by norm_num [q])
        · exact (crossingGraph_residual_coord q 1).trans (by norm_num [q])
        · simp [q, projectionDirectionalHessian, crossingGraph_hessian, Fin.sum_univ_two,
            v, d, loadDirection, primalDirection, axis]
      refine ⟨hC, ?_, by rw [he, inner_zero_right]⟩
      rw [he]
      exact PointedCone.mem_dual.mpr fun _ _ => by simp
    · intro p hp
      rw [hz]
      obtain ⟨_, he⟩ := (crossingGraph_base_weight_iff p).mp hp
      simp only [v, crossingGraph_curvature_one, mul_one, Fin.sum_univ_two, he, q]
      norm_num
  · intro q hq' hlin hsol
    rw [hz, sub_zero] at hsol
    have hdual := (Complementarity.isSolution_iff.mp hsol).2.1
    have hnonneg (i : Fin 2) : 0 ≤ 2 * q.2 i - 1 := by
      have hc : axis i.castSucc ∈ ConvexAnalysis.criticalConeAt K 0 z :=
        crossingGraph_critical_of_horizontal (by
          have hn : i.castSucc ≠ (2 : Fin 3) := by fin_cases i <;> decide
          simp [axis, Ne.symm hn])
      have he : 0 ≤ inner ℝ (axis i.castSucc) (projectionDirectionalHessian G 0 q.2 v - d) :=
        PointedCone.mem_dual.mp hdual hc
      rw [inner_axis, crossingGraph_residual_coord] at he
      exact he
    have hpos (i : Fin 2) : q.2 i ≠ 0 := fun he => by linarith only [hnonneg i, he]
    rw [hz] at hlin
    have hej : gradient (G 0) 0 = gradient (G 1) 0 := by
      simp [crossingGraph_gradient]
    have he : (⟨0, hpos 0⟩ : {j : Fin 2 // q.2 j ≠ 0}) = ⟨1, hpos 1⟩ :=
      hlin.injective hej
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Subtype.val he)

end FacchineiPang.Chapter04
