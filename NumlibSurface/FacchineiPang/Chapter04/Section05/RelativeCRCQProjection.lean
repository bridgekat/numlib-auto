/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Numlib.Analysis.InnerProductSpace.Projection.CompactConstraints
import NumlibSurface.FacchineiPang.Chapter04.Section05.DirectionalProjection

/-!
# Projection differentiability under feasible-relative constant rank

A convex twice continuously differentiable inequality can vanish with zero
gradient on an entire feasible set. The feasible-relative constant-rank
condition then holds even if the second-order geometry of that set changes
across the projection point.
-/

open Constrained ConvexAnalysis Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval NNReal Topology

namespace FacchineiPang.Chapter04

local notation "V" => EuclideanSpace ℝ (Fin 2)

private def contact (v : V) (t : ℝ) : ℝ := 2 * t * v 0 - v 1 - t ^ 2

private noncomputable def contactIntegral : V → ℝ :=
  integratedConstraint (fun p ↦ contact p.1 p.2) 0 1

private theorem contact_contDiff :
    ContDiff ℝ 2 (fun p : V × ℝ ↦ contact p.1 p.2) := by
  have h₀ : ContDiff ℝ 2 (fun p : V × ℝ ↦ p.1 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp contDiff_fst
  have h₁ : ContDiff ℝ 2 (fun p : V × ℝ ↦ p.1 1) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp contDiff_fst
  exact (((contDiff_const.mul contDiff_snd).mul h₀).sub h₁).sub (contDiff_snd.pow 2)

private theorem contactIntegral_contDiff : ContDiff ℝ 2 contactIntegral :=
  integratedConstraint_contDiff contact_contDiff

private theorem contactIntegral_convexOn : ConvexOn ℝ univ contactIntegral := by
  apply integratedConstraint_convexOn contact_contDiff.continuous
  intro t
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [contact, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  apply le_of_eq
  linear_combination t ^ 2 * hab

private def contactSet : Set V := {v | ∀ t ∈ Icc (0 : ℝ) 1, contact v t ≤ 0}

private theorem contactIntegral_feasible :
    inequalityFeasible (fun _ : Unit ↦ contactIntegral) = contactSet :=
  inequalityFeasible_integratedConstraint zero_lt_one contact_contDiff.continuous

private theorem contactSet_crcq {x : V} (hx : x ∈ contactSet) :
    IsInequalityCRCQPoint (fun _ : Unit ↦ contactIntegral) x :=
  isInequalityCRCQPoint_of_nonnegative (contactIntegral_feasible.symm ▸ hx)
    (fun _ ↦ integratedConstraint_nonneg _ _ _)

private def planeVec (x y : ℝ) : V := WithLp.toLp 2 ![x, y]

@[simp] private theorem planeVec_first (x y : ℝ) : planeVec x y 0 = x := rfl

@[simp] private theorem planeVec_second (x y : ℝ) : planeVec x y 1 = y := rfl

@[simp] private theorem planeVec_zero : planeVec 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

private theorem planeVec_eq_smul (x y : ℝ) :
    planeVec x y = x • planeVec 1 0 + y • planeVec 0 1 := by
  ext i
  fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply]

private theorem continuous_planeVec {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t ↦ planeVec (f t) (g t)) := by
  have he : (fun t ↦ planeVec (f t) (g t)) =
      (fun t ↦ f t • planeVec 1 0 + g t • planeVec 0 1) :=
    funext fun t ↦ planeVec_eq_smul (f t) (g t)
  rw [he]
  exact (hf.smul continuous_const).add (hg.smul continuous_const)

private theorem hasDerivAt_planeVec {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ planeVec (f s) (g s)) (planeVec f' g') t := by
  have he : (fun t ↦ planeVec (f t) (g t)) =
      (fun t ↦ f t • planeVec 1 0 + g t • planeVec 0 1) :=
    funext fun t ↦ planeVec_eq_smul (f t) (g t)
  rw [he, planeVec_eq_smul f' g']
  exact (hf.smul_const _).add (hg.smul_const _)

private theorem contactSet_eq_sublevel : contactSet = {v | contactIntegral v ≤ 0} := by
  rw [← contactIntegral_feasible]
  ext v
  exact ⟨fun h ↦ h (), fun h _ ↦ h⟩

private theorem contactSet_closed : IsClosed contactSet := by
  rw [contactSet_eq_sublevel]
  exact isClosed_le contactIntegral_contDiff.continuous continuous_const

private theorem contactSet_convex : Convex ℝ contactSet := by
  rw [contactSet_eq_sublevel]
  simpa only [mem_univ, true_and] using contactIntegral_convexOn.convex_le 0

private theorem planeVec_quad_mem (x : ℝ) : planeVec x (x ^ 2) ∈ contactSet := by
  intro t _
  simp only [contact, planeVec_first, planeVec_second]
  nlinarith only [sq_nonneg (x - t)]

private theorem planeVec_flat_mem {x : ℝ} (hx : x ≤ 0) : planeVec x 0 ∈ contactSet := by
  intro t ht
  simp only [contact, planeVec_first, planeVec_second, sub_zero]
  have ht₀ : 0 ≤ t := ht.1
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos ht₀ hx, sq_nonneg t]

private theorem contactSet_zero_mem : (0 : V) ∈ contactSet := by
  simpa only [planeVec_zero] using planeVec_flat_mem (x := 0) le_rfl

private theorem projection_quad {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    bestApprox contactSet (planeVec (3 * x) (x ^ 2 - 1)) = planeVec x (x ^ 2) := by
  apply (bestApprox_eq_iff ⟨0, contactSet_zero_mem⟩ contactSet_closed contactSet_convex).mpr
  refine ⟨planeVec_quad_mem _, fun v hv ↦ ?_⟩
  have h := hv x hx
  simp only [contact, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
    planeVec_first, planeVec_second] at h ⊢
  linarith only [h]

private theorem projection_flat {x : ℝ} (hx : x ≤ 0) :
    bestApprox contactSet (planeVec x (-1)) = planeVec x 0 := by
  apply (bestApprox_eq_iff ⟨0, contactSet_zero_mem⟩ contactSet_closed contactSet_convex).mpr
  refine ⟨planeVec_flat_mem hx, fun v hv ↦ ?_⟩
  have h := hv 0 (by simp)
  simp only [contact, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
    planeVec_first, planeVec_second] at h ⊢
  linarith only [h]

private theorem projection_zero : bestApprox contactSet (planeVec 0 (-1)) = 0 := by
  simpa only [planeVec_zero] using projection_flat (x := 0) le_rfl

private theorem planeVec_horizontal_tangent (x : ℝ) :
    planeVec x 0 ∈ posTangentConeAt contactSet 0 := by
  let p (t : ℝ) := planeVec (t * x) ((t * x) ^ 2)
  let scale (t : ℝ) : ℝ≥0 := ⟨max t⁻¹ 0, le_max_right _ _⟩
  have hp : Continuous p := continuous_planeVec (by fun_prop) (by fun_prop)
  have hp₀ : p 0 = 0 := by simp [p]
  have hq : Continuous (fun t : ℝ ↦ planeVec x (t * x ^ 2)) :=
    continuous_planeVec continuous_const (by fun_prop)
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) scale p ?_ ?_ ?_
  · simpa only [hp₀] using (hp.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  · exact Eventually.of_forall fun t ↦ by simpa only [zero_add] using planeVec_quad_mem (t * x)
  · have hlim : Tendsto (fun t : ℝ ↦ planeVec x (t * x ^ 2)) (𝓝[>] 0) (𝓝 (planeVec x 0)) := by
      simpa only [zero_mul] using (hq.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : 0 < t := ht
    change planeVec x (t * x ^ 2) = scale t • p t
    ext i
    fin_cases i
    · change x = max t⁻¹ 0 * (t * x)
      rw [max_eq_left (inv_pos.mpr ht₀).le, ← mul_assoc, inv_mul_cancel₀ ht₀.ne', one_mul]
    · change t * x ^ 2 = max t⁻¹ 0 * (t * x) ^ 2
      rw [max_eq_left (inv_pos.mpr ht₀).le]
      field_simp

private def horizontal : Submodule ℝ V :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap.ker

private theorem projection_criticalCone_horizontal :
    projectionCriticalCone contactSet (planeVec 0 (-1)) = (horizontal : Set V) := by
  rw [projectionCriticalCone, _root_.projectionCriticalCone, projection_zero, sub_zero]
  ext v
  have ho : inner ℝ v (planeVec 0 (-1)) = -v 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  rw [mem_criticalConeAt, ho, neg_eq_zero]
  change v ∈ posTangentConeAt contactSet 0 ∧ v 1 = 0 ↔ v 1 = 0
  refine ⟨And.right, fun hv ↦ ⟨?_, hv⟩⟩
  convert planeVec_horizontal_tangent (v 0) using 1
  ext i
  fin_cases i <;> simp [hv]

private theorem projection_not_differentiable :
    ¬ DifferentiableAt ℝ (bestApprox contactSet) (planeVec 0 (-1)) := by
  intro h
  let z₁ (t : ℝ) := planeVec (3 * t) (t ^ 2 - 1)
  let z₂ (t : ℝ) := planeVec (-t) (-1)
  let p₁ (t : ℝ) := planeVec t (t ^ 2)
  let p₂ (t : ℝ) := planeVec (-t) 0
  let D := fderiv ℝ (bestApprox contactSet) (planeVec 0 (-1))
  have hz₁ : HasDerivAt z₁ (planeVec 3 0) 0 := by
    apply hasDerivAt_planeVec
    · simpa using (hasDerivAt_id (0 : ℝ)).const_mul 3
    · simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).sub_const 1
  have hz₂ : HasDerivAt z₂ (planeVec (-1) 0) 0 :=
    hasDerivAt_planeVec (hasDerivAt_id (0 : ℝ)).neg (hasDerivAt_const 0 (-1 : ℝ))
  have hp₁ : HasDerivAt p₁ (planeVec 1 0) 0 := by
    apply hasDerivAt_planeVec (hasDerivAt_id (0 : ℝ))
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hp₂ : HasDerivAt p₂ (planeVec (-1) 0) 0 :=
    hasDerivAt_planeVec (hasDerivAt_id (0 : ℝ)).neg (hasDerivAt_const 0 0)
  let S : Set ℝ := Icc 0 1
  have hS : (0 : ℝ) ∈ S := by simp [S]
  have hu : UniqueDiffWithinAt ℝ S 0 := uniqueDiffOn_Icc zero_lt_one 0 hS
  have h₁ : HasDerivWithinAt (bestApprox contactSet ∘ z₁) (D (planeVec 3 0)) S 0 := by
    apply (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hz₁ ?_).hasDerivWithinAt
    simp [z₁]
  have h₂ : HasDerivWithinAt (bestApprox contactSet ∘ z₂) (D (planeVec (-1) 0)) S 0 := by
    apply (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hz₂ ?_).hasDerivWithinAt
    simp [z₂]
  have hw₁ := hp₁.hasDerivWithinAt.congr_of_mem
    (fun t ht ↦ projection_quad ht : EqOn (bestApprox contactSet ∘ z₁) p₁ S) hS
  have hw₂ := hp₂.hasDerivWithinAt.congr_of_mem
    (fun t ht ↦ projection_flat (neg_nonpos.mpr ht.1) :
      EqOn (bestApprox contactSet ∘ z₂) p₂ S) hS
  have he₁ : D (planeVec 3 0) = planeVec 1 0 := (h₁.derivWithin hu).symm.trans (hw₁.derivWithin hu)
  have he₂ : D (planeVec (-1) 0) = planeVec (-1) 0 :=
    (h₂.derivWithin hu).symm.trans (hw₂.derivWithin hu)
  rw [planeVec_eq_smul 3 0, zero_smul, add_zero, map_smul] at he₁
  rw [planeVec_eq_smul (-1) 0, zero_smul, add_zero, map_smul, neg_one_smul,
    neg_one_smul, neg_inj] at he₂
  rw [he₂] at he₁
  have hh := congrArg (fun v : V ↦ v 0) he₁
  norm_num [PiLp.smul_apply] at hh

/-- The printed Corollary 4.5.5 fails under feasible-relative CRCQ alone.
A smooth convex defining inequality with zero feasible gradients can
give a linear critical cone and a nondifferentiable projector. -/
theorem corollary_4_5_5_without_projection_multipliers_counterexample :
    ∃ (g : Unit → V → ℝ) (z : V),
      (∀ i, ContDiff ℝ 2 (g i)) ∧ (∀ i, ConvexOn ℝ univ (g i)) ∧
      IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) z) ∧
      (∃ S : Submodule ℝ V, projectionCriticalCone (inequalityFeasible g) z = (S : Set V)) ∧
      ¬ DifferentiableAt ℝ (bestApprox (inequalityFeasible g)) z := by
  refine ⟨fun _ ↦ contactIntegral, planeVec 0 (-1), fun _ ↦ contactIntegral_contDiff,
    fun _ ↦ contactIntegral_convexOn, ?_, ?_⟩
  · rw [contactIntegral_feasible, projection_zero]
    exact contactSet_crcq contactSet_zero_mem
  · rw [contactIntegral_feasible]
    exact ⟨⟨horizontal, projection_criticalCone_horizontal⟩, projection_not_differentiable⟩

end FacchineiPang.Chapter04
