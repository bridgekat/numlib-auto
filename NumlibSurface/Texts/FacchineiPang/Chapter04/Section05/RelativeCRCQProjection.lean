/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Numlib.Analysis.InnerProductSpace.Projection.CompactConstraints
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section05.DirectionalProjection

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

private theorem projection_horizontal_right :
    HasRightLineDerivAt (bestApprox contactSet) (planeVec 1 0)
      (planeVec 0 (-1)) (planeVec 3 0) := by
  let P := bestApprox contactSet
  let z := planeVec 0 (-1)
  let d := planeVec 3 0
  let q (t : ℝ) := planeVec (3 * t) (t ^ 2 - 1)
  let err (t : ℝ) := t⁻¹ • (P (z + t • d) - P (q t))
  have hLip := lipschitzWith_bestApprox ⟨0, contactSet_zero_mem⟩ contactSet_closed contactSet_convex
  have htend : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have herr : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ htend
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : 0 < t := ht
    have hq : z + t • d - q t = planeVec 0 (-(t ^ 2)) := by
      ext i
      fin_cases i <;> simp [z, d, q, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;> ring
    have hn : ‖planeVec 0 (-(t ^ 2))‖ = t ^ 2 := by
      rw [planeVec_eq_smul 0 (-(t ^ 2)), zero_smul, zero_add, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_nonneg (sq_nonneg t)]
      have hu : ‖planeVec 0 1‖ = 1 := by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      rw [hu, mul_one]
    have hbound := hLip.dist_le_mul (z + t • d) (q t)
    have hdist : ‖P (z + t • d) - P (q t)‖ ≤ t ^ 2 := by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm, hq, hn] using hbound
    dsimp only [err]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht₀)]
    exact (mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr ht₀.le)).trans_eq (by field_simp)
  have hp : Tendsto (fun t : ℝ ↦ planeVec 1 t) (𝓝[>] 0) (𝓝 (planeVec 1 0)) :=
    ((continuous_planeVec continuous_const continuous_id).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  apply hasRightLineDerivAt_iff_tendsto.mpr
  have hl := hp.add herr
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hqP : P (q t) = planeVec t (t ^ 2) :=
    projection_quad ⟨ht.1.le, ht.2.le⟩
  have he : t⁻¹ • planeVec t (t ^ 2) = planeVec 1 t := by
    ext i
    fin_cases i
    · change t⁻¹ * t = 1
      exact inv_mul_cancel₀ ht.1.ne'
    · change t⁻¹ * t ^ 2 = t
      field_simp
  change planeVec 1 t + err t = t⁻¹ • (P (z + t • d) - P z)
  dsimp only [err]
  rw [← he, hqP, show P z = 0 from projection_zero, sub_zero, smul_sub]
  abel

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

private noncomputable def supportFunctional : V →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ V (planeVec 0 (-1))

private theorem supportFunctional_apply (v : V) : supportFunctional v = -v 1 := by
  change inner ℝ (planeVec 0 (-1)) v = -v 1
  simp [PiLp.inner_apply, Fin.sum_univ_two]

private theorem gradient_supportFunctional :
    gradient (fun v ↦ supportFunctional v) = fun _ ↦ planeVec 0 (-1) := by
  funext v
  rw [gradient, supportFunctional.fderiv]
  exact (InnerProductSpace.toDual ℝ V).symm_apply_apply _

private noncomputable def redundantConstraint : Bool → V → ℝ
  | false => supportFunctional
  | true => contactIntegral

private theorem redundantConstraint_feasible :
    inequalityFeasible redundantConstraint = contactSet := by
  ext v
  change (∀ j, redundantConstraint j v ≤ 0) ↔ v ∈ contactSet
  rw [← contactIntegral_feasible]
  constructor
  · exact fun h _ ↦ h true
  · intro hv j
    cases j with
    | false =>
        have hz : v ∈ contactSet := contactIntegral_feasible ▸ hv
        have he := hz 0 (by simp)
        change supportFunctional v ≤ 0
        rw [supportFunctional_apply]
        simpa only [contact, mul_zero, zero_mul, zero_sub, zero_pow two_ne_zero, sub_zero] using he
    | true => exact hv ()

private theorem redundantConstraint_contDiff (j : Bool) :
    ContDiff ℝ 2 (redundantConstraint j) := by
  cases j
  · exact supportFunctional.contDiff
  · exact contactIntegral_contDiff

private theorem redundantConstraint_convexOn (j : Bool) :
    ConvexOn ℝ univ (redundantConstraint j) := by
  cases j with
  | false =>
      refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ le_of_eq ?_⟩
      change supportFunctional (a • x + b • y) = a • supportFunctional x + b • supportFunctional y
      rw [map_add, map_smul, map_smul]
  | true => exact contactIntegral_convexOn

private theorem contactIntegral_gradient_zero {v : V} (hv : v ∈ contactSet) :
    gradient contactIntegral v = 0 := by
  have h : contactIntegral v ≤ 0 :=
    (show v ∈ inequalityFeasible (fun _ : Unit ↦ contactIntegral)
      from contactIntegral_feasible.symm ▸ hv) ()
  have hm : IsLocalMin contactIntegral v :=
    IsMinOn.isLocalMin (s := univ)
      (fun w _ ↦ h.trans (integratedConstraint_nonneg _ _ _ w)) univ_mem
  rw [gradient, hm.fderiv_eq_zero, map_zero]

private theorem redundantConstraint_crcq :
    IsInequalityCRCQPoint redundantConstraint 0 := by
  refine ⟨redundantConstraint_feasible.symm ▸ contactSet_zero_mem, ?_⟩
  rw [redundantConstraint_feasible]
  filter_upwards [self_mem_nhdsWithin (s := contactSet)] with v hv
  intro J _
  have he : (fun j : J ↦ gradient (redundantConstraint j) v) =
      fun j : J ↦ gradient (redundantConstraint j) 0 := by
    funext j
    cases hj : (j : Bool)
    · change gradient (fun w ↦ supportFunctional w) v = gradient (fun w ↦ supportFunctional w) 0
      rw [gradient_supportFunctional]
    · exact (contactIntegral_gradient_zero hv).trans
        (contactIntegral_gradient_zero contactSet_zero_mem).symm
  rw [he]

private def redundantMultiplier (j : Bool) : ℝ := if j then 0 else 1

private theorem redundantMultiplier_mem :
    redundantMultiplier ∈ projectionMultiplierSet redundantConstraint (planeVec 0 (-1)) := by
  let p := bestApprox (inequalityFeasible redundantConstraint) (planeVec 0 (-1))
  have hp : p = 0 := by
    dsimp only [p]
    rw [redundantConstraint_feasible, projection_zero]
  change (∀ j, 0 ≤ redundantMultiplier j) ∧
    (∀ j ∉ activeSet redundantConstraint p, redundantMultiplier j = 0) ∧
    ∑ j, redundantMultiplier j • gradient (redundantConstraint j) p = planeVec 0 (-1) - p
  rw [hp]
  refine ⟨fun j ↦ by cases j <;> norm_num [redundantMultiplier], ?_, ?_⟩
  · intro j hj
    cases j with
    | false =>
        have hzero : redundantConstraint false (0 : V) = 0 := supportFunctional.map_zero
        exact (hj hzero).elim
    | true => rfl
  · rw [Fintype.sum_bool]
    have hgrad : gradient (redundantConstraint false) 0 = planeVec 0 (-1) :=
      congrFun gradient_supportFunctional 0
    simp [redundantMultiplier, hgrad]

private theorem redundantMultiplier_metric :
    projectionNewtonMetric redundantConstraint Finset.univ (0 : V)
      (WithLp.toLp 2 fun j ↦ redundantMultiplier j) = LinearMap.id := by
  have hh : Optimization.hessianOperator (redundantConstraint false) (0 : V) = 0 := by
    change fderiv ℝ (gradient (fun v ↦ supportFunctional v)) 0 = 0
    rw [gradient_supportFunctional, fderiv_const_apply]
  unfold projectionNewtonMetric
  have hz :
      (∑ j : (Finset.univ : Finset Bool),
        (WithLp.toLp 2 fun j ↦ redundantMultiplier j) j •
          (Optimization.hessianOperator (redundantConstraint j) (0 : V) : V →ₗ[ℝ] V)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    change redundantMultiplier j.val •
      (Optimization.hessianOperator (redundantConstraint j.val) (0 : V) : V →ₗ[ℝ] V) = 0
    cases j.val
    · simp only [hh, ContinuousLinearMap.toLinearMap_zero, smul_zero]
    · simp only [redundantMultiplier, ite_true, zero_smul]
  rw [hz, add_zero]

/-- Theorem 4.5.3's formula can fail with a nonempty base multiplier set.
A redundant supporting halfspace gives a base multiplier with zero
Hessian, while the curved side changes the projector derivative. -/
theorem counterexample_4_5_3_feasible_relative_crcq :
    ∃ (g : Bool → V → ℝ) (z d u : V) (l : Bool → ℝ),
      (∀ i, ContDiff ℝ 2 (g i)) ∧ (∀ i, ConvexOn ℝ univ (g i)) ∧
      IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) z) ∧
      l ∈ projectionMultiplierSet g z ∧
      HasRightLineDerivAt (bestApprox (inequalityFeasible g)) u z d ∧
      ¬ IsVariationalInequalitySolution
        (fun w ↦ projectionNewtonMetric g Finset.univ (bestApprox (inequalityFeasible g) z)
          (WithLp.toLp 2 fun j ↦ l j) w - d)
        0 0 (projectionCriticalCone (inequalityFeasible g) z) u := by
  refine ⟨redundantConstraint, planeVec 0 (-1), planeVec 3 0, planeVec 1 0, redundantMultiplier,
    redundantConstraint_contDiff, redundantConstraint_convexOn, ?_, redundantMultiplier_mem, ?_, ?_⟩
  · rw [redundantConstraint_feasible, projection_zero]
    exact redundantConstraint_crcq
  · rw [redundantConstraint_feasible]
    exact projection_horizontal_right
  · rw [redundantConstraint_feasible, projection_zero, redundantMultiplier_metric,
      projection_criticalCone_horizontal, isVariationalInequalitySolution_zero_zero_iff]
    intro h
    have hd : planeVec 3 0 ∈ horizontal := by
      change planeVec 3 0 1 = 0
      rfl
    have hh := h.2 _ hd
    change 0 ≤ inner ℝ (planeVec 1 0 - planeVec 3 0) (planeVec 3 0 - planeVec 1 0) at hh
    norm_num [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two, PiLp.sub_apply] at hh

end FacchineiPang.Chapter04
