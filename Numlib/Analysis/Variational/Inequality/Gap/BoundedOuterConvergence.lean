/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.Sequences
import Numlib.Analysis.Variational.Inequality.Gap.BoundedLineSearch
import Numlib.Analysis.Variational.Inequality.Gap.NormalizedValue
import Numlib.Analysis.Variational.Inequality.Gap.GradientNewton

/-!
# Stationarity limits for the bounded-set D-gap outer run
-/

open Bornology Constrained Filter Set Topology

namespace DGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {K : Set E} {F : E → E} {c : ℝ} {x : ℕ → E}
  {a b η : ℕ → ℝ} {trials : ℕ → ℕ → E} {stop σ : ℕ → ℕ} {y : E}

local notation "V" => value K LinearMap.id F
local notation "P" => bestApprox K

private theorem gradient_value_eq_projectedInputs (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (hF : ContDiff ℝ 1 F) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : E) :
    let u := P (projectedInput F α z)
    let v := P (projectedInput F β z)
    gradient (V α β) z = (fderiv ℝ F z).adjoint (v - u) + α • (u - z) + β • (z - v) := by
  have hI := isSymmetricCoercive_id (E := E)
  have hG := (hasGradientAt_value hne hcl hconv hI.isCoercive hI.isSymmetric hα hβ
    (hF.differentiable one_ne_zero z).hasFDerivAt).gradient
  rw [point_eq_bestApprox hne hcl hconv hα, point_eq_bestApprox hne hcl hconv hβ] at hG
  dsimp only
  rw [hG]
  simp only [LinearMap.id_apply, projectedInput]
  rw [← neg_sub z (P (z - β⁻¹ • F z)), smul_neg, sub_neg_eq_add]

omit [FiniteDimensional ℝ E] in
private theorem BoundedGapOuterRun.weights
    (h : BoundedGapOuterRun K F c a b η x trials stop) :
    (∀ k, 0 < a k ∧ a k < b k) ∧ Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop atTop := by
  have hw (k : ℕ) : 0 < a k ∧ a k < b k := by
    induction k with
    | zero => exact h.initialWeights
    | succ k ih =>
      obtain ⟨ha, haa, hbb⟩ := h.weightUpdate k
      have hb := ih.1.trans ih.2
      exact ⟨ha, haa.trans_lt ((half_lt_self ih.1).trans (ih.2.trans (by linarith only [hb, hbb])))⟩
  have hpow (k : ℕ) : a k ≤ a 0 * (1 / 2 : ℝ) ^ k ∧ b 0 * (2 : ℝ) ^ k ≤ b k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
      obtain ⟨_, haa, hbb⟩ := h.weightUpdate k
      exact ⟨by linarith only [haa, ih.1], by linarith only [hbb, ih.2]⟩
  have hlimA := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have hlimB := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  exact ⟨hw, squeeze_zero (fun k => (hw k).1.le) (fun k => (hpow k).1)
    (by simpa only [mul_zero] using hlimA.const_mul (a 0)),
    tendsto_atTop_mono (fun k => (hpow k).2)
      ((tendsto_const_mul_atTop_of_pos (h.initialWeights.1.trans h.initialWeights.2)).mpr hlimB)⟩

/-- An accumulation point of an infinite bounded-set outer run with a positive semidefinite
Jacobian solves the original VI. The large-weight residual supplies the limiting normal,
so the conclusion uses semidefiniteness rather than positive definiteness. -/
theorem BoundedGapOuterRun.isSolution_of_subseq_of_posSemidefinite
    (h : BoundedGapOuterRun K F c a b η x trials stop)
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) (hbd : IsBounded K)
    (hF : ContDiff ℝ 1 F) (hc : 0 < c) (hη : Summable η)
    (hσ : StrictMono σ) (hy : Tendsto (x ∘ σ) atTop (𝓝 y))
    (hpsd : ∀ v : E, 0 ≤ inner ℝ (fderiv ℝ F y v) v) :
    IsVariationalInequalitySolution F 0 0 K y := by
  let w (k : ℕ) := x (k + 1)
  let pa (k : ℕ) := P (projectedInput F (a k) (w k))
  let pb (k : ℕ) := P (projectedInput F (b k) (w k))
  let G (k : ℕ) := gradient (V (a k) (b k)) (w k)
  let δ (k : ℕ) := V (a k) (b k) (x k) / (b k - a k)
  obtain ⟨hw, ha, hb⟩ := h.weights
  have hI := isSymmetricCoercive_id (E := E)
  have hδ (k : ℕ) : 0 ≤ δ k :=
    div_nonneg (value_nonneg hne hcl hconv hI.isCoercive hI.isSymmetric
      (hw k).1 (hw k).2 F (x k)) (sub_nonneg.mpr (hw k).2.le)
  obtain ⟨D, hδlim⟩ := exists_tendsto_of_nonneg_of_le_add_summable hδ h.normalizedUpdate hη
  have hGbound (k : ℕ) : ‖G k‖ ≤ c * δ k := by
    have he := (h.updateTest k).1
    change (b k - a k) * ‖gradient (V (a k) (b k)) (trials k (stop k))‖ ≤
      c * V (a k) (b k) (trials k (stop k)) at he
    rw [h.nextPoint k] at he
    have hd : V (a k) (b k) (w k) ≤ V (a k) (b k) (x k) := by
      have hle (j : ℕ) (hj : j ≤ stop k) :
          V (a k) (b k) (trials k j) ≤ V (a k) (b k) (trials k 0) := by
        induction j with
        | zero => exact le_rfl
        | succ j ih =>
          exact (h.descent k j (Nat.lt_of_succ_le hj)).trans (ih (Nat.le_of_succ_le hj))
      simpa only [w, h.nextPoint, h.initialPoint] using hle (stop k) le_rfl
    change ‖G k‖ ≤ c * (V (a k) (b k) (x k) / (b k - a k))
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sub_pos.mpr (hw k).2)).mpr
    rw [mul_comm]
    exact he.trans (mul_le_mul_of_nonneg_left hd hc.le)
  have hab (k : ℕ) : 0 < b k := (hw k).1.trans (hw k).2
  have hbinv : Tendsto (fun k => (b k)⁻¹) atTop (𝓝 0) := hb.inv_tendsto_atTop
  have hGscale : Tendsto (fun k => (b k)⁻¹ • G k) atTop (𝓝 0) := by
    have hl : Tendsto (fun k => (b k)⁻¹ * (c * δ k)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hbinv.mul (hδlim.const_mul c)
    refine squeeze_zero_norm (a := fun k => (b k)⁻¹ * (c * δ k)) (fun k => ?_) hl
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hab k))]
    exact mul_le_mul_of_nonneg_left (hGbound k) (inv_nonneg.mpr (hab k).le)
  have hpai (k : ℕ) : pa k ∈ K := bestApprox_mem hne hcl hconv _
  have hpbi (k : ℕ) : pb k ∈ K := bestApprox_mem hne hcl hconv _
  have hGradient (k : ℕ) : G k = (fderiv ℝ F (w k)).adjoint (pb k - pa k) +
      a k • (pa k - w k) + b k • (w k - pb k) :=
    gradient_value_eq_projectedInputs hne hcl hconv hF (hw k).1 (hab k) _
  have hbothLimits {τ : ℕ → ℕ} {z q : E} (hτ : StrictMono τ)
      (hz : Tendsto (w ∘ τ) atTop (𝓝 z)) (hq : Tendsto (pa ∘ τ) atTop (𝓝 q)) :
      z ∈ K ∧ Tendsto (pb ∘ τ) atTop (𝓝 z) := by
    have hFz := hF.continuous.continuousAt.tendsto.comp hz
    have hJz := (hF.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp hz
    have hAdj := ContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp hJz
    have hApproach : Tendsto (fun k => projectedInput F (b (τ k)) (w (τ k))) atTop (𝓝 z) := by
      simpa only [projectedInput, zero_smul, sub_zero, Function.comp_apply] using
        hz.sub ((hbinv.comp hτ.tendsto_atTop).smul hFz)
    have hpbz : Tendsto (pb ∘ τ) atTop (𝓝 (P z)) :=
      (lipschitzWith_bestApprox hne hcl hconv).continuous.continuousAt.tendsto.comp hApproach
    have hApp : Continuous (fun q : (E →L[ℝ] E) × E => q.1 q.2) := by fun_prop
    have hterm := hApp.continuousAt.tendsto.comp (hAdj.prodMk_nhds (hpbz.sub hq))
    have haTerm := (ha.comp hτ.tendsto_atTop).smul (hq.sub hz)
    have hboth := (hbinv.comp hτ.tendsto_atTop).smul (hterm.add haTerm)
    have hRlim : Tendsto (fun k => w (τ k) - pb (τ k)) atTop (𝓝 0) := by
      have he := (hGscale.comp hτ.tendsto_atTop).sub hboth
      have he' : Tendsto (fun k => (b (τ k))⁻¹ • G (τ k) -
        (b (τ k))⁻¹ • ((fderiv ℝ F (w (τ k))).adjoint (pb (τ k) - pa (τ k)) +
          a (τ k) • (pa (τ k) - w (τ k)))) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, zero_smul, sub_zero] using he
      refine he'.congr fun k => ?_
      rw [hGradient, smul_add, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ (hab _).ne', one_smul]
    have hpz : P z = z := (sub_eq_zero.mp (tendsto_nhds_unique (hz.sub hpbz) hRlim)).symm
    rw [hpz] at hpbz
    exact ⟨hpz ▸ bestApprox_mem hne hcl hconv z, hpbz⟩
  let _ := FiniteDimensional.proper ℝ E
  have hwbd : IsBounded (range w) := (h.isBounded_range hne hcl hconv hbd hη).subset
    (range_subset_iff.mpr fun k => mem_range_self (k + 1))
  have hD : D = 0 := by
    obtain ⟨z, _, τ, hτ, hz⟩ := tendsto_subseq_of_bounded hwbd (fun k => mem_range_self k)
    obtain ⟨q, _, ξ, hξ, hq⟩ := tendsto_subseq_of_bounded hbd (fun k => hpai (τ k))
    let ψ := τ ∘ ξ
    have hψ : StrictMono ψ := hτ.comp hξ
    have hz' : Tendsto (w ∘ ψ) atTop (𝓝 z) := hz.comp hξ.tendsto_atTop
    have hq' : Tendsto (pa ∘ ψ) atTop (𝓝 q) := hq
    have hzK := (hbothLimits hψ hz' hq').1
    let ψ' (k : ℕ) := ψ k + 1
    have hψ' : StrictMono ψ' := fun _ _ hlt => Nat.add_lt_add_right (hψ hlt) _
    have hlim := tendsto_normalized_value_of_tendsto_point hne hcl hconv hbd hz'
      (hF.continuous.continuousAt.tendsto.comp hz') (ha.comp hψ'.tendsto_atTop)
      (hb.comp hψ'.tendsto_atTop) (Eventually.of_forall fun k => (hw (ψ' k)).1)
    have he := bestApprox_eq_self_of_mem hconv hzK
    rw [he, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] at hlim
    exact tendsto_nhds_unique (hδlim.comp hψ'.tendsto_atTop) hlim
  have hG : Tendsto G atTop (𝓝 0) := by
    rw [hD] at hδlim
    exact squeeze_zero_norm hGbound (by simpa only [mul_zero] using hδlim.const_mul c)
  let τ (k : ℕ) := σ (k + 1) - 1
  have hτ' (k : ℕ) : τ k + 1 = σ (k + 1) :=
    Nat.sub_add_cancel ((Nat.le_add_left 1 k).trans (hσ.id_le _))
  have hτ : StrictMono τ := by
    intro j k hjk
    have he := hσ (Nat.add_lt_add_right hjk 1)
    rw [← hτ' j, ← hτ' k] at he
    exact Nat.lt_of_add_lt_add_right he
  have hyl : Tendsto (w ∘ τ) atTop (𝓝 y) := by
    refine (hy.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
    simp only [Function.comp_apply, w, hτ']
  obtain ⟨q, hq, ξ, hξ, hql⟩ := tendsto_subseq_of_bounded hbd (fun k => hpai (τ k))
  rw [hcl.closure_eq] at hq
  let ψ := τ ∘ ξ
  have hψ := hτ.comp hξ
  have hy' : Tendsto (w ∘ ψ) atTop (𝓝 y) := hyl.comp hξ.tendsto_atTop
  have hq' : Tendsto (pa ∘ ψ) atTop (𝓝 q) := hql
  obtain ⟨hyK, hpbl⟩ := hbothLimits hψ hy' hq'
  let D := fderiv ℝ F y
  let v := y - q
  have haTerm := (ha.comp hψ.tendsto_atTop).smul (hq'.sub hy')
  have hAdj := ContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp
    ((hF.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp hy')
  have hApp : Continuous (fun q : (E →L[ℝ] E) × E => q.1 q.2) := by fun_prop
  have hterm := hApp.continuousAt.tendsto.comp (hAdj.prodMk_nhds (hpbl.sub hq'))
  have hvlim : Tendsto (fun k => b (ψ k) • (w (ψ k) - pb (ψ k))) atTop (𝓝 (-(D.adjoint v))) := by
    have he := (hG.comp hψ.tendsto_atTop).sub (hterm.add haTerm)
    refine (by simpa only [zero_smul, add_zero, zero_sub] using he : Tendsto _ atTop _).congr ?_
    intro k
    change G (ψ k) - ((fderiv ℝ F (w (ψ k))).adjoint (pb (ψ k) - pa (ψ k)) +
      a (ψ k) • (pa (ψ k) - w (ψ k))) = _
    rw [hGradient, add_sub_cancel_left]
  have hba : 0 ≤ inner ℝ (F y + D.adjoint v) (q - y) := by
    have hFyl := hF.continuous.continuousAt.tendsto.comp hy'
    have hl := (hFyl.sub hvlim).inner (𝕜 := ℝ) (hq'.sub hpbl)
    rw [sub_neg_eq_add] at hl
    refine ge_of_tendsto' hl fun k => ?_
    have hp := (point_spec hne hcl hconv hI.isCoercive (hab (ψ k)) F (w (ψ k))).2
      (pa (ψ k)) (hpai (ψ k))
    rw [point_eq_bestApprox hne hcl hconv (hab (ψ k))] at hp
    change 0 ≤ inner ℝ (F (w (ψ k)) - b (ψ k) • (w (ψ k) - pb (ψ k)))
      (pa (ψ k) - pb (ψ k))
    simpa only [pb, projectedInput, LinearMap.id_apply, ← neg_sub (w (ψ k)), smul_neg,
      ← sub_eq_add_neg] using hp
  have hgap : inner ℝ (F y) v ≤ 0 := by
    have hd := hpsd v
    have hv : q - y = -v := by dsimp only [v]; abel
    rw [hv, inner_neg_right, inner_add_left, D.adjoint_inner_left] at hba
    linarith only [hba, hd, real_inner_comm v (D v)]
  refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hyK, fun z hz => ?_⟩
  have htest : 0 ≤ inner ℝ (F y) (z - q) := by
    have hFyl := hF.continuous.continuousAt.tendsto.comp hy'
    have hl := (hFyl.add ((ha.comp hψ.tendsto_atTop).smul (hq'.sub hy'))).inner (𝕜 := ℝ)
      ((tendsto_const_nhds (x := z)).sub hq')
    rw [zero_smul, add_zero] at hl
    refine ge_of_tendsto' hl fun k => ?_
    have hp := (point_spec hne hcl hconv hI.isCoercive (hw (ψ k)).1 F (w (ψ k))).2 z hz
    rw [point_eq_bestApprox hne hcl hconv (hw (ψ k)).1] at hp
    simpa only [ψ, pa, projectedInput, Function.comp_apply, LinearMap.id_apply] using hp
  rw [show z - y = (z - q) - v by dsimp only [v]; abel, inner_sub_right]
  linarith only [hgap, htest]

end DGap
