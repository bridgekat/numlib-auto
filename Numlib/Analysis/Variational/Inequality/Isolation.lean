/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand
import Numlib.Analysis.Variational.Inequality.CriticalCone

/-!
# Isolation of a variational inequality solution

The Bouligand derivative of the field determines local uniqueness when its
quadratic pairing is strictly positive on nonzero critical directions.
-/

open Filter Metric Set ConvexAnalysis
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F D : E → E} {K : Set E} {x : E}

/-- Strict positivity of the Bouligand derivative on the nonzero critical directions is
sufficient for local uniqueness. The feasible set may be nonconvex. -/
theorem exists_nhds_inter_setOf_isVariationalInequalitySolution_eq_singleton
    (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hF : HasBouligandDerivativeAt F D x)
    (hpos : ∀ d ∈ criticalConeAt K x (-F x), d ≠ 0 → 0 < inner ℝ (D d) d) :
    ∃ U ∈ 𝓝 x, {y | IsVariationalInequalitySolution F 0 0 K y} ∩ U = {x} := by
  let S := {y | IsVariationalInequalitySolution F 0 0 K y}
  obtain ⟨hxK, hxvi⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  by_contra hn
  have hcl : x ∈ closure (S \ {x}) := by
    rw [mem_closure_iff_nhdsWithin_neBot, nhdsWithin_neBot]
    intro U hU
    by_contra h
    apply hn
    refine ⟨U, hU, subset_antisymm (fun y hy => ?_) (singleton_subset_iff.mpr
      ⟨hx, mem_of_mem_nhds hU⟩)⟩
    by_contra hyx
    exact h ⟨y, hy.2, hy.1, hyx⟩
  obtain ⟨z, hz, hzx⟩ := mem_closure_iff_seq_limit.mp hcl
  let t (y : E) := ‖y - x‖
  let d (y : E) := (t y)⁻¹ • (y - x)
  have ht (y : E) (hy : y ≠ x) : 0 < t y := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hunit (y : E) (hy : y ≠ x) : d y ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm]
    dsimp only [d]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (ht y hy)]
    exact inv_mul_cancel₀ (ht y hy).ne'
  obtain ⟨v, hv, φ, hφ, hlim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq (fun i => hunit (z i) (hz i).2)
  let y (i : ℕ) := z (φ i)
  have hyx : Tendsto y atTop (𝓝 x) := hzx.comp hφ.tendsto_atTop
  have hdy : Tendsto (fun i => d (y i)) atTop (𝓝 v) := hlim
  have hyne (i : ℕ) : y i ≠ x := (hz (φ i)).2
  have hyvi (i : ℕ) := isVariationalInequalitySolution_zero_zero_iff.mp
    (show IsVariationalInequalitySolution F 0 0 K (y i) from (hz (φ i)).1)
  have hsub : Tendsto (fun i => y i - x) atTop (𝓝 0) := by simpa using hyx.sub_const x
  have hvT : v ∈ posTangentConeAt K x := by
    apply mem_tangentConeAt_of_seq atTop (fun i => (⟨(t (y i))⁻¹, by positivity⟩ : ℝ≥0))
      (fun i => y i - x) hsub
    · exact Eventually.of_forall fun i => by simpa only [add_sub_cancel] using (hyvi i).1
    · exact hdy
  have hvne : v ≠ 0 := by
    rw [mem_sphere_zero_iff_norm] at hv
    rintro rfl
    norm_num at hv
  have hFxd (i : ℕ) : 0 ≤ inner ℝ (F x) (d (y i)) := by
    simp only [d, real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr (ht _ (hyne i)).le) (hxvi _ (hyvi i).1)
  have hFyd (i : ℕ) : inner ℝ (F (y i)) (d (y i)) ≤ 0 := by
    have hh := (hyvi i).2 x hxK
    rw [← neg_sub (y i) x, inner_neg_right, neg_nonneg] at hh
    simp only [d, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (ht _ (hyne i)).le) hh
  obtain ⟨L, U, hU, hLip⟩ := hF.1
  have hFcont : ContinuousAt F x := (hLip.continuousOn x (mem_of_mem_nhds hU)).continuousAt hU
  have hcrit : v ∈ criticalConeAt K x (-F x) := by
    have hlo := ge_of_tendsto' (tendsto_const_nhds.inner hdy) hFxd
    have hhi := le_of_tendsto' ((hFcont.tendsto.comp hyx).inner hdy) hFyd
    refine ⟨hvT, ?_⟩
    change inner ℝ v (-F x) = 0
    rw [inner_neg_right, real_inner_comm (F x) v, le_antisymm hhi hlo, neg_zero]
  have hyx' : Tendsto y atTop (𝓝[≠] x) := tendsto_nhdsWithin_iff.2
    ⟨hyx, Eventually.of_forall hyne⟩
  let r (z : E) := (t z)⁻¹ • (F z - F x - D (z - x))
  have hr : Tendsto (fun i => r (y i)) atTop (𝓝 0) :=
    hF.tendsto_normalized_error.comp hyx'
  have hDcont := (hF.lipschitzWith hU hLip).continuous
  have hquot : Tendsto (fun i => (t (y i))⁻¹ • (F (y i) - F x)) atTop (𝓝 (D v)) := by
    have hl : Tendsto (fun i => r (y i) + D (d (y i))) atTop (𝓝 (D v)) := by
      simpa only [zero_add, Function.comp_apply] using hr.add (hDcont.continuousAt.tendsto.comp hdy)
    convert hl using 1
    ext i
    dsimp only [r, d]
    rw [hF.map_nonneg_smul (inv_nonneg.mpr (ht _ (hyne i)).le), ← smul_add, sub_add_cancel]
  have hvq : inner ℝ (D v) v ≤ 0 := by
    apply le_of_tendsto' (hquot.inner hdy)
    intro i
    rw [real_inner_smul_left, inner_sub_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (ht _ (hyne i)).le)
      (sub_nonpos.mpr ((hFyd i).trans (hFxd i)))
  exact (hpos v hcrit hvne).not_ge hvq
