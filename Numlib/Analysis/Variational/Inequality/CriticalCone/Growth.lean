/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Operations
import Numlib.Analysis.Variational.Inequality.CriticalCone

/-!
# Quadratic growth from critical directions

Strict positivity of the Bouligand derivative on nonzero critical directions gives
a uniform local lower bound on the pairing of the field with feasible displacements.
Testing a comparison solution against the base point converts this lower bound into
an estimate in the pointwise perturbation.
-/

open ConvexAnalysis Filter Metric Set
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F G : E → E} {K : Set E} {x : E}

/-- At a VI solution, positivity of the Bouligand derivative on nonzero critical directions
implies a uniform quadratic lower bound on the pairing of the field with nearby feasible
displacements. -/
theorem exists_pos_ball_mul_norm_sq_le_inner_of_criticalPos [FiniteDimensional ℝ E]
    {D : E → E} (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hF : HasBouligandDerivativeAt F D x)
    (hpos : ∀ d ∈ criticalConeAt K x (-F x), d ≠ 0 → 0 < inner ℝ (D d) d) :
    ∃ r > 0, ∃ c > 0, ∀ y ∈ K ∩ ball x r, c * ‖y - x‖ ^ 2 ≤ inner ℝ (F y) (y - x) := by
  have hxvi := (isVariationalInequalitySolution_zero_zero_iff.mp hx).2
  by_contra hn
  have hbad (s : ℝ) (hs : 0 < s) :
      ∃ y ∈ K ∩ ball x s, inner ℝ (F y) (y - x) < s * ‖y - x‖ ^ 2 := by
    by_contra! h
    exact hn ⟨s, hs, s, hs, h⟩
  let c (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hc (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  have hc_lim : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose z hz hzbad using fun n ↦ hbad (c n) (hc n)
  have hzne (n : ℕ) : z n ≠ x := by
    intro he
    have hb := hzbad n
    simp [he] at hb
  have hzx : Tendsto z atTop (𝓝 x) := Metric.tendsto_nhds.2 fun ε hε ↦ by
    filter_upwards [hc_lim.eventually (Iio_mem_nhds hε)] with n hnε
    exact (mem_ball.1 (hz n).2).trans hnε
  let t (y : E) : ℝ := ‖y - x‖
  let d (y : E) : E := (t y)⁻¹ • (y - x)
  have ht (y : E) (hy : y ≠ x) : 0 < t y := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hunit (y : E) (hy : y ≠ x) : d y ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm]
    dsimp only [d]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (ht y hy)]
    exact inv_mul_cancel₀ (ht y hy).ne'
  obtain ⟨v, hv, φ, hφ, hlim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq (fun n ↦ hunit (z n) (hzne n))
  let y (n : ℕ) := z (φ n)
  have hyx : Tendsto y atTop (𝓝 x) := hzx.comp hφ.tendsto_atTop
  have hdy : Tendsto (fun n ↦ d (y n)) atTop (𝓝 v) := hlim
  have hyne (n : ℕ) : y n ≠ x := hzne (φ n)
  have hyK (n : ℕ) : y n ∈ K := (hz (φ n)).1
  have hsub : Tendsto (fun n ↦ y n - x) atTop (𝓝 0) := by simpa using hyx.sub_const x
  have ht_lim : Tendsto (fun n ↦ t (y n)) atTop (𝓝 0) := by simpa only [norm_zero] using hsub.norm
  have hvT : v ∈ posTangentConeAt K x := by
    apply mem_tangentConeAt_of_seq atTop (fun n ↦ (⟨(t (y n))⁻¹, by positivity⟩ : ℝ≥0))
      (fun n ↦ y n - x) hsub
    · exact Eventually.of_forall fun n ↦ by simpa only [add_sub_cancel] using hyK n
    · exact hdy
  have hvne : v ≠ 0 := by
    rw [mem_sphere_zero_iff_norm] at hv
    rintro rfl
    norm_num at hv
  have hFxd (n : ℕ) : 0 ≤ inner ℝ (F x) (d (y n)) := by
    simp only [d, real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr (ht _ (hyne n)).le) (hxvi _ (hyK n))
  have hFyd (n : ℕ) : inner ℝ (F (y n)) (d (y n)) ≤ c (φ n) * t (y n) := by
    simp only [d, real_inner_smul_right, ← div_eq_inv_mul]
    apply (div_le_iff₀ (ht _ (hyne n))).2
    calc
      inner ℝ (F (y n)) (y n - x) ≤ c (φ n) * t (y n) ^ 2 := (hzbad (φ n)).le
      _ = c (φ n) * t (y n) * t (y n) := by ring
  have hcφ : Tendsto (c ∘ φ) atTop (𝓝 0) := hc_lim.comp hφ.tendsto_atTop
  have hright : Tendsto (fun n ↦ c (φ n) * t (y n)) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_apply] using hcφ.mul ht_lim
  have hcrit : v ∈ criticalConeAt K x (-F x) := by
    have hlo := ge_of_tendsto' (tendsto_const_nhds.inner hdy) hFxd
    have hhi := le_of_tendsto_of_tendsto ((hF.continuousAt.tendsto.comp hyx).inner hdy)
      hright (Eventually.of_forall hFyd)
    refine ⟨hvT, ?_⟩
    change inner ℝ v (-F x) = 0
    rw [inner_neg_right, real_inner_comm (F x) v, le_antisymm hhi hlo, neg_zero]
  have hyx' : Tendsto y atTop (𝓝[≠] x) := tendsto_nhdsWithin_iff.2
    ⟨hyx, Eventually.of_forall hyne⟩
  let r (w : E) := (t w)⁻¹ • (F w - F x - D (w - x))
  have hr : Tendsto (fun n ↦ r (y n)) atTop (𝓝 0) := hF.tendsto_normalized_error.comp hyx'
  obtain ⟨L, U, hU, hLip⟩ := hF.1
  have hDcont := (hF.lipschitzWith hU hLip).continuous
  have hquot : Tendsto (fun n ↦ (t (y n))⁻¹ • (F (y n) - F x)) atTop (𝓝 (D v)) := by
    have hl : Tendsto (fun n ↦ r (y n) + D (d (y n))) atTop (𝓝 (D v)) := by
      simpa only [zero_add, Function.comp_apply] using hr.add (hDcont.continuousAt.tendsto.comp hdy)
    convert hl using 1
    ext n
    dsimp only [r, d]
    rw [hF.map_nonneg_smul (inv_nonneg.mpr (ht _ (hyne n)).le), ← smul_add, sub_add_cancel]
  have hvq : inner ℝ (D v) v ≤ 0 := by
    refine le_of_tendsto_of_tendsto (hquot.inner hdy) hcφ (Eventually.of_forall fun n ↦ ?_)
    change inner ℝ ((t (y n))⁻¹ • (F (y n) - F x)) (d (y n)) ≤ c (φ n)
    rw [real_inner_smul_left, inner_sub_left, ← div_eq_inv_mul]
    exact (div_le_iff₀ (ht _ (hyne n))).2 ((sub_le_self _ (hFxd n)).trans (hFyd n))
  exact (hpos v hcrit hvne).not_ge hvq

/-- If the base field has radial quadratic growth, the distance from a comparison solution
to the base point is bounded by the field error at that solution divided by the growth
constant. -/
theorem IsVariationalInequalitySolution.norm_sub_le_inv_mul_norm_error {y : E} {c : ℝ}
    (h : IsVariationalInequalitySolution G 0 0 K y) (hx : x ∈ K) (hc : 0 < c)
    (hgrowth : c * ‖y - x‖ ^ 2 ≤ inner ℝ (F y) (y - x)) :
    ‖y - x‖ ≤ c⁻¹ * ‖G y - F y‖ := by
  by_cases he : y = x
  · subst y
    rw [sub_self, norm_zero]
    positivity
  have hnorm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have htest := (isVariationalInequalitySolution_zero_zero_iff.mp h).2 x hx
  rw [← neg_sub y x, inner_neg_right, neg_nonneg] at htest
  have hpair : c * ‖y - x‖ ^ 2 ≤ ‖G y - F y‖ * ‖y - x‖ := by
    calc
      c * ‖y - x‖ ^ 2 ≤ inner ℝ (F y) (y - x) := hgrowth
      _ ≤ inner ℝ (F y - G y) (y - x) := by
        rw [inner_sub_left]
        linarith only [htest]
      _ ≤ ‖G y - F y‖ * ‖y - x‖ := by
        simpa only [norm_sub_rev] using real_inner_le_norm (F y - G y) (y - x)
  rw [← div_eq_inv_mul, le_div_iff₀ hc]
  apply (mul_le_mul_iff_right₀ hnorm).1
  convert hpair using 1 <;> ring
