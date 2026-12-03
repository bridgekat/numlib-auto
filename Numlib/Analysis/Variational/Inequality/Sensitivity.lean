/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Numlib.Analysis.Variational.Inequality.CriticalCone.Growth

/-!
# Localized perturbations of a variational inequality

Solutions of perturbations that remain in a compact set converge to the unique solution
of the limit problem in that set. A stronger quantitative estimate follows if the
Bouligand derivative is strictly positive on nonzero critical directions. The field
then has a quadratic lower bound when paired with feasible displacements. This gives
a linear estimate in the perturbation at every comparison solution.
-/

open ConvexAnalysis Filter Metric Set
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F G : E → E} {K S : Set E} {x : E}

/-- Approximate solutions contained eventually in a compact set converge to the unique
solution of the limit VI in that set, provided their field errors tend to zero. -/
theorem tendsto_of_isCompact_of_approx_variationalInequalitySolution {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {H : ι → E → E} {z : ι → E}
    (hK : IsClosed K) (hS : IsCompact S) (hF : ContinuousOn F S)
    (huniq : ∀ y ∈ S, IsVariationalInequalitySolution F 0 0 K y → y = x)
    (hzS : ∀ᶠ i in l, z i ∈ S)
    (hz : ∀ᶠ i in l, IsVariationalInequalitySolution (H i) 0 0 K (z i))
    (herr : Tendsto (fun i ↦ H i (z i) - F (z i)) l (𝓝 0)) : Tendsto z l (𝓝 x) := by
  refine hS.tendsto_nhds_of_unique_mapClusterPt hzS fun y hy hc ↦ huniq y hy ?_
  obtain ⟨φ, hφz, hφ⟩ := hc.exists_seq_tendsto
  have hφK : ∀ᶠ n in atTop, z (φ n) ∈ K :=
    hφ.eventually (hz.mono fun _ hi ↦ (isVariationalInequalitySolution_zero_zero_iff.mp hi).1)
  have hφS : ∀ᶠ n in atTop, z (φ n) ∈ S := hφ.eventually hzS
  have hφzS : Tendsto (z ∘ φ) atTop (𝓝[S] y) := tendsto_nhdsWithin_iff.2 ⟨hφz, hφS⟩
  have hFz : Tendsto (fun n ↦ F (z (φ n))) atTop (𝓝 (F y)) := (hF y hy).tendsto.comp hφzS
  have hHz : Tendsto (fun n ↦ H (φ n) (z (φ n))) atTop (𝓝 (F y)) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using (herr.comp hφ).add hFz
  apply isVariationalInequalitySolution_zero_zero_iff.mpr
  refine ⟨hK.mem_of_tendsto hφz hφK, fun w hw ↦ ?_⟩
  refine ge_of_tendsto (hHz.inner (tendsto_const_nhds.sub hφz)) ?_
  exact hφ.eventually (hz.mono fun _ hi ↦
    (isVariationalInequalitySolution_zero_zero_iff.mp hi).2 w hw)

/-- Uniform convergence on the set containing the perturbed solutions allows passage to the
limit problem in any compact superset where the limit field is continuous and the solution
is unique. -/
theorem tendsto_of_isCompact_of_tendstoUniformlyOn_variationalInequalitySolution {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {H : ι → E → E} {z : ι → E} {N : Set E}
    (hK : IsClosed K) (hS : IsCompact S) (hF : ContinuousOn F S) (hNS : N ⊆ S)
    (huniq : ∀ y ∈ S, IsVariationalInequalitySolution F 0 0 K y → y = x)
    (hzN : ∀ᶠ i in l, z i ∈ N)
    (hz : ∀ᶠ i in l, IsVariationalInequalitySolution (H i) 0 0 K (z i))
    (hH : TendstoUniformlyOn H F l N) : Tendsto z l (𝓝 x) := by
  refine tendsto_of_isCompact_of_approx_variationalInequalitySolution hK hS hF huniq
    (hzN.mono fun _ hi ↦ hNS hi) hz (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hH ε hε, hzN] with i hi hzi
  rw [dist_zero_right, norm_sub_rev]
  simpa only [dist_eq_norm] using hi (z i) hzi

/-- A compact localization in which the unperturbed solution is unique admits a uniform
linear bound in the norm of every constant shift of the field. -/
theorem exists_pos_norm_sub_le_mul_norm_shift_of_criticalPos [FiniteDimensional ℝ E]
    {D : E → E} (hK : IsClosed K) (hS : IsCompact S) (hFc : ContinuousOn F S)
    (hx : IsVariationalInequalitySolution F 0 0 K x) (hF : HasBouligandDerivativeAt F D x)
    (hpos : ∀ d ∈ criticalConeAt K x (-F x), d ≠ 0 → 0 < inner ℝ (D d) d)
    (huniq : ∀ y ∈ S, IsVariationalInequalitySolution F 0 0 K y → y = x) :
    ∃ c > 0, ∀ q y, y ∈ S → IsVariationalInequalitySolution (fun w ↦ q + F w) 0 0 K y →
      ‖y - x‖ ≤ c * ‖q‖ := by
  obtain ⟨r, hr, c, hc, hgrowth⟩ := exists_pos_ball_mul_norm_sq_le_inner_of_criticalPos hx hF hpos
  obtain ⟨M, hM⟩ := hS.isBounded.exists_norm_le
  by_contra hn
  have hbad (a : ℝ) (ha : 0 < a) : ∃ q y, y ∈ S ∧
      IsVariationalInequalitySolution (fun w ↦ q + F w) 0 0 K y ∧
      a * ‖q‖ < ‖y - x‖ := by
    by_contra! h
    exact hn ⟨a, ha, h⟩
  let a (n : ℕ) : ℝ := (n : ℝ) + 1
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  choose q z hzS hzVI hzbad using fun n ↦ hbad (a n) (ha n)
  have hnorm (n : ℕ) : ‖q n‖ ≤ (M + ‖x‖) / a n := by
    apply (le_div_iff₀ (ha n)).2
    rw [mul_comm]
    exact (hzbad n).le.trans ((norm_sub_le _ _).trans (add_le_add (hM _ (hzS n)) le_rfl))
  have hscale : Tendsto (fun n ↦ (M + ‖x‖) / a n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ 1 / a n) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [← mul_div_assoc, mul_one, mul_zero] using ht.const_mul (M + ‖x‖)
  have hq : Tendsto q atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm hscale)
  have hzx : Tendsto z atTop (𝓝 x) := by
    refine tendsto_of_isCompact_of_approx_variationalInequalitySolution (H := fun n w ↦ q n + F w)
      hK hS hFc huniq (Eventually.of_forall hzS) (Eventually.of_forall hzVI) ?_
    simpa only [add_sub_cancel_right] using hq
  have hlater : ∀ᶠ n in atTop, ‖z n - x‖ ≤ c⁻¹ * ‖q n‖ := by
    filter_upwards [hzx.eventually (ball_mem_nhds x hr)] with n hnR
    have hvK := (isVariationalInequalitySolution_zero_zero_iff.mp (hzVI n)).1
    have hbase := (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
    have hv := (hzVI n).norm_sub_le_inv_mul_norm_error (F := F) hbase hc (hgrowth _ ⟨hvK, hnR⟩)
    simpa only [add_sub_cancel_right] using hv
  have hlarge : ∀ᶠ n in atTop, c⁻¹ ≤ a n := by
    obtain ⟨N, hN⟩ := exists_nat_ge c⁻¹
    filter_upwards [eventually_ge_atTop N] with n hnN
    have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hnN
    exact hN.trans (hNn.trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨n, hn', hnL⟩ := (hlater.and hlarge).exists
  exact (hzbad n).not_ge (hn'.trans (mul_le_mul_of_nonneg_right hnL (norm_nonneg _)))

/-- The same uniform perturbation bound holds for a comparison field, with the perturbation
measured at the comparison solution. -/
theorem exists_pos_norm_sub_le_mul_norm_fieldError_of_criticalPos [FiniteDimensional ℝ E]
    {D : E → E} (hK : IsClosed K) (hS : IsCompact S) (hFc : ContinuousOn F S)
    (hx : IsVariationalInequalitySolution F 0 0 K x) (hF : HasBouligandDerivativeAt F D x)
    (hpos : ∀ d ∈ criticalConeAt K x (-F x), d ≠ 0 → 0 < inner ℝ (D d) d)
    (huniq : ∀ y ∈ S, IsVariationalInequalitySolution F 0 0 K y → y = x) :
    ∃ c > 0, ∀ G y, y ∈ S → IsVariationalInequalitySolution G 0 0 K y →
      ‖y - x‖ ≤ c * ‖G y - F y‖ := by
  obtain ⟨c, hc, hshift⟩ :=
    exists_pos_norm_sub_le_mul_norm_shift_of_criticalPos hK hS hFc hx hF hpos huniq
  refine ⟨c, hc, fun G y hy hvi ↦ hshift (G y - F y) y hy ?_⟩
  rw [isVariationalInequalitySolution_zero_zero_iff] at hvi ⊢
  simpa only [sub_add_cancel] using hvi
