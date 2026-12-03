/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Dual
import Numlib.Analysis.Variational.Inequality.PowerMonotonicity
import Numlib.Analysis.Variational.Inequality.Regularization.Trajectory

/-!
# Strongly monotone regularization of monotone variational inequalities
-/

open Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F G : E → E} {u : ℝ → E}

/-- The identity is strongly monotone on any subset of a real inner product space. -/
theorem isStronglyMonotoneOn_id (K : Set E) : IsStronglyMonotoneOn (id : E → E) K := by
  exact isStronglyMonotoneOn_iff_exists_pos.mpr
    ⟨1, one_pos, isStronglyMonotoneWith_id.isStronglyMonotoneOnWith K⟩

/-- Adding a positive multiple of a strongly monotone field to a monotone field
gives a strongly monotone field. -/
theorem IsMonotoneOperatorOn.isStronglyMonotoneOn_add_smul
    (hF : IsMonotoneOperatorOn F K) (hG : IsStronglyMonotoneOn G K) {t : ℝ} (ht : 0 < t) :
    IsStronglyMonotoneOn (fun x => F x + t • G x) K := by
  obtain ⟨hξ, c, hc, hG⟩ := hG
  refine ⟨hξ, t * c, mul_pos ht hc, fun x hx y hy => ?_⟩
  have he : F x + t • G x - (F y + t • G y) =
      (F x - F y) + t • (G x - G y) := by module
  rw [he, inner_add_left, real_inner_smul_left, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hG hx hy) ht.le).trans
    (le_add_of_nonneg_left (isMonotoneOperatorOn_iff.mp hF hx hy))

/-- A positive-parameter trajectory exists for a continuous monotone field
regularized by a continuous strongly monotone field on a nonempty closed
convex set. -/
theorem exists_regularizationTrajectory_of_monotone [FiniteDimensional ℝ E]
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : ContinuousOn F K) (hG : ContinuousOn G K)
    (hm : IsMonotoneOperatorOn F K) (hs : IsStronglyMonotoneOn G K) :
    ∃ u, IsVariationalInequalityRegularizationTrajectory K F G u := by
  have hex (t : ℝ) (ht : 0 < t) :
      ∃! z, IsVariationalInequalitySolution (fun x => F x + t • G x) 0 0 K z :=
    existsUnique_isVariationalInequalitySolution_of_isPowerMonotoneOn hne hcl hK
      (hF.add (hG.const_smul t)) (hm.isStronglyMonotoneOn_add_smul hs ht)
  classical
  refine ⟨fun t => if ht : 0 < t then (hex t ht).exists.choose else 0, fun t ht => ?_⟩
  simpa only [dite_eq_left ht] using (hex t ht).exists.choose_spec

/-- Solving the VI for the identity on a convex set is equivalent to being a
best approximation to zero, that is, a point of least norm in the set. -/
theorem isVariationalInequalitySolution_id_iff_isLeastNorm {z : E}
    (hK : Convex ℝ K) :
    IsVariationalInequalitySolution (id : E → E) 0 0 K z ↔ IsBestApprox K 0 z := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · rintro ⟨hz, h⟩
    apply (isBestApprox_iff_inner_le_zero hK hz).mpr
    simpa only [zero_sub, inner_neg_left, neg_nonpos, id_eq] using h
  · intro hz
    refine ⟨hz.1, ?_⟩
    simpa only [zero_sub, inner_neg_left, neg_nonpos, id_eq] using
      (isBestApprox_iff_inner_le_zero hK hz.1).mp hz

namespace IsVariationalInequalityRegularizationTrajectory

variable (h : IsVariationalInequalityRegularizationTrajectory K F G u)

include h

/-- Against any original solution, a positively regularized solution satisfies
the selection inequality for the regularizing field. -/
theorem inner_reg_nonneg_of_solution (hm : IsMonotoneOperatorOn F K) {a : E}
    (ha : IsVariationalInequalitySolution F 0 0 K a) {t : ℝ} (ht : 0 < t) :
    0 ≤ inner ℝ (G (u t)) (a - u t) := by
  obtain ⟨haK, haF⟩ := isVariationalInequalitySolution_zero_zero_iff.mp ha
  have hmono := hm.isPseudoMonotoneOn (h.mem ht) haK (haF (u t) (h.mem ht))
  have hVI := (isVariationalInequalitySolution_zero_zero_iff.mp (h t ht)).2 a haK
  rw [inner_add_left, real_inner_smul_left,
    show a - u t = -(u t - a) by abel, inner_neg_right, inner_neg_right] at hVI
  apply (mul_nonneg_iff_of_pos_left ht).mp
  rw [show a - u t = -(u t - a) by abel, inner_neg_right]
  linarith only [hVI, hmono]

/-- Strong monotonicity of the regularizer gives a uniform distance bound
from every regularized solution to any original solution. -/
theorem dist_le_of_solution (hm : IsMonotoneOperatorOn F K)
    {c : ℝ} (hc : 0 < c) (hG : IsStronglyMonotoneOnWith ℝ G K c)
    {a : E} (ha : IsVariationalInequalitySolution F 0 0 K a) {t : ℝ} (ht : 0 < t) :
    dist (u t) a ≤ ‖G a‖ / c := by
  have hstrong := ((isStronglyMonotoneOnWith_real_iff G K c).mp hG) a
    (isVariationalInequalitySolution_zero_zero_iff.mp ha).1 (u t) (h.mem ht)
  have hreg := h.inner_reg_nonneg_of_solution hm ha ht
  have hCauchy := real_inner_le_norm (G a) (a - u t)
  rw [inner_sub_left] at hstrong
  rw [dist_eq_norm, norm_sub_rev]
  apply (le_div_iff₀ hc).mpr
  by_cases hr : ‖a - u t‖ = 0
  · rw [hr, zero_mul]
    exact norm_nonneg _
  · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr))).mp
    nlinarith only [hstrong, hreg, hCauchy]

/-- The cluster points at parameter zero solve the original VI and the VI
for the regularizing field restricted to its solution set. -/
theorem selection_solution_of_mapClusterPt_zero
    (hcl : IsClosed K) (hF : ContinuousOn F K) (hG : ContinuousOn G K)
    (hm : IsMonotoneOperatorOn F K) {z : E}
    (hz : MapClusterPt z (𝓝[>] (0 : ℝ)) u) :
    IsVariationalInequalitySolution G 0 0 {a | IsVariationalInequalitySolution F 0 0 K a} z := by
  have hzsol := h.solution_of_mapClusterPt_zero hcl hF hG hz
  have hzK := (isVariationalInequalitySolution_zero_zero_iff.mp hzsol).1
  refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hzsol, fun a ha => ?_⟩
  let L := comap u (𝓝 z) ⊓ 𝓝[>] (0 : ℝ)
  have : NeBot L := neBot_inf_comap_iff_map'.mpr hz
  have hu : Tendsto u L (𝓝 z) := tendsto_comap.mono_left inf_le_left
  have hpos : ∀ᶠ t in L, 0 < t :=
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).filter_mono inf_le_right
  have huw : Tendsto u L (𝓝[K] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, hpos.mono fun _ ht => h.mem ht⟩
  exact ge_of_tendsto (((hG z hzK).tendsto.comp huw).inner (tendsto_const_nhds.sub hu))
    (hpos.mono fun _ ht => h.inner_reg_nonneg_of_solution hm ha ht)

/-- For a monotone VI regularized by a strongly monotone field, convergence
at zero, boundedness near zero, and solvability of the original VI are
equivalent. The limit is characterized by the VI for the regularizer on
the original solution set. -/
theorem convergence_iff_of_monotone [FiniteDimensional ℝ E]
    (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : ContinuousOn F K) (hG : ContinuousOn G K)
    (hm : IsMonotoneOperatorOn F K) (hs : IsStronglyMonotoneOn G K) :
    let S := {a | IsVariationalInequalitySolution F 0 0 K a}
    let A := ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (A ↔ B) ∧ (B ↔ S.Nonempty) ∧
      (∀ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z) ↔ IsVariationalInequalitySolution G 0 0 S z) := by
  dsimp only
  let S := {a | IsVariationalInequalitySolution F 0 0 K a}
  have hSK : S ⊆ K := fun _ ha => (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  have hScl : IsClosed S := isClosed_setOf_isVariationalInequalitySolution_zero_zero hcl hF
  have hScv : Convex ℝ S :=
    convex_setOf_isVariationalInequalitySolution_of_pseudoMonotone hK hF hm.isPseudoMonotoneOn
  have hsS : IsStronglyMonotoneOn G S := by
    obtain ⟨hξ, c, hc, hstrong⟩ := hs
    exact ⟨hξ, c, hc, fun _ hx _ hy => hstrong (hSK hx) (hSK hy)⟩
  have hA_B : (∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) →
      limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤ :=
    fun ⟨_, hz⟩ => limsup_norm_lt_top_of_tendsto hz
  have hB_C := h.nonempty_solutions_of_limsup_norm_lt_top hcl hF hG
  have hconverges {z : E} (hz : IsVariationalInequalitySolution G 0 0 S z) :
      Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    obtain ⟨c, hc, hstrong⟩ := isStronglyMonotoneOn_iff_exists_pos.mp hs
    have hzS := (isVariationalInequalitySolution_zero_zero_iff.mp hz).1
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ∈ closedBall z (‖G z‖ / c) :=
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).mono fun _ ht =>
        mem_closedBall.mpr (h.dist_le_of_solution hm hc hstrong hzS ht)
    refine (isCompact_closedBall z (‖G z‖ / c)).tendsto_nhds_of_unique_mapClusterPt
      hmem (fun y _ hy => ?_)
    exact (subsingleton_setOf_isVariationalInequalitySolution_of_strictlyMonotoneOn
      hsS.isStrictlyMonotoneOn) (h.selection_solution_of_mapClusterPt_zero hcl hF hG hm hy) hz
  have hC_A (hne : S.Nonempty) : ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    obtain ⟨z, hz, _⟩ := existsUnique_isVariationalInequalitySolution_of_isPowerMonotoneOn
      hne hScl hScv (hG.mono hSK) hsS
    exact ⟨z, hconverges hz⟩
  exact ⟨⟨hA_B, fun hb => hC_A (hB_C hb)⟩, ⟨hB_C, fun hne => hA_B (hC_A hne)⟩,
    fun z => ⟨fun hz => h.selection_solution_of_mapClusterPt_zero hcl hF hG hm hz.mapClusterPt,
      hconverges⟩⟩

end IsVariationalInequalityRegularizationTrajectory
