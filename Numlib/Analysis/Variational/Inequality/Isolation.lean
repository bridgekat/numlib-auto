/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.CriticalCone.Growth

/-!
# Isolation of a variational inequality solution

The Bouligand derivative of the field determines local uniqueness when its
quadratic pairing is strictly positive on nonzero critical directions.
-/

open Metric Set ConvexAnalysis
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F D : E → E} {K : Set E} {x : E}

/-- Strict positivity of the Bouligand derivative on the nonzero critical directions is
sufficient for local uniqueness. The feasible set may be nonconvex. -/
theorem exists_nhds_inter_setOf_isVariationalInequalitySolution_eq_singleton
    (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hF : HasBouligandDerivativeAt F D x)
    (hpos : ∀ d ∈ criticalConeAt K x (-F x), d ≠ 0 → 0 < inner ℝ (D d) d) :
    ∃ U ∈ 𝓝 x, {y | IsVariationalInequalitySolution F 0 0 K y} ∩ U = {x} := by
  obtain ⟨r, hr, c, hc, hgrowth⟩ := exists_pos_ball_mul_norm_sq_le_inner_of_criticalPos hx hF hpos
  refine ⟨ball x r, ball_mem_nhds x hr, Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨hx, mem_ball_self hr⟩)⟩
  rintro y ⟨hy, hyr⟩
  have hxK := (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
  have hyK := (isVariationalInequalitySolution_zero_zero_iff.mp hy).1
  have hl := hy.norm_sub_le_inv_mul_norm_error hxK hc (hgrowth y ⟨hyK, hyr⟩)
  rw [sub_self, norm_zero, mul_zero] at hl
  exact mem_singleton_iff.2 (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hl (norm_nonneg _))))
