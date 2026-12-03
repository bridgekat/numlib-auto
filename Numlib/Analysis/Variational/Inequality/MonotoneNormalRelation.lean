/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.Resolvent
import Numlib.Analysis.Variational.Inequality.PowerMonotonicity

/-!
# Monotone variational inequalities as inclusions

The sum of a continuous monotone field and the feasible normal-cone
relation is maximal monotone. Its resolvent graph encodes the variational
inequality with an identity term and the given right-hand side.
-/

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {F : E → E}

/-- The graph of the field plus the normal cone, with values only at feasible points. -/
def normalFieldRel (K : Set E) (F : E → E) : SetRel E E :=
  {p | p.1 ∈ K ∧ p.2 - F p.1 ∈ normalCone (innerₗ E) K p.1}

/-- The normal-cone graph with empty values outside the set. -/
def normalConeRel (K : Set E) : SetRel E E :=
  normalFieldRel K 0

/-- Zeros of the field-plus-normal relation are exactly the solutions of the VI. -/
theorem zero_mem_normalFieldRel_iff {x : E} :
    (x, 0) ∈ normalFieldRel K F ↔ IsVariationalInequalitySolution F 0 0 K x := by
  rw [isVariationalInequalitySolution_zero_zero_iff_neg_mem_normalCone]
  change (x ∈ K ∧ 0 - F x ∈ normalCone (innerₗ E) K x) ↔ _
  rw [zero_sub]

/-- The sum of a monotone field and the feasible normal cone is monotone. -/
theorem isMonotoneRel_normalFieldRel (hF : IsMonotoneOperatorOn F K) :
    IsMonotoneRel (innerₗ E) (normalFieldRel K F) := by
  intro p hp q hq
  have hpK : p.1 ∈ K := hp.1
  have hqK : q.1 ∈ K := hq.1
  have hpN := (mem_normalCone.mp hp.2) q.1 hqK
  have hqN := (mem_normalCone.mp hq.2) p.1 hpK
  have hmono := isMonotoneOperatorOn_iff.mp hF hpK hqK
  simp only [innerₗ_apply_apply] at hpN hqN ⊢
  rw [show q.1 - p.1 = -(p.1 - q.1) by abel, inner_neg_left] at hpN
  rw [real_inner_comm, inner_sub_right] at hmono
  simp only [inner_sub_right] at hpN hqN ⊢
  linarith only [hpN, hqN, hmono]

/-- The resolvent value set is the solution set of the shifted and regularized VI. -/
theorem mem_resolventRel_normalFieldRel_iff {c : ℝ} (hc : 0 < c) {x y : E} :
    (x, y) ∈ resolventRel (normalFieldRel K F) c ↔
      IsVariationalInequalitySolution (fun z ↦ z - x + c • F z) 0 0 K y := by
  rw [isVariationalInequalitySolution_zero_zero_iff]
  constructor
  · rintro ⟨u, ⟨hy, hu⟩, hx⟩
    change x = y + c • u at hx
    have he : y - x + c • F y = -(c • (u - F y)) := by rw [hx, smul_sub]; abel
    refine ⟨hy, fun z hz ↦ ?_⟩
    rw [he, inner_neg_left, real_inner_smul_left, neg_nonneg, real_inner_comm (z - y) (u - F y)]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (mem_normalCone.mp hu z hz)
  · rintro ⟨hy, hVI⟩
    let u := c⁻¹ • (x - y)
    have hu : c • u = x - y := by
      change c • (c⁻¹ • (x - y)) = x - y
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    have he : y - x + c • F y = -(c • (u - F y)) := by rw [smul_sub, hu]; abel
    refine ⟨u, ⟨hy, mem_normalCone.mpr fun z hz ↦ ?_⟩, ?_⟩
    · have h := hVI z hz
      rw [he, inner_neg_left, real_inner_smul_left, neg_nonneg,
        real_inner_comm (z - y) (u - F y)] at h
      exact nonpos_of_mul_nonpos_right h hc
    · change x = y + c • u
      rw [hu]
      abel

/-- The field-plus-normal relation of a continuous monotone VI is maximal monotone. -/
theorem isMaximalMonotoneRel_normalFieldRel [FiniteDimensional ℝ E]
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : ContinuousOn F K) (hm : IsMonotoneOperatorOn F K) :
    IsMaximalMonotoneRel (innerₗ E) (normalFieldRel K F) := by
  apply (isMonotoneRel_normalFieldRel hm).isMaximalMonotoneRel_of_surjOn (c := 1) zero_lt_one
  intro x _
  let G (z : E) := z - x + (1 : ℝ) • F z
  have hG : ContinuousOn G K :=
    (continuous_id.continuousOn.sub continuous_const.continuousOn).add
      (continuousOn_const.smul hF)
  have hstrong : IsStronglyMonotoneOn G K := by
    refine ⟨by norm_num, 1, one_pos, fun y hy z hz ↦ ?_⟩
    rw [Real.rpow_two, one_mul, show G y - G z = y - z + (F y - F z) by
      dsimp [G]
      simp only [one_smul]
      abel, inner_add_left, real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (isMonotoneOperatorOn_iff.mp hm hy hz)
  obtain ⟨y, hy⟩ := (existsUnique_isVariationalInequalitySolution_of_isPowerMonotoneOn
    hne hcl hK hG hstrong).exists
  obtain ⟨u, hu, he⟩ :=
    (mem_resolventRel_normalFieldRel_iff (F := F) zero_lt_one).mpr hy
  exact ⟨(y, u), hu, he.symm⟩

/-- The normal cone of a nonempty closed convex set is a maximal monotone relation. -/
theorem isMaximalMonotoneRel_normalConeRel [FiniteDimensional ℝ E]
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K) :
    IsMaximalMonotoneRel (innerₗ E) (normalConeRel K) :=
  isMaximalMonotoneRel_normalFieldRel hne hcl hK continuousOn_const
    (isMonotoneOperatorOn_iff.mpr (by simp))

end ConvexAnalysis
