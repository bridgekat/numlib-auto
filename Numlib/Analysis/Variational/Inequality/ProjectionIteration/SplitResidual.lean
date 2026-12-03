/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.ForwardBackward
import Numlib.Analysis.Variational.Inequality.MonotoneNormalRelation

/-!
# Forward–backward residuals for split variational inequalities
-/

open ConvexAnalysis Metric Set
open scoped InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {K : Set E} {G H : E → E} {x w : E} {c : ℝ} {L : ℝ≥0}

omit [CompleteSpace E] in
/-- Adding the forward field to the backward graph yields the normal-field
graph for their sum. -/
theorem addOperatorRel_normalFieldRel :
    addOperatorRel (normalFieldRel K G) H = normalFieldRel K (fun z ↦ G z + H z) := by
  ext p
  change (p.1 ∈ K ∧ p.2 - H p.1 - G p.1 ∈ _) ↔
    (p.1 ∈ K ∧ p.2 - (G p.1 + H p.1) ∈ _)
  rw [show p.2 - H p.1 - G p.1 = p.2 - (G p.1 + H p.1) by abel]

omit [CompleteSpace E] in
/-- The normal-field graph has a value at every feasible point. -/
theorem image_fst_normalFieldRel :
    Prod.fst '' (normalFieldRel K G : Set (E × E)) = K := by
  ext z
  constructor
  · rintro ⟨⟨x, v⟩, hv, rfl⟩
    exact hv.1
  · intro hz
    refine ⟨(z, G z), ⟨hz, ?_⟩, rfl⟩
    change G z - G z ∈ normalCone (innerₗ E) K z
    rw [sub_self]
    exact mem_normalCone.mpr (by simp)

/-- Comparing two values of the same resolvent bounds the displacement
between the implicit step and the projected Euler step. -/
theorem norm_splitStep_sub_projectedStep_le (hcl : IsClosed K) (hK : Convex ℝ K)
    (hG : IsMonotoneOperatorOn G K) (hlip : LipschitzOnWith L G K)
    (hc : 0 < c) (hx : x ∈ K)
    (hw : (x - c • H x, w) ∈ resolventRel (normalFieldRel K G) c) :
    let p := bestApprox K (x - c • (G x + H x))
    ‖w - p‖ ≤ (c * (L : ℝ)) * ‖x - p‖ := by
  let p := bestApprox K (x - c • (G x + H x))
  let b := x - c • H x + c • (G p - G x)
  have hne : K.Nonempty := ⟨x, hx⟩
  have hp := (bestApprox_eq_iff hne hcl hK).mp (show bestApprox K _ = p from rfl)
  have hb : (b, p) ∈ resolventRel (normalFieldRel K G) c := by
    apply (mem_resolventRel_normalFieldRel_iff hc).mpr
    apply isVariationalInequalitySolution_zero_zero_iff.mpr
    refine ⟨hp.1, fun z hz ↦ ?_⟩
    have he : p - b + c • G p = -(x - c • (G x + H x) - p) := by
      simp only [b, smul_add, smul_sub]
      abel
    rw [he, inner_neg_left, neg_nonneg]
    exact hp.2 z hz
  have he := ((isMonotoneRel_iff_isFirmlyNonexpansiveRel_resolventRel hc).mp
    (isMonotoneRel_normalFieldRel hG)).isNonexpansiveRel _ hw _ hb
  change ‖w - p‖ ≤ ‖(x - c • H x) - b‖ at he
  rw [show x - c • H x - b = c • (G x - G p) by
    simp only [b, smul_sub]
    abel, norm_smul, Real.norm_of_nonneg hc.le] at he
  have hl : ‖G x - G p‖ ≤ (L : ℝ) * ‖x - p‖ := by
    simpa only [dist_eq_norm] using hlip.dist_le_mul x hx p hp.1
  exact he.trans ((mul_le_mul_of_nonneg_left hl hc.le).trans_eq (by ring))

/-- The forward–backward residual is equivalent to the scaled natural VI
residual when the step is below the reciprocal Lipschitz constant. -/
theorem splitStep_residual_bounds (hcl : IsClosed K) (hK : Convex ℝ K)
    (hG : IsMonotoneOperatorOn G K) (hlip : LipschitzOnWith L G K)
    (hc : 0 < c) (hx : x ∈ K)
    (hw : (x - c • H x, w) ∈ resolventRel (normalFieldRel K G) c) :
    let r := ‖variationalInequalityNaturalMap K (fun z ↦ c • (G z + H z)) x‖
    (1 - c * (L : ℝ)) * r ≤ dist x w ∧ dist x w ≤ (1 + c * (L : ℝ)) * r := by
  let p := bestApprox K (x - c • (G x + H x))
  have hh : ‖w - p‖ ≤ (c * (L : ℝ)) * ‖x - p‖ :=
    norm_splitStep_sub_projectedStep_le hcl hK hG hlip hc hx hw
  change (1 - c * (L : ℝ)) * ‖x - p‖ ≤ dist x w ∧
    dist x w ≤ (1 + c * (L : ℝ)) * ‖x - p‖
  rw [dist_eq_norm]
  constructor
  · linarith only [hh, norm_sub_le_norm_sub_add_norm_sub x w p]
  · have ht := norm_sub_le_norm_sub_add_norm_sub x p w
    rw [norm_sub_rev p w] at ht
    linarith only [hh, ht]
