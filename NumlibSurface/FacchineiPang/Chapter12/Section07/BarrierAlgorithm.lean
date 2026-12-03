/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Recession.Conjugate
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Numlib.Analysis.Variational.Inequality.Standard

/-!
# The interior and exterior barrier equation method

All accesses to finite barrier values are made on their scaled domain.
The affine minorants isolate the two recession assumptions used to
control the iteration.
-/

open Set Filter ConvexAnalysis InnerProductSpace
open scoped Topology

namespace FacchineiPang.Chapter12

/-- The scalar assumptions in §12.7.4 of [facchinei2003finite].
Closedness accounts for the endpoint growth condition (r3). -/
structure IsEquationReductionBarrier (r : ℝ → EReal) (η : EReal) : Prop where
  closedProper : ClosedProperConvexFn r
  cutoff_nonneg : 0 ≤ η
  dom : convexDom r = {t : ℝ | (t : EReal) < η}
  monotone : Monotone r
  contDiffOn : ContDiffOn ℝ 1 (fun t => (r t).toReal) (convexDom r)
  recession_neg : recessionFn r (-1) = 0
  recession_pos : recessionFn r 1 = ⊤

variable {E ι : Type*} [Fintype ι]

/-- The feasible region in formula (12.7.23) of [facchinei2003finite]. -/
def equationReductionRegion (g : ι → E → ℝ) : Set E := {x | ∀ i, g i x ≤ 0}

/-- The domain of the scaled barrier penalty in (12.7.24). The cutoff is
tested on the scaled constraint values. -/
noncomputable def equationReductionBarrierDomain (r : ℝ → EReal) (g : ι → E → ℝ)
    (ε : ℝ) : Set E := {x | ∀ i, g i x / ε ∈ convexDom r}

/-- The real representative of the scaled penalty on its effective domain. -/
noncomputable def equationReductionBarrierPenalty (r : ℝ → EReal) (g : ι → E → ℝ)
    (ε : ℝ) (x : E) : ℝ := ∑ i, (r (g i x / ε)).toReal

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The residual of the scaled equation at the candidate point. -/
noncomputable def equationReductionBarrierError (r : ℝ → EReal) (g : ι → E → ℝ) (F : E → E)
    (ε : ℝ) (x : E) : E := F x + ε • gradient (equationReductionBarrierPenalty r g ε) x

/-- Algorithm 12.7.20 of [facchinei2003finite], for trajectories before
termination. Its stopped state is a solution by the stopping condition. -/
def algorithm_12_7_20 (r : ℝ → EReal) (g : ι → E → ℝ) (F : E → E)
    (ε ρ : ℕ → ℝ) (x : ℕ → E) : Prop :=
  StrictAnti ε ∧ StrictAnti ρ ∧
    ∀ k, 0 < ε k ∧ 0 < ρ k ∧
      ¬ IsVariationalInequalitySolution F 0 0 (equationReductionRegion g) (x k) ∧
      x (k + 1) ∈ equationReductionBarrierDomain r g (ε k) ∧
      ‖equationReductionBarrierError r g F (ε k) (x (k + 1))‖ ≤ ρ k

private theorem affine_minorant_of_mem_conjugateDom {r : ℝ → EReal} {η : EReal}
    (h : IsEquationReductionBarrier r η) {a : ℝ}
    (ha : a ∈ convexDom (convexConj (innerₗ ℝ) r)) :
    ∃ b : ℝ, ∀ t ∈ convexDom r, a * t - b ≤ (r t).toReal := by
  let q := convexConj (innerₗ ℝ) r
  let b := (q a).toReal
  have hb : (b : EReal) = q a :=
    EReal.coe_toReal ha.ne ((properConvex_convexConj h.closedProper).ne_bot a)
  refine ⟨b, fun t ht => ?_⟩
  have hc := sub_le_convexConj (innerₗ ℝ) r t a
  have hto : ((r t).toReal : EReal) = r t :=
    EReal.coe_toReal ht.ne (h.closedProper.proper.ne_bot t)
  change (((innerₗ ℝ) t a : ℝ) : EReal) - r t ≤ q a at hc
  rw [← hto, ← hb, ← EReal.coe_sub, EReal.coe_le_coe_iff, innerₗ_apply_apply,
    Real.inner_apply] at hc
  linarith only [hc]

private theorem recession_real_support {r : ℝ → EReal} {η : EReal}
    (h : IsEquationReductionBarrier r η) :
    recessionFn r = supportFn (innerₗ ℝ).flip (convexDom (convexConj (innerₗ ℝ) r)) :=
  recessionFn_eq_supportFn_convexDom_convexConj h.closedProper

/-- An arbitrarily small nonnegative slope supports a lower affine
bound for the barrier on its finite domain. -/
theorem IsEquationReductionBarrier.exists_affineMinorant_smallSlope {r : ℝ → EReal} {η : EReal}
    (h : IsEquationReductionBarrier r η) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ δ ∧ ∀ t ∈ convexDom r, a * t - b ≤ (r t).toReal := by
  have hzero := h.recession_neg
  rw [recession_real_support h] at hzero
  have hpos : ∀ a ∈ convexDom (convexConj (innerₗ ℝ) r), 0 ≤ a := by
    intro a ha
    have hp := (supportFn_le_zero_iff.mp hzero.le) a ha
    change innerₗ ℝ (-1) a ≤ 0 at hp
    rw [innerₗ_apply_apply, Real.inner_apply, neg_one_mul, neg_nonpos] at hp
    exact hp
  have hex : ∃ a ∈ convexDom (convexConj (innerₗ ℝ) r), a ≤ δ := by
    by_contra hn
    have hb : supportFn (innerₗ ℝ).flip (convexDom (convexConj (innerₗ ℝ) r)) (-1) ≤
        ((-δ : ℝ) : EReal) := by
      apply supportFn_le_coe_iff.mpr
      intro a ha
      have hh : δ < a := lt_of_not_ge fun he => hn ⟨a, ha, he⟩
      change innerₗ ℝ (-1) a ≤ -δ
      rw [innerₗ_apply_apply, Real.inner_apply, neg_one_mul, neg_le_neg_iff]
      exact hh.le
    rw [hzero] at hb
    have hb₀ : (0 : ℝ) ≤ -δ := by simpa only [← EReal.coe_zero, EReal.coe_le_coe_iff] using hb
    exact (neg_lt_zero.mpr hδ).not_ge hb₀
  obtain ⟨a, ha, haδ⟩ := hex
  obtain ⟨b, hb⟩ := affine_minorant_of_mem_conjugateDom h ha
  exact ⟨a, b, hpos a ha, haδ, hb⟩

/-- An arbitrarily large slope supports a lower affine bound for the
barrier on its finite domain. -/
theorem IsEquationReductionBarrier.exists_affineMinorant_largeSlope {r : ℝ → EReal} {η : EReal}
    (h : IsEquationReductionBarrier r η) (M : ℝ) :
    ∃ a b : ℝ, M < a ∧ ∀ t ∈ convexDom r, a * t - b ≤ (r t).toReal := by
  have hex : ∃ a ∈ convexDom (convexConj (innerₗ ℝ) r), M < a := by
    by_contra hn
    have hb : supportFn (innerₗ ℝ).flip (convexDom (convexConj (innerₗ ℝ) r)) 1 ≤
        (M : EReal) := by
      apply supportFn_le_coe_iff.mpr
      intro a ha
      change innerₗ ℝ 1 a ≤ M
      rw [innerₗ_apply_apply, Real.inner_apply, one_mul]
      exact le_of_not_gt (fun he => hn ⟨a, ha, he⟩)
    rw [← recession_real_support h, h.recession_pos] at hb
    exact EReal.coe_ne_top M (top_le_iff.mp hb)
  obtain ⟨a, ha, hMa⟩ := hex
  obtain ⟨b, hb⟩ := affine_minorant_of_mem_conjugateDom h ha
  exact ⟨a, b, hMa, hb⟩

end FacchineiPang.Chapter12
