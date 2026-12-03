/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Numlib.Analysis.Convex.Subdifferential.Monotone

/-!
# Resolvent graphs of monotone relations

The resolvent replaces each graph point `(x, u)` by `(x + c • u, x)`.
For a positive step, the resolvent of a monotone relation is single-valued
on its domain and firmly nonexpansive there.
-/

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : SetRel E E} {c : ℝ}

/-- The graph of the resolvent with step `c` of a relation. -/
def resolventRel (T : SetRel E E) (c : ℝ) : SetRel E E :=
  { q | ∃ u, (q.2, u) ∈ T ∧ q.1 = q.2 + c • u }

/-- The resolvent relation is firmly nonexpansive on its domain. -/
def IsFirmlyNonexpansiveRel (R : SetRel E E) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, ‖p.2 - q.2‖ ^ 2 ≤ ⟪p.1 - q.1, p.2 - q.2⟫_ℝ

/-- The resolvent relation is nonexpansive on its domain. -/
def IsNonexpansiveRel (R : SetRel E E) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, ‖p.2 - q.2‖ ≤ ‖p.1 - q.1‖

omit [InnerProductSpace ℝ E] in
/-- A nonexpansive relation has at most one value at each point. -/
theorem IsNonexpansiveRel.eq_of_fst_eq {R : SetRel E E}
    (h : IsNonexpansiveRel R) {p q : E × E} (hp : p ∈ R) (hq : q ∈ R)
    (he : p.1 = q.1) : p.2 = q.2 := by
  apply sub_eq_zero.mp
  have hn := h p hp q hq
  rw [he, sub_self, norm_zero] at hn
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))

/-- Firm nonexpansiveness implies nonexpansiveness by Cauchy–Schwarz. -/
theorem IsFirmlyNonexpansiveRel.isNonexpansiveRel {R : SetRel E E}
    (h : IsFirmlyNonexpansiveRel R) : IsNonexpansiveRel R := by
  intro p hp q hq
  have hle := (h p hp q hq).trans (real_inner_le_norm _ _)
  rcases eq_or_lt_of_le (norm_nonneg (p.2 - q.2)) with hzero | hpos
  · rw [← hzero]
    exact norm_nonneg _
  rw [pow_two, mul_comm ‖p.1 - q.1‖] at hle
  exact le_of_mul_le_mul_left hle hpos

/-- Monotonicity is equivalent to firm nonexpansiveness at any fixed positive step. -/
theorem isMonotoneRel_iff_isFirmlyNonexpansiveRel_resolventRel (hc : 0 < c) :
    IsMonotoneRel (innerₗ E) T ↔ IsFirmlyNonexpansiveRel (resolventRel T c) := by
  have he (x y u v : E) :
      ⟪(x + c • u) - (y + c • v), x - y⟫_ℝ =
        ‖x - y‖ ^ 2 + c * ⟪x - y, u - v⟫_ℝ := by
    rw [show x + c • u - (y + c • v) = (x - y) + c • (u - v) by
      rw [smul_sub]
      abel, inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
      real_inner_comm (u - v)]
  constructor
  · intro h p hp q hq
    obtain ⟨u, hu, he₁⟩ := hp
    obtain ⟨v, hv, he₂⟩ := hq
    rw [he₁, he₂, he]
    exact le_add_of_nonneg_right (mul_nonneg hc.le (h _ hu _ hv))
  · intro h p hp q hq
    have hle := h (p.1 + c • p.2, p.1) ⟨p.2, hp, rfl⟩
      (q.1 + c • q.2, q.1) ⟨q.2, hq, rfl⟩
    dsimp only at hle
    rw [he] at hle
    change 0 ≤ ⟪p.1 - q.1, p.2 - q.2⟫_ℝ
    exact nonneg_of_mul_nonneg_right (by linarith only [hle]) hc

/-- Monotonicity is equivalent to nonexpansiveness of the resolvent at all positive steps. -/
theorem isMonotoneRel_iff_forall_isNonexpansiveRel_resolventRel :
    IsMonotoneRel (innerₗ E) T ↔ ∀ c > (0 : ℝ), IsNonexpansiveRel (resolventRel T c) := by
  refine ⟨fun h c hc ↦ ((isMonotoneRel_iff_isFirmlyNonexpansiveRel_resolventRel hc).mp h)
    |>.isNonexpansiveRel, ?_⟩
  intro h p hp q hq
  let d := p.1 - q.1
  let v := p.2 - q.2
  change 0 ≤ ⟪d, v⟫_ℝ
  by_contra! hn
  let c := -⟪d, v⟫_ℝ / (‖v‖ ^ 2 + 1)
  have hc : 0 < c := div_pos (neg_pos.mpr hn) (by positivity)
  have hle := h c hc (p.1 + c • p.2, p.1) ⟨p.2, hp, rfl⟩
    (q.1 + c • q.2, q.1) ⟨q.2, hq, rfl⟩
  change ‖d‖ ≤ ‖(p.1 + c • p.2) - (q.1 + c • q.2)‖ at hle
  rw [show p.1 + c • p.2 - (q.1 + c • q.2) = d + c • v by
    dsimp [d, v]
    rw [smul_sub]
    abel] at hle
  have hsq := pow_le_pow_left₀ (norm_nonneg d) hle 2
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, mul_pow] at hsq
  have hmul : c * ‖v‖ ^ 2 ≤ -⟪d, v⟫_ℝ := by
    have hh : c * (‖v‖ ^ 2 + 1) = -⟪d, v⟫_ℝ :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  have hnn : 0 ≤ c * (2 * ⟪d, v⟫_ℝ + c * ‖v‖ ^ 2) := by linarith
  have hpos := nonneg_of_mul_nonneg_right hnn hc
  linarith

/-- The affine map `(x, u) ↦ x + c • u` is injective on a monotone graph for positive `c`. -/
theorem IsMonotoneRel.injOn_add_smul (h : IsMonotoneRel (innerₗ E) T) (hc : 0 < c) :
    Set.InjOn (fun p : E × E ↦ p.1 + c • p.2) T := by
  intro p hp q hq he
  have hf := (isMonotoneRel_iff_isFirmlyNonexpansiveRel_resolventRel hc).mp h
  have he₁ : p.1 = q.1 := hf.isNonexpansiveRel.eq_of_fst_eq
    (p := (p.1 + c • p.2, p.1)) (q := (q.1 + c • q.2, q.1))
    ⟨p.2, hp, rfl⟩ ⟨q.2, hq, rfl⟩ he
  change p.1 + c • p.2 = q.1 + c • q.2 at he
  rw [he₁] at he
  have he₂ : c • p.2 = c • q.2 := add_left_cancel he
  exact Prod.ext he₁ (smul_right_injective E (ne_of_gt hc) he₂)

/-- A pair is in a maximal monotone graph exactly when it is compatible with every graph point. -/
theorem IsMaximalMonotoneRel.mem_iff_forall_inner_nonneg
    (h : IsMaximalMonotoneRel (innerₗ E) T) {p : E × E} :
    p ∈ T ↔ ∀ q ∈ T, 0 ≤ ⟪p.1 - q.1, p.2 - q.2⟫_ℝ := by
  refine ⟨fun hp q hq ↦ h.1 p hp q hq, fun hp ↦ ?_⟩
  have hmono : IsMonotoneRel (innerₗ E) (insert p T) := by
    intro a ha b hb
    rcases Set.mem_insert_iff.mp ha with ha | ha
    · subst a
      rcases Set.mem_insert_iff.mp hb with hb | hb
      · subst b
        simp
      · exact hp b hb
    · rcases Set.mem_insert_iff.mp hb with hb | hb
      · subst b
        have he₁ : a.1 - p.1 = -(p.1 - a.1) := by abel
        have he₂ : a.2 - p.2 = -(p.2 - a.2) := by abel
        simpa only [he₁, he₂, innerₗ_apply_apply, inner_neg_left, inner_neg_right, neg_neg]
          using hp a ha
      · exact h.1 a ha b hb
  exact h.2 (insert p T) hmono (subset_insert _ _) (mem_insert _ _)

/-- A monotone graph with full affine range at one positive step is maximal. -/
theorem IsMonotoneRel.isMaximalMonotoneRel_of_surjOn
    (h : IsMonotoneRel (innerₗ E) T) (hc : 0 < c)
    (hsurj : Set.SurjOn (fun p : E × E ↦ p.1 + c • p.2) T Set.univ) :
    IsMaximalMonotoneRel (innerₗ E) T := by
  refine ⟨h, fun S hS hsub p hp ↦ ?_⟩
  obtain ⟨q, hq, he⟩ := hsurj (mem_univ (p.1 + c • p.2))
  rwa [← hS.injOn_add_smul hc (hsub hq) hp he]

/-- A maximal monotone graph is closed. -/
theorem IsMaximalMonotoneRel.isClosed (h : IsMaximalMonotoneRel (innerₗ E) T) :
    IsClosed (T : Set (E × E)) := by
  have he : (T : Set (E × E)) =
      ⋂ q : T, {p | 0 ≤ ⟪p.1 - q.1.1, p.2 - q.1.2⟫_ℝ} := by
    ext p
    rw [h.mem_iff_forall_inner_nonneg, mem_iInter]
    exact ⟨fun hp q ↦ hp q q.2, fun hp q hq ↦ hp ⟨q, hq⟩⟩
  rw [he]
  exact isClosed_iInter fun q ↦ isClosed_le continuous_const
    ((continuous_fst.sub continuous_const).inner (continuous_snd.sub continuous_const))

end ConvexAnalysis
