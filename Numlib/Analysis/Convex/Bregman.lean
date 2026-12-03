/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Numlib.Analysis.Convex.Function.Gateaux
import Numlib.Analysis.InnerProductSpace.Monotonicity

/-!
# Bregman functions and divergence

The source of separation for vanishing Bregman divergence is strict convexity.
On a compact set it supplies a uniform positive Jensen gap away from the
diagonal. Segments allow that argument even when only one input is bounded.
-/

open Filter Set Metric
open scoped Topology

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : Set E} {f : E → ℝ}

/-- The error of the affine tangent approximation at the second point. -/
noncomputable def bregmanDivergence (f : E → ℝ) (x y : E) : ℝ :=
  f x - f y - inner ℝ (gradient f y) (x - y)

/-- A Bregman function on a solid closed convex zone, as in Definition 12.7.2
of [facchinei2003finite]. -/
structure IsBregmanFunction (f : E → ℝ) (K : Set E) : Prop where
  solid : (interior K).Nonempty
  isClosed : IsClosed K
  strictConvexOn : StrictConvexOn ℝ K f
  continuousOn : ContinuousOn f K
  contDiffOn : ContDiffOn ℝ 1 f (interior K)
  isBounded_sublevel : ∀ x ∈ K, ∀ η : ℝ, Bornology.IsBounded
    {y ∈ interior K | bregmanDivergence f x y ≤ η}
  tendsto_divergence_zero : ∀ {x : E} {y : ℕ → E}, (∀ k, y k ∈ interior K) →
    Tendsto y atTop (𝓝 x) → Tendsto (fun k => bregmanDivergence f x (y k)) atTop (𝓝 0)

/-- Full-range Bregman functions have surjective gradient on the interior of their zone. -/
def IsFullRangeBregmanFunction (f : E → ℝ) (K : Set E) : Prop :=
  IsBregmanFunction f K ∧ Set.SurjOn (gradient f) (interior K) univ

/-- The three-point identity for the Bregman divergence. -/
theorem bregmanDivergence_threePoint (f : E → ℝ) (x y z : E) :
    bregmanDivergence f x y = bregmanDivergence f x z + bregmanDivergence f z y +
      inner ℝ (gradient f y - gradient f z) (z - x) := by
  simp only [bregmanDivergence, inner_sub_left, inner_sub_right]
  ring

private theorem add_inner_gradient_le (h : IsBregmanFunction f K) {x y : E}
    (hx : x ∈ K) (hy : y ∈ interior K) :
    f y + inner ℝ (gradient f y) (x - y) ≤ f x := by
  have hd := (h.contDiffOn.differentiableOn (by norm_num) y hy).differentiableAt
    (isOpen_interior.mem_nhds hy)
  rw [inner_gradient_left]
  exact h.strictConvexOn.convexOn.add_lineDeriv_le (interior_subset hy) hx
    (fun v => hd.hasFDerivAt.hasLineDerivAt v)

/-- A Bregman divergence is nonnegative for the stated domain of its arguments. -/
theorem IsBregmanFunction.nonneg (h : IsBregmanFunction f K) {x y : E}
    (hx : x ∈ K) (hy : y ∈ interior K) : 0 ≤ bregmanDivergence f x y := by
  unfold bregmanDivergence
  linarith only [add_inner_gradient_le h hx hy]

/-- The gradient of a Bregman function is monotone on the interior of its zone. -/
theorem IsBregmanFunction.gradient_monotone (h : IsBregmanFunction f K) :
    IsMonotoneOperatorOn (gradient f) (interior K) := by
  apply isMonotoneOperatorOn_iff.mpr
  intro x hx y hy
  have h₁ := add_inner_gradient_le h (interior_subset hx) hy
  have h₂ := add_inner_gradient_le h (interior_subset hy) hx
  rw [← neg_sub x y, inner_neg_right] at h₂
  rw [inner_sub_left]
  linarith only [h₁, h₂]

private theorem divergence_segment_le (h : IsBregmanFunction f K) {x y : E}
    (hx : x ∈ K) (hy : y ∈ interior K) {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    let z := a • x + (1 - a) • y
    z ∈ interior K ∧
      bregmanDivergence f x z + bregmanDivergence f z y ≤ bregmanDivergence f x y := by
  let z := a • x + (1 - a) • y
  have hz : z ∈ interior K :=
    h.strictConvexOn.convexOn.1.openSegment_self_interior_subset_interior hx hy
      ⟨a, 1 - a, ha, sub_pos.mpr ha₁, by ring, rfl⟩
  refine ⟨hz, ?_⟩
  have hm := isMonotoneOperatorOn_iff.mp h.gradient_monotone hy hz
  have he : a • (z - x) = (1 - a) • (y - z) := by dsimp only [z]; module
  have hi := congrArg (fun v => inner ℝ (gradient f y - gradient f z) v) he
  simp only [real_inner_smul_right] at hi
  have hp : 0 ≤ inner ℝ (gradient f y - gradient f z) (z - x) :=
    nonneg_of_mul_nonneg_right (hi ▸ mul_nonneg (sub_nonneg.mpr ha₁.le) hm) ha
  linarith only [bregmanDivergence_threePoint f x y z, hp]

private theorem exists_clipped_pair (h : IsBregmanFunction f K) {x y : E}
    (hx : x ∈ K) (hy : y ∈ interior K) {ε B : ℝ} (hε : 0 < ε)
    (hd : ε ≤ dist x y) (hB : ‖x‖ ≤ B ∨ ‖y‖ ≤ B) :
    ∃ u ∈ K, ∃ v ∈ interior K, dist u v = ε ∧
      bregmanDivergence f u v ≤ bregmanDivergence f x y ∧ ‖u‖ ≤ B + ε ∧ ‖v‖ ≤ B + ε := by
  have hn : ‖x - y‖ = dist x y := (dist_eq_norm x y).symm
  have hnorm₁ {u v : E} (hv : ‖v‖ ≤ B) (he : dist u v = ε) : ‖u‖ ≤ B + ε := by
    have hn := norm_add_le (u - v) v
    rw [sub_add_cancel, ← dist_eq_norm, he] at hn
    linarith only [hn, hv]
  rcases hd.lt_or_eq with hd | hd
  · let a := ε / dist x y
    have hd₀ : 0 < dist x y := hε.trans hd
    have ha : 0 < a := div_pos hε hd₀
    have ha₁ : a < 1 := (div_lt_one hd₀).2 hd
    rcases hB with hB | hB
    · let z := (1 - a) • x + a • y
      obtain ⟨hz, hD⟩ := divergence_segment_le h hx hy (sub_pos.mpr ha₁)
        (sub_lt_self 1 ha)
      simp only [sub_sub_cancel] at hz hD
      change z ∈ interior K at hz
      change bregmanDivergence f x z + bregmanDivergence f z y ≤ bregmanDivergence f x y at hD
      have hdist : dist x z = ε := by
        have he : x - z = a • (x - y) := by dsimp only [z]; module
        rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos ha, hn]
        exact div_mul_cancel₀ _ hd₀.ne'
      refine ⟨x, hx, z, hz, hdist, ?_, hB.trans (le_add_of_nonneg_right hε.le), ?_⟩
      · linarith only [hD, h.nonneg (interior_subset hz) hy]
      · exact hnorm₁ hB ((dist_comm z x).trans hdist)
    · let z := a • x + (1 - a) • y
      obtain ⟨hz, hD⟩ := divergence_segment_le h hx hy ha ha₁
      have hdist : dist z y = ε := by
        have he : z - y = a • (x - y) := by dsimp only [z]; module
        rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos ha, hn]
        exact div_mul_cancel₀ _ hd₀.ne'
      refine ⟨z, interior_subset hz, y, hy, hdist, ?_, hnorm₁ hB hdist,
        hB.trans (le_add_of_nonneg_right hε.le)⟩
      linarith only [hD, h.nonneg hx hz]
  · refine ⟨x, hx, y, hy, hd.symm, le_rfl, ?_, ?_⟩
    · rcases hB with he | he
      · exact he.trans (le_add_of_nonneg_right hε.le)
      · exact hnorm₁ he hd.symm
    · rcases hB with he | he
      · exact hnorm₁ he ((dist_comm y x).trans hd.symm)
      · exact he.trans (le_add_of_nonneg_right hε.le)

private noncomputable def jensenGap (f : E → ℝ) (x y : E) : ℝ :=
  (f x + f y) / 2 - f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)

private theorem jensenGap_le_half_divergence (h : IsBregmanFunction f K) {x y : E}
    (hx : x ∈ K) (hy : y ∈ interior K) : jensenGap f x y ≤ bregmanDivergence f x y / 2 := by
  have hz : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ K :=
    h.strictConvexOn.convexOn.1 hx (interior_subset hy) (by norm_num) (by norm_num) (by norm_num)
  have he : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - y = (1 / 2 : ℝ) • (x - y) := by module
  have hs := add_inner_gradient_le h hz hy
  rw [he, real_inner_smul_right] at hs
  unfold jensenGap bregmanDivergence
  linarith only [hs]

private theorem jensenGap_pos (h : IsBregmanFunction f K) {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    (hne : x ≠ y) : 0 < jensenGap f x y := by
  have hs : f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) <
      (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • f y :=
    h.strictConvexOn.2 hx hy hne (by norm_num) (by norm_num) (by norm_num)
  unfold jensenGap
  simp only [smul_eq_mul] at hs
  linarith only [hs]

set_option maxHeartbeats 1600000 in
-- The compactness argument keeps both the clipped points and their midpoints in the zone.
/-- If the divergence tends to zero and either input sequence is bounded,
the arguments approach each other in norm. -/
theorem IsBregmanFunction.tendsto_dist_zero [ProperSpace E]
    (h : IsBregmanFunction f K) {x y : ℕ → E}
    (hx : ∀ k, x k ∈ K) (hy : ∀ k, y k ∈ interior K)
    (hb : Bornology.IsBounded (range x) ∨ Bornology.IsBounded (range y))
    (hD : Tendsto (fun k => bregmanDivergence f (x k) (y k)) atTop (𝓝 0)) :
    Tendsto (fun k => dist (x k) (y k)) atTop (𝓝 0) := by
  by_contra hn
  rw [Metric.tendsto_nhds] at hn
  push Not at hn
  obtain ⟨ε, hε, hsep⟩ := hn
  have hfreq : ∃ᶠ k in atTop, ε ≤ dist (x k) (y k) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hsep
  obtain ⟨φ, hφ, hφsep⟩ := extraction_of_frequently_atTop hfreq
  have hB : ∃ B : ℝ, ∀ k, ‖x k‖ ≤ B ∨ ‖y k‖ ≤ B := by
    rcases hb with hbx | hby
    · obtain ⟨B, hB⟩ := hbx.exists_norm_le
      exact ⟨B, fun k => Or.inl (hB _ (mem_range_self k))⟩
    · obtain ⟨B, hB⟩ := hby.exists_norm_le
      exact ⟨B, fun k => Or.inr (hB _ (mem_range_self k))⟩
  obtain ⟨B, hB⟩ := hB
  choose u hu v hv hsep hclip huB hvB using fun k =>
    exists_clipped_pair h (hx (φ k)) (hy (φ k)) hε (hφsep k) (hB (φ k))
  let uv (k : ℕ) := (u k, v k)
  have hball (k : ℕ) : uv k ∈ closedBall (0 : E × E) (B + ε) := by
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨huB k, hvB k⟩
  obtain ⟨w, _, ψ, hψ, hw⟩ := (isCompact_closedBall (0 : E × E) (B + ε)).tendsto_subseq hball
  have hU : Tendsto (fun k => u (ψ k)) atTop (𝓝 w.1) := hw.fst_nhds
  have hV : Tendsto (fun k => v (ψ k)) atTop (𝓝 w.2) := hw.snd_nhds
  have hw₁ : w.1 ∈ K := h.isClosed.mem_of_tendsto hU (Eventually.of_forall fun k => hu (ψ k))
  have hw₂ : w.2 ∈ K := h.isClosed.mem_of_tendsto hV
    (Eventually.of_forall fun k => interior_subset (hv (ψ k)))
  have hsep' : dist w.1 w.2 = ε := by
    apply tendsto_nhds_unique (hU.dist hV)
    simpa only [hsep] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => ε) atTop (𝓝 ε))
  have hmid {p q : E} (hp : p ∈ K) (hq : q ∈ K) :
      (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ K :=
    h.strictConvexOn.convexOn.1 hp hq (by norm_num) (by norm_num) (by norm_num)
  have hcompose {p : ℕ → E} {z : E} (ht : Tendsto p atTop (𝓝 z))
      (hz : z ∈ K) (hp : ∀ k, p k ∈ K) : Tendsto (fun k => f (p k)) atTop (𝓝 (f z)) :=
    (h.continuousOn z hz).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hp⟩)
  have hM := hcompose ((hU.const_smul (1 / 2 : ℝ)).add (hV.const_smul (1 / 2 : ℝ)))
    (hmid hw₁ hw₂) (fun k => hmid (hu (ψ k)) (interior_subset (hv (ψ k))))
  have hJ : Tendsto (fun k => jensenGap f (u (ψ k)) (v (ψ k))) atTop
      (𝓝 (jensenGap f w.1 w.2)) :=
    (((hcompose hU hw₁ (fun k => hu (ψ k))).add
      (hcompose hV hw₂ (fun k => interior_subset (hv (ψ k))))).div_const 2).sub hM
  have hDz := ((hD.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)).div_const 2)
  rw [zero_div] at hDz
  have hnonpos := le_of_tendsto_of_tendsto' hJ hDz fun k =>
    (jensenGap_le_half_divergence h (hu (ψ k)) (hv (ψ k))).trans
      (div_le_div_of_nonneg_right (hclip (ψ k)) (by norm_num))
  exact (jensenGap_pos h hw₁ hw₂ (dist_pos.mp (hsep' ▸ hε))).not_ge hnonpos

/-- Convergence to a prescribed point is equivalent to vanishing divergence
from that point, with the second arguments in the interior of the zone. -/
theorem IsBregmanFunction.tendsto_iff [ProperSpace E]
    (h : IsBregmanFunction f K) {x : E} (hx : x ∈ K) {y : ℕ → E}
    (hy : ∀ k, y k ∈ interior K) :
    Tendsto y atTop (𝓝 x) ↔ Tendsto (fun k => bregmanDivergence f x (y k)) atTop (𝓝 0) := by
  refine ⟨h.tendsto_divergence_zero hy, fun hD => ?_⟩
  have hd := h.tendsto_dist_zero (x := fun _ => x) (fun _ => hx) hy
    (Or.inl (by simpa only [range_const] using (Bornology.isBounded_singleton (x := x)))) hD
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_comm x] using hd)

end ConvexAnalysis
