/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.WeakUnivalence
import Mathlib.Analysis.Normed.Group.Pointwise

/-!
# Perturbation stability of zero fibers for open-embedding limits
-/

open Bornology Filter Metric Set Topology
open scoped Pointwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]

/-- A compact nonempty zero set of a locally uniform limit of open embeddings
admits a compact norm sublevel and confines the nonempty connected zero sets
of nearby limits of open embeddings to any prescribed open tube. -/
theorem compact_tube_zeroSet_stability_of_openEmbedding_approximation {f : X → X}
    {G : ℕ → X → X} (hf : Continuous f) (hG : ∀ n, IsOpenEmbedding (G n))
    (hlim : ∀ S : Set X, IsBounded S → TendstoUniformlyOn G f atTop S)
    (hne : (f ⁻¹' {0}).Nonempty) (hc : IsCompact (f ⁻¹' {0})) {ε : ℝ} (hε : 0 < ε) :
    let U := f ⁻¹' {0} + ball 0 ε
    ∃ δ > (0 : ℝ),
      (∀ (h : X → X) (H : ℕ → X → X), Continuous h → (∀ n, IsOpenEmbedding (H n)) →
        (∀ S : Set X, IsBounded S → TendstoUniformlyOn H h atTop S) →
        (∀ x ∈ closure U, ‖h x - f x‖ ≤ δ) →
        (h ⁻¹' {0}).Nonempty ∧ h ⁻¹' {0} ⊆ U ∧ IsConnected (h ⁻¹' {0})) ∧
      IsCompact {x | ‖f x‖ ≤ δ} := by
  let U := f ⁻¹' {0} + ball (0 : X) ε
  have hU : IsOpen U := isOpen_ball.add_left
  have hb : IsBounded U := hc.isBounded.add isBounded_ball
  have hSU : f ⁻¹' {0} ⊆ U := fun x hx ↦ mem_add.mpr ⟨x, hx, 0, mem_ball_self hε, add_zero x⟩
  obtain ⟨s, hs, hbd⟩ := exists_pos_le_norm_on_frontier_of_no_zero hf hb
    (fun _ hx hz ↦ hx.2 (hU.interior_eq.symm ▸ hSU hz))
  obtain ⟨a, ha⟩ := hne
  have ha₀ : f a = 0 := ha
  have hr : 0 < s / 4 := by positivity
  have hδ : 0 < s / 8 := by positivity
  have hδr : s / 8 < s / 4 := by linarith only [hs]
  have hloc := ball_subset_image_and_preimage_subset_of_openEmbedding_approximation
    hf hG hlim hU hb (hSU ha) hr (by simpa [ha₀] using hr)
      (fun x hx ↦ by linarith only [hbd x hx, hs])
  refine ⟨s / 8, hδ, ?_, ?_⟩
  · intro h H hh hH hHlim hclose
    have ha' : ‖h a‖ < s / 4 := by
      rw [← sub_zero (h a), ← ha₀]
      exact (hclose a (subset_closure (hSU ha))).trans_lt hδr
    have hsep (x : X) (hx : x ∈ frontier U) : 3 * (s / 4) ≤ ‖h x‖ := by
      have htri := norm_sub_le (h x - f x) (h x)
      rw [sub_sub_cancel_left, norm_neg] at htri
      linarith only [htri, hclose x hx.1, hbd x hx, hs]
    obtain ⟨him, hpre⟩ := ball_subset_image_and_preimage_subset_of_openEmbedding_approximation
      hh hH hHlim hU hb (hSU ha) hr ha' hsep
    obtain ⟨b, hbU, hb₀⟩ := him (mem_ball_self hr)
    have hn : (h ⁻¹' {0}).Nonempty := ⟨b, hb₀⟩
    have hsub : h ⁻¹' {0} ⊆ U := by
      intro x hx
      have hx₀ : h x = 0 := hx
      exact hpre (show h x ∈ ball 0 (s / 4) from hx₀.symm ▸ mem_ball_self hr)
    have hcom : IsCompact (h ⁻¹' {0}) :=
      hb.isCompact_closure.of_isClosed_subset (isClosed_singleton.preimage hh)
        (hsub.trans subset_closure)
    exact ⟨hn, hsub, isConnected_zeroSet_of_openEmbedding_approximation hh hH hHlim hn hcom⟩
  · apply hb.isCompact_closure.of_isClosed_subset (isClosed_le hf.norm continuous_const)
    exact fun x hx ↦ subset_closure (hloc.2 (mem_ball_zero_iff.mpr (lt_of_le_of_lt hx hδr)))
