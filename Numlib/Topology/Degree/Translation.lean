/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Numlib.Topology.Degree.Brouwer

/-!
# Translation of the degree domain

Excision lets a small translation of the domain be compared on a common
neighborhood of the target fiber. Consequently the degree is locally constant
as a function of the translation.
-/

open Bornology Filter Metric Set
open scoped Topology

namespace BrouwerDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f : E → E} {p : E}

omit [NormedSpace ℝ E] in
/-- Translating both the domain and the argument of the map preserves admissibility. -/
theorem Admissible.translate_domain (h : Admissible f U p) (a : E) :
    Admissible (fun x => f (x + a)) ((fun x => x + a) ⁻¹' U) p := by
  let e : E ≃ₜ E := Homeomorph.addRight a
  change Admissible (f ∘ e) (e ⁻¹' U) p
  have hiso : Isometry e := Isometry.of_dist_eq fun x y => by
    change dist (x + a) (y + a) = dist x y
    simp only [dist_eq_norm, add_sub_add_right_eq_sub]
  refine ⟨h.1.preimage e.continuous, hiso.antilipschitzWith.isBounded_preimage h.2.1, ?_, ?_⟩
  · rw [← e.preimage_closure]
    exact h.2.2.1.comp e.continuous.continuousOn fun _ hx => hx
  · rw [← e.preimage_frontier]
    rintro ⟨x, hx, he⟩
    exact h.2.2.2 ⟨e x, hx, he⟩

variable [FiniteDimensional ℝ E] (d : BrouwerDegree E)

private theorem value_translate_domain_small (h : Admissible f U p) :
    ∃ r > (0 : ℝ), ∀ a : E, ‖a‖ < r →
      d.value (fun x => f (x + a)) ((fun x => x + a) ⁻¹' U) p = d.value f U p := by
  let Z := closure U ∩ f ⁻¹' {p}
  have hZc : IsCompact Z := h.2.1.isCompact_closure.of_isClosed_subset
    (h.2.2.1.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton) inter_subset_left
  have hZU : Z ⊆ U := by
    intro x hx
    by_contra hn
    exact h.2.2.2 ⟨x, ⟨hx.1, fun hi => hn (interior_subset hi)⟩, hx.2⟩
  obtain ⟨r, hr, hthick⟩ := hZc.exists_cthickening_subset_open h.1 hZU
  let W := thickening (r / 2) Z
  have hWc : closure W ⊆ cthickening (r / 2) Z := closure_thickening_subset_cthickening _ _
  have hWUZ : W ⊆ U := subset_closure.trans (hWc.trans
    ((cthickening_mono (by linarith : r / 2 ≤ r) Z).trans hthick))
  have hZWs : Z ⊆ W := self_subset_thickening (half_pos hr) Z
  have hWopen : IsOpen W := isOpen_thickening
  have hWbound : IsBounded W := h.2.1.subset hWUZ
  refine ⟨r / 2, half_pos hr, fun a ha => ?_⟩
  let e (t : ℝ × E) := t.2 + t.1 • a
  have heDist (x : E) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (x + t • a) x ≤ ‖a‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hmove (x : E) (hx : x ∈ closure W) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      x + t • a ∈ U := by
    have hxthick := hWc hx
    rw [hZc.cthickening_eq_biUnion_closedBall (half_pos hr).le] at hxthick
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hxthick
    apply hthick
    rw [hZc.cthickening_eq_biUnion_closedBall hr.le]
    refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
    exact (dist_triangle _ x _).trans (by linarith [heDist x t ht, mem_closedBall.mp hxz])
  have hkeep (x : E) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hx : x + t • a ∈ Z) :
      x ∈ W := by
    refine mem_thickening_iff.mpr ⟨x + t • a, hx, ?_⟩
    rw [dist_comm]
    exact (heDist x t ht).trans_lt ha
  have hH : ContinuousOn (f ∘ e) (Icc 0 1 ×ˢ closure W) := by
    have he : Continuous e := continuous_snd.add (continuous_fst.smul continuous_const)
    exact h.2.2.1.comp he.continuousOn fun v hv => subset_closure (hmove v.2 hv.2 v.1 hv.1)
  have havoid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ frontier W) :
      (f ∘ e) (t, x) ≠ p := by
    intro hh
    apply hx.2
    rw [hWopen.interior_eq]
    exact hkeep x t ht ⟨subset_closure (hmove x hx.1 t ht), hh⟩
  have hhomotopy := d.homotopy_invariance hWopen hWbound hH
    (continuousOn_const (c := p)) havoid 0 (by simp) 1 (by simp)
  have hdeg : d.value f W p = d.value (fun x => f (x + a)) W p := by
    simpa only [e, Function.comp_apply, zero_smul, add_zero, one_smul] using hhomotopy
  have hleft : d.value f U p = d.value f W p :=
    d.excision h hWUZ hWopen fun _ hx hfx => hZWs ⟨subset_closure hx, hfx⟩
  have hright : d.value (fun x => f (x + a)) ((fun x => x + a) ⁻¹' U) p =
      d.value (fun x => f (x + a)) W p := by
    refine d.excision (h.translate_domain a) ?_ hWopen ?_
    · intro x hx
      exact (one_smul ℝ a) ▸ hmove x (subset_closure hx) 1 (by simp)
    · intro x hx he
      apply hkeep x 1 (by simp)
      rw [one_smul]
      exact ⟨subset_closure hx, he⟩
  exact hright.trans (hdeg.symm.trans hleft.symm)

/-- Translating the domain by `-a` while precomposing the map with translation by `a`
preserves the degree. -/
theorem value_translate_domain (h : Admissible f U p) (a : E) :
    d.value (fun x => f (x + a)) ((fun x => x + a) ⁻¹' U) p = d.value f U p := by
  let D (b : E) := d.value (fun x => f (x + b)) ((fun x => x + b) ⁻¹' U) p
  have hD : IsLocallyConstant D := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro b
    obtain ⟨r, hr, ht⟩ := d.value_translate_domain_small (h.translate_domain b)
    filter_upwards [ball_mem_nhds b hr] with c hc
    have hc' : ‖c - b‖ < r := by
      rwa [mem_ball, dist_eq_norm] at hc
    have he := ht (c - b) hc'
    have harg (x : E) : x + (c - b) + b = x + c := by abel
    have hdom : (fun x => x + (c - b)) ⁻¹' ((fun x => x + b) ⁻¹' U) =
        (fun x => x + c) ⁻¹' U := by
      ext x
      change x + (c - b) + b ∈ U ↔ x + c ∈ U
      rw [harg]
    simpa only [D, harg, hdom] using he
  have he := hD.apply_eq_of_preconnectedSpace a 0
  simpa only [D, add_zero, preimage_id'] using he

end BrouwerDegree
