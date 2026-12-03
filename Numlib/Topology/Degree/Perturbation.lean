/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Numlib.Topology.Degree.Brouwer

/-!
# Perturbation stability of the Brouwer degree

A perturbation smaller than the boundary clearance preserves the degree.
The same argument gives local constancy in the target and stability under
uniform convergence.
-/

open Bornology Filter Metric Set
open scoped Topology

namespace BrouwerDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (d : BrouwerDegree E) {U : Set E} {f g : E → E} {p q : E}

/-- A map perturbation smaller than the initial target distance at each boundary point
preserves both admissibility and degree. -/
theorem admissible_and_value_eq_of_boundary_close (h : Admissible f U p)
    (hg : ContinuousOn g (closure U)) (hclose : ∀ x ∈ frontier U, dist (g x) (f x) < dist (f x) p) :
    Admissible g U p ∧ d.value f U p = d.value g U p := by
  let H (q : ℝ × E) := f q.2 + q.1 • (g q.2 - f q.2)
  have hf : ContinuousOn (fun a : ℝ × E => f a.2) (Icc 0 1 ×ˢ closure U) :=
    h.2.2.1.comp continuousOn_snd fun _ ha => ha.2
  have hg' : ContinuousOn (fun a : ℝ × E => g a.2) (Icc 0 1 ×ˢ closure U) :=
    hg.comp continuousOn_snd fun _ ha => ha.2
  have hH : ContinuousOn H (Icc 0 1 ×ˢ closure U) :=
    hf.add (continuousOn_fst.smul (hg'.sub hf))
  have havoid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ frontier U) : H (t, x) ≠ p := by
    intro he
    have hdiff : p - f x = t • (g x - f x) := by
      change f x + t • (g x - f x) = p at he
      rw [← he, add_sub_cancel_left]
    have hd : dist (f x) p = t * dist (g x) (f x) := by
      rw [dist_comm (f x) p, dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
    exact (hclose x hx).not_ge (hd.trans_le (mul_le_of_le_one_left dist_nonneg ht.2))
  have hgAd : Admissible g U p := by
    refine ⟨h.1, h.2.1, hg, ?_⟩
    rintro ⟨x, hx, he⟩
    apply havoid 1 (by simp) x hx
    simp [H, he]
  refine ⟨hgAd, ?_⟩
  have he := d.homotopy_invariance h.1 h.2.1 hH (continuousOn_const (c := p))
    havoid 0 (by simp) 1 (by simp)
  simpa [H] using he

/-- A uniform perturbation bound strictly below the boundary clearance preserves the degree. -/
theorem value_eq_of_dist_lt_infDist (h : Admissible f U p) (hg : ContinuousOn g (closure U))
    (hclose : ∀ x ∈ closure U, dist (f x) (g x) < infDist p (f '' frontier U)) :
    d.value f U p = d.value g U p := by
  apply (d.admissible_and_value_eq_of_boundary_close h hg ?_).2
  intro x hx
  rw [dist_comm (g x), dist_comm (f x) p]
  exact (hclose x (frontier_subset_closure hx)).trans_le
    (infDist_le_dist_of_mem (mem_image_of_mem f hx))

/-- Changing the target by less than its distance to each boundary value preserves the degree. -/
theorem value_eq_at_nearby_target (h : Admissible f U p)
    (hclose : ∀ x ∈ frontier U, dist p q < dist (f x) p) :
    d.value f U p = d.value f U q := by
  have hq : Admissible f U q := by
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    rintro ⟨x, hx, rfl⟩
    have hh := hclose x hx
    rw [dist_comm (f x) p] at hh
    exact (lt_irrefl _) hh
  have h0 : Admissible (fun x => f x - p) U (0 : E) := by
    refine ⟨h.1, h.2.1, h.2.2.1.sub continuousOn_const, ?_⟩
    rintro ⟨x, hx, he⟩
    exact h.2.2.2 ⟨x, hx, sub_eq_zero.mp he⟩
  rw [d.value_sub_target h, d.value_sub_target hq]
  apply (d.admissible_and_value_eq_of_boundary_close h0 (h.2.2.1.sub continuousOn_const) ?_).2
  intro x hx
  change dist (f x - q) (f x - p) < dist (f x - p) 0
  rw [dist_eq_norm, dist_zero_right, show f x - q - (f x - p) = p - q by abel]
  simpa only [dist_eq_norm] using hclose x hx

variable [FiniteDimensional ℝ E]

/-- The degree as a function of its target is constant on each connected component
of the complement of the boundary image. -/
theorem value_eq_on_connectedComponent (h : Admissible f U p)
    (hq : q ∈ connectedComponentIn (f '' frontier U)ᶜ p) :
    d.value f U p = d.value f U q := by
  let S := (f '' frontier U)ᶜ
  have hfrontier : IsCompact (frontier U) :=
    h.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hclosed : IsClosed (f '' frontier U) :=
    (hfrontier.image_of_continuousOn (h.2.2.1.mono frontier_subset_closure)).isClosed
  let D (y : S) := d.value f U y.1
  have hD : IsLocallyConstant D := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl y.1 y.2
    have hev : ∀ᶠ z : S in 𝓝 y, dist (z : E) y.1 < r :=
      (continuous_subtype_val.continuousAt (x := y)).preimage_mem_nhds (ball_mem_nhds _ hr)
    refine hev.mono fun z hz => (d.value_eq_at_nearby_target ⟨h.1, h.2.1, h.2.2.1, y.2⟩ ?_).symm
    intro x hx
    rw [dist_comm y.1 z.1]
    exact hz.trans_le (not_lt.mp fun hl => hball hl (mem_image_of_mem f hx))
  let y : S := ⟨p, h.2.2.2⟩
  let z : S := ⟨q, connectedComponentIn_subset S p hq⟩
  have hz : z ∈ connectedComponent y := by
    rw [connectedComponentIn_eq_image y.2] at hq
    obtain ⟨w, hw, he⟩ := hq
    have hwz : w = z := Subtype.ext he
    exact hwz ▸ hw
  exact hD.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent hz

/-- Uniform convergence on the closure eventually preserves admissibility and degree. -/
theorem eventually_admissible_and_value_eq {ι : Type*} {l : Filter ι} {F : ι → E → E}
    (h : Admissible f U p) (hF : ∀ i, ContinuousOn (F i) (closure U))
    (hconv : TendstoUniformlyOn F f l (closure U)) :
    ∀ᶠ i in l, Admissible (F i) U p ∧ d.value (F i) U p = d.value f U p := by
  have hfrontier : IsCompact (frontier U) :=
    h.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hc : IsCompact (f '' frontier U) :=
    hfrontier.image_of_continuousOn (h.2.2.1.mono frontier_subset_closure)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hc.isClosed.isOpen_compl p h.2.2.2
  refine ((Metric.tendstoUniformlyOn_iff.mp hconv) r hr).mono fun i hi => ?_
  have hclose (x : E) (hx : x ∈ frontier U) : dist (F i x) (f x) < dist (f x) p := by
    rw [dist_comm (F i x)]
    exact (hi x (frontier_subset_closure hx)).trans_le
      (not_lt.mp fun hl => hball hl (mem_image_of_mem f hx))
  obtain ⟨ha, he⟩ := d.admissible_and_value_eq_of_boundary_close h (hF i) hclose
  exact ⟨ha, he.symm⟩

end BrouwerDegree
