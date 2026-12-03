/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Weak univalence and localization of fibers

For maps approximated by open embeddings, separation of boundary values
from a small target ball localizes every fiber over that ball. A compact
piece of the zero set that is relatively open must then be the whole zero
set.
-/

open Bornology Filter Metric Set Topology

/-- Weak univalence on a domain is continuity and approximation, uniformly on
bounded subsets of the domain, by continuous injective maps on the domain. -/
def IsWeaklyUnivalentOn {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (D : Set X) : Prop :=
  ContinuousOn f D ∧ ∃ F : ℕ → X → Y,
    (∀ n, ContinuousOn (F n) D ∧ InjOn (F n) D) ∧
    ∀ S ⊆ D, IsBounded S → TendstoUniformlyOn F f atTop S

/-- Translating the values of a weakly univalent function preserves weak univalence. -/
theorem IsWeaklyUnivalentOn.sub_const {X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] {f : X → Y} {D : Set X} (h : IsWeaklyUnivalentOn f D) (q : Y) :
    IsWeaklyUnivalentOn (fun x => f x - q) D := by
  obtain ⟨hf, G, hG, hlim⟩ := h
  refine ⟨hf.sub continuousOn_const, fun n x => G n x - q, ?_, ?_⟩
  · intro n
    exact ⟨(hG n).1.sub continuousOn_const, fun x hx y hy he => (hG n).2 hx hy
      (sub_left_inj.mp he)⟩
  · intro S hS hb
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlim S hS hb) ε hε] with n hn x hx
    simpa only [dist_sub_right] using hn x hx

section Localization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  {f : X → X} {G : ℕ → X → X} {U : Set X}

omit [ProperSpace X] in
/-- An open embedding maps a neighborhood over a target ball if its boundary
avoids the ball and it sends one point of the neighborhood into the ball. -/
private theorem ball_subset_image_of_openEmbedding {g : X → X}
    (hg : IsOpenEmbedding g) (hU : IsOpen U) (hUc : IsCompact (closure U))
    {a : X} (ha : a ∈ U) {r : ℝ} (hga : g a ∈ ball (0 : X) r)
    (hbd : ∀ x ∈ frontier U, g x ∉ ball (0 : X) r) :
    ball (0 : X) r ⊆ g '' U := by
  let B := ball (0 : X) r
  let p : B → X := Subtype.val
  have hE : p ⁻¹' (g '' U) = p ⁻¹' (g '' closure U) := by
    refine Subset.antisymm (preimage_mono (image_mono subset_closure)) ?_
    rintro y ⟨x, hx, he⟩
    have hxU : x ∈ U := by
      by_contra hn
      have hxf : x ∈ frontier U := ⟨hx, by rwa [hU.interior_eq]⟩
      exact hbd x hxf (he.symm ▸ y.property)
    exact ⟨x, hxU, he⟩
  have hS : IsClopen (p ⁻¹' (g '' U)) :=
    ⟨hE.symm ▸ ((hUc.image hg.continuous).isClosed.preimage continuous_subtype_val),
      (hg.isOpenMap U hU).preimage continuous_subtype_val⟩
  let := isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : X) r).isPreconnected
  have hne : (p ⁻¹' (g '' U)).Nonempty := ⟨⟨g a, hga⟩, ⟨a, ha, rfl⟩⟩
  have hall := (isClopen_iff.mp hS).resolve_left hne.ne_empty
  intro b hb
  have : (⟨b, hb⟩ : B) ∈ p ⁻¹' (g '' U) := hall ▸ mem_univ _
  exact this

/-- Boundary clearance and a small image at one interior point localize every
nearby fiber of a locally uniform limit of open embeddings. -/
theorem ball_subset_image_and_preimage_subset_of_openEmbedding_approximation
    (hf : Continuous f) (hG : ∀ n, IsOpenEmbedding (G n))
    (hlim : ∀ S : Set X, IsBounded S → TendstoUniformlyOn G f atTop S)
    (hU : IsOpen U) (hb : IsBounded U) {a : X} (ha : a ∈ U)
    {r : ℝ} (hr : 0 < r) (hfa : ‖f a‖ < r)
    (hbd : ∀ x ∈ frontier U, 3 * r ≤ ‖f x‖) :
    ball (0 : X) r ⊆ f '' U ∧ f ⁻¹' ball (0 : X) r ⊆ U := by
  have hUc : IsCompact (closure U) := hb.isCompact_closure
  have huni := Metric.tendstoUniformlyOn_iff.mp (hlim _ hb.closure)
  have himage (n : ℕ) (hn : ∀ x ∈ closure U, dist (f x) (G n x) < r) :
      ball (0 : X) (2 * r) ⊆ G n '' U := by
    refine ball_subset_image_of_openEmbedding (hG n) hU hUc ha ?_ ?_
    · rw [mem_ball, dist_zero_right]
      have ht := dist_triangle (G n a) (f a) 0
      rw [dist_zero_right, dist_zero_right, dist_comm (G n a) (f a)] at ht
      linarith only [ht, hn a (subset_closure ha), hfa]
    · intro x hx hg
      rw [mem_ball, dist_zero_right] at hg
      have ht := dist_triangle (f x) (G n x) 0
      rw [dist_zero_right, dist_zero_right] at ht
      linarith only [ht, hg, hn x (frontier_subset_closure hx), hbd x hx]
  constructor
  · intro q hq
    have hq' : q ∈ ball (0 : X) (2 * r) := ball_subset_ball (by linarith) hq
    have hclosure : q ∈ f '' closure U := by
      apply (hUc.image hf).isClosed.closure_eq ▸ Metric.mem_closure_iff.mpr ?_
      intro ε hε
      obtain ⟨n, hn⟩ := ((huni r hr).and (huni ε hε)).exists
      obtain ⟨x, hx, he⟩ := himage n hn.1 hq'
      refine ⟨f x, ⟨x, subset_closure hx, rfl⟩, ?_⟩
      rw [← he, dist_comm]
      exact hn.2 x (subset_closure hx)
    obtain ⟨x, hx, rfl⟩ := hclosure
    refine ⟨x, ?_, rfl⟩
    by_contra hn
    have hxf : x ∈ frontier U := ⟨hx, by rwa [hU.interior_eq]⟩
    rw [mem_ball, dist_zero_right] at hq
    linarith only [hbd x hxf, hq, hr]
  · intro x hx
    have hpoint := (Metric.tendstoUniformlyOn_iff.mp (hlim {x} isBounded_singleton)) r hr
    obtain ⟨n, hn⟩ := ((huni r hr).and hpoint).exists
    have hg : G n x ∈ ball (0 : X) (2 * r) := by
      rw [mem_ball, dist_zero_right]
      have hx' : ‖f x‖ < r := mem_ball_zero_iff.mp hx
      have ht := dist_triangle (G n x) (f x) 0
      rw [dist_zero_right, dist_zero_right, dist_comm (G n x) (f x)] at ht
      linarith only [ht, hx', hn.2 x rfl]
    obtain ⟨y, hy, he⟩ := himage n hn.1 hg
    exact (hG n).injective he ▸ hy

omit [NormedSpace ℝ X] in
/-- A continuous map with no zero on the boundary of a bounded set has a
positive uniform norm bound on that boundary. -/
theorem exists_pos_le_norm_on_frontier_of_no_zero (hf : Continuous f) (hb : IsBounded U)
    (hn : ∀ x ∈ frontier U, f x ≠ 0) :
    ∃ r > (0 : ℝ), ∀ x ∈ frontier U, r ≤ ‖f x‖ := by
  have hc := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  exact hc.exists_forall_le' hf.norm.continuousOn fun x hx => norm_pos_iff.mpr (hn x hx)

/-- A nonempty compact relatively open piece of the zero set of a locally
uniform limit of open embeddings is the entire zero set. -/
theorem zeroSet_eq_of_compact_clopen_of_openEmbedding_approximation
    (hf : Continuous f) (hG : ∀ n, IsOpenEmbedding (G n))
    (hlim : ∀ S : Set X, IsBounded S → TendstoUniformlyOn G f atTop S)
    {E : Set X} (hEne : E.Nonempty) (hEc : IsCompact E)
    (hES : E ⊆ f ⁻¹' {0})
    (hEo : IsOpen ((Subtype.val : (f ⁻¹' {0}) → X) ⁻¹' E)) :
    f ⁻¹' {0} = E := by
  let S := f ⁻¹' ({0} : Set X)
  obtain ⟨O, hO, hOE⟩ := isOpen_induced_iff.mp hEo
  have hSO (x : X) (hx : x ∈ S) : x ∈ O ↔ x ∈ E :=
    Iff.of_eq (congrArg (fun T : Set S => (⟨x, hx⟩ : S) ∈ T) hOE)
  obtain ⟨R, _, hR⟩ := hEc.isBounded.subset_ball_lt 0 (0 : X)
  have hsubset : E ⊆ O ∩ ball 0 R :=
    fun x hx => ⟨(hSO x (hES hx)).mpr hx, hR hx⟩
  obtain ⟨W, hW, hEW, hWO⟩ := hEc.exists_isOpen_closure_subset
    ((hO.inter isOpen_ball).mem_nhdsSet.mpr hsubset)
  have hWb : IsBounded W := isBounded_ball.subset
    (fun x hx => (hWO (subset_closure hx)).2)
  have hn (x : X) (hx : x ∈ frontier W) : f x ≠ 0 := by
    intro he
    have hxE := (hSO x he).mp (hWO (frontier_subset_closure hx)).1
    exact hx.2 (hW.interior_eq.symm ▸ hEW hxE)
  obtain ⟨s, hs, hsW⟩ := exists_pos_le_norm_on_frontier_of_no_zero hf hWb hn
  obtain ⟨a, ha⟩ := hEne
  have hs3 : 0 < s / 3 := by positivity
  have ha0 : f a = 0 := hES ha
  have hs3bd (x : X) (hx : x ∈ frontier W) : 3 * (s / 3) ≤ ‖f x‖ := by
    linarith only [hsW x hx]
  have hh := ball_subset_image_and_preimage_subset_of_openEmbedding_approximation
    hf hG hlim hW hWb (hEW ha) hs3 (by simpa [ha0] using hs3) hs3bd
  refine Subset.antisymm (fun x hx => ?_) hES
  have hx0 : f x = 0 := hx
  have hxW := hh.2 (show f x ∈ ball (0 : X) (s / 3) by rw [hx0]; exact mem_ball_self hs3)
  exact (hSO x hx).mp (hWO (subset_closure hxW)).1

/-- A nonempty compact zero set of a locally uniform limit of open embeddings
is connected. -/
theorem isConnected_zeroSet_of_openEmbedding_approximation
    (hf : Continuous f) (hG : ∀ n, IsOpenEmbedding (G n))
    (hlim : ∀ S : Set X, IsBounded S → TendstoUniformlyOn G f atTop S)
    (hne : (f ⁻¹' {0}).Nonempty) (hc : IsCompact (f ⁻¹' {0})) :
    IsConnected (f ⁻¹' {0}) := by
  let S := f ⁻¹' ({0} : Set X)
  have : CompactSpace S := isCompact_iff_compactSpace.mp hc
  rw [isConnected_iff_connectedSpace, connectedSpace_iff_clopen]
  refine ⟨nonempty_subtype.mpr hne, fun W hW => ?_⟩
  by_cases hn : W.Nonempty
  · right
    let p : S → X := Subtype.val
    let E := p '' W
    have hEq : p ⁻¹' E = W := preimage_image_eq _ Subtype.val_injective
    have hES : E ⊆ S := fun _ ⟨x, _, he⟩ => he ▸ x.property
    have hE := zeroSet_eq_of_compact_clopen_of_openEmbedding_approximation hf hG hlim (E := E)
      (hn.image _) (hW.1.isCompact.image continuous_subtype_val) hES (hEq.symm ▸ hW.2)
    rw [← hEq, ← hE]
    exact eq_univ_of_forall fun x => x.property
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hn)

omit [NormedSpace ℝ X] in
/-- When the zero set is bounded, a bounded open neighborhood containing it
has a positive uniform boundary clearance. -/
theorem exists_ball_clearance_zeroSet (hf : Continuous f) (hb : IsBounded (f ⁻¹' {0})) :
    ∃ U : Set X, IsOpen U ∧ IsBounded U ∧ f ⁻¹' {0} ⊆ U ∧
      ∃ r > (0 : ℝ), ∀ x ∈ frontier U, 4 * r ≤ ‖f x‖ := by
  obtain ⟨R, _, hR⟩ := hb.subset_ball_lt 0 (0 : X)
  have hO : IsOpen (ball (0 : X) R) := isOpen_ball
  obtain ⟨s, hs, hsep⟩ := exists_pos_le_norm_on_frontier_of_no_zero hf
    (isBounded_ball (x := (0 : X)) (r := R)) fun x hxf hx =>
      hxf.2 (hO.interior_eq.symm ▸ hR hx)
  exact ⟨ball 0 R, isOpen_ball, isBounded_ball, hR, s / 4, by positivity,
    fun x hx => by linarith only [hsep x hx]⟩

end Localization
