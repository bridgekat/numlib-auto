/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Topology.Degree.RealInjective
import Numlib.Topology.WeakUnivalenceStability

/-!
# Weak univalence and compact zero sets
-/

open Bornology Filter Metric Set Topology
open scoped Pointwise

namespace FacchineiPang.Chapter03

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 3.6.4** of [facchinei2003finite], using the unit-degree property
for continuous injections. For clause (c), the degree region must have closure
inside the domain of the map. -/
theorem theorem_3_6_4_of_unit_degree (d : BrouwerDegree E) (hd : d.HasUnitValueOnInjective)
    {D A : Set E} {f : E → E} (hf : IsWeaklyUnivalentOn f D)
    (hne : A.Nonempty) (hc : IsCompact A) (hA : A ⊆ (D ∩ f ⁻¹' {0}) ∩ interior D)
    (ho : IsClopen ((Subtype.val : ↥(D ∩ f ⁻¹' {0}) → E) ⁻¹' A)) :
    let S := D ∩ f ⁻¹' {0}
    S = A ∧ (S.Nonempty ∧ IsConnected S ∧ IsCompact S) ∧
      ∀ U : Set E, IsOpen U → IsBounded U → S ⊆ U → closure U ⊆ D →
        d.value f U 0 = 1 ∨ d.value f U 0 = -1 := by
  have hAS : A ⊆ D ∩ f ⁻¹' {0} := hA.trans inter_subset_left
  have hAD : A ⊆ interior D := hA.trans inter_subset_right
  obtain ⟨he, hcon⟩ := d.zeroSet_eq_isConnected_of_weaklyUnivalent hd hf hne hc hAS hAD ho.2
  refine ⟨he, ⟨he.symm ▸ hne, hcon, he.symm ▸ hc⟩, ?_⟩
  intro U hU hb hSU hUD
  have hadm : BrouwerDegree.Admissible f U 0 := by
    refine ⟨hU, hb, hf.1.mono hUD, ?_⟩
    rintro ⟨x, hx, hz⟩
    exact hx.2 (hU.interior_eq.symm ▸ hSU ⟨hUD hx.1, hz⟩)
  obtain ⟨a, ha⟩ := hne
  exact d.value_unit_of_weaklyUnivalent hd hf hadm hUD (hSU (hAS ha)) (hAS ha).2

private theorem global_zeroSet_eq_isConnected (d : BrouwerDegree E)
    (hd : d.HasUnitValueOnInjective) {f : E → E} {A : Set E}
    (hf : IsWeaklyUnivalentOn f univ) (hne : A.Nonempty) (hc : IsCompact A)
    (hA : A ⊆ f ⁻¹' {0}) (hAo : IsOpen ((Subtype.val : (f ⁻¹' {0}) → E) ⁻¹' A)) :
    f ⁻¹' {0} = A ∧ IsConnected (f ⁻¹' {0}) := by
  have hAS : A ⊆ univ ∩ f ⁻¹' {0} := fun x hx ↦ ⟨mem_univ _, hA hx⟩
  have hAi : A ⊆ interior (univ : Set E) := by simp
  have hAr : IsOpen ((Subtype.val : ↥(univ ∩ f ⁻¹' {0}) → E) ⁻¹' A) := by
    obtain ⟨O, hO, hOA⟩ := isOpen_induced_iff.mp hAo
    refine isOpen_induced_iff.mpr ⟨O, hO, ?_⟩
    ext x
    exact Iff.of_eq (congrArg (fun A ↦ (⟨x.1, x.2.2⟩ : f ⁻¹' {0}) ∈ A) hOA)
  simpa only [univ_inter] using d.zeroSet_eq_isConnected_of_weaklyUnivalent hd hf hne hc hAS hAi hAr

/-- **Corollary 3.6.5** of [facchinei2003finite], using the unit-degree
property for continuous injections. Pointwise proximity on the closed tube
expresses the source's uniform bound there. -/
theorem corollary_3_6_5_of_unit_degree (d : BrouwerDegree E) (hd : d.HasUnitValueOnInjective)
    {f : E → E} (hf : IsWeaklyUnivalentOn f univ) (hne : (f ⁻¹' {0}).Nonempty) :
    let S := f ⁻¹' {0}
    (IsCompact S → IsConnected S) ∧
      (∀ a ∈ S, IsOpen ((Subtype.val : S → E) ⁻¹' {a}) → S = {a}) ∧
      (IsCompact S → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        (∀ h : E → E, IsWeaklyUnivalentOn h univ →
          (∀ x ∈ closure (S + ball 0 ε), ‖h x - f x‖ ≤ δ) →
          (h ⁻¹' {0}).Nonempty ∧ h ⁻¹' {0} ⊆ S + ball 0 ε ∧ IsConnected (h ⁻¹' {0})) ∧
        IsCompact {x | ‖f x‖ ≤ δ}) := by
  let S := f ⁻¹' ({0} : Set E)
  have hfc : Continuous f := continuousOn_univ.mp hf.1
  refine ⟨fun hSc ↦ ?_, fun a ha hao ↦ ?_, fun hSc ε hε ↦ ?_⟩
  · have hSo : IsOpen ((Subtype.val : S → E) ⁻¹' S) := by
      convert isOpen_univ using 1
      exact eq_univ_of_forall fun x ↦ x.property
    exact (global_zeroSet_eq_isConnected d hd hf hne hSc Subset.rfl hSo).2
  · exact (global_zeroSet_eq_isConnected d hd hf (singleton_nonempty a) isCompact_singleton
      (singleton_subset_iff.mpr ha) hao).1
  · let U := S + ball (0 : E) ε
    have hU : IsOpen U := isOpen_ball.add_left
    have hUb : IsBounded U := hSc.isBounded.add isBounded_ball
    have hSU : S ⊆ U := fun x hx ↦ mem_add.mpr ⟨x, hx, 0, mem_ball_self hε, add_zero x⟩
    have hn (x : E) (hx : x ∈ frontier U) : f x ≠ 0 :=
      fun hz ↦ hx.2 (hU.interior_eq.symm ▸ hSU hz)
    obtain ⟨s, hs, hbd⟩ := exists_pos_le_norm_on_frontier_of_no_zero hfc hUb hn
    have hadm : BrouwerDegree.Admissible f U 0 := by
      refine ⟨hU, hUb, hfc.continuousOn, ?_⟩
      rintro ⟨x, hx, he⟩
      exact hn x hx he
    obtain ⟨a, ha⟩ := hne
    have hfd : d.value f U 0 ≠ 0 := by
      rcases d.value_unit_of_weaklyUnivalent hd hf hadm (subset_univ _) (hSU ha) ha with he | he <;>
        omega
    have hloc (h : E → E) (hh : IsWeaklyUnivalentOn h univ)
        (hclose : ∀ x ∈ closure U, ‖h x - f x‖ ≤ s / 2) :
        (h ⁻¹' {0}).Nonempty ∧ h ⁻¹' {0} ⊆ U ∧ IsConnected (h ⁻¹' {0}) := by
      have hhc : Continuous h := continuousOn_univ.mp hh.1
      obtain ⟨hha, hhd⟩ := d.admissible_and_value_eq_of_boundary_close hadm hhc.continuousOn
        (fun x hx ↦ by
          rw [dist_eq_norm, dist_zero_right]
          exact (hclose x hx.1).trans_lt ((by linarith only [hs] : s / 2 < s).trans_le (hbd x hx)))
      obtain ⟨b, hb, hb₀⟩ := d.exists_preimage_of_value_ne_zero hha (hhd ▸ hfd)
      let T := h ⁻¹' ({0} : Set E)
      let A := U ∩ T
      have he : closure U ∩ T = A := by
        refine subset_antisymm (fun x hx ↦ ⟨?_, hx.2⟩) (inter_subset_inter_left _ subset_closure)
        by_contra hxU
        exact hha.2.2.2 ⟨x, ⟨hx.1, fun hi ↦ hxU (interior_subset hi)⟩, hx.2⟩
      have hAc : IsCompact A :=
        he ▸ hUb.isCompact_closure.inter_right (isClosed_singleton.preimage hhc)
      have hAo : IsOpen ((Subtype.val : T → E) ⁻¹' A) := by
        convert hU.preimage (f := (Subtype.val : T → E)) continuous_subtype_val using 1
        ext x
        exact ⟨And.left, fun hx ↦ ⟨hx, x.property⟩⟩
      obtain ⟨hEq, hcon⟩ := global_zeroSet_eq_isConnected d hd hh
        (show A.Nonempty from ⟨b, hb, hb₀⟩) hAc inter_subset_right hAo
      exact ⟨⟨b, hb₀⟩, hEq.symm ▸ inter_subset_left, hcon⟩
    refine ⟨s / 2, half_pos hs, hloc, ?_⟩
    apply hUb.isCompact_closure.of_isClosed_subset (isClosed_le hfc.norm continuous_const)
    intro x hx
    have hx' : ‖f x‖ ≤ s / 2 := hx
    have hclose (y : E) (_ : y ∈ closure U) : ‖f y - f x - f y‖ ≤ s / 2 := by
      simpa only [sub_sub_cancel_left, norm_neg] using hx'
    exact subset_closure ((hloc (fun y ↦ f y - f x) (hf.sub_const (f x)) hclose).2.1 (sub_self _))

local notation "Line" => EuclideanSpace ℝ (Fin 1)

/-- **Theorem 3.6.4** of [facchinei2003finite] in one Euclidean dimension. -/
theorem theorem_3_6_4_euclidean_one (d : BrouwerDegree Line)
    {D A : Set Line} {f : Line → Line} (hf : IsWeaklyUnivalentOn f D)
    (hne : A.Nonempty) (hc : IsCompact A) (hA : A ⊆ (D ∩ f ⁻¹' {0}) ∩ interior D)
    (ho : IsClopen ((Subtype.val : ↥(D ∩ f ⁻¹' {0}) → Line) ⁻¹' A)) :
    let S := D ∩ f ⁻¹' {0}
    S = A ∧ (S.Nonempty ∧ IsConnected S ∧ IsCompact S) ∧
      ∀ U : Set Line, IsOpen U → IsBounded U → S ⊆ U → closure U ⊆ D →
        d.value f U 0 = 1 ∨ d.value f U 0 = -1 :=
  theorem_3_6_4_of_unit_degree d d.hasUnitValueOnInjective_euclidean_one hf hne hc hA ho

/-- **Corollary 3.6.5** of [facchinei2003finite] in one Euclidean dimension. -/
theorem corollary_3_6_5_euclidean_one (d : BrouwerDegree Line)
    {f : Line → Line} (hf : IsWeaklyUnivalentOn f univ) (hne : (f ⁻¹' {0}).Nonempty) :
    let S := f ⁻¹' {0}
    (IsCompact S → IsConnected S) ∧
      (∀ a ∈ S, IsOpen ((Subtype.val : S → Line) ⁻¹' {a}) → S = {a}) ∧
      (IsCompact S → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        (∀ h : Line → Line, IsWeaklyUnivalentOn h univ →
          (∀ x ∈ closure (S + ball 0 ε), ‖h x - f x‖ ≤ δ) →
          (h ⁻¹' {0}).Nonempty ∧ h ⁻¹' {0} ⊆ S + ball 0 ε ∧ IsConnected (h ⁻¹' {0})) ∧
        IsCompact {x | ‖f x‖ ≤ δ}) :=
  corollary_3_6_5_of_unit_degree d d.hasUnitValueOnInjective_euclidean_one hf hne

/-- The conclusions of **Corollary 3.6.5** of [facchinei2003finite] for limits
of open embeddings follow directly from localization of fibers. -/
theorem corollary_3_6_5_of_openEmbedding_approximation {f : E → E} {G : ℕ → E → E}
    (hf : Continuous f) (hG : ∀ n, IsOpenEmbedding (G n))
    (hlim : ∀ S : Set E, IsBounded S → TendstoUniformlyOn G f atTop S)
    (hne : (f ⁻¹' {0}).Nonempty) :
    let S := f ⁻¹' {0}
    (IsCompact S → IsConnected S) ∧
      (∀ a ∈ S, IsOpen ((Subtype.val : S → E) ⁻¹' {a}) → S = {a}) ∧
      (IsCompact S → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        (∀ (h : E → E) (H : ℕ → E → E), Continuous h → (∀ n, IsOpenEmbedding (H n)) →
          (∀ S : Set E, IsBounded S → TendstoUniformlyOn H h atTop S) →
          (∀ x ∈ closure (S + ball 0 ε), ‖h x - f x‖ ≤ δ) →
          (h ⁻¹' {0}).Nonempty ∧ h ⁻¹' {0} ⊆ S + ball 0 ε ∧ IsConnected (h ⁻¹' {0})) ∧
        IsCompact {x | ‖f x‖ ≤ δ}) := by
  exact ⟨isConnected_zeroSet_of_openEmbedding_approximation hf hG hlim hne,
    fun a ha ho ↦ zeroSet_eq_of_compact_clopen_of_openEmbedding_approximation hf hG hlim
      (singleton_nonempty a) isCompact_singleton (singleton_subset_iff.mpr ha) ho,
    fun hc _ hε ↦
      compact_tube_zeroSet_stability_of_openEmbedding_approximation hf hG hlim hne hc hε⟩

end FacchineiPang.Chapter03
