/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.Perturbation
import Numlib.Topology.WeakUnivalence

/-!
# Degree of a weakly univalent map

The degree of an injective map on an admissible domain containing a preimage
is a unit. Given that local degree theorem, centering the approximating
injections at points of the fiber transfers the unit-degree calculation
and rules out additional components outside a compact relatively open piece.
-/

open Bornology Filter Metric Set Topology
open scoped Pointwise

namespace BrouwerDegree

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- An admissible continuous injection on the closure of the degree domain
has degree one or negative one at a target reached in the interior. -/
def HasUnitValueOnInjective (d : BrouwerDegree X) : Prop :=
  ∀ ⦃g : X → X⦄ ⦃U : Set X⦄ ⦃p : X⦄, Admissible g U p →
    InjOn g (closure U) → p ∈ g '' U →
    d.value g U p = 1 ∨ d.value g U p = -1

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
private theorem tendstoUniformlyOn_sub_fiber_value {f : X → X} {G : ℕ → X → X}
    {D K : Set X} {a : X}
    (h : ∀ S ⊆ D, IsBounded S → TendstoUniformlyOn G f atTop S)
    (hK : K ⊆ D) (hb : IsBounded K) (ha : a ∈ D) (hz : f a = 0) :
    TendstoUniformlyOn (fun k x ↦ G k x - G k a) f atTop K := by
  have hs : K ∪ {a} ⊆ D := union_subset hK (singleton_subset_iff.mpr ha)
  have hb' : IsBounded (K ∪ {a}) := hb.union isBounded_singleton
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h (K ∪ {a}) hs hb') (ε / 2)
    (half_pos hε)] with k hk x hx
  have ha₁ := hk a (Or.inr (mem_singleton a))
  have hx₁ := hk x (Or.inl hx)
  rw [hz, dist_comm, dist_zero_right] at ha₁
  rw [dist_comm, dist_eq_norm] at hx₁
  rw [dist_comm, dist_eq_norm, show G k x - G k a - f x = (G k x - f x) - G k a by abel]
  exact (norm_sub_le _ _).trans_lt (by linarith only [ha₁, hx₁])

/-- A bounded degree region containing a zero of a weakly univalent map has
unit degree, provided the approximating injections have unit degree. -/
theorem value_unit_of_weaklyUnivalent (d : BrouwerDegree X) (hd : d.HasUnitValueOnInjective)
    {f : X → X} {D U : Set X} (hf : IsWeaklyUnivalentOn f D)
    (hU : Admissible f U 0) (hUD : closure U ⊆ D) {a : X} (ha : a ∈ U) (ha₀ : f a = 0) :
    d.value f U 0 = 1 ∨ d.value f U 0 = -1 := by
  obtain ⟨_, G, hG, hlim⟩ := hf
  let H (k : ℕ) (x : X) := G k x - G k a
  have hH (k : ℕ) : ContinuousOn (H k) (closure U) :=
    ((hG k).1.mono hUD).sub continuousOn_const
  have hHH : TendstoUniformlyOn H f atTop (closure U) :=
    tendstoUniformlyOn_sub_fiber_value hlim hUD hU.2.1.closure (hUD (subset_closure ha)) ha₀
  obtain ⟨k, hk, he⟩ := (d.eventually_admissible_and_value_eq hU hH hHH).exists
  have hi : InjOn (H k) (closure U) := fun x hx y hy hxy ↦
    (hG k).2 (hUD hx) (hUD hy) (sub_left_inj.mp hxy)
  have hzero : (0 : X) ∈ H k '' U := ⟨a, ha, sub_self _⟩
  rw [← he]
  exact hd hk hi hzero

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
private theorem exists_bounded_open_isolates_relative_clopen {S D A : Set X}
    (hAc : IsCompact A) (hAS : A ⊆ S) (hAD : A ⊆ interior D)
    (hAo : IsOpen ((Subtype.val : S → X) ⁻¹' A)) :
    ∃ U : Set X, IsOpen U ∧ IsBounded U ∧ A ⊆ U ∧
      closure U ⊆ interior D ∧ closure U ∩ S ⊆ A := by
  obtain ⟨O, hO, hOE⟩ := isOpen_induced_iff.mp hAo
  have hSO (x : X) (hx : x ∈ S) : x ∈ O ↔ x ∈ A :=
    Iff.of_eq (congrArg (fun T : Set S ↦ (⟨x, hx⟩ : S) ∈ T) hOE)
  obtain ⟨R, _, hR⟩ := hAc.isBounded.subset_ball_lt 0 (0 : X)
  have hsub : A ⊆ O ∩ interior D ∩ ball 0 R :=
    fun x hx ↦ ⟨⟨(hSO x (hAS hx)).mpr hx, hAD hx⟩, hR hx⟩
  obtain ⟨W, hW, hAW, hWO⟩ := hAc.exists_isOpen_closure_subset
    (((hO.inter isOpen_interior).inter isOpen_ball).mem_nhdsSet.mpr hsub)
  have hWb : IsBounded W := isBounded_ball.subset
    (fun x hx ↦ (hWO (subset_closure hx)).2)
  exact ⟨W, hW, hWb, hAW, fun x hx ↦ (hWO hx).1.2,
    fun x hx ↦ (hSO x hx.2).mp (hWO hx.1).1.1⟩

private theorem zeroSet_eq_of_weaklyUnivalent (d : BrouwerDegree X)
    (hd : d.HasUnitValueOnInjective) {f : X → X} {D A : Set X}
    (hf : IsWeaklyUnivalentOn f D) (hne : A.Nonempty) (hAc : IsCompact A)
    (hA : A ⊆ D ∩ f ⁻¹' {0}) (hAD : A ⊆ interior D)
    (hAo : IsOpen ((Subtype.val : ↥(D ∩ f ⁻¹' {0}) → X) ⁻¹' A)) :
    D ∩ f ⁻¹' {0} = A := by
  obtain ⟨U, ho, hb, hAU, hclD, hclA⟩ :=
    exists_bounded_open_isolates_relative_clopen hAc hA hAD hAo
  have hUD : closure U ⊆ D := hclD.trans interior_subset
  have hadm : Admissible f U 0 := by
    refine ⟨ho, hb, hf.1.mono hUD, ?_⟩
    rintro ⟨x, hx, hz⟩
    have hxA : x ∈ A := hclA ⟨hx.1, hUD hx.1, hz⟩
    exact hx.2 (ho.interior_eq.symm ▸ hAU hxA)
  obtain ⟨a, ha⟩ := hne
  have hn : d.value f U 0 ≠ 0 := by
    rcases d.value_unit_of_weaklyUnivalent hd hf hadm hUD (hAU ha) (hA ha).2 with h | h <;> omega
  refine subset_antisymm (fun x hx ↦ ?_) hA
  obtain ⟨_, G, hG, hlim⟩ := hf
  let H (k : ℕ) (y : X) := G k y - G k x
  have hH (k : ℕ) : ContinuousOn (H k) (closure U) :=
    ((hG k).1.mono hUD).sub continuousOn_const
  obtain ⟨k, hk, he⟩ := (d.eventually_admissible_and_value_eq hadm hH
    (tendstoUniformlyOn_sub_fiber_value hlim hUD hb.closure hx.1 hx.2)).exists
  obtain ⟨y, hy, hy₀⟩ := d.exists_preimage_of_value_ne_zero hk (he.symm ▸ hn)
  have hxy : y = x := (hG k).2 (hUD (subset_closure hy)) hx.1 (sub_eq_zero.mp hy₀)
  exact hclA ⟨subset_closure (hxy ▸ hy), hx⟩

/-- A nonempty compact relatively open piece of the zero fiber of a weakly
univalent map is the entire fiber, which is connected. -/
theorem zeroSet_eq_isConnected_of_weaklyUnivalent (d : BrouwerDegree X)
    (hd : d.HasUnitValueOnInjective) {f : X → X} {D A : Set X}
    (hf : IsWeaklyUnivalentOn f D) (hne : A.Nonempty) (hAc : IsCompact A)
    (hA : A ⊆ D ∩ f ⁻¹' {0}) (hAD : A ⊆ interior D)
    (hAo : IsOpen ((Subtype.val : ↥(D ∩ f ⁻¹' {0}) → X) ⁻¹' A)) :
    D ∩ f ⁻¹' {0} = A ∧ IsConnected (D ∩ f ⁻¹' {0}) := by
  let S := D ∩ f ⁻¹' ({0} : Set X)
  have he : S = A := d.zeroSet_eq_of_weaklyUnivalent hd hf hne hAc hA hAD hAo
  have hSc : IsCompact S := he.symm ▸ hAc
  have : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  refine ⟨he, ?_⟩
  change IsConnected S
  rw [isConnected_iff_connectedSpace, connectedSpace_iff_clopen]
  refine ⟨nonempty_subtype.mpr (he.symm ▸ hne), fun W hW ↦ ?_⟩
  by_cases hn : W.Nonempty
  · right
    let p : S → X := Subtype.val
    let B := p '' W
    have hEq : p ⁻¹' B = W := preimage_image_eq _ Subtype.val_injective
    have hBS : B ⊆ S := fun _ ⟨x, _, hxe⟩ ↦ hxe ▸ x.property
    have hB := d.zeroSet_eq_of_weaklyUnivalent hd hf (A := B)
      (hn.image _) (hW.1.isCompact.image continuous_subtype_val) hBS
      (hBS.trans (he.symm ▸ hAD)) (hEq.symm ▸ hW.2)
    rw [← hEq, ← hB]
    exact eq_univ_of_forall fun x ↦ x.property
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hn)

end BrouwerDegree
