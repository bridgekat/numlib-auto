/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Contractible
import Numlib.Analysis.Calculus.PiecewiseAffine.OpenMap
import Numlib.Topology.LocalHomeomorphism.Proper

/-!
# Punctured piecewise affine coverings

In dimension at least three, a two-segment path between two points in a
fiber maps into finitely many two-dimensional subspaces. The image loop
therefore lies in the open star-shaped complement of a ray. Lifting the
inclusion of that complement forces the original path to close.
-/

open Set Function Filter Topology
open scoped Topology unitInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem span_pair_ne_top_of_finrank (hd : 2 < Module.finrank ℝ E) (a b : E) :
    Submodule.span ℝ ({a, b} : Set E) ≠ ⊤ := by
  have h := finrank_span_le_ncard (R := ℝ) ({a, b} : Set E) ((finite_singleton b).insert a)
  have hc : ({a, b} : Set E).ncard ≤ 2 := by
    by_cases hab : a = b
    · simp [hab]
    · rw [Set.ncard_pair hab]
  intro he
  rw [he, finrank_top] at h
  exact (not_lt_of_ge (h.trans hc)) hd

private theorem exists_outside_finite_submodules {ι : Type*} [Finite ι]
    (M : ι → Submodule ℝ E) (hM : ∀ i, M i ≠ ⊤) : ∃ v : E, ∀ i, v ∉ M i := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have ho (i : ι) : IsOpen ((M i : Set E)ᶜ) :=
    (M i).isClosed_of_finiteDimensional.isOpen_compl
  have hd (i : ι) : Dense ((M i : Set E)ᶜ) := by
    rw [← interior_eq_empty_iff_dense_compl, ← not_nonempty_iff_eq_empty]
    exact fun hi => hM i ((M i).eq_top_of_nonempty_interior' hi)
  obtain ⟨v, hv⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨v, fun i => mem_iInter.mp hv i⟩

omit [FiniteDimensional ℝ E] in
private theorem zero_notMem_segment_of_notMem_submodule {M : Submodule ℝ E} {a b : E}
    (ha : a ∈ M) (ha₀ : a ≠ 0) (hb : b ∉ M) : (0 : E) ∉ segment ℝ a b := by
  rw [segment_eq_image_lineMap]
  rintro ⟨t, ht, h⟩
  rw [AffineMap.lineMap_apply_module] at h
  have ht₀ : t ≠ 0 := by
    intro ht₀
    subst t
    simp [ha₀] at h
  have hm : t • b ∈ M := by
    rw [show t • b = -((1 - t) • a) by
      rw [← add_eq_zero_iff_eq_neg']
      exact h]
    exact M.neg_mem (M.smul_mem _ ha)
  exact hb ((M.smul_mem_iff ht₀).mp hm)

omit [FiniteDimensional ℝ E] in
private theorem isStarConvex_compl_negativeRay {v : E} (hv : v ≠ 0) :
    StarConvex ℝ v ({w : E | w ∈ ℝ ∙ v ∧ inner ℝ w v ≤ 0}ᶜ) := by
  intro w hw a b ha hb hab
  change ¬ (a • v + b • w ∈ ℝ ∙ v ∧ inner ℝ (a • v + b • w) v ≤ 0)
  rintro ⟨hm, hle⟩
  have hvM := Submodule.mem_span_singleton_self (R := ℝ) v
  have hvpos := real_inner_self_pos.mpr hv
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hle
  by_cases hb₀ : b = 0
  · have ha₁ : a = 1 := by linarith
    have hvle : inner ℝ v v ≤ 0 := by simpa [ha₁, hb₀] using hle
    exact hvpos.not_ge hvle
  have hwM : w ∈ ℝ ∙ v := ((ℝ ∙ v).smul_mem_iff hb₀).mp
    (by simpa using (ℝ ∙ v).sub_mem hm ((ℝ ∙ v).smul_mem a hvM))
  have hwpos : 0 < inner ℝ w v := lt_of_not_ge (fun h => hw ⟨hwM, h⟩)
  exact (add_pos_of_nonneg_of_pos (mul_nonneg ha hvpos.le)
    (mul_pos (lt_of_le_of_ne hb (Ne.symm hb₀)) hwpos)).not_ge hle

/-- A proper map is a covering over any target set above which it is a local
homeomorphism. -/
theorem IsProperMap.isCoveringMapOn_of_isLocalHomeomorphOn {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] {f : X → Y} {S : Set Y}
    (hp : IsProperMap f) (hl : IsLocalHomeomorphOn f (f ⁻¹' S)) :
    IsCoveringMapOn f S := by
  refine hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun y hy => ?_) hl
  refine (hp.isCompact_preimage isCompact_singleton).finite
    (IsDiscrete.of_openPartialHomeomorph f subset_rfl fun x hx => ?_)
  have hxS : x ∈ f ⁻¹' S := by
    change f x ∈ S
    rw [mem_singleton_iff.mp hx]
    exact hy
  obtain ⟨e, he, h⟩ := hl x hxS
  exact ⟨e, he, h.symm⟩

/-- A proper piecewise affine map, locally a homeomorphism off its unique
zero at the origin, is injective if the ambient dimension exceeds two. -/
theorem IsPiecewiseAffine.injective_of_isProperMap_of_isLocalHomeomorphOn_compl_zero
    {f : E → E} (hf : IsPiecewiseAffine f) (hd : 2 < Module.finrank ℝ E)
    (hp : IsProperMap f) (hzero : ∀ x, f x = 0 ↔ x = 0)
    (hl : IsLocalHomeomorphOn f ({0} : Set E)ᶜ) : Function.Injective f := by
  classical
  let S : Set E := ({0} : Set E)ᶜ
  have heS : f ⁻¹' S = S := by
    ext x
    simpa [S] using not_congr (hzero x)
  have hc₀ : IsCoveringMapOn f S :=
    hp.isCoveringMapOn_of_isLocalHomeomorphOn (heS.symm ▸ hl)
  let p := S.restrictPreimage f
  have hc : IsCoveringMap p := hc₀.isCoveringMap_restrictPreimage
  intro a b hab
  by_cases ha₀ : a = 0
  · have hb₀ := (hzero b).mp (hab.symm.trans ((hzero a).mpr ha₀))
    exact ha₀.trans hb₀.symm
  have hb₀ : b ≠ 0 := fun h => ha₀ ((hzero a).mp (hab.trans ((hzero b).mpr h)))
  let M := Submodule.span ℝ ({a, b} : Set E)
  have hM : M ≠ ⊤ := span_pair_ne_top_of_finrank hd _ _
  obtain ⟨w, hw⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hM)
  have haM : a ∈ M := Submodule.subset_span (by simp)
  have hbM : b ∈ M := Submodule.subset_span (by simp)
  have haw := zero_notMem_segment_of_notMem_submodule haM ha₀ hw.2
  have hbw := zero_notMem_segment_of_notMem_submodule hbM hb₀ hw.2
  let γ := (Path.segment a w).trans (Path.segment w b)
  have hγ (t : I) : γ t ≠ 0 := by
    have h : γ t ∈ range γ := mem_range_self t
    rw [Path.trans_range, Path.range_segment, Path.range_segment, segment_symm ℝ w b] at h
    rintro e
    rw [e] at h
    exact h.elim haw hbw
  obtain ⟨_, T, hT⟩ := hf
  let A (j : Bool) := if j then a else w
  let B (j : Bool) := if j then w else b
  let P (i : Bool × T) := Submodule.span ℝ
    ({i.2.1 (A i.1), i.2.1 (B i.1)} : Set E)
  obtain ⟨v, hv⟩ := exists_outside_finite_submodules P
    (fun i => span_pair_ne_top_of_finrank hd _ _)
  have hv₀ : v ≠ 0 := by
    obtain ⟨q, hq, _⟩ := hT 0
    intro h
    exact hv (true, ⟨q, hq⟩) (h.symm ▸ (P (true, ⟨q, hq⟩)).zero_mem)
  let W : Set E := {z | z ∈ ℝ ∙ v ∧ inner ℝ z v ≤ 0}ᶜ
  have hWo : IsOpen W := by
    change IsOpen (((ℝ ∙ v : Submodule ℝ E) : Set E) ∩ {z : E | inner ℝ z v ≤ 0})ᶜ
    exact ((ℝ ∙ v).isClosed_of_finiteDimensional.inter
      (isClosed_le (by fun_prop) continuous_const)).isOpen_compl
  have hvW : v ∈ W := fun h => (real_inner_self_pos.mpr hv₀).not_ge h.2
  have hWS : W ⊆ S := by
    intro z hz
    rintro ⟨⟩
    exact hz ⟨Submodule.zero_mem _, by simp⟩
  have hfγ (t : I) : f (γ t) ∈ W := by
    obtain ⟨q, hq, he⟩ := hT (γ t)
    have h : γ t ∈ range γ := mem_range_self t
    rw [Path.trans_range, Path.range_segment, Path.range_segment] at h
    have hs : ∃ j : Bool, γ t ∈ segment ℝ (A j) (B j) := by
      rcases h with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    obtain ⟨j, hj⟩ := hs
    let i : Bool × T := (j, ⟨q, hq⟩)
    have hqP : q (γ t) ∈ P i := by
      have him : q (γ t) ∈ q '' segment ℝ (A j) (B j) := mem_image_of_mem q hj
      change q (γ t) ∈ q.toAffineMap '' _ at him
      rw [image_segment ℝ] at him
      exact (P i).convex.segment_subset (Submodule.subset_span (by simp [i]))
        (Submodule.subset_span (by simp [i])) him
    intro hbad
    have hmem : q (γ t) ∈ ℝ ∙ v := he ▸ hbad.1
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
    have hs₀ : s ≠ 0 := by
      intro hz
      have hzero' : f (γ t) = 0 := by simpa [he, hz] using hs.symm
      exact hγ t ((hzero _).mp hzero')
    exact hv i (((P i).smul_mem_iff hs₀).mp (hs.symm ▸ hqP))
  let : ContractibleSpace W := (isStarConvex_compl_negativeRay hv₀).contractibleSpace ⟨v, hvW⟩
  have : LocallyPathConnectedSpace E :=
    LocallyPathConnectedSpace.of_bases (fun _ ↦ Metric.nhds_basis_ball) fun _ _ hr ↦
      Metric.isPathConnected_ball hr
  have : LocallyPathConnectedSpace W := hWo.locallyPathConnectedSpace
  let inc : C(W, S) := ⟨Set.inclusion hWS, continuous_inclusion hWS⟩
  let α : C(I, W) :=
    ⟨fun t => ⟨f (γ t), hfγ t⟩, (hp.continuous.comp γ.continuous).subtype_mk _⟩
  have hΓmem (t : I) : γ t ∈ f ⁻¹' S := by
    rw [heS]
    exact hγ t
  let Γ : C(I, f ⁻¹' S) :=
    ⟨fun t => ⟨γ t, hΓmem t⟩, γ.continuous.subtype_mk hΓmem⟩
  obtain ⟨g, ⟨hg₀, hg⟩, _⟩ := hc.existsUnique_continuousMap_lifts inc (α 0) (Γ 0) rfl
  have hcomp : p ∘ g ∘ α = p ∘ Γ := by
    funext t
    exact congrFun hg (α t)
  have hΓ := hc.eq_of_comp_eq (g.continuous.comp α.continuous) Γ.continuous hcomp 0 hg₀
  have hα : α 0 = α 1 := Subtype.ext (by simpa [α, γ] using hab)
  have h := congrArg Subtype.val
    ((congrFun hΓ 0).symm.trans ((congrArg (g : W → f ⁻¹' S) hα).trans (congrFun hΓ 1)))
  simpa [Γ, γ] using h
