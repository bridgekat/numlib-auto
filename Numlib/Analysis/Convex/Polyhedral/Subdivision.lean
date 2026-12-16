/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Numlib.Analysis.Convex.Polyhedral.Calculus
import Numlib.Analysis.Convex.Set.Face

/-!
# Polyhedral subdivisions from affine sign arrangements

The closures of the nonempty strict sign cells of finitely many nonzero affine
functionals cover the space. Distinct cells meet along common proper faces,
since different prescribed signs impose equality on their intersection.
-/

open Set Filter
open scoped Topology

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite cover by polyhedra with nonempty interior is a polyhedral subdivision when
distinct members have empty intersection or intersect in a common proper face. -/
def IsPolyhedralSubdivision (P : Finset (Set E)) : Prop :=
  (∀ x : E, ∃ C ∈ P, x ∈ C) ∧
  (∀ C ∈ P, Polyhedral C ∧ (interior C).Nonempty) ∧
  ∀ C ∈ P, ∀ D ∈ P, C ≠ D →
    (C ∩ D = ∅ ∨ IsFace C (C ∩ D) ∧ IsFace D (C ∩ D) ∧ C ∩ D ≠ C ∧ C ∩ D ≠ D)

namespace AffineSignArrangement

variable {ι : Type*}

/-- Reorient an affine functional by the prescribed sign. -/
def signed (a : ι → E →ᴬ[ℝ] ℝ) (s : ι → Bool) (i : ι) : E →ᴬ[ℝ] ℝ :=
  if s i then a i else -a i

/-- The closed cell with a prescribed weak inequality for each affine functional. -/
def closedCell (a : ι → E →ᴬ[ℝ] ℝ) (s : ι → Bool) : Set E :=
  {x | ∀ i, signed a s i x ≤ 0}

/-- The open cell with all the prescribed affine inequalities strict. -/
def openCell (a : ι → E →ᴬ[ℝ] ℝ) (s : ι → Bool) : Set E :=
  {x | ∀ i, signed a s i x < 0}

private theorem signed_eq_neg_of_ne (a : ι → E →ᴬ[ℝ] ℝ) {s t : ι → Bool} {i : ι}
    (h : s i ≠ t i) (x : E) : signed a t i x = -signed a s i x := by
  cases hs : s i <;> cases ht : t i <;> simp_all [signed]

/-- A closed sign cell is polyhedral. -/
theorem polyhedral_closedCell [Finite ι] (a : ι → E →ᴬ[ℝ] ℝ) (s : ι → Bool) :
    Polyhedral (closedCell a s) := by
  have he : closedCell a s = ⋂ i, {x | signed a s i x ≤ 0} := by
    ext x
    simp [closedCell]
  rw [he]
  refine polyhedral_iInter fun i => ?_
  let g := signed a s i
  have hg : {x | g x ≤ 0} = {x | g.toAffineMap.linear x ≤ -g 0} := by
    ext x
    simp only [mem_ofPred_eq]
    have heval := congrFun g.decomp x
    change g x = g.contLinear x + g 0 at heval
    rw [heval]
    change g.contLinear x + g 0 ≤ 0 ↔ g.contLinear x ≤ -g 0
    exact le_neg_iff_add_nonpos_right.symm
  change Polyhedral {x | g x ≤ 0}
  rw [hg]
  exact polyhedral_halfSpace _ _

/-- Strict sign cells are convex. -/
theorem convex_openCell (a : ι → E →ᴬ[ℝ] ℝ) (s : ι → Bool) :
    Convex ℝ (openCell a s) := by
  have he : openCell a s = ⋂ i, (signed a s i) ⁻¹' Iio 0 := by
    ext x
    simp [openCell]
  rw [he]
  exact convex_iInter fun i => (convex_Iio 0).affine_preimage (signed a s i).toAffineMap

/-- A strict sign cell of a finite arrangement is open. -/
theorem isOpen_openCell [Finite ι] (a : ι → E →ᴬ[ℝ] ℝ) (s : ι → Bool) :
    IsOpen (openCell a s) := by
  have he : openCell a s = ⋂ i, {x | signed a s i x < 0} := by
    ext x
    simp [openCell]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (signed a s i).cont continuous_const

/-- A nonempty strict cell is dense in the corresponding closed cell. -/
theorem closure_openCell [Finite ι] [FiniteDimensional ℝ E] (a : ι → E →ᴬ[ℝ] ℝ) (s : ι → Bool)
    (hne : (openCell a s).Nonempty) : closure (openCell a s) = closedCell a s := by
  refine Subset.antisymm
    (closure_minimal (fun x hx i => (hx i).le) (polyhedral_closedCell a s).isClosed) ?_
  rcases hne with ⟨z, hz⟩
  intro x hx
  let γ : ℝ → E := AffineMap.lineMap x z
  have hγ : Continuous γ := (AffineMap.contDiff_lineMap (n := 0) x z).continuous
  have hlim : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have ht : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 (γ 0)) := hγ.continuousAt
    rw [show γ 0 = x by simp [γ]] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hnear] with t ht
  intro i
  let g := signed a s i
  have hval : g (γ t) = (1 - t) * g x + t * g z := by
    change g.toAffineMap (AffineMap.lineMap x z t) = _
    rw [g.toAffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    rfl
  change g (γ t) < 0
  rw [hval]
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) (hx i))
    (mul_neg_of_pos_of_neg ht.1 (hz i))

/-- The nonempty strict sign cells index the full-dimensional cells of the arrangement. -/
abbrev Chamber (a : ι → E →ᴬ[ℝ] ℝ) :=
  {s : ι → Bool // (openCell a s).Nonempty}

/-- Intersection of two closed cells is a face of the first cell. -/
theorem isFace_inter_closedCell [Finite ι] (a : ι → E →ᴬ[ℝ] ℝ) (s t : ι → Bool) :
    IsFace (closedCell a s) (closedCell a s ∩ closedCell a t) := by
  have hs := (polyhedral_closedCell a s).convex
  have ht := (polyhedral_closedCell a t).convex
  refine ⟨⟨inter_subset_left, ?_⟩, hs.inter ht⟩
  intro x hx y hy z hz hseg
  refine ⟨hx, fun i => ?_⟩
  by_cases h : s i = t i
  · simpa only [signed, ← h] using hx i
  · let g := signed a s i
    have hgz : g z = 0 := le_antisymm (hz.1 i) (by
      have hz' := hz.2 i
      rw [signed_eq_neg_of_ne a h z, neg_nonpos] at hz'
      exact hz')
    have hrewrite (w : E) : g w = g.toAffineMap.linear w + g 0 := congrFun g.decomp w
    have hF := hs.isFace_inter_setOf_eq (g := g.toAffineMap.linear)
      (α := -(g 0)) (fun w hw => by
        have hle : g w ≤ 0 := hw i
        rw [hrewrite] at hle
        linarith)
    have hzF : z ∈ closedCell a s ∩ {w | g.toAffineMap.linear w = -(g 0)} :=
      ⟨hz.1, by
        change g.toAffineMap.linear z = -(g 0)
        rw [hrewrite] at hgz
        linarith⟩
    have hxF := hF.left_mem_of_mem_openSegment hx hy hzF hseg
    have hx0 : g x = 0 := by rw [hrewrite, hxF.2, neg_add_cancel]
    rw [signed_eq_neg_of_ne a h x]
    change -g x ≤ 0
    rw [hx0, neg_zero]

private theorem inter_closedCell_ne_left (a : ι → E →ᴬ[ℝ] ℝ) {s t : ι → Bool}
    (hs : (openCell a s).Nonempty) (hst : s ≠ t) :
    closedCell a s ∩ closedCell a t ≠ closedCell a s := by
  obtain ⟨x, hx⟩ := hs
  have hxs : x ∈ closedCell a s := fun i => (hx i).le
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hst
  intro he
  have hxt := (show x ∈ closedCell a s ∩ closedCell a t from he.symm ▸ hxs).2 i
  rw [signed_eq_neg_of_ne a hi x, neg_nonpos] at hxt
  exact (hx i).not_ge hxt

/-- Nonempty strict sign cells of a finite arrangement of nonzero affine functionals
cover a dense subset. Their closed cells cover the whole space. -/
theorem iUnion_closedCell [Finite ι] [FiniteDimensional ℝ E] (a : ι → E →ᴬ[ℝ] ℝ)
    (ha : ∀ i, a i ≠ 0) : (⋃ s : Chamber a, closedCell a s.1) = univ := by
  classical
  let := FiniteDimensional.completeSpace ℝ E
  let R : ι → Set E := fun i => {x | a i x ≠ 0}
  have hRopen (i : ι) : IsOpen (R i) := isOpen_ne_fun (a i).cont continuous_const
  have hRdense (i : ι) : Dense (R i) := by
    apply dense_iff_inter_open.mpr
    intro U hU hne
    by_contra hempty
    have heq : EqOn (a i) (fun _ => 0) U := by
      intro x hx
      by_contra hne'
      exact hempty ⟨x, hx, hne'⟩
    have heq' : (a i).toAffineMap = (0 : E →ᴬ[ℝ] ℝ).toAffineMap :=
      AffineMap.ext_on (hU.affineSpan_eq_top hne) heq
    exact ha i (ContinuousAffineMap.ext fun x => congrArg (fun g : E →ᵃ[ℝ] ℝ => g x) heq')
  have hd : Dense (⋂ i, R i) := dense_iInter_of_isOpen hRopen hRdense
  have hsub : (⋂ i, R i) ⊆ ⋃ s : Chamber a, closedCell a s.1 := by
    intro x hx
    let s : ι → Bool := fun i => decide (a i x < 0)
    have hxs : x ∈ openCell a s := by
      intro i
      have hi : a i x ≠ 0 := mem_iInter.mp hx i
      by_cases hn : a i x < 0
      · simp [signed, s, hn]
      · simpa [signed, s, hn] using lt_of_le_of_ne (le_of_not_gt hn) hi.symm
    exact mem_iUnion.mpr ⟨⟨s, x, hxs⟩, fun i => (hxs i).le⟩
  have hcl : IsClosed (⋃ s : Chamber a, closedCell a s.1) :=
    isClosed_iUnion_of_finite fun s => (polyhedral_closedCell a s.1).isClosed
  exact eq_univ_iff_forall.mpr fun x => closure_minimal hsub hcl (hd x)

/-- The closed cells of the nonempty strict sign patterns give a polyhedral subdivision. -/
theorem isPolyhedralSubdivision [Finite ι] [FiniteDimensional ℝ E] (a : ι → E →ᴬ[ℝ] ℝ)
    (ha : ∀ i, a i ≠ 0) :
    letI := Fintype.ofFinite (Chamber a)
    IsPolyhedralSubdivision (Finset.univ.image fun s : Chamber a => closedCell a s.1) := by
  classical
  let := Fintype.ofFinite (Chamber a)
  refine ⟨fun x => ?_, fun C hC => ?_, fun C hC D hD hCD => ?_⟩
  · have hx : x ∈ ⋃ s : Chamber a, closedCell a s.1 := by rw [iUnion_closedCell a ha]; trivial
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    exact ⟨closedCell a s.1, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩, hs⟩
  · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hC
    refine ⟨polyhedral_closedCell a s.1, s.2.mono ?_⟩
    exact interior_maximal (fun x hx i => (hx i).le) (isOpen_openCell a s.1)
  · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hD
    have hst : s.1 ≠ t.1 := fun h => hCD (congrArg (closedCell a) h)
    refine Or.inr ⟨isFace_inter_closedCell a s.1 t.1, ?_, inter_closedCell_ne_left a s.2 hst, ?_⟩
    · simpa only [inter_comm] using isFace_inter_closedCell a t.1 s.1
    · simpa only [inter_comm] using inter_closedCell_ne_left a t.2 hst.symm

end AffineSignArrangement
end ConvexAnalysis
