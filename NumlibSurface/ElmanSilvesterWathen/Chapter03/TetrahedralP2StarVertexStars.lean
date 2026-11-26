/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Numlib.Analysis.Sobolev.Boundary.LipschitzRegularOpen
import Numlib.Analysis.Sobolev.LipschitzStarShapedCover
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralP2StarMeshFlux

/-!
# Physical vertex stars of conforming tetrahedral meshes

For a finite face-to-face mesh of a Lipschitz domain, a small graph
neighborhood connects the cells incident to a vertex by whole interior
facets. The connecting paths avoid the affine hulls of edges and vertices.
At a boundary vertex of a regular-open domain there is a whole exterior
facet in the star, which anchors the zero boundary coefficient.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace MeasureTheory Metric MvPolynomial
  Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "Kref" => EuclideanSpace.referenceTetrahedron
variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)
local notation "K(" i ")" => (M.partition.cell i : Set V)
local notation "v(" i ", " k ")" => poissonTetrahedronVertex (M.linear i) (M.origin i) k
local notation "b(" i ", " k ")" => stokesTetrahedronPhysicalBarycentric M i k
local notation "F(" i ", " s ")" => poissonTetrahedronFace (M.linear i) (M.origin i) s
local notation "facet" r:arg => Finset.erase (Finset.univ : Finset (Fin 4)) r
local notation "openF(" i ", " r ")" => stokesTetrahedronOpenFace M i r

/-- The cells incident to a physical vertex. -/
abbrev StokesTetrahedronVertexStar (z : V) := {i : I // ∃ a : Fin 4, v(i, a) = z}

instance [Finite I] (z : V) : Fintype (StokesTetrahedronVertexStar M z) :=
  Fintype.ofFinite _

/-- Edges of the star graph are certified whole physical interior facets. -/
def stokesTetrahedronVertexStarGraph (z : V) : SimpleGraph (StokesTetrahedronVertexStar M z) where
  Adj i j := ∃ F : StokesTetrahedronInteriorFace M,
    (F.left = i.val ∧ F.right = j.val) ∨ (F.left = j.val ∧ F.right = i.val)
  symm := ⟨fun _ _ ⟨F, h⟩ => ⟨F, h.symm⟩⟩
  loopless := ⟨fun _ ⟨F, h⟩ => F.distinct (h.elim
    (fun h => h.1.trans h.2.symm) (fun h => h.1.trans h.2.symm))⟩

/-- Every pair of incident cells is joined by whole interior facets in the star. -/
def StokesTetrahedronConnectedVertexStars : Prop :=
  ∀ z (i j : StokesTetrahedronVertexStar M z), (stokesTetrahedronVertexStarGraph M z).Reachable i j

private theorem vertex_mem_face_iff (i : I) (s : Finset (Fin 4)) (a : Fin 4) :
    v(i, a) ∈ F(i, s) ↔ a ∈ s := by
  change (fun k => (M.linear i).symm (v(i, a) - M.origin i) k) ∈ referenceFace s ↔ _
  rw [poissonTetrahedronVertex, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  exact p1Node_mem_face_iff s a

private theorem vertex_mem_closure (i : I) (a : Fin 4) : v(i, a) ∈ closure K(i) := by
  apply (mem_poissonAffineTetrahedron_closure (M.linear i) (M.origin i) _).2
  rw [poissonTetrahedronVertex, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  exact poissonTetrahedronReferencePoint_mem_closure (p1Node_mem a)

private theorem vertex_of_mem_closure {i j : I} {a : Fin 4}
    (h : v(i, a) ∈ closure K(j)) : ∃ k, v(j, k) = v(i, a) := by
  by_cases he : i = j
  · subst j
    exact ⟨a, rfl⟩
  obtain ⟨s, t, hst, hvertices⟩ := M.shared_faces i j
  have ha : v(i, a) ∈ F(i, s) := hst ▸ (show v(i, a) ∈ closure K(i) ∩ closure K(j)
    from ⟨vertex_mem_closure M i a, h⟩)
  have hb : v(i, a) ∈ (fun k => v(i, k)) '' (s : Set (Fin 4)) :=
    mem_image_of_mem _ ((vertex_mem_face_iff M i s a).1 ha)
  rw [hvertices] at hb
  obtain ⟨k, _, hk⟩ := hb
  exact ⟨k, hk⟩

private theorem bary_succ (i : I) (x : V) (k : Fin 3) :
    b(i, k.succ) x = (M.linear i).symm (x - M.origin i) k := by
  simp [stokesTetrahedronPhysicalBarycentric, bary]

private theorem bary_zero (i : I) (x : V) :
    b(i, 0) x = 1 - ((M.linear i).symm (x - M.origin i) 0 +
      (M.linear i).symm (x - M.origin i) 1 + (M.linear i).symm (x - M.origin i) 2) := by
  simp [stokesTetrahedronPhysicalBarycentric, bary, Fin.sum_univ_three]

private theorem bary_continuous (i : I) (a : Fin 4) : Continuous (b(i, a)) := by
  have h : Continuous (fun x : V => (M.linear i).symm (x - M.origin i)) :=
    (M.linear i).symm.continuous.comp (continuous_id.sub continuous_const)
  have hc (k : Fin 3) : Continuous (fun x : V => (M.linear i).symm (x - M.origin i) k) :=
    (EuclideanSpace.proj k).continuous.comp h
  refine Fin.cases ?_ (fun k => ?_) a
  · have he : b(i, 0) = _ := funext (bary_zero M i)
    rw [he]
    exact continuous_const.sub (((hc 0).add (hc 1)).add (hc 2))
  · have he : b(i, k.succ) = _ := funext (fun x => bary_succ M i x k)
    rw [he]
    exact hc k

/-- Membership in the physical closed cell is equivalent to nonnegative
physical barycentric coordinates. -/
theorem stokesTetrahedron_mem_closure_iff_bary_nonneg (i : I) (x : V) :
    x ∈ closure K(i) ↔ ∀ k : Fin 4, 0 ≤ b(i, k) x := by
  change x ∈ closure (poissonAffineTetrahedron (M.linear i) (M.origin i) : Set V) ↔ _
  rw [mem_poissonAffineTetrahedron_closure, mem_closure_referenceTetrahedron_iff]
  constructor
  · rintro ⟨h, hs⟩ k
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [bary_zero]
      exact sub_nonneg.2 hs
    · simpa only [bary_succ] using h j
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · simpa only [bary_succ] using h j.succ
    · have hz := h 0
      rw [bary_zero] at hz
      exact sub_nonneg.1 hz

private theorem mem_cell_iff_bary_pos (i : I) (x : V) :
    x ∈ K(i) ↔ ∀ k : Fin 4, 0 < b(i, k) x := by
  have he : x ∈ K(i) ↔ (M.linear i).symm (x - M.origin i) ∈ Kref := by
    change (M.linear i).symm x + -(M.linear i).symm (M.origin i) ∈ Kref ↔ _
    rw [map_sub, sub_eq_add_neg]
  rw [he, mem_referenceTetrahedron]
  constructor
  · rintro ⟨h, hs⟩ k
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [bary_zero]
      exact sub_pos.2 hs
    · simpa only [bary_succ] using h j
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · simpa only [bary_succ] using h j.succ
    · have hz := h 0
      rw [bary_zero] at hz
      exact sub_pos.1 hz

private theorem face_closed (i : I) (s : Finset (Fin 4)) : IsClosed (F(i, s)) := by
  have he : F(i, s) = closure K(i) ∩ ⋂ k : {k : Fin 4 // k ∉ s}, {x | b(i, k.val) x = 0} := by
    ext x
    exact ⟨fun h => ⟨(stokesTetrahedron_mem_closure_iff_bary_nonneg M i x).2 h.1,
      mem_iInter.2 (fun k => h.2 k.val k.property)⟩,
      fun h => ⟨(stokesTetrahedron_mem_closure_iff_bary_nonneg M i x).1 h.1,
        fun k hk => mem_iInter.1 h.2 ⟨k, hk⟩⟩⟩
  rw [he]
  exact isClosed_closure.inter (isClosed_iInter fun k =>
    isClosed_eq (bary_continuous M i k) continuous_const)

private theorem barycentric_reconstruction (i : I) (x : V) :
    ∑ k : Fin 4, b(i, k) x • v(i, k) = x := by
  let y := (M.linear i).symm (x - M.origin i)
  have href : (∑ k : Fin 4, b(i, k) x • (WithLp.toLp 2 (p1Node k) : V)) = y := by
    ext j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, p1Node, point,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true, bary_succ, y]
  simp_rw [poissonTetrahedronVertex, smul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, show (∑ k : Fin 4, b(i, k) x) = 1 from sum_bary _,
    one_smul]
  simp_rw [← map_smul, ← map_sum, href, y, ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]

private theorem face_subset_affineSpan (i : I) (s : Finset (Fin 4)) :
    F(i, s) ⊆ (affineSpan ℝ ((fun k => v(i, k)) '' (s : Set (Fin 4))) : Set V) := by
  intro x hx
  have hsum : ∑ k : Fin 4, b(i, k) x = 1 := sum_bary _
  have he := affineCombination_mem_affineSpan_image hsum
    (fun k _ hk => hx.2 k hk) (fun k => v(i, k))
  rwa [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    barycentric_reconstruction M i x] at he

private abbrev LowFace := I × {s : Finset (Fin 4) // s.card ≤ 2}

private def lowPoints (p : LowFace (I := I)) : Finset V := by
  classical
  exact p.2.val.image (fun k => v(p.1, k))

private def lowSkeleton : Set V :=
  ⋃ p : LowFace (I := I), (affineSpan ℝ (lowPoints M p : Set V) : Set V)

private theorem affineSpan_ne_top_of_card_le_three (s : Finset V) (hs : s.card ≤ 3) :
    affineSpan ℝ (s : Set V) ≠ ⊤ := by
  have h : (s : Set V).encard ≤ Module.finrank ℝ V := by
    rw [Set.encard_coe_eq_coe_finsetCard, finrank_euclideanSpace_fin]
    exact_mod_cast hs
  simpa only [Set.image_id] using
    affineSpan_image_ne_top_of_encard_le_finrank ℝ s.finite_toSet h (id : V → V)

private theorem lowPoints_card_le (p : LowFace (I := I)) : (lowPoints M p).card ≤ 2 :=
  Finset.card_image_le.trans p.2.property

private theorem face_subset_skeleton (i : I) (s : Finset (Fin 4)) (hs : s.card ≤ 2) :
    F(i, s) ⊆ lowSkeleton M := by
  intro x hx
  apply mem_iUnion.2
  refine ⟨(i, ⟨s, hs⟩), ?_⟩
  simpa only [lowPoints, Finset.coe_image] using face_subset_affineSpan M i s hx

private theorem closure_eq_cell_or_openFacet (i : I) {x : V} (hx : x ∈ closure K(i))
    (hoff : x ∉ lowSkeleton M) : x ∈ K(i) ∨ ∃ r, x ∈ openF(i, r) := by
  classical
  by_cases h : x ∈ K(i)
  · exact Or.inl h
  right
  let s := (Finset.univ : Finset (Fin 4)).filter (fun j => 0 < b(i, j) x)
  have hface : x ∈ F(i, s) :=
    ⟨(stokesTetrahedron_mem_closure_iff_bary_nonneg M i x).1 hx, fun k hk => le_antisymm
      (not_lt.1 (fun hp => hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)))
      ((stokesTetrahedron_mem_closure_iff_bary_nonneg M i x).1 hx k)⟩
  have hcard : 2 < s.card :=
    lt_of_not_ge (fun hs => hoff (face_subset_skeleton M i s hs hface))
  obtain ⟨r, hr⟩ := not_forall.1 (mt (mem_cell_iff_bary_pos M i x).2 h)
  have her : s = facet r := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => Finset.mem_erase.2
      ⟨fun he => hr (he ▸ (Finset.mem_filter.1 hk).2), Finset.mem_univ _⟩) ?_
    simpa [Finset.card_erase_of_mem (Finset.mem_univ r)] using Nat.succ_le_of_lt hcard
  refine ⟨r, ⟨her ▸ hface, fun k hk => ?_⟩⟩
  have hk' : k ∈ s := her.symm ▸ Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩
  exact (Finset.mem_filter.1 hk').2

variable [Finite I]

private theorem lowSkeleton_null : volume (lowSkeleton M) = 0 :=
  measure_iUnion_null fun p => Measure.addHaar_affineSubspace volume _
    (affineSpan_ne_top_of_card_le_three _ ((lowPoints_card_le M p).trans (by decide)))

private theorem open_nonempty_sdiff_null {U Z : Set V} (hU : IsOpen U) (hne : U.Nonempty)
    (hZ : volume Z = 0) : (U \ Z).Nonempty := by
  by_contra h
  apply hU.measure_ne_zero volume hne
  exact measure_mono_null (fun x hx => by by_contra hz; exact h ⟨x, hx, hz⟩) hZ

private theorem punctured_starShaped_isPreconnected {U : Set V}
    {c : V} {ρ : ℝ} (hρ : 0 < ρ) (hstar : ∀ w ∈ ball c ρ, StarConvex ℝ w U) :
    IsPreconnected (U \ lowSkeleton M) := by
  classical
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let P (a : V) (p : LowFace (I := I)) : AffineSubspace ℝ V :=
    affineSpan ℝ (insert a (lowPoints M p) : Finset V)
  have hP (a : V) : volume (⋃ p, (P a p : Set V)) = 0 := by
    apply measure_iUnion_null
    intro p
    exact Measure.addHaar_affineSubspace volume _
      (affineSpan_ne_top_of_card_le_three _ ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (lowPoints_card_le M p) 1)))
  obtain ⟨w, hw, havoid⟩ := open_nonempty_sdiff_null isOpen_ball (nonempty_ball.2 hρ)
    (measure_union_null (hP x) (hP y))
  have hseg (a : V) (ha : a ∈ U \ lowSkeleton M)
      (hpa : w ∉ ⋃ p, (P a p : Set V)) : segment ℝ a w ⊆ U \ lowSkeleton M := by
    intro t ht
    refine ⟨(hstar w hw).segment_subset ha.1 (segment_symm ℝ a w ▸ ht), ?_⟩
    intro hl
    obtain ⟨p, hp⟩ := mem_iUnion.1 hl
    have haP : a ∈ P a p := subset_affineSpan ℝ _ (by simp)
    have htP : t ∈ P a p :=
      affineSpan_mono ℝ (by simp) hp
    have hat : a ≠ t := fun he => ha.2 (he.symm ▸ hl)
    exact hpa (mem_iUnion.2 ⟨p, AffineSubspace.right_mem_of_wbtw
      (mem_segment_iff_wbtw.1 ht) haP htP hat⟩)
  refine ⟨segment ℝ x w ∪ segment ℝ y w,
    union_subset (hseg x hx (fun h => havoid (Or.inl h)))
      (hseg y hy (fun h => havoid (Or.inr h))),
    Or.inl (left_mem_segment ℝ _ _), Or.inr (left_mem_segment ℝ _ _), ?_⟩
  exact IsPreconnected.union' ⟨w, right_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
    ((show Convex ℝ (segment ℝ x w) from convex_segment _ _).isPreconnected)
    ((show Convex ℝ (segment ℝ y w) from convex_segment _ _).isPreconnected)

private theorem exists_ball_near_vertex (z : V) :
    ∃ ε > 0, ∀ ⦃x : V⦄, x ∈ ball z ε →
      (∀ i, x ∈ closure K(i) → z ∈ closure K(i)) ∧
      (∀ i r, x ∈ F(i, facet r) → z ∈ F(i, facet r)) := by
  let C := {i : I // z ∉ closure K(i)}
  let T := {p : I × Fin 4 // z ∉ F(p.1, facet p.2)}
  let B := (⋃ i : C, closure K(i.val)) ∪ (⋃ p : T, F(p.val.1, facet p.val.2))
  have hb : IsClosed B := (isClosed_iUnion_of_finite fun _ => isClosed_closure).union
    (isClosed_iUnion_of_finite fun p => face_closed M p.val.1 _)
  have hz : z ∉ B := by
    rintro (h | h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact i.property hi
    · obtain ⟨p, hp⟩ := mem_iUnion.1 h
      exact p.property hp
  obtain ⟨ε, hε, hnear⟩ := Metric.isOpen_iff.1 hb.isOpen_compl z hz
  refine ⟨ε, hε, fun x hx => ⟨fun i hi => ?_, fun i r hr => ?_⟩⟩
  · by_contra hn
    exact hnear hx (Or.inl (mem_iUnion.2 ⟨⟨i, hn⟩, hi⟩))
  · by_contra hn
    exact hnear hx (Or.inr (mem_iUnion.2 ⟨⟨(i, r), hn⟩, hr⟩))

private theorem exists_near_cell_off_skeleton {z : V} {i : I} (hz : z ∈ closure K(i))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ x, x ∈ K(i) ∧ x ∈ ball z δ ∧ x ∉ lowSkeleton M := by
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hz δ hδ
  obtain ⟨x, hx, hout⟩ := open_nonempty_sdiff_null
    ((M.partition.cell i).isOpen.inter isOpen_ball)
    ⟨y, hy, mem_ball'.2 hd⟩ (lowSkeleton_null M)
  exact ⟨x, hx.1, hx.2, hout⟩

private theorem adjacent_of_contact_off_skeleton {z x : V}
    {i j : StokesTetrahedronVertexStar M z} (hne : i ≠ j)
    (hxi : x ∈ closure K(i.val)) (hxj : x ∈ closure K(j.val))
    (hΩ : x ∈ (Ω : Set V)) (hoff : x ∉ lowSkeleton M) :
    (stokesTetrahedronVertexStarGraph M z).Adj i j := by
  have hij : i.val ≠ j.val := fun h => hne (Subtype.ext h)
  have hn : x ∉ K(i.val) :=
    closure_minimal (M.partition.cell_disjoint hij.symm).subset_compl_right
      (M.partition.cell i.val).isOpen.isClosed_compl hxj
  obtain ⟨r, hx⟩ := (closure_eq_cell_or_openFacet M i.val hxi hoff).resolve_left hn
  obtain ⟨F, hl, hs⟩ := StokesTetrahedronInteriorFace.exists_of_openFace_intersects M i.val r
    ⟨x, hx, hΩ⟩
  have hright : F.right = j.val := by
    by_contra hnr
    have hleft : j.val ≠ F.left := hl.symm ▸ hij.symm
    exact Set.disjoint_left.1 (F.only_incident j.val hleft (Ne.symm hnr))
      (by simpa only [hl, hs] using hx) hxj
  exact ⟨F, Or.inl ⟨hl, hright⟩⟩

private theorem connected_stars_of_local_windows
    (hconn : ∀ (z : V) (_i : StokesTetrahedronVertexStar M z)
      (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∃ U : Set V, IsPreconnected (U \ lowSkeleton M) ∧
        (Ω : Set V) ∩ ball z δ ⊆ U ∧ U ⊆ (Ω : Set V) ∩ ball z ε) :
    StokesTetrahedronConnectedVertexStars M := by
  classical
  intro z i j
  obtain ⟨ε, hε, hnear⟩ := exists_ball_near_vertex M z
  obtain ⟨δ, hδ, U, hpre, hsmall, hlarge⟩ := hconn z i ε hε
  by_contra hn
  let A (k : StokesTetrahedronVertexStar M z) :=
    (stokesTetrahedronVertexStarGraph M z).Reachable i k
  let S := ⋃ k : {k // A k}, closure K(k.val.val)
  let T := ⋃ k : {k // ¬ A k}, closure K(k.val.val)
  have hcover : U \ lowSkeleton M ⊆ S ∪ T := by
    intro x hx
    have hcl : x ∈ closure (Ω : Set V) := subset_closure (hlarge hx.1).1
    rw [M.partition.closure_eq] at hcl
    obtain ⟨k, hk⟩ := mem_iUnion.1 hcl
    have hz := (hnear (hlarge hx.1).2).1 k hk
    obtain ⟨a, ha⟩ := i.property
    let v : StokesTetrahedronVertexStar M z :=
      ⟨k, by rw [← ha]; exact vertex_of_mem_closure M (ha.symm ▸ hz)⟩
    by_cases h : A v
    · exact Or.inl (mem_iUnion.2 ⟨⟨v, h⟩, hk⟩)
    · exact Or.inr (mem_iUnion.2 ⟨⟨v, h⟩, hk⟩)
  have hsep : (U \ lowSkeleton M) ∩ (S ∩ T) = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    rintro x ⟨hx, hS, hT⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hS
    obtain ⟨l, hl⟩ := mem_iUnion.1 hT
    have hkl : k.val ≠ l.val := fun h => l.property (h ▸ k.property)
    exact l.property (k.property.trans (adjacent_of_contact_off_skeleton M hkl hk hl
      (hlarge hx.1).1 hx.2).reachable)
  have hS : IsClosed S := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hT : IsClosed T := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hpoint (k : StokesTetrahedronVertexStar M z) :
      ∃ x, x ∈ U \ lowSkeleton M ∧ x ∈ closure K(k.val) := by
    obtain ⟨a, ha⟩ := k.property
    obtain ⟨x, hx, hball, hoff⟩ := exists_near_cell_off_skeleton M
      (ha ▸ vertex_mem_closure M k.val a) hδ
    exact ⟨x, ⟨hsmall ⟨M.cell_le k.val hx, hball⟩, hoff⟩, subset_closure hx⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre S T hS hT hcover hsep with h | h
  · obtain ⟨x, hx, hxj⟩ := hpoint j
    exact eq_empty_iff_forall_notMem.1 hsep x ⟨hx, h hx, mem_iUnion.2 ⟨⟨j, hn⟩, hxj⟩⟩
  · obtain ⟨x, hx, hxi⟩ := hpoint i
    exact eq_empty_iff_forall_notMem.1 hsep x
      ⟨hx, mem_iUnion.2 ⟨⟨i, SimpleGraph.Reachable.refl i⟩, hxi⟩, h hx⟩

/-- On a finite conforming tetrahedral mesh of a Lipschitz domain, every
physical vertex star is connected along whole interior facets. -/
theorem stokesTetrahedronConnectedVertexStars_of_isLipschitzDomain
    (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V)) : StokesTetrahedronConnectedVertexStars M := by
  apply connected_stars_of_local_windows M
  intro z i ε hε
  by_cases hz : z ∈ (Ω : Set V)
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen z hz
    let t := min r ε
    have ht : 0 < t := lt_min hr hε
    have hsub : ball z t ⊆ (Ω : Set V) := (ball_subset_ball (min_le_left _ _)).trans hball
    refine ⟨t, ht, ball z t, punctured_starShaped_isPreconnected M ht
      (fun w hw => (convex_ball z t).starConvex hw), inter_subset_right, ?_⟩
    exact subset_inter hsub (ball_subset_ball (min_le_right _ _))
  · obtain ⟨a, ha⟩ := i.property
    have hzK : z ∈ closure K(i.val) := by
      simpa only [ha] using vertex_mem_closure M i.val a
    have hzF : z ∈ frontier (Ω : Set V) := by
      rw [Ω.isOpen.frontier_eq]
      exact ⟨closure_mono (M.cell_le i.val) hzK, hz⟩
    obtain ⟨r, hr, hgraph⟩ := hΩ.isBoundaryOfClass z hzF
    obtain ⟨U, hU, hzU, hlarge, c, ρ, hρ, _, hs⟩ :=
      hgraph.exists_starShaped_neighborhood_subset_ball Ω.isOpen hzF hr hε
    obtain ⟨δ, hδ, hsmall⟩ := Metric.isOpen_iff.1 hU z hzU
    exact ⟨δ, hδ, (Ω : Set V) ∩ U, punctured_starShaped_isPreconnected M hρ hs,
      inter_subset_inter_right _ hsmall, inter_subset_inter_right _ hlarge⟩

/-- Each physical boundary vertex of a regular-open fitted domain belongs
to an exterior whole facet of a cell in its vertex star. -/
theorem stokesTetrahedron_exists_exteriorFacet_at_vertex
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) {z : V}
    (i : StokesTetrahedronVertexStar M z) (hz : z ∈ frontier (Ω : Set V)) :
    ∃ (j : StokesTetrahedronVertexStar M z) (r : Fin 4),
      z ∈ F(j.val, facet r) ∧ openF(j.val, r) ⊆ frontier (Ω : Set V) := by
  obtain ⟨ε, hε, hnear⟩ := exists_ball_near_vertex M z
  obtain ⟨a, ha⟩ := i.property
  obtain ⟨x, hxi, hxb, hxs⟩ := exists_near_cell_off_skeleton M
    (ha ▸ vertex_mem_closure M i.val a) hε
  have hzout : z ∉ (Ω : Set V) := (Ω.isOpen.frontier_eq ▸ hz).2
  have hout : (ball z ε ∩ (closure (Ω : Set V))ᶜ).Nonempty := by
    by_contra hn
    apply hzout
    rw [← hreg]
    refine mem_interior.2 ⟨ball z ε, ?_, isOpen_ball, mem_ball_self hε⟩
    intro y hy
    by_contra hny
    exact hn ⟨y, hy, hny⟩
  obtain ⟨y, hy, hys⟩ := open_nonempty_sdiff_null
    (isOpen_ball.inter isClosed_closure.isOpen_compl) hout (lowSkeleton_null M)
  have hpre := punctured_starShaped_isPreconnected M hε
    (fun w hw => (convex_ball z ε).starConvex hw)
  obtain ⟨w, hw, hwf⟩ : ∃ w ∈ ball z ε \ lowSkeleton M, w ∈ frontier (Ω : Set V) := by
    by_contra! hn
    let A := closure (Ω : Set V)
    let B := (Ω : Set V)ᶜ
    have hcov : ball z ε \ lowSkeleton M ⊆ A ∪ B := by
      intro t _
      by_cases ht : t ∈ (Ω : Set V)
      · exact Or.inl (subset_closure ht)
      · exact Or.inr ht
    have hsep : (ball z ε \ lowSkeleton M) ∩ (A ∩ B) = ∅ := by
      exact eq_empty_iff_forall_notMem.2 fun t ht => hn t ht.1 (Ω.isOpen.frontier_eq ▸ ht.2)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre A B isClosed_closure
      Ω.isOpen.isClosed_compl hcov hsep with h | h
    · exact hy.2 (h ⟨hy.1, hys⟩)
    · exact h ⟨hxb, hxs⟩ (M.cell_le i.val hxi)
  have hcl : w ∈ closure (Ω : Set V) := frontier_subset_closure hwf
  rw [M.partition.closure_eq] at hcl
  obtain ⟨j, hj⟩ := mem_iUnion.1 hcl
  have hwout : w ∉ (Ω : Set V) := (Ω.isOpen.frontier_eq ▸ hwf).2
  obtain ⟨r, hr⟩ := (closure_eq_cell_or_openFacet M j hj hw.2).resolve_left
    (fun hh => hwout (M.cell_le j hh))
  have hf : z ∈ F(j, facet r) := (hnear hw.1).2 j r hr.1
  let j' : StokesTetrahedronVertexStar M z :=
    ⟨j, by rw [← ha]; exact vertex_of_mem_closure M (ha.symm ▸ (hnear hw.1).1 j hj)⟩
  refine ⟨j', r, hf, fun t ht => ?_⟩
  rw [Ω.isOpen.frontier_eq]
  refine ⟨closure_mono (M.cell_le j) (stokesTetrahedronOpenFace_subset_closure M j r ht), ?_⟩
  intro hΩ
  obtain ⟨F, hl, hs⟩ := StokesTetrahedronInteriorFace.exists_of_openFace_intersects M j r
    ⟨t, ht, hΩ⟩
  exact hwout (F.interior (by simpa only [hl, hs] using hr))

end
end ElmanSilvesterWathen.Chapter03
