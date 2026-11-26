/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralP2StarCoarseTransfer

/-!
# Gauss–Green flux rows on the tetrahedral mesh

For the face-bubble enrichment in §3.3.4 of [elman2014finite], the coarse
divergence transfer uses one oriented flux on each physical interior facet.
The two chart measures agree and the outward normals oppose. Every uncovered
facet has relative interior in the domain frontier when the family covers all
interior slots, so its contribution vanishes for smooth zero-boundary fields.
Indexing by the distinct physical relative-open interior facets gives a
covering family on every finite mesh satisfying the face-to-face geometry.

## Main results

* `ElmanSilvesterWathen.Chapter03.StokesTetrahedronFacetFamily.cellFluxBalance_smooth`
  assembles the physical cell moments from the signed smooth facet fluxes.
* `ElmanSilvesterWathen.Chapter03.StokesTetrahedronFacetFamily.cellFluxBalance_of_coversInterior`
  proves the weak mesh rows using the bounded physical trace and smooth density.
* `ElmanSilvesterWathen.Chapter03.stokesTetrahedronInteriorFacetFamily_coversInterior`
  gives the covering family on a finite physical mesh.

## Not formalized

* §3.3.4. The weak rows use a bounded trace into physical facet $L^2$
  agreeing with smooth restriction. See `Chapter03.TetrahedralP2StarFacetTrace`
  for the physical trace construction. Uniform interpolation residual bounds
  for the coarse transfer remain open.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3

variable {Ω : Opens V} {I E : Type*} {M : PoissonTetrahedralMesh Ω I}

local notation "U₀" => stokesZeroBoundaryVelocity Ω
local notation "n(" i ", " r ")" => stokesTetrahedronFaceOutwardNormal M i r
local notation "μ(" i ", " r ")" => stokesTetrahedronFaceMeasure M i r
local notation "openFace(" i ", " r ")" => stokesTetrahedronOpenFace M i r

namespace StokesTetrahedronInteriorFace

variable (F : StokesTetrahedronInteriorFace M)

/-- The two sides use the same measure and opposite outward normals. -/
theorem faceMeasure_eq_and_normal_eq_neg :
    μ(F.right, F.rightOpposite) = F.surfaceMeasure ∧
      n(F.right, F.rightOpposite) = -n(F.left, F.leftOpposite) :=
  ⟨F.faceMeasure_eq, F.outwardNormal_eq_neg⟩

private theorem openFace_cellFacet_eq_left {i : I} (hi : F.Incident i) :
    openFace(i, F.cellFacet i) = openFace(F.left, F.leftOpposite) := by
  classical
  rcases hi with rfl | rfl
  · simp [cellFacet]
  · simpa only [cellFacet, F.distinct.symm, ite_false] using F.openFace_eq.symm

/-- On an incident cell, the local outward integral is the signed integral
with the physical measure and orientation of the shared facet. -/
theorem integral_outward_eq_signed (g : V → V) {i : I} (hi : F.Incident i) :
    (∫ x, ⟪n(i, F.cellFacet i), g x⟫_ℝ ∂μ(i, F.cellFacet i)) =
      F.incidenceSign i * (∫ x, ⟪n(F.left, F.leftOpposite), g x⟫_ℝ ∂F.surfaceMeasure) := by
  classical
  rcases hi with rfl | rfl
  · simp [cellFacet, incidenceSign, surfaceMeasure]
  · obtain ⟨hμ, hn⟩ := F.faceMeasure_eq_and_normal_eq_neg
    simp only [cellFacet, incidenceSign, F.distinct.symm, ite_false, ite_true, hμ, hn,
      inner_neg_left, integral_neg, neg_one_mul]

end StokesTetrahedronInteriorFace

namespace StokesTetrahedronFacetFamily

variable (G : StokesTetrahedronFacetFamily M E)

/-- A facet family covers the mesh interior if it contains a facet incident to
every local slot whose relative interior meets the open domain. -/
def CoversInterior : Prop :=
  ∀ (i : I) (r : Fin 4), (openFace(i, r) ∩ (Ω : Set V)).Nonempty →
    ∃ e : E, (G.face e).Incident i ∧ (G.face e).cellFacet i = r

/-- An uncovered local slot belongs to the exterior frontier, since its
relative interior lies in the closed domain and cannot meet the open domain. -/
theorem openFace_subset_frontier_of_uncovered (hG : G.CoversInterior)
    {i : I} {r : Fin 4} (hr : ¬ ∃ e : E, (G.face e).Incident i ∧ (G.face e).cellFacet i = r) :
    openFace(i, r) ⊆ frontier (Ω : Set V) := by
  intro x hx
  rw [Ω.isOpen.frontier_eq]
  exact ⟨closure_mono (M.cell_le i) (stokesTetrahedronOpenFace_subset_closure M i r hx),
    fun hΩ => hr (hG i r ⟨x, hx, hΩ⟩)⟩

variable [Fintype E] [Finite I]

/-- The physical Gauss–Green row on any tetrahedron for a smooth representative
whose vector field vanishes on the domain frontier. Each interior facet uses
one common physical integral and contributes with the sign of the cell's
outward orientation. -/
theorem cellFluxBalance_of_smooth_zeroOn_frontier (hG : G.CoversInterior)
    (u : StokesVelocity Ω) (g : Fin 3 → V → ℝ)
    (hg : ∀ k, ContDiff ℝ 1 (g k))
    (hrep : ∀ k, fn (u k) =ᵐ[volume.restrict (Ω : Set V)] g k)
    (hzero : ∀ k, EqOn (g k) 0 (frontier (Ω : Set V))) (i : I) :
    stokesTetrahedronCellDivergenceMoments M u i =
      ∑ e : E, (G.face e).incidenceSign i *
        (∫ x, ⟪n((G.face e).left, (G.face e).leftOpposite), WithLp.toLp 2 (fun k => g k x)⟫_ℝ
          ∂(G.face e).surfaceMeasure) := by
  classical
  let v : V → V := fun x => WithLp.toLp 2 (fun k => g k x)
  let slot (e : E) := (G.face e).cellFacet i
  let f (r : Fin 4) := ∫ x, ⟪n(i, r), v x⟫_ℝ ∂μ(i, r)
  let b (e : E) := (G.face e).incidenceSign i *
    (∫ x, ⟪n((G.face e).left, (G.face e).leftOpposite), v x⟫_ℝ ∂(G.face e).surfaceMeasure)
  let s := G.incident i
  change stokesTetrahedronCellDivergenceMoments M u i = ∑ e : E, b e
  rw [stokesTetrahedronCellDivergenceMoments_apply,
    stokesTetrahedron_integral_divergence_eq_facetFlux_of_smooth_cell i u g hg
      (fun k => ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl) (hrep k))]
  change (∑ r : Fin 4, f r) = ∑ e : E, b e
  calc
    (∑ r : Fin 4, f r) = ∑ r ∈ s.image slot, f r := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      have huncovered : ¬ ∃ e : E, (G.face e).Incident i ∧ (G.face e).cellFacet i = r := by
        rintro ⟨e, he, hs⟩
        exact hr (Finset.mem_image.2 ⟨e, (G.mem_incident_iff i e).2 he, hs⟩)
      have hfrontier := G.openFace_subset_frontier_of_uncovered hG huncovered
      have hae : ∀ᵐ x ∂μ(i, r), x ∈ openFace(i, r) :=
        ae_iff.2 (stokesTetrahedronFaceMeasure_compl_openFace M i r)
      apply integral_eq_zero_of_ae
      filter_upwards [hae] with x hx
      have hv : v x = 0 := by
        ext k
        exact hzero k (hfrontier hx)
      simp [hv]
    _ = ∑ e ∈ s, f (slot e) := by
      apply Finset.sum_image
      intro e he e' he' hslot
      exact G.slot_injective i ((G.mem_incident_iff i e).1 he)
        ((G.mem_incident_iff i e').1 he') hslot
    _ = ∑ e ∈ s, b e := by
      exact Finset.sum_congr rfl fun e he =>
        (G.face e).integral_outward_eq_signed v ((G.mem_incident_iff i e).1 he)
    _ = ∑ e : E, b e := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      have hleft : i ≠ (G.face e).left := fun h => he ((G.mem_incident_iff i e).2 (Or.inl h))
      have hright : i ≠ (G.face e).right := fun h => he ((G.mem_incident_iff i e).2 (Or.inr h))
      simp [b, StokesTetrahedronInteriorFace.incidenceSign, hleft, hright]

/-- The assembled row on the smooth compactly supported representatives used
by homogeneous Sobolev density. -/
theorem cellFluxBalance_smooth (hG : G.CoversInterior) (u : U₀) (φ : Fin 3 → 𝓓(Ω, ℝ))
    (hφ : ∀ k, fn (u.val k) =ᵐ[volume.restrict (Ω : Set V)] φ k) (i : I) :
    stokesTetrahedronCellDivergenceMoments M u.val i =
      ∑ e : E, (G.face e).incidenceSign i *
        (∫ x, ⟪n((G.face e).left, (G.face e).leftOpposite), WithLp.toLp 2 (fun k => φ k x)⟫_ℝ
          ∂(G.face e).surfaceMeasure) := by
  apply G.cellFluxBalance_of_smooth_zeroOn_frontier hG u.val (fun k => φ k)
    (fun k => (φ k).contDiff.of_le (by simp)) hφ _ i
  intro k x hx
  by_contra hn
  have ht : x ∈ tsupport (φ k : V → ℝ) :=
    subset_tsupport (φ k : V → ℝ) (Function.mem_support.2 hn)
  exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Ω.isOpen) hx
    ((φ k).tsupport_subset ht)

/-- With bounded physical traces agreeing with the smooth restrictions, the
assembled physical Gauss–Green rows hold on the entire homogeneous space. -/
theorem cellFluxBalance_of_coversInterior (hG : G.CoversInterior)
    (tr : StokesTetrahedronInteriorTrace G) : G.CellFluxBalance tr :=
  G.cellFluxBalance_of_smooth tr (G.cellFluxBalance_smooth hG)

/-- Testing the cell rows by arbitrary cell weights gives the difference of
the two cell weights on each physical interior facet. -/
theorem CellFluxBalance.sum_cellMoments_eq_pressureJumps [Fintype I]
    {tr : StokesTetrahedronInteriorTrace G} (h : G.CellFluxBalance tr)
    (u : U₀) (c : I → ℝ) :
    (∑ i, c i * stokesTetrahedronCellDivergenceMoments M u.val i) =
      ∑ e : E, (c (G.face e).left - c (G.face e).right) *
        (G.face e).normalFlux (tr.trace e u) := by
  classical
  simp_rw [h u, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  have he (i : I) : c i * (G.face e).incidenceSign i =
      (if i = (G.face e).left then c (G.face e).left else 0) -
        (if i = (G.face e).right then c (G.face e).right else 0) := by
    by_cases hleft : i = (G.face e).left
    · subst i
      simp [StokesTetrahedronInteriorFace.incidenceSign, (G.face e).distinct]
    · by_cases hright : i = (G.face e).right
      · subst i
        simp [StokesTetrahedronInteriorFace.incidenceSign, (G.face e).distinct.symm]
      · simp [StokesTetrahedronInteriorFace.incidenceSign, hleft, hright]
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  simp

end StokesTetrahedronFacetFamily

/-- The actual relative-open facets of the mesh that meet the domain.
The index is a physical set, so the two cell charts give a single index. -/
def StokesTetrahedronInteriorFacetSet (M : PoissonTetrahedralMesh Ω I) :=
  {S : Set V // ∃ (i : I) (r : Fin 4),
    stokesTetrahedronOpenFace M i r = S ∧
      (stokesTetrahedronOpenFace M i r ∩ (Ω : Set V)).Nonempty}

instance [Finite I] : Finite (StokesTetrahedronInteriorFacetSet M) := by
  let Slots := {a : I × Fin 4 // (openFace(a.1, a.2) ∩ (Ω : Set V)).Nonempty}
  let f (a : Slots) : StokesTetrahedronInteriorFacetSet M :=
    ⟨openFace(a.val.1, a.val.2), a.val.1, a.val.2, rfl, a.property⟩
  apply Finite.of_surjective f
  intro S
  obtain ⟨i, r, hr, hi⟩ := S.property
  exact ⟨⟨(i, r), hi⟩, Subtype.ext hr⟩

instance [Finite I] : Fintype (StokesTetrahedronInteriorFacetSet M) :=
  Fintype.ofFinite _

private theorem exists_interiorFace_of_facetSet [Finite I]
    (S : StokesTetrahedronInteriorFacetSet M) :
    ∃ F : StokesTetrahedronInteriorFace M, openFace(F.left, F.leftOpposite) = S.val := by
  obtain ⟨i, r, hre, hi⟩ := S.property
  obtain ⟨F, hleft, hslot⟩ := StokesTetrahedronInteriorFace.exists_of_openFace_intersects M i r hi
  exact ⟨F, by rw [hleft, hslot, hre]⟩

/-- The facet family indexed once by each distinct physical relative-open
facet meeting the domain, with a choice of one of its two orientations. -/
def stokesTetrahedronInteriorFacetFamily [Finite I] (M : PoissonTetrahedralMesh Ω I) :
    StokesTetrahedronFacetFamily M (StokesTetrahedronInteriorFacetSet M) where
  face S := (exists_interiorFace_of_facetSet S).choose
  slot_injective := by
    intro i S hS T hT he
    let F := (exists_interiorFace_of_facetSet S).choose
    let F' := (exists_interiorFace_of_facetSet T).choose
    apply Subtype.ext
    calc
      S.val = stokesTetrahedronOpenFace M F.left F.leftOpposite :=
        (exists_interiorFace_of_facetSet S).choose_spec.symm
      _ = stokesTetrahedronOpenFace M i (F.cellFacet i) := (F.openFace_cellFacet_eq_left hS).symm
      _ = stokesTetrahedronOpenFace M i (F'.cellFacet i) :=
        congrArg (stokesTetrahedronOpenFace M i) he
      _ = stokesTetrahedronOpenFace M F'.left F'.leftOpposite := F'.openFace_cellFacet_eq_left hT
      _ = T.val := (exists_interiorFace_of_facetSet T).choose_spec

/-- The canonical index by physical facets covers every interior local slot. -/
theorem stokesTetrahedronInteriorFacetFamily_coversInterior [Finite I] :
    (stokesTetrahedronInteriorFacetFamily M).CoversInterior := by
  intro i r hinter
  let S : StokesTetrahedronInteriorFacetSet M := ⟨openFace(i, r), i, r, rfl, hinter⟩
  let F := (stokesTetrahedronInteriorFacetFamily M).face S
  have hset : openFace(F.left, F.leftOpposite) = openFace(i, r) :=
    (exists_interiorFace_of_facetSet S).choose_spec
  obtain ⟨x, hx, _⟩ := hinter
  have hi : F.Incident i := by
    by_contra hn
    have h := not_or.mp hn
    exact Set.disjoint_left.1 (F.only_incident i h.1 h.2) (hset.symm ▸ hx)
      (stokesTetrahedronOpenFace_subset_closure M i r hx)
  refine ⟨S, hi, ?_⟩
  change F.cellFacet i = r
  by_contra hn
  have he := (F.openFace_cellFacet_eq_left hi).trans hset
  exact Set.disjoint_left.1 (stokesTetrahedronOpenFace_disjoint M i hn) (he.symm ▸ hx) hx

/-- The classical signed Gauss–Green rows over all actual physical
interior facets on the smooth compactly supported class. -/
theorem stokesTetrahedronCellFluxBalance_smooth [Finite I] (u : U₀) (φ : Fin 3 → 𝓓(Ω, ℝ))
    (hφ : ∀ k, fn (u.val k) =ᵐ[volume.restrict (Ω : Set V)] φ k) (i : I) :
    let G := stokesTetrahedronInteriorFacetFamily M
    stokesTetrahedronCellDivergenceMoments M u.val i =
      ∑ e, (G.face e).incidenceSign i *
        (∫ x, ⟪n((G.face e).left, (G.face e).leftOpposite), WithLp.toLp 2 (fun k => φ k x)⟫_ℝ
          ∂(G.face e).surfaceMeasure) :=
  (stokesTetrahedronInteriorFacetFamily M).cellFluxBalance_smooth
    stokesTetrahedronInteriorFacetFamily_coversInterior u φ hφ i

/-- The signed weak Gauss–Green rows for all cells and all actual interior
facets, with bounded physical traces on the homogeneous velocity space. -/
theorem stokesTetrahedronCellFluxBalance [Finite I]
    (tr : StokesTetrahedronInteriorTrace (stokesTetrahedronInteriorFacetFamily M)) :
    (stokesTetrahedronInteriorFacetFamily M).CellFluxBalance tr :=
  (stokesTetrahedronInteriorFacetFamily M).cellFluxBalance_of_coversInterior
    stokesTetrahedronInteriorFacetFamily_coversInterior tr

end
end ElmanSilvesterWathen.Chapter03
