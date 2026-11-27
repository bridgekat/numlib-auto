/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralFacetIncidence
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralP2StarVertexStars

/-! # Physical exterior facets of a regular-open tetrahedral mesh domain -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set StokesTetrahedronFacetIncidence
  TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)

local notation "A" => StokesTetrahedronFacetIncidence I
local notation "K[" a "]" => (M.partition.cell a.1 : Set V)
local notation "b[" a "," k "]" => stokesTetrahedronPhysicalBarycentric M a.1 k
local notation "n[" a "]" => stokesTetrahedronFaceOutwardNormal M a.1 a.2
local notation "h[" a "]" => stokesTetrahedronFaceHeight M a.1 a.2
local notation "area[" a "]" => stokesTetrahedronFaceMeasure M a.1 a.2

private theorem barycentric_sub (a : A) (x y : V) :
    b[a,a.2] x - b[a,a.2] y = stokesTetrahedronPhysicalBarycentricDerivative M a.1 a.2 (x - y) := by
  let D := stokesTetrahedronPhysicalBarycentricDerivative M a.1 a.2
  let g (z : V) := b[a,a.2] z - D z
  have hd (z : V) : HasFDerivAt g (0 : V →L[ℝ] ℝ) z := by
    have he := (stokesTetrahedronBarycentric_hasFDerivAt M a.1 a.2 z).sub
      (D.hasFDerivAt (x := z))
    change HasFDerivAt g (D - D) z at he
    simpa only [sub_self] using he
  have he := is_const_of_fderiv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).fderiv) x y
  change b[a,a.2] x - D x = b[a,a.2] y - D y at he
  change _ = D (x - y)
  rw [map_sub]
  linarith only [he]

private theorem inner_normal_displacement (a : A) {x : V} (hx : x ∈ openFace M a) (y : V) :
    ⟪n[a], y - x⟫_ℝ = -(h[a] * b[a,a.2] y) := by
  let D := stokesTetrahedronPhysicalBarycentricDerivative M a.1 a.2
  let g := (InnerProductSpace.toDual ℝ V).symm D
  have hz : b[a,a.2] x = 0 := hx.1.2 a.2 (Finset.notMem_erase _ _)
  change ⟪-(‖g‖⁻¹ • g), y - x⟫_ℝ = -(‖g‖⁻¹ * b[a,a.2] y)
  rw [inner_neg_left, real_inner_smul_left]
  have hg : ⟪g, y - x⟫_ℝ = D (y - x) := InnerProductSpace.toDual_symm_apply
  rw [hg, ← barycentric_sub M a y x, hz, sub_zero]

private theorem eventually_other_barycentric_pos (a : A) {x : V} (hx : x ∈ openFace M a) :
    ∀ᶠ y in 𝓝 x, ∀ k ≠ a.2, 0 < b[a,k] y := by
  apply Filter.eventually_all.2
  intro k
  by_cases hk : k = a.2
  · exact .of_forall (fun _ hn => (hn hk).elim)
  · have hc := (stokesTetrahedronBarycentric_hasFDerivAt M a.1 k x).continuousAt
    have hp := hx.2 k hk
    have hpos : ∀ᶠ y in 𝓝 x, 0 < b[a,k] y := hc (Ioi_mem_nhds hp)
    exact hpos.mono fun _ hy _ => hy

/-- Near a point of a matched relative-open facet, the two closed cells
cover a neighborhood. The point therefore lies in the interior of the
closure of the physical mesh domain. -/
theorem stokesTetrahedronMatchedFacet_mem_interior_closure {a b : A} (hm : Matches M a b)
    {x : V} (hx : x ∈ openFace M a) : x ∈ interior (closure (Ω : Set V)) := by
  obtain ⟨_, _, hopen, _, hn⟩ := matches_geometry M hm
  have hxb : x ∈ openFace M b := hopen ▸ hx
  apply mem_interior_iff_mem_nhds.2
  filter_upwards [eventually_other_barycentric_pos M a hx,
    eventually_other_barycentric_pos M b hxb] with y hya hyb
  by_cases hp : 0 ≤ b[a,a.2] y
  · apply closure_mono (M.cell_le a.1)
    apply (stokesTetrahedron_mem_closure_iff_bary_nonneg M a.1 y).2
    intro k
    by_cases hk : k = a.2
    · simpa only [hk] using hp
    · exact (hya k hk).le
  · apply closure_mono (M.cell_le b.1)
    apply (stokesTetrahedron_mem_closure_iff_bary_nonneg M b.1 y).2
    intro k
    by_cases hk : k = b.2
    · subst k
      have he := inner_normal_displacement M b hxb y
      rw [hn, inner_neg_left, inner_normal_displacement M a hx] at he
      by_contra! hneg
      linarith only [he, mul_neg_of_pos_of_neg (stokesTetrahedronFaceHeight_pos M a.1 a.2)
        (lt_of_not_ge hp), mul_neg_of_pos_of_neg (stokesTetrahedronFaceHeight_pos M b.1 b.2) hneg]
    · exact (hyb k hk).le

/-- The exterior incidences are the relative-open facet slots disjoint from the open domain. -/
abbrev StokesTetrahedronExteriorIncidence := {a : A // ¬IsInterior M a}

local notation "E" => StokesTetrahedronExteriorIncidence M

instance [Finite I] : Fintype E := Fintype.ofFinite _

/-- Distinct exterior slots of a regular-open mesh have disjoint relative-open facets. -/
theorem stokesTetrahedronExteriorOpenFace_disjoint
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    Pairwise (fun a b : E => Disjoint (openFace M a.val) (openFace M b.val)) := by
  intro a b hab
  apply Set.disjoint_left.2
  intro x ha hb
  by_cases hc : a.val.1 = b.val.1
  · have hs : a.val.2 ≠ b.val.2 := fun h => hab (Subtype.ext (Prod.ext hc h))
    change x ∈ stokesTetrahedronOpenFace M b.val.1 b.val.2 at hb
    rw [← hc] at hb
    exact Set.disjoint_left.1 (stokesTetrahedronOpenFace_disjoint M a.val.1 hs) ha hb
  · have hm : Matches M a.val b.val := ⟨hc, ⟨x, ha, hb⟩⟩
    have hi := stokesTetrahedronMatchedFacet_mem_interior_closure M hm ha
    rw [hreg] at hi
    exact a.property ⟨x, ha, hi⟩

private theorem measurableSet_openFace (a : A) : MeasurableSet (openFace M a) := by
  have hc (k : Fin 4) : Continuous (b[a,k]) :=
    continuous_iff_continuousAt.2 fun x =>
      (stokesTetrahedronBarycentric_hasFDerivAt M a.1 k x).continuousAt
  have he : openFace M a = {x | b[a,a.2] x = 0} ∩ ⋂ k : {k : Fin 4 // k ≠ a.2},
      {x | 0 < b[a,k.val] x} := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1.2 a.2 (Finset.notMem_erase _ _), mem_iInter.2 fun k => hx.2 k.val k.property⟩
    · rintro ⟨hz, hp⟩
      change b[a,a.2] x = 0 at hz
      have hpos (k : Fin 4) (hk : k ≠ a.2) : 0 < b[a,k] x :=
        mem_iInter.1 hp ⟨k, hk⟩
      refine ⟨⟨fun k => ?_, fun k hk => ?_⟩, hpos⟩
      · change 0 ≤ b[a,k] x
        by_cases hk : k = a.2
        · simpa only [hk, hz] using le_rfl (α := ℝ) (a := 0)
        · exact (hpos k hk).le
      · have hk' : k = a.2 := by simpa using hk
        exact hk'.symm ▸ hz
  rw [he]
  exact (isClosed_eq (hc a.2) continuous_const).measurableSet.inter <|
    MeasurableSet.iInter fun k => (isOpen_lt continuous_const (hc k.val)).measurableSet

variable [Finite I]

/-- The sum of the physical area measures on the exterior facet incidences. -/
def stokesTetrahedronMeshExteriorMeasure : Measure V := ∑ e : E, area[e.val]

local notation "σ" => stokesTetrahedronMeshExteriorMeasure M

local instance exteriorFacet_isFiniteMeasure (e : E) : IsFiniteMeasure (area[e.val]) :=
  stokesTetrahedronFaceMeasure_isFinite M _ _

instance : IsFiniteMeasure σ := by
  unfold stokesTetrahedronMeshExteriorMeasure
  infer_instance

/-- For a regular-open mesh domain the exterior area sum is the restriction of
two-dimensional Hausdorff area to the union of its relative-open exterior facets. -/
theorem stokesTetrahedronMeshExteriorMeasure_eq_hausdorff
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    σ = (μHE[2] : Measure V).restrict (⋃ e : E, openFace M e.val) := by
  rw [Measure.restrict_iUnion (stokesTetrahedronExteriorOpenFace_disjoint M hreg)
    (fun e => measurableSet_openFace M e.val), Measure.sum_fintype]
  unfold stokesTetrahedronMeshExteriorMeasure
  exact Finset.sum_congr rfl fun e _ => stokesTetrahedronFaceMeasure_eq_hausdorff M _ _

/-- The exterior mesh normal is the incident cell's outward unit normal on each open facet. -/
def stokesTetrahedronMeshExteriorNormal (x : V) : V := by
  classical
  exact if h : ∃ e : E, x ∈ openFace M e.val then n[h.choose.val] else 0

local notation "ν" => stokesTetrahedronMeshExteriorNormal M

/-- The normal on a regular-open exterior facet agrees with the physical outward cell normal. -/
theorem stokesTetrahedronMeshExteriorNormal_eq
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) (e : E) {x : V}
    (hx : x ∈ openFace M e.val) : ν x = n[e.val] := by
  have h : ∃ e : E, x ∈ openFace M e.val := ⟨e, hx⟩
  rw [stokesTetrahedronMeshExteriorNormal, dite_eq_left h]
  have he : h.choose = e := by
    by_contra hn
    exact Set.disjoint_left.1 (stokesTetrahedronExteriorOpenFace_disjoint M hreg hn)
      h.choose_spec hx
  rw [he]

/-- Almost every point of an exterior facet has the incident cell's outward normal. -/
theorem stokesTetrahedronMeshExteriorNormal_ae_eq
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) (e : E) :
    ν =ᵐ[area[e.val]] fun _ => n[e.val] :=
  (ae_iff.2 (stokesTetrahedronFaceMeasure_compl_openFace M e.val.1 e.val.2)).mono
    fun _ hx => stokesTetrahedronMeshExteriorNormal_eq M hreg e hx

end

end ElmanSilvesterWathen.Chapter03
