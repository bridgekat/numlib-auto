/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PlanarStiffness
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleCoordinates
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PoiseuilleSquareTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedTaylorHoodUngauged
import NumlibSurface.ElmanSilvesterWathen.Chapter09.MixedPCD
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section03

/-!
# The mixed unsteady pressure PCD forms on the Poiseuille square

The auxiliary pressure has zero trace on the open right edge. The remaining
boundary is natural for the conservative form of (9.37). The homogeneous trace
fixes all physical right-edge vertices, including the two corners. The time-step
reaction matrix is assembled in the remaining continuous Q₁ nodal basis.

This specializes the boundary prescription from the backward-facing step
discussion after (10.41) in [elman2014finite] to the Poiseuille square. The
limit uses the assembled mixed Laplacian of (9.17) on the free auxiliary vertices.
The saddle-point pressure and the divergence Gram matrix
$B T^{-1} B^T$ in the book's computational example have full vertex indices.
-/

namespace ElmanSilvesterWathen.Chapter10

open Chapter01 Chapter03 Chapter04 Chapter09 EuclideanSpace Filter Matrix MeasureTheory Module
open Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain
local notation "B" => squareStokesBoundaryData
local notation "T" => squareStokesTraceFamily
local notation "H" => SobolevEuclidean 2 1 2 S
local notation "μ" => volume.restrict (S : Set V)

local instance : IsFiniteMeasure μ := squareStokesBoundaryData.isFiniteMeasure_volume_restrict

private theorem measurableSet_pcdOutlet : MeasurableSet poiseuilleOutlet :=
  (measurableSet_eq_fun (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
    measurable_const).inter
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable measurableSet_Ioo)

private theorem mem_squareClosure_iff (x : V) :
    x ∈ closure (S : Set V) ↔ ∀ k : Fin 2, x k ∈ Icc (-1 : ℝ) 1 := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  have he : (S : Set V) = e ⁻¹' Set.pi univ (fun _ => Ioo (-1 : ℝ) 1) := by
    ext y
    change (y 0 ∈ Ioo (-1 : ℝ) 1 ∧ y 1 ∈ Ioo (-1 : ℝ) 1) ↔ _
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Fin.forall_fin_two]
    rfl
  rw [he, ← e.preimage_closure, closure_pi_set]
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
    closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  rfl

private theorem trace_zero_iff_rightEdge {u : H} {f : V → ℝ} (hf : fn u =ᵐ[μ] f)
    (hc : ContinuousOn f (closure (S : Set V))) :
    poissonBoundaryTrace T poiseuilleOutlet u = 0 ↔
      ∀ x ∈ closure (S : Set V), x 0 = 1 → f x = 0 := by
  have htrace := (poissonBoundaryTrace_ae_eq T poiseuilleOutlet u).trans
    (ae_restrict_of_ae (squareStokesTraceFamily.traceL_ae_eq 2 ENNReal.ofNat_ne_top u f hf hc))
  rw [Lp.eq_zero_iff_ae_eq_zero]
  constructor
  · intro hz
    have hs : ∀ᵐ x ∂squareStokesArclength, x ∈ poiseuilleOutlet → f x = 0 :=
      (ae_restrict_iff' measurableSet_pcdOutlet).mp (htrace.symm.trans hz)
    rw [squareStokesArclength, ae_add_measure_iff, ae_add_measure_iff, ae_add_measure_iff] at hs
    let right := planeVector 1
    have hr : Continuous right := by unfold right planeVector; fun_prop
    have ha : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1),
        right t ∈ poiseuilleOutlet → f (right t) = 0 :=
      ae_of_ae_map hr.measurable.aemeasurable hs.1.1.2
    have hz' : (f ∘ right) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun _ => 0 := by
      filter_upwards [ha, ae_restrict_mem measurableSet_Ioo] with t ht hI
      exact ht (by simpa [right, poiseuilleOutlet] using hI)
    have hc' : ContinuousOn (f ∘ right) (Icc (-1 : ℝ) 1) :=
      hc.comp hr.continuousOn fun t ht => (mem_squareClosure_iff _).mpr (by
        rw [Fin.forall_fin_two]
        simpa [right] using ht)
    have hright := eqOn_Icc_of_ae_eq (by norm_num : (-1 : ℝ) < 1) hc' continuousOn_const hz'
    intro x hx h₀
    have he : right (x 1) = x := by
      ext k
      fin_cases k <;> simp [right, h₀]
    simpa only [Function.comp_apply, he] using hright ((mem_squareClosure_iff x).mp hx 1)
  · intro hz
    refine htrace.trans ?_
    filter_upwards [ae_restrict_mem measurableSet_pcdOutlet,
      ae_restrict_of_ae squareStokesBoundaryData.ae_mem_frontier] with x hx hb
    exact hz x (frontier_subset_closure hb) hx.1

variable {I : Type*} (M : PoissonRectangleQ1Mesh S I)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- The physical auxiliary trial and test carrier is continuous Q₁ with zero
arclength trace on the open outlet. -/
def poiseuillePCDPressureSpace : Submodule ℝ H :=
  M.q1Space ⊓ pcdPressureTestSpace T poiseuilleOutlet

/-- The free auxiliary indices are the vertices away from the closed right edge.
Continuity fixes its endpoint values as part of the open-outlet condition. -/
abbrev poiseuillePCDFreeVertex := {i : M.Vertex // i.val 0 ≠ 1}

private theorem rightEdge_cell {x : V} (hx : x ∈ closure (S : Set V)) (h₀ : x 0 = 1) :
    ∃ i : I, x ∈ (M.cells i).edge 1 ∧ (M.cells i).vertex 1 0 = 1 ∧
      (M.cells i).vertex 2 0 = 1 := by
  rw [M.triangulation.closure_eq_iUnion_closedK] at hx
  obtain ⟨t, ht⟩ := mem_iUnion.mp hx
  let i := M.owner t
  let R := M.cells i
  have hxR : x ∈ closure (R.cell : Set V) := M.triangle_in_cell t ht
  have hmax (j : Fin 4) : R.vertex j 0 ≤ 1 :=
    ((mem_squareClosure_iff _).mp
      (closure_mono (M.cell_le i) (R.vertex_mem_closure_cell j)) 0).2
  have hends : R.vertex 1 0 = R.coordUpper 0 ∧ R.vertex 2 0 = R.coordUpper 0 := by
    norm_num [PoissonRectangle.vertex_apply, PoissonRectangle.coordUpper,
      quadrilateralVertexIndex, q1Axis]
    ring
  have hu : R.coordUpper 0 = 1 :=
    le_antisymm (hends.1 ▸ hmax 1) (h₀ ▸ (R.coords_of_mem_closure 0 hxR).2)
  refine ⟨i, ?_, hends.1.trans hu, hends.2.trans hu⟩
  change x ∈ segment ℝ (R.vertex 1) (R.vertex 2)
  rw [segment_eq_image_lineMap]
  let l := R.coordLower 1
  let r := R.coordUpper 1
  have hlr : 0 < r - l := sub_pos.mpr (R.coordLower_lt_upper 1)
  have hx₁ : x 1 ∈ Icc l r := R.coords_of_mem_closure 1 hxR
  have hl : R.vertex 1 1 = l := by
    simp [PoissonRectangle.vertex_apply, l, PoissonRectangle.coordLower,
      quadrilateralVertexIndex, q1Axis]
    ring
  have hr : R.vertex 2 1 = r := by
    simp [PoissonRectangle.vertex_apply, r, PoissonRectangle.coordUpper,
      quadrilateralVertexIndex, q1Axis]
    ring
  refine ⟨(x 1 - l) / (r - l), ⟨div_nonneg (sub_nonneg.mpr hx₁.1) hlr.le,
    (div_le_one hlr).mpr (sub_le_sub_right hx₁.2 _)⟩, ?_⟩
  ext k
  fin_cases k
  · change AffineMap.lineMap (R.vertex 1) (R.vertex 2) _ 0 = x 0
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hends.1.trans hu, hends.2.trans hu, h₀]
    ring
  · change AffineMap.lineMap (R.vertex 1) (R.vertex 2) _ 1 = x 1
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hl, hr]
    field_simp [hlr.ne']
    ring

/-- A physical Q₁ interpolant belongs to the auxiliary space precisely when all
its right-edge nodal values vanish. -/
theorem poiseuillePCD_nodal_mem_iff (a : M.Vertex → ℝ) :
    (M.q1NodalInterpolation a : H) ∈ poiseuillePCDPressureSpace M ↔
      ∀ i : M.Vertex, i.val 0 = 1 → a i = 0 := by
  obtain ⟨f, hcf, hf, hn⟩ := M.q1NodalInterpolation_hasRepresentative a
  change ((M.q1NodalInterpolation a : H) ∈ M.q1Space ∧
    poissonBoundaryTrace T poiseuilleOutlet (M.q1NodalInterpolation a : H) = 0) ↔ _
  rw [trace_zero_iff_rightEdge hf hcf]
  constructor
  · rintro ⟨_, hz⟩ ⟨x, ⟨⟨i, j⟩, rfl⟩⟩ h₀
    rw [← hn]
    exact hz _ (closure_mono (M.cell_le i) ((M.cells i).vertex_mem_closure_cell j)) h₀
  · intro hz
    refine ⟨(M.q1NodalInterpolation a).property, fun x hx h₀ => ?_⟩
    obtain ⟨i, he, h₁, h₂⟩ := rightEdge_cell M hx h₀
    obtain ⟨g, hg⟩ := (M.q1NodalInterpolation a).property
    change M.q1Interp g = (M.q1NodalInterpolation a : H) at hg
    have hrep : M.glued g =ᵐ[μ] f := (M.fn_q1Interp g).symm.trans (hg ▸ hf)
    have heq := (M.continuousOn_glued g).eqOn_closure_of_ae_eq squareStokesDomain.isOpen hcf hrep
    have hgzero (j : Fin 4) (hj : (M.cells i).vertex j 0 = 1) :
        g ((M.cells i).vertex j) = 0 := by
      let v : M.Vertex := ⟨_, ⟨(i, j), rfl⟩⟩
      calc
        _ = M.glued g v.val := (M.glued_vertex g i j).symm
        _ = f v.val := heq (closure_mono (M.cell_le i) ((M.cells i).vertex_mem_closure_cell j))
        _ = a v := hn v
        _ = 0 := hz v hj
    rw [← heq hx, M.glued_on_cell g i ((M.cells i).edge_subset_closure_cell 1 he)]
    rw [PoissonRectangle.edge, segment_eq_image_lineMap] at he
    obtain ⟨s, _, rfl⟩ := he
    rw [PoissonRectangle.interpolate_lineMap]
    change (1 - s) * g ((M.cells i).vertex 1) + s * g ((M.cells i).vertex 2) = 0
    simp [hgzero 1 h₁, hgzero 2 h₂]

open Classical in
private theorem q1MassBasis_eq_nodal [Fintype I] (i : M.Vertex) :
    poissonQ1MassBasis M i = M.q1NodalInterpolation (Pi.single i 1) := by
  rw [poissonQ1MassBasis, Basis.coe_ofEquivFun, LinearEquiv.symm_symm]

private abbrev freeInclusion : poiseuillePCDFreeVertex M ↪ M.Vertex :=
  Function.Embedding.subtype fun i : M.Vertex => i.val 0 ≠ 1

set_option maxHeartbeats 600000 in
-- The span calculation unfolds the physical nodal equivalence and its coefficients.
private theorem poiseuillePCD_span_eq [Fintype I] :
    Submodule.span ℝ (Set.range fun i => (poissonQ1MassBasis M (freeInclusion M i) : H)) =
      poiseuillePCDPressureSpace M := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change (poissonQ1MassBasis M i.val : H) ∈ poiseuillePCDPressureSpace M
    rw [q1MassBasis_eq_nodal]
    apply (poiseuillePCD_nodal_mem_iff M _).mpr
    intro j hj
    apply Pi.single_eq_of_ne
    intro h
    subst j
    exact i.property hj
  · intro u hu
    let q : M.q1Space := ⟨u, hu.1⟩
    let a := (M.q1NodalInterpolation).symm q
    have ha : ∀ i : M.Vertex, i.val 0 = 1 → a i = 0 :=
      (poiseuillePCD_nodal_mem_iff M a).mp (by
        simpa only [a, LinearEquiv.apply_symm_apply] using hu)
    have hsum := congrArg Subtype.val ((poissonQ1MassBasis M).sum_equivFun q)
    simp only [Submodule.coe_sum, Submodule.coe_smul, poissonQ1MassBasis, Basis.equivFun_ofEquivFun]
      at hsum
    change (∑ i, a i • (poissonQ1MassBasis M i : H)) = u at hsum
    rw [← hsum]
    apply Submodule.sum_mem
    intro i _
    by_cases h : i.val 0 = 1
    · rw [ha i h, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, h⟩, rfl⟩)

/-- The physical nodal basis of the auxiliary pressure space, with the
right-edge nodes eliminated in both trial and test slots. -/
def poiseuillePCDPressureBasis [Fintype I] :
    Basis (poiseuillePCDFreeVertex M) ℝ (poiseuillePCDPressureSpace M) :=
  (poissonFreeNodalBasis (poissonQ1MassBasis M) (freeInclusion M)).map
    (LinearEquiv.ofEq _ _ (poiseuillePCD_span_eq M))

set_option maxHeartbeats 800000 in
-- Transporting the span basis requires comparing the coerced submodule types.
/-- Applying a free basis function as an ambient Sobolev function recovers
the full physical nodal function at its vertex. -/
theorem poiseuillePCDPressureBasis_apply [Fintype I] (i : poiseuillePCDFreeVertex M) :
    (poiseuillePCDPressureBasis M i : H) = (poissonQ1MassBasis M i.val : H) := by
  rw [poiseuillePCDPressureBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  have h : LinearIndependent ℝ (fun j : poiseuillePCDFreeVertex M =>
      (poissonQ1MassBasis M (freeInclusion M j) : H)) :=
    ((poissonQ1MassBasis M).linearIndependent.map' M.q1Space.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).comp
        (freeInclusion M) (freeInclusion M).injective
  exact Basis.coe_span_apply h i

set_option maxHeartbeats 600000 in
-- The two nodal interpolation maps have different ambient submodule types.
/-- In volume coordinates each auxiliary shape is the corresponding
physical nodal shape in the full Taylor–Hood pressure basis. -/
theorem poiseuillePCDPressureBasis_volume [Fintype I] (i : poiseuillePCDFreeVertex M) :
    poissonVolumeValue (poiseuillePCDPressureBasis M i : H) =
      (stokesFittedTaylorHoodFullPressureBasis M i.val : StokesPressure S) := by
  classical
  rw [poiseuillePCDPressureBasis_apply, q1MassBasis_eq_nodal,
    stokesFittedTaylorHoodFullPressureBasis, Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  rfl

open Classical in
/-- The auxiliary index is strictly smaller than the full pressure index.
The zero extension into full nodal coordinates leaves out a nonempty outlet. -/
theorem card_poiseuillePCDFreeVertex_lt [Finite I] :
    Fintype.card (poiseuillePCDFreeVertex M) < Fintype.card M.Vertex := by
  have hx : planeVector 1 0 ∈ closure (S : Set V) :=
    (mem_squareClosure_iff _).mpr (by rw [Fin.forall_fin_two]; norm_num)
  obtain ⟨i, _, hi, _⟩ := rightEdge_cell M hx (planeVector_zero_coord _ _)
  let j : M.Vertex := ⟨_, ⟨(i, (1 : Fin 4)), rfl⟩⟩
  refine Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := j) ?_
  rintro ⟨v, hv⟩
  exact v.property ((congrArg (fun n : M.Vertex => n.val 0) hv).trans hi)

section Boundary

local notation "H₂" => SobolevEuclidean 2 2 2 S
local notation "toH₁" => toLowerOrderL ℝ (OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ))
  2 S volume (by decide : (1 : ℕ) ≤ 2)
local notation "trace" => squareStokesTraceFamily.traceL 2 ENNReal.ofNat_ne_top

/-- The Poiseuille inflow is the open left edge of the square. -/
def poiseuillePCDInlet : Set V := {x | x 0 = -1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1}

/-- The characteristic walls are the two horizontal edges. -/
def poiseuillePCDWalls : Set V :=
  {x | x 0 ∈ Icc (-1 : ℝ) 1 ∧ (x 1 = -1 ∨ x 1 = 1)}

/-- Away from the open outlet the whole physical boundary carries the
natural condition. The two wall segments include their endpoints. -/
theorem poiseuillePCD_naturalBoundary :
    frontier (S : Set V) \ poiseuilleOutlet = poiseuillePCDInlet ∪ poiseuillePCDWalls := by
  ext x
  rw [Set.mem_sdiff, squareStokesDomain.isOpen.frontier_eq, Set.mem_sdiff,
    mem_squareClosure_iff, Fin.forall_fin_two]
  change (((x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1) ∧
    ¬ (x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1)) ∧
      ¬ (x 0 = 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1)) ↔
        (x 0 = -1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1) ∨
        (x 0 ∈ Icc (-1 : ℝ) 1 ∧ (x 1 = -1 ∨ x 1 = 1))
  constructor
  · rintro ⟨⟨⟨hx, hy⟩, hnot⟩, hout⟩
    rcases eq_or_lt_of_le hy.1 with hb | hb
    · exact Or.inr ⟨hx, Or.inl hb.symm⟩
    rcases eq_or_lt_of_le hy.2 with ht | ht
    · exact Or.inr ⟨hx, Or.inr ht⟩
    have hy' : x 1 ∈ Ioo (-1 : ℝ) 1 := ⟨hb, ht⟩
    have hx' : x 0 < 1 := lt_of_le_of_ne hx.2 (fun h => hout ⟨h, hy'⟩)
    exact Or.inl ⟨le_antisymm (le_of_not_gt (fun h => hnot ⟨⟨h, hx'⟩, hy'⟩)) hx.1, hy'⟩
  · rintro (⟨hl, hy⟩ | ⟨hx, hh⟩)
    · norm_num [hl, hy, Ioo_subset_Icc_self hy]
    · rcases hh with hb | ht
      · simp [hx, hb]
      · simp [hx, ht]

/-- The physical outward wind on the inlet is minus the parabolic profile.
The amplitude can be the current ramp factor. -/
theorem poiseuillePCD_normalWind_inlet (a : ℝ) {x : V} (hx : x ∈ poiseuillePCDInlet) :
    ⟪a • poiseuilleVelocity x, squareStokesBoundaryData.ν x⟫_ℝ =
      -(a * (1 - x 1 ^ 2)) := by
  have h : x 1 ∈ Ioo (-1 : ℝ) 1 := hx.2
  have h₀ : x 0 ≠ 1 := by have := hx.1; linarith
  change ⟪a • poiseuilleVelocity x, squareStokesNormal x⟫_ℝ = _
  simp [squareStokesNormal, h.2.ne, h.1.ne', h₀, poiseuilleVelocity,
    EuclideanSpace.inner_single_right, PiLp.smul_apply]

/-- The scaled Poiseuille wind is tangential on both walls. -/
theorem poiseuillePCD_normalWind_walls (a : ℝ) {x : V} (hx : x ∈ poiseuillePCDWalls) :
    ⟪a • poiseuilleVelocity x, squareStokesBoundaryData.ν x⟫_ℝ = 0 := by
  change ⟪a • poiseuilleVelocity x, squareStokesNormal x⟫_ℝ = _
  rcases hx.2 with h | h
  · norm_num [squareStokesNormal, h, poiseuilleVelocity, EuclideanSpace.inner_single_right,
      PiLp.smul_apply]
  · simp [squareStokesNormal, h, poiseuilleVelocity, EuclideanSpace.inner_single_right,
      PiLp.smul_apply]

private theorem measurableSet_pcdInlet : MeasurableSet poiseuillePCDInlet :=
  (measurableSet_eq_fun (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
    measurable_const).inter
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable measurableSet_Ioo)

private theorem measurableSet_pcdWalls : MeasurableSet poiseuillePCDWalls :=
  ((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurableSet_Icc).inter
    ((measurableSet_eq_fun (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
      measurable_const).union
      (measurableSet_eq_fun (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
        measurable_const))

/-- At positive viscosity, the natural conservative flux on the complementary
boundary is precisely the parabolic Robin condition on the inlet and zero
normal derivative on the tangential walls. -/
theorem poiseuillePCD_oseenDomain_iff (a : ℝ) {ν : ℝ} (hν : 0 < ν) (u : H₂) :
    u ∈ (pcdPressureBoundaryConditions T poiseuilleOutlet ν
      (fun x => a • poiseuilleVelocity x)).oseenDomain ↔
      poissonBoundaryTrace T poiseuilleOutlet (toH₁ u) = 0 ∧
        (fun x => -ν * squareStokesTraceFamily.normalTrace u x -
          (a * (1 - x 1 ^ 2)) * trace (toH₁ u) x)
            =ᵐ[squareStokesBoundaryData.σ.restrict poiseuillePCDInlet] 0 ∧
        squareStokesTraceFamily.normalTrace u
          =ᵐ[squareStokesBoundaryData.σ.restrict poiseuillePCDWalls] 0 := by
  rw [mem_pcdPressureOseenDomain, poiseuillePCD_naturalBoundary]
  apply and_congr_right'
  let f := pcdPressureRobinFlux T ν (fun x => a • poiseuilleVelocity x) u
  have hsplit :
      (f =ᵐ[squareStokesBoundaryData.σ.restrict
        (poiseuillePCDInlet ∪ poiseuillePCDWalls)] 0) ↔
        (f =ᵐ[squareStokesBoundaryData.σ.restrict poiseuillePCDInlet] 0) ∧
        f =ᵐ[squareStokesBoundaryData.σ.restrict poiseuillePCDWalls] 0 :=
    ae_restrict_union_iff _ _ _
  refine hsplit.trans (and_congr ?_ ?_)
  · have he : f =ᵐ[squareStokesBoundaryData.σ.restrict poiseuillePCDInlet]
          (fun x => -ν * squareStokesTraceFamily.normalTrace u x -
            (a * (1 - x 1 ^ 2)) * trace (toH₁ u) x) := by
      filter_upwards [ae_restrict_mem measurableSet_pcdInlet] with x hx
      simp only [f, pcdPressureRobinFlux, poiseuillePCD_normalWind_inlet a hx, neg_mul,
        sub_eq_add_neg]
    exact ⟨fun h => he.symm.trans h, fun h => he.trans h⟩
  · apply pcdPressureRobinFlux_eq_zero_iff_of_tangent T poiseuillePCDWalls hν
    exact (ae_restrict_mem measurableSet_pcdWalls).mono
      fun _ hx => poiseuillePCD_normalWind_walls a hx

private theorem poiseuillePCD_profile_contDiff (a : ℝ) :
    ContDiff ℝ 1 (fun x => a • poiseuilleVelocity x) := by
  unfold poiseuilleVelocity planeVector
  fun_prop

/-- The physical scaled Poiseuille wind, viewed as a bounded volume field. -/
def poiseuillePCDWind (a : ℝ) : Lp V ⊤ μ :=
  Chapter06.closureWindLp B (poiseuillePCD_profile_contDiff a).continuous.continuousOn

/-- For the Poiseuille wind the conservative form agrees with the advective
form plus the inflow Robin pairing. The tangential walls give zero boundary
pairing, and outlet terms vanish by the essential test trace. -/
theorem poiseuillePCDConservativeForm_eq_advective (a ν : ℝ) (u v : H)
    (hv : v ∈ pcdPressureTestSpace T poiseuilleOutlet) :
    pcdPressureConservativeForm S ν (poiseuillePCDWind a) u v =
      Chapter06.convectionDiffusionForm S ν (poiseuillePCDWind a) u v +
        ∫ x in poiseuillePCDInlet, a * (1 - x 1 ^ 2) * trace u x * trace v x
          ∂squareStokesBoundaryData.σ := by
  let W : V → V := fun x => a • poiseuilleVelocity x
  have hW₀ : ContinuousOn W (closure (S : Set V)) :=
    (poiseuillePCD_profile_contDiff a).continuous.continuousOn
  have hW : ContDiffOnClosure ℝ 1 W (S : Set V) :=
    (poiseuillePCD_profile_contDiff a).contDiffOn.contDiffOnClosure squareStokesDomain.isOpen
  have hdiv : EuclideanSpace.div W =ᵐ[μ] 0 := by
    refine Filter.Eventually.of_forall fun x => ?_
    change EuclideanSpace.div (a • poiseuilleVelocity) x = 0
    rw [EuclideanSpace.div_smul,
      (poiseuille_satisfies_stokes Set.univ x (Set.mem_univ x)).2, mul_zero]
  have hd := (squareStokes_isSobolevExtensionDomainAll.isSobolevExtensionDomain 2).hasSmoothDensity
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have he := pcdPressureConservativeForm_eq_advective_of_div_zero T measurableSet_pcdOutlet
    hd hW₀ hW hdiv ν u v hv
  rw [poiseuillePCD_naturalBoundary, integral_union_eq_left_of_forall measurableSet_pcdWalls
    (fun x hx => by rw [poiseuillePCD_normalWind_walls a hx, zero_mul, zero_mul])] at he
  have hi : (∫ x in poiseuillePCDInlet, ⟪W x, squareStokesBoundaryData.ν x⟫_ℝ *
      trace u x * trace v x ∂squareStokesBoundaryData.σ) =
      -(∫ x in poiseuillePCDInlet, a * (1 - x 1 ^ 2) * trace u x * trace v x
        ∂squareStokesBoundaryData.σ) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_pcdInlet fun x hx => by
      simp only [W, poiseuillePCD_normalWind_inlet a hx, neg_mul]
  rw [hi, sub_neg_eq_add] at he
  exact he

end Boundary

section Assembly

variable [Fintype I]

local notation "J" => poiseuillePCDFreeVertex M
local notation "Wind" => Lp V ⊤ μ

private def poiseuillePCDShape (i : J) : pcdPressureTestSpace T poiseuilleOutlet :=
  ⟨poiseuillePCDPressureBasis M i, (poiseuillePCDPressureBasis M i).property.2⟩

/-- The auxiliary pressure mass is the physical volume Gram matrix. -/
def poiseuillePCDPressureMass : Matrix J J ℝ :=
  poissonMassMatrix (poiseuillePCDPressureBasis M)

/-- The auxiliary mass is the principal submatrix of the full physical
pressure mass in the free nodal ordering. -/
theorem poiseuillePCDPressureMass_eq_submatrix :
    poiseuillePCDPressureMass M =
      (stokesPressureMass (fun i =>
        (stokesFittedTaylorHoodFullPressureBasis M i : StokesPressure S))).submatrix
          Subtype.val Subtype.val := by
  ext i j
  simp only [poiseuillePCDPressureMass, poissonMassMatrix, SesqForm.gramMatrix_apply,
    innerSL_apply_apply, Matrix.submatrix_apply, stokesPressureMass, Matrix.of_apply,
    poiseuillePCDPressureBasis_volume]
  exact real_inner_comm _ _

/-- The assembled auxiliary Laplacian (9.17) uses the same essential outlet
as the pressure Oseen form and homogeneous Neumann data on the rest. -/
def poiseuillePCDLaplacian : Matrix J J ℝ :=
  pcdMixedLaplacianMatrix T poiseuilleOutlet (poiseuillePCDShape M)

/-- The pressure convection–diffusion matrix has the natural conservative
flux (9.37) on the boundary complementary to the outlet. -/
def poiseuillePCDOseen (ν : ℝ) (w : Wind) : Matrix J J ℝ :=
  pcdMixedOseenMatrix T poiseuilleOutlet ν w (poiseuillePCDShape M)

/-- The unsteady pressure form consists of twice the physical volume mass
and the step-scaled conservative pressure Oseen form. -/
def poiseuillePCDReactionForm (ν k : ℝ) (w : Wind) : SesqForm ℝ H :=
  (2 : ℝ) • (innerSL ℝ).bilinearComp poissonVolumeValue poissonVolumeValue +
    k • pcdPressureConservativeForm S ν w

/-- Scaling the pressure operator with reaction coefficient $2/k$ by $k$
gives the trapezoidal step form with reaction coefficient two. -/
theorem poiseuillePCDReactionForm_stepScaling (ν : ℝ) {k : ℝ} (hk : k ≠ 0) (w : Wind) :
    poiseuillePCDReactionForm ν k w =
      k • ((2 / k) • (innerSL ℝ).bilinearComp poissonVolumeValue poissonVolumeValue +
        pcdPressureConservativeForm S ν w) := by
  have h : k * (2 / k) = 2 := by field_simp
  simp only [poiseuillePCDReactionForm, smul_add, smul_smul, h]

/-- The time-step pressure matrix assembled from the convection–diffusion–reaction
form, with physical free nodal trial and test shapes. -/
def poiseuillePCDReactionMatrix (ν k : ℝ) (w : Wind) : Matrix J J ℝ :=
  (poiseuillePCDReactionForm ν k w).gramMatrix
    (fun i => (poiseuillePCDPressureBasis M i : H))

/-- Assembly of the original volume mass and conservative spatial forms gives
$2M_p + k F_p$ in the common auxiliary basis. -/
theorem poiseuillePCDReactionMatrix_eq (ν k : ℝ) (w : Wind) :
    poiseuillePCDReactionMatrix M ν k w =
      (2 : ℝ) • poiseuillePCDPressureMass M + k • poiseuillePCDOseen M ν w := by
  ext i j
  rfl

set_option maxHeartbeats 800000 in
-- Rewriting the physical Gram entries compares the nested Sobolev and volume carriers.
/-- Each entry tests the step form on the column pressure shape against
the row pressure shape. The conservative derivative acts on the test. -/
theorem poiseuillePCDReactionMatrix_apply (ν k : ℝ) (w : Wind) (i j : J) :
    let u := (poiseuillePCDPressureBasis M j : H)
    let v := (poiseuillePCDPressureBasis M i : H)
    poiseuillePCDReactionMatrix M ν k w i j =
      2 * (∫ x, fn u x * fn v x ∂μ) +
        k * (ν * Elliptic.dirichletForm S u v -
          ∫ x, ⟪w x, gradFn v x⟫_ℝ * fn u x ∂μ) := by
  dsimp only
  rw [poiseuillePCDReactionMatrix_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    poiseuillePCDPressureMass, poissonMassMatrix_apply, poiseuillePCDOseen,
    pcdMixedOseenMatrix_apply]
  rfl

/-- Both positive definiteness and invertibility of the volume mass follow
from the physical free basis. -/
theorem poiseuillePCDPressureMass_posDef : (poiseuillePCDPressureMass M).PosDef :=
  poissonMassMatrix_posDef (poiseuillePCDPressureBasis M)

/-- The assembled mixed Laplacian is positive definite because the physical
outlet has positive arclength. -/
theorem poiseuillePCDLaplacian_posDef : (poiseuillePCDLaplacian M).PosDef := by
  have hconv : Convex ℝ (S : Set V) :=
    ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hμ : volume (S : Set V) ≠ ⊤ := squareStokesBoundaryData.isBounded.measure_lt_top.ne
  have hc := SobolevEuclidean.isCompactEmbedding_toLp_self_of_isSobolevExtensionDomain
    (p := (2 : NNReal)) (squareStokes_isSobolevExtensionDomainAll.isSobolevExtensionDomain 2) hμ
  rw [toLpₗ_self] at hc
  exact pcdMixedLaplacianMatrix_posDef T poiseuille_outlet_pos.ne'
    hconv.isPreconnected hc inf_le_right (poiseuillePCDPressureBasis M)

/-- The auxiliary pressure reaction matrix tends to twice its mass at a
fixed wind and viscosity. -/
theorem poiseuillePCDReactionMatrix_tendsto (ν : ℝ) (w : Wind) :
    Tendsto (fun k => poiseuillePCDReactionMatrix M ν k w) (𝓝 0)
      (𝓝 ((2 : ℝ) • poiseuillePCDPressureMass M)) := by
  simp_rw [poiseuillePCDReactionMatrix_eq]
  have hc : Continuous (fun k : ℝ => (2 : ℝ) • poiseuillePCDPressureMass M +
      k • poiseuillePCDOseen M ν w) := continuous_const.add (continuous_id.smul continuous_const)
  simpa only [zero_smul, add_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto

/-- The assembled reaction block is nonsingular for all sufficiently small
time steps at fixed wind and viscosity. -/
theorem poiseuillePCDReactionMatrix_eventually_isUnit (ν : ℝ) (w : Wind) :
    ∀ᶠ k in 𝓝 (0 : ℝ), IsUnit (poiseuillePCDReactionMatrix M ν k w) := by
  have hpos := (poiseuillePCDPressureMass_posDef M).smul (by norm_num : 0 < (2 : ℝ))
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit).ne_zero
  have ht := (continuous_id.matrix_det.tendsto _).comp (poiseuillePCDReactionMatrix_tendsto M ν w)
  filter_upwards [ht.eventually (isOpen_ne.mem_nhds hdet)] with k hk
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hk)

/-- The exact §10.3 small-step PCD limit with the assembled auxiliary
Laplacian on the free pressure index. -/
theorem poiseuillePCD_small_step (ν : ℝ) (w : Wind) :
    Tendsto (fun k => pressureConvectionDiffusionPreconditioner (poiseuillePCDPressureMass M)
      (poiseuillePCDReactionMatrix M ν k w) (poiseuillePCDLaplacian M)) (𝓝 0)
      (𝓝 ((2 : ℝ)⁻¹ • poiseuillePCDLaplacian M)) :=
  small_step_pcd_schur _ _ _ (poiseuillePCDPressureMass_posDef M).isUnit
    (poiseuillePCDReactionMatrix_tendsto M ν w)

end Assembly

end

end ElmanSilvesterWathen.Chapter10
