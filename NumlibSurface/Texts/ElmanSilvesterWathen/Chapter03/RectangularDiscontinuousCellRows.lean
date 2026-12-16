/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PoissonRectangleRefinement
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBoundaryBasics
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleLift
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementPressure
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesZeroBoundaryVelocity

/-!
# Elman, Silvester and Wathen, Chapter 3: Center-node divergence rows for discontinuous pressure

The scalar center lift gives two homogeneous conforming velocities on each rectangle. The derivative
in their signed pressure pairing can be moved onto the physical affine pressure using a cell trace
family. This realizes the Cartesian rows on the fitted mesh. The mean-zero pressure gauge also
permits testing with a cell indicator after subtracting a global constant. This material accompanies
Chapter 3 of [elman2014finite].
-/

open Approximation EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal Matrix

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)

private def singletonRectanglePartition (T : PoissonRectangle) :
    PoissonRectanglePartition T.cell Unit where
  cells _ := T
  cell_le _ := le_rfl
  pairwise_disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  ae_union := Filter.EventuallyEqSet.of_eq (Set.iUnion_const _)

private theorem singletonRectanglePartition_faceToFace (T : PoissonRectangle) :
    (singletonRectanglePartition T).FaceToFace :=
  fun _ _ h => (h (Subsingleton.elim _ _)).elim

private def rectangleCellTriangulation (T : PoissonRectangle) : Triangulation T.cell :=
  (singletonRectanglePartition T).diagonalTriangulation (singletonRectanglePartition_faceToFace T)

/-- The physical boundary data of a rectangle, obtained from its diagonal split. -/
def stokesRectangleCellBoundaryData (T : PoissonRectangle) : BoundaryData T.cell :=
  (rectangleCellTriangulation T).boundaryData

/-- The cell trace family of a rectangle. Its artificial diagonal lies in the
open cell, by regular openness, and contributes no exterior boundary trace. -/
def stokesRectangleCellTraceFamily (T : PoissonRectangle) :
    (stokesRectangleCellBoundaryData T).TraceFamily :=
  (rectangleCellTriangulation T).traceFamily
    ((rectangleCellTriangulation T).interiorEdgesSubset_of_regularOpen T.regularOpen_cell)

set_option maxHeartbeats 1400000 in
-- The physical side refinement identifies the four rectangle sides with exterior triangle edges.
/-- The physical boundary measure of a rectangle is exactly the sum of the
arclength measures of its four whole sides. -/
theorem stokesRectangleCellBoundaryData_measure_eq_sum_sides (T : PoissonRectangle) :
    (stokesRectangleCellBoundaryData T).σ =
      ∑ a : Fin 4, edgeMeasure (T.vertex (PoissonRectangle.edgeStart a))
        (T.vertex (PoissonRectangle.edgeEnd a)) := by
  classical
  let P := singletonRectanglePartition T
  let hP := singletonRectanglePartition_faceToFace T
  let M := P.diagonalMesh hP
  let R := P.diagonalSideRefinement hP
  let τ := M.triangulation
  have hphysical (e : τ.elems × Fin 3) :
      M.IsPhysicalIncidence e ↔ e ∈ τ.boundaryEdges := by
    rw [Triangulation.mem_boundaryEdges]
    constructor
    · rintro (h | ⟨S, b, _, hne⟩)
      · exact h
      · exact (hne (Subsingleton.elim _ _)).elim
    · exact Or.inl
  let equiv : Unit × Fin 4 ≃ {e // e ∈ τ.boundaryEdges} :=
    R.side.trans (Equiv.subtypeEquivRight hphysical)
  let sideMeasure (e : τ.elems × Fin 3) :=
    edgeMeasure (e.1.val e.2) (e.1.val (e.2 + 1))
  calc
    (stokesRectangleCellBoundaryData T).σ =
        ∑ e ∈ τ.boundaryEdges, sideMeasure e := rfl
    _ = ∑ e : {e // e ∈ τ.boundaryEdges}, sideMeasure e.val :=
      Finset.sum_subtype _ (fun _ => Iff.rfl) _
    _ = ∑ e : Unit × Fin 4, sideMeasure (equiv e).val :=
      (Equiv.sum_comp equiv (fun e => sideMeasure e.val)).symm
    _ = ∑ e : Unit × Fin 4, poissonRectangleSideMeasure M e := by
      refine Finset.sum_congr rfl fun e _ => ?_
      exact poissonRectangleSideMeasure_eq_triangleEdge M R e
    _ = ∑ a : Fin 4, edgeMeasure (T.vertex (PoissonRectangle.edgeStart a))
        (T.vertex (PoissonRectangle.edgeEnd a)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_unique]
      rfl

private def rectangleLowerLeft (T : PoissonRectangle) : ℝ × ℝ :=
  (T.coordLower 0, T.coordLower 1)

private def physicalPressureShape (T : PoissonRectangle) (b : Fin 3) : V → ℝ :=
  stokesRectPMinusOneShape (rectangleLowerLeft T) T.width T.height b

private theorem physicalPressureShape_contDiff (T : PoissonRectangle) (b : Fin 3) :
    ContDiff ℝ 1 (physicalPressureShape T b) := by
  fin_cases b
  · exact contDiff_const
  · change ContDiff ℝ 1 (fun x : V => 2 * (x 0 - T.coordLower 0) / T.width - 1)
    fun_prop
  · change ContDiff ℝ 1 (fun x : V => 2 * (x 1 - T.coordLower 1) / T.height - 1)
    fun_prop

private def physicalPressureDeriv (T : PoissonRectangle) (a : Fin 2) (b : Fin 3) : ℝ :=
  (![![0, 2 / T.width, 0], ![0, 0, 2 / T.height]] : Fin 2 → Fin 3 → ℝ) a b

private theorem physicalPressureShape_partial (T : PoissonRectangle) (a : Fin 2)
    (b : Fin 3) (x : V) :
    fderiv ℝ (physicalPressureShape T b) x (EuclideanSpace.single a 1) =
      physicalPressureDeriv T a b := by
  have h (k : Fin 2) (d : ℝ) :
      HasFDerivAt (fun y : V => 2 * (y k - T.coordLower k) / d - 1)
        ((2 / d : ℝ) • (EuclideanSpace.proj k : V →L[ℝ] ℝ)) x := by
    rw [show (fun y : V => 2 * (y k - T.coordLower k) / d - 1) =
        (fun y : V => (2 / d) * (y k - T.coordLower k) - 1) by
      funext y
      ring]
    exact ((((EuclideanSpace.proj k : V →L[ℝ] ℝ).hasFDerivAt.sub_const
      (T.coordLower k)).const_mul (2 / d : ℝ)).sub_const (1 : ℝ))
  fin_cases b
  · change fderiv ℝ (fun _ : V => (1 : ℝ)) x (EuclideanSpace.single a 1) = _
    rw [fderiv_const_apply, zero_apply]
    fin_cases a <;> rfl
  · change fderiv ℝ (fun y : V => 2 * (y 0 - T.coordLower 0) / T.width - 1) x
      (EuclideanSpace.single a 1) = _
    rw [(h 0 T.width).fderiv]
    fin_cases a <;> norm_num [physicalPressureDeriv, EuclideanSpace.single,
      smul_apply, smul_eq_mul]
  · change fderiv ℝ (fun y : V => 2 * (y 1 - T.coordLower 1) / T.height - 1) x
      (EuclideanSpace.single a 1) = _
    rw [(h 1 T.height).fderiv]
    fin_cases a <;> norm_num [physicalPressureDeriv, EuclideanSpace.single,
      smul_apply, smul_eq_mul]

private theorem rectangleCell_bounded {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (i : I) :
    Bornology.IsBounded ((M.cells i).cell : Set V) :=
  M.triangulation.isBounded.subset (M.cell_le i)

/-- The physical affine pressure basis on one fitted rectangle,
extended by zero to the rest of the mesh. -/
def stokesRectPhysicalPressureBasis {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (i : I) (b : Fin 3) : StokesPressure Ω :=
  stokesRectPMinusOneCellPressure (stokesRectangleElementPartition M) i
    (rectangleCell_bounded M i) (rectangleLowerLeft (M.cells i))
    (M.cells i).width (M.cells i).height b

/-- The basis is represented by the translated Cartesian shape on its own cell
and is zero on the other cells almost everywhere. -/
theorem stokesRectPhysicalPressureBasis_ae {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (i : I) (b : Fin 3) :
    let T := M.cells i
    (stokesRectPhysicalPressureBasis M i b : V → ℝ) =ᵐ[μ[Ω]]
      (T.cell : Set V).indicator
        (stokesRectPMinusOneShape (T.coordLower 0, T.coordLower 1) T.width T.height b) := by
  unfold stokesRectPhysicalPressureBasis stokesRectPMinusOneCellPressure
  exact stokesCellPressureExtension_ae (stokesRectangleElementPartition M) i _ _

/-- The physical discontinuous affine pressure space on the fitted mesh. -/
def stokesRectPhysicalPMinusOne {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) : Submodule ℝ (StokesPressure Ω) :=
  stokesRectCellwisePMinusOne (stokesRectangleElementPartition M) (rectangleCell_bounded M)
    (fun i => rectangleLowerLeft (M.cells i)) (fun i => (M.cells i).width)
    (fun i => (M.cells i).height)

/-- Each zero-extended physical affine basis function is a discrete pressure. -/
theorem stokesRectPhysicalPressureBasis_mem {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (i : I) (b : Fin 3) :
    stokesRectPhysicalPressureBasis M i b ∈ stokesRectPhysicalPMinusOne M :=
  Submodule.subset_span ⟨(i, b), rfl⟩

private theorem stokesPressureForm_physicalPressureBasis {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (i : I) (b : Fin 3) (u : StokesVelocity Ω) :
    stokesPressureForm Ω (stokesRectPhysicalPressureBasis M i b) u =
      ∫ x in ((M.cells i).cell : Set V),
        physicalPressureShape (M.cells i) b x * stokesDivergence Ω u x := by
  unfold stokesRectPhysicalPressureBasis stokesRectPMinusOneCellPressure
  exact stokesPressureForm_cellExtension (stokesRectangleElementPartition M) i _ _ u

private theorem rectangleCenterBubble_contDiff (T : PoissonRectangle) :
    ContDiff ℝ 1 (poissonRectangleBubble T none) :=
  (referenceTensorShape_contDiff q2Axis (poissonBubbleTensorIndex none) 1).comp
    (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))

private theorem rectangleCenterBubble_local_row (T : PoissonRectangle)
    (w : H[T.cell]) (hw : fn w =ᵐ[μ[T.cell]] poissonRectangleBubble T none)
    (a : Fin 2) (b : Fin 3) :
    -(∫ x in (T.cell : Set V), physicalPressureShape T b x *
      weakDeriv w (MultiIndexLE.single a) x) =
      stokesRectPMinusOneDivergenceTranspose T.width T.height a b := by
  let B := stokesRectangleCellBoundaryData T
  let tr := stokesRectangleCellTraceFamily T
  let p := physicalPressureShape T b
  let φ := poissonRectangleBubble T none
  have hpC := physicalPressureShape_contDiff T b
  obtain ⟨q, hq⟩ := ((hpC.contDiffOn.contDiffOnClosure T.cell.isOpen
    ).memSobolevMultiIndex_of_isBounded T.cell B.isBounded 2).exists_sobolevMultiIndex
  have hder : weakDeriv q (MultiIndexLE.single a) =ᵐ[μ[T.cell]]
      fun _ => physicalPressureDeriv T a b :=
    (SobolevEuclidean.weakDeriv_single_ae_eq_fderiv q hpC hq a).trans
      (Filter.Eventually.of_forall (physicalPressureShape_partial T a b))
  have ht : tr.traceL 2 ENNReal.ofNat_ne_top w = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    refine (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top w φ hw
      (rectangleCenterBubble_contDiff T).continuous.continuousOn).trans ?_
    exact B.ae_mem_frontier.mono fun x hx => poissonRectangleCenterBubble_eq_zero_on_frontier T hx
  have hg := tr.green 2 2 ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top q w a
  rw [ht] at hg
  have hz : (∫ x, tr.traceL 2 ENNReal.ofNat_ne_top q x *
      (0 : Lp ℝ 2 B.σ) x * B.ν x a ∂B.σ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 B.σ] with x hx
    rw [hx, Pi.zero_apply, mul_zero, zero_mul]
  have hfirst : (∫ x, weakDeriv q (MultiIndexLE.single a) x * fn w x ∂μ[T.cell]) =
      physicalPressureDeriv T a b * (∫ x, φ x ∂μ[T.cell]) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hder, hw] with x hx hx'
    rw [hx, hx']
  have hsecond : (∫ x, fn q x * weakDeriv w (MultiIndexLE.single a) x ∂μ[T.cell]) =
      ∫ x, p x * weakDeriv w (MultiIndexLE.single a) x ∂μ[T.cell] := by
    apply integral_congr_ae
    filter_upwards [hq] with x hx
    rw [hx]
  rw [hfirst, hsecond, hz] at hg
  calc
    _ = physicalPressureDeriv T a b * (∫ x, φ x ∂μ[T.cell]) := by linarith only [hg]
    _ = _ := by
      rw [poissonRectangleBubble_center_integral,
        stokesRectPMinusOneDivergenceTranspose_eq T.width_pos T.height_pos]
      fin_cases a <;> fin_cases b <;> norm_num [physicalPressureDeriv] <;>
        field_simp [T.width_pos.ne', T.height_pos.ne'] <;> norm_num

private theorem stokesDivergence_singleComponent {Ω : Opens V} (w : H[Ω]) (a : Fin 2) :
    stokesDivergence Ω (WithLp.toLp 2 fun c : Fin 2 => if c = a then w else 0) =
      weakDeriv w (MultiIndexLE.single a) := by
  rw [stokesDivergence_apply, Finset.sum_eq_single a]
  · simp
  · intro c _ hc
    change weakDeriv (if c = a then w else 0) (MultiIndexLE.single c) = 0
    rw [ite_eq_right hc]
    exact (weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume
      (MultiIndexLE.single c)).map_zero
  · simp

open Classical in
/-- **Equations (3.61)–(3.63)** of [elman2014finite]. The ambient conforming
$Q_2$ velocity with the center bubble in component `a` on cell `j`
pairs with the discontinuous physical pressure basis by the Cartesian
row there and by zero on other cells. The signed row uses minus the
library's positive pressure-divergence pairing. -/
theorem stokesRectDiscontinuousConformingCellRows {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (j : I) (a : Fin 2) :
    ∃ (u : stokesZeroBoundaryVelocity Ω) (F : V → ℝ),
      ContinuousOn F (closure (Ω : Set V)) ∧
      EqOn F 0 (frontier (Ω : Set V)) ∧
      EqOn F (((M.cells j).cell : Set V).indicator (poissonRectangleBubble (M.cells j) none))
        (closure (Ω : Set V)) ∧
      (∀ c, fn ((u : StokesVelocity Ω) c) =ᵐ[μ[Ω]] if c = a then F else 0) ∧
      EqOn F (poissonRectangleBubble (M.cells j) none) (closure ((M.cells j).cell : Set V)) ∧
      (∀ i, i ≠ j → EqOn F 0 (closure ((M.cells i).cell : Set V))) ∧
      ∀ i b, -stokesPressureForm Ω (stokesRectPhysicalPressureBasis M i b) u =
        if i = j then
          stokesRectPMinusOneDivergenceTranspose (M.cells j).width (M.cells j).height a b
        else 0 := by
  classical
  obtain ⟨w, F, hF, hw, hboundary, hj, hzero⟩ := exists_poissonRectangleCenterBubbleLift M j
  have hw₀ : w ∈ SobolevEuclideanZero 2 1 2 Ω :=
    SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier ENNReal.ofNat_ne_top
      w hw hF hboundary
  let u : StokesVelocity Ω := WithLp.toLp 2 fun c => if c = a then w else 0
  have hu : u ∈ stokesZeroBoundaryVelocity Ω := by
    intro c
    change (if c = a then w else 0) ∈ SobolevEuclideanZero 2 1 2 Ω
    split
    · exact hw₀
    · exact Submodule.zero_mem _
  refine ⟨⟨u, hu⟩, F, hF, hboundary, ?_, ?_, hj, hzero, ?_⟩
  · intro x hx
    by_cases htarget : x ∈ ((M.cells j).cell : Set V)
    · rw [indicator_of_mem htarget]
      exact hj (subset_closure htarget)
    · rw [indicator_of_notMem htarget]
      obtain ⟨t, ht⟩ := mem_iUnion.mp (M.triangulation.closure_eq_iUnion_closedK ▸ hx)
      let i := M.owner t
      have hi : x ∈ closure ((M.cells i).cell : Set V) := M.triangle_in_cell t ht
      by_cases h : i = j
      · have hxj : x ∈ closure ((M.cells j).cell : Set V) := h ▸ hi
        refine (hj hxj).trans (poissonRectangleCenterBubble_eq_zero_on_frontier (M.cells j) ?_)
        rw [(M.cells j).cell.isOpen.frontier_eq]
        exact ⟨hxj, htarget⟩
      · exact hzero i h hi
  · intro c
    change fn (if c = a then w else 0) =ᵐ[μ[Ω]] if c = a then F else 0
    by_cases h : c = a
    · simpa only [ite_eq_left h] using hw
    · simp only [ite_eq_right h]
      exact fn_zero
  intro i b
  change -stokesPressureForm Ω (stokesRectPhysicalPressureBasis M i b) u = _
  let wᵢ := poissonRectangleRestrictH1 M i w
  have hdiv : (stokesDivergence Ω u : V → ℝ) =ᵐ[μ[(M.cells i).cell]]
      weakDeriv wᵢ (MultiIndexLE.single a) := by
    rw [show stokesDivergence Ω u = weakDeriv w (MultiIndexLE.single a) from
      stokesDivergence_singleComponent w a]
    exact (weakDeriv_restrictL (M.cell_le i) w (MultiIndexLE.single a)).symm
  rw [stokesPressureForm_physicalPressureBasis,
    integral_congr_ae (hdiv.mono fun x hx => by rw [hx])]
  have hFᵢ : fn wᵢ =ᵐ[μ[(M.cells i).cell]] F :=
    (fn_restrictL (M.cell_le i) w).trans
      (ae_restrict_of_ae_restrict_of_subset (M.cell_le i) hw)
  have hcell : ∀ᵐ x ∂μ[(M.cells i).cell], x ∈ ((M.cells i).cell : Set V) :=
    ae_restrict_mem (M.cells i).cell.isOpen.measurableSet
  by_cases hi : i = j
  · subst i
    rw [ite_eq_left rfl]
    exact rectangleCenterBubble_local_row (M.cells j) wᵢ
      (hFᵢ.trans (hcell.mono fun _ hx => hj (subset_closure hx))) a b
  · have hwᵢ : wᵢ = 0 := by
      apply ext_of_fn_ae_eq
      have hzero' : F =ᵐ[μ[(M.cells i).cell]] (0 : V → ℝ) :=
        hcell.mono fun _ hx => hzero i hi (subset_closure hx)
      exact hFᵢ.trans (hzero'.trans fn_zero.symm)
    have hder : weakDeriv wᵢ (MultiIndexLE.single a) = 0 := by
      rw [hwᵢ]
      exact (weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 (M.cells i).cell volume
        (MultiIndexLE.single a)).map_zero
    rw [hder, ite_eq_right hi]
    have hz : (∫ x in ((M.cells i).cell : Set V), physicalPressureShape (M.cells i) b x *
        (0 : StokesPressure (M.cells i).cell) x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero ℝ 2 μ[(M.cells i).cell]] with x hx
      rw [hx, Pi.zero_apply, mul_zero]
    rw [hz, neg_zero]

section CellFlux

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)

/-- The constant column of the physical pressure basis is the cell indicator. -/
theorem stokesRectPhysicalPressureBasis_zero (i : I) :
    stokesRectPhysicalPressureBasis M i 0 = stokesRectanglePressureBasis M i := rfl

variable [IsFiniteMeasure μ[Ω]]

private theorem stokesRectanglePressureBasis_sum_one [Fintype I] :
    (∑ i, stokesRectanglePressureBasis M i) = stokesConstantPressure Ω := by
  classical
  apply Lp.ext
  refine (Lp.coeFn_fun_finsetSum Finset.univ (stokesRectanglePressureBasis M)).trans ?_
  have hcover : ∀ᵐ x ∂μ[Ω], x ∈ ⋃ i, ((M.cells i).cell : Set V) := by
    filter_upwards [M.ae_union.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    exact hx.mpr hxΩ
  have hb (i : I) := stokesRectanglePressureBasis_ae M i
  have hconst : (stokesConstantPressure Ω : V → ℝ) =ᵐ[μ[Ω]] fun _ => 1 :=
    (memLp_const (μ := μ[Ω]) (p := 2) (1 : ℝ)).coeFn_toLp
  filter_upwards [ae_all_iff.2 hb, hconst, hcover] with x hx hx₁ hxu
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxu
  rw [hx₁, Finset.sum_eq_single i]
  · rw [hx i, indicator_of_mem hi]
  · intro k _ hk
    rw [hx k, indicator_of_notMem]
    exact fun hm => Set.disjoint_left.mp (M.pairwise_disjoint hk) hm hi
  · simp

/-- The physical discontinuous affine space contains the global constant one. -/
theorem stokesConstantPressure_mem_rectPhysicalPMinusOne [Finite I] :
    stokesConstantPressure Ω ∈ stokesRectPhysicalPMinusOne M := by
  let _ := Fintype.ofFinite I
  rw [← stokesRectanglePressureBasis_sum_one M]
  apply Submodule.sum_mem
  intro i _
  rw [← stokesRectPhysicalPressureBasis_zero M i]
  exact stokesRectPhysicalPressureBasis_mem M i 0

/-- Subtracting the global mean keeps the cell indicator in the physical
discontinuous affine space and puts it in the mean-zero gauge. -/
theorem stokesRectCenteredCellIndicator_mem [Finite I] (i : I) :
    stokesPressureMeanZeroProjection Ω (stokesRectanglePressureBasis M i) ∈
      stokesRectPhysicalPMinusOne M ⊓ stokesMeanZeroPressure Ω := by
  refine ⟨?_, stokesPressureMeanZeroProjection_mem Ω _⟩
  rw [stokesPressureMeanZeroProjection_eq_sub_average]
  refine (stokesRectPhysicalPMinusOne M).sub_mem ?_ ?_
  · rw [← stokesRectPhysicalPressureBasis_zero M i]
    exact stokesRectPhysicalPressureBasis_mem M i 0
  · exact (stokesRectPhysicalPMinusOne M).smul_mem _
      (stokesConstantPressure_mem_rectPhysicalPMinusOne M)

/-- For a velocity with zero integrated divergence, the centered cell
indicator has the same pairing as the actual outward cell flux. -/
theorem stokesRectPressureForm_centeredCellIndicator_eq_flux
    (i : I) (u : StokesVelocity Ω)
    (hflux : (∫ x in (Ω : Set V), stokesDivergence Ω u x) = 0) :
    stokesPressureForm Ω (stokesPressureMeanZeroProjection Ω (stokesRectanglePressureBasis M i)) u =
      stokesBoundaryFlux (M.cells i).cell (stokesRectangleCellBoundaryData (M.cells i))
        (stokesRectangleCellTraceFamily (M.cells i))
        (stokesCellVelocityRestrict (stokesRectangleElementPartition M) i u) := by
  rw [stokesPressureForm_meanZeroProjection_eq Ω _ hflux]
  exact stokesCellConstantPressure_eq_boundaryFlux (stokesRectangleElementPartition M) i
    (stokesRectangleCellBoundaryData (M.cells i)) (stokesRectangleCellTraceFamily (M.cells i)) u

/-- **Equation (3.64)** of [elman2014finite] on fitted rectangles. If the
velocity has zero total physical flux, testing the continuity equation with
mean-zero discontinuous affine pressures gives zero net outward flux on
every cell. The argument applies also to compatible nonhomogeneous data. -/
theorem stokesRectDiscontinuous_netFlux_zero_of_meanZero [Finite I]
    (hI : M.triangulation.InteriorEdgesSubset) (u : StokesVelocity Ω)
    (hflux : stokesBoundaryFlux Ω M.triangulation.boundaryData
      (M.triangulation.traceFamily hI) u = 0)
    (hdiv : ∀ q : ↥(stokesRectPhysicalPMinusOne M ⊓ stokesMeanZeroPressure Ω),
      stokesPressureForm Ω q u = 0) (i : I) :
    stokesBoundaryFlux (M.cells i).cell (stokesRectangleCellBoundaryData (M.cells i))
      (stokesRectangleCellTraceFamily (M.cells i))
      (stokesCellVelocityRestrict (stokesRectangleElementPartition M) i u) = 0 := by
  have hvol : (∫ x in (Ω : Set V), stokesDivergence Ω u x) = 0 := by
    rw [stokesDivergence_integral_eq_flux Ω (M.triangulation.traceFamily hI)]
    simpa only [stokesBoundaryFlux, mul_comm] using hflux
  rw [← stokesRectPressureForm_centeredCellIndicator_eq_flux M i u hvol]
  exact hdiv ⟨_, stokesRectCenteredCellIndicator_mem M i⟩

end CellFlux

end
end ElmanSilvesterWathen.Chapter03
