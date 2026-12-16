/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section04
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.StreamlineError

/-!
# Elman, Silvester and Wathen, Chapter 1: Poisson residuals on triangular and rectangular meshes

The residual localization of [elman2014finite], §1.5.2, uses the volume residual $f+\Delta u_h$, its
cell average, and the two outward half jumps on an interior edge. The cell Laplacian vanishes for
the conforming triangular $P_1$ and fitted axis-aligned rectangular $Q_1$ spaces. The rectangular
identity uses arclength and matching test traces on the physical sides or their refinement subedges.

## Deviations from the source

On the Neumann part, the flux subtracted from the volume residual is the outward numerical flux
minus the prescribed datum. This gives the sign of the natural load in the weak equation. The
formula includes the homogeneous case of the text.

The identity on subdivided sides sums exactly the physical subedge pairings. The two incidences of a
shared subedge contribute equal half jumps, and refinement edges within one rectangle cancel.
-/

namespace ElmanSilvesterWathen.Chapter01

open Chapter06 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₁[" D "]" => SobolevEuclidean 2 1 2 D
local notation "H₂[" D "]" => SobolevEuclidean 2 2 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "L²[" D "]" => Lp ℝ 2 μ[D]
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {Ω : Opens V} (mesh : Triangulation Ω)

local notation "K°[" T "]" => mesh.Kopens T
local notation "ΓN[" D "]" => (frontier (Ω : Set V) \ D)

private abbrev cellEdgeMeasure (T : mesh.elems) (a : Fin 3) : Measure V :=
  edgeMeasure (T.val a) (T.val (a + 1))

/-- The volume and flux residuals attached to each open triangle and each
incidence of a triangle and an edge. -/
structure PoissonTriangleResiduals where
  /-- The square-integrable cell residual. -/
  cell : ∀ T : mesh.elems, L²[K°[T]]
  /-- The flux residual measured with the arclength of the edge. -/
  edge : mesh.elems → Fin 3 → V → ℝ

/-- **Equations (1.91)–(1.93)** of [elman2014finite]. The broken Poisson
residual is the no-wind, unit-diffusion case of the physical triangle residual. -/
def poissonResiduals (ΓD : Set V) (f : L²[Ω])
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (w : ∀ T : mesh.elems, H₂[K°[T]]) : PoissonTriangleResiduals mesh :=
  ⟨fun T => triangulationCellResidual mesh 1 f 0 T (w T),
    triangulationEdgeResidual mesh ΓD gN w⟩

/-- The cell average $R_T^0$ used to supply constant data to the correction
problem in (1.94). -/
def poissonResidualCellMean (r : PoissonTriangleResiduals mesh) (T : mesh.elems) : ℝ :=
  elementResidualMean (r.cell T)

private theorem windDerivative_zero_apply (D : Opens V) (u : H₁[D]) :
    windDerivative D (0 : Lp V ⊤ μ[D]) u = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  exact (coeFn_windDerivative D 0 u).trans (by
    filter_upwards [Lp.coeFn_zero V (⊤ : ℝ≥0∞) μ[D]] with x hx
    change (0 : Lp V ⊤ μ[D]) x = 0 at hx
    simp only [hx, inner_zero_left, Pi.zero_apply])

/-- The cell residual is exactly the restriction of the load plus the broken
Laplacian, with no differentiation across the interfaces. -/
theorem poissonResiduals_cell (ΓD : Set V) (f : L²[Ω])
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (w : ∀ T : mesh.elems, H₂[K°[T]]) (T : mesh.elems) :
    (poissonResiduals mesh ΓD f gN w).cell T =
      Lp.monoMeasureL (μ := μ[Ω]) (ν := μ[K°[T]])
        (Measure.restrict_mono (mesh.K_subset T) le_rfl) f +
        sobolevLaplacianL K°[T] (w T) := by
  let hμ : μ[K°[T]] ≤ μ[Ω] := Measure.restrict_mono (mesh.K_subset T) le_rfl
  let w0 : Lp V ⊤ μ[Ω] := 0
  let hw := (Lp.memLp w0).mono_measure hμ
  change elementResidual 1 (Lp.monoMeasureL hμ f) (hw.toLp w0)
    (transportLowerOrder (w T)) (sobolevLaplacianL K°[T] (w T)) = _
  have hz : hw.toLp w0 = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    exact (hw.coeFn_toLp).trans (ae_mono hμ (Lp.coeFn_zero V (⊤ : ℝ≥0∞) μ[Ω]))
  simp only [elementResidual, hz, windDerivative_zero_apply, one_smul, sub_zero]

/-- Each incidence of an interior edge takes half the sum of the outward
normal derivatives of the two incident triangles. -/
theorem poissonResiduals_interior (ΓD : Set V) (f : L²[Ω])
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (w : ∀ T : mesh.elems, H₂[K°[T]]) {T S : mesh.elems} {a b : Fin 3}
    (hp : mesh.IsPartner T a S b) (x : V) :
    (poissonResiduals mesh ΓD f gN w).edge T a x =
      (triangulationOutwardFlux mesh w T x + triangulationOutwardFlux mesh w S x) / 2 := by
  have hs := (Triangulation.partner_unique hp
    (mesh.isPartner_partner T a hp.not_isBoundaryEdge)).1
  simp only [poissonResiduals, triangulationEdgeResidual, dite_eq_right hp.not_isBoundaryEdge,
    hs, edgeResidual, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- On a boundary incidence, the numerical outward flux minus the Neumann
datum contributes on the natural portion of the edge. -/
theorem poissonResiduals_boundary (ΓD : Set V) (f : L²[Ω])
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (w : ∀ T : mesh.elems, H₂[K°[T]]) {T : mesh.elems} {a : Fin 3}
    (hb : mesh.IsBoundaryEdge T a) :
    (poissonResiduals mesh ΓD f gN w).edge T a =
      ΓN[ΓD].indicator (fun x => triangulationOutwardFlux mesh w T x - gN x) := by
  simp only [poissonResiduals, triangulationEdgeResidual, dite_eq_left hb, edgeResidual]
  rfl

/-- Sum of volume pairings minus the edge pairings with the physical cell
traces in (1.93). Each interior edge is represented by its two incidences. -/
def poissonResidualAction (r : PoissonTriangleResiduals mesh) (v : H₁[Ω]) : ℝ :=
  ∑ T, (⟪r.cell T, weakDeriv (triangulationRestrictH1 mesh T v) 0⟫_ℝ -
    ∑ a : Fin 3, ∫ x, r.edge T a x * mesh.elemTraceL 2 p₂ T v x ∂cellEdgeMeasure mesh T a)

private theorem poissonResidualAction_eq_load_sub_form (hI : mesh.InteriorEdgesSubset)
    {ΓD : Set V} (hΓD : MeasurableSet ΓD) (f : L²[Ω])
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (uh v : H₁[Ω]) (w : ∀ T : mesh.elems, H₂[K°[T]])
    (hw : ∀ T, transportLowerOrder (w T) = triangulationRestrictH1 mesh T uh)
    (hv : poissonBoundaryTrace (mesh.traceFamily hI) ΓD v = 0) :
    poissonWeakLoad Ω (poissonBoundaryTrace (mesh.traceFamily hI) ΓN[ΓD]) f gN v -
      Elliptic.dirichletForm Ω uh v =
    poissonResidualAction mesh (poissonResiduals mesh ΓD f gN w) v := by
  let τ := poissonBoundaryTrace (mesh.traceFamily hI) ΓN[ΓD]
  have hload : convectionDiffusionLoad Ω 1 τ f gN v = poissonWeakLoad Ω τ f gN v := by
    change Elliptic.load Ω f v + 1 * ⟪gN, τ v⟫_ℝ = Elliptic.load Ω f v + ⟪gN, τ v⟫_ℝ
    rw [one_mul]
  have h := triangulationResidualAction_eq_load_sub_form mesh hI hΓD 1 f 0 gN uh v w hw hv
  change convectionDiffusionLoad Ω 1 τ f gN v - _ = _ at h
  rw [hload] at h
  simpa only [poissonResidualAction, poissonResiduals, triangulationResidualAction,
    convectionDiffusionForm_apply, convectionForm_apply_inner, windDerivative_zero_apply,
    inner_zero_left, one_mul, add_zero] using h

/-- **Equation (1.93)** of [elman2014finite] with compatible broken $H^2$
comparison data. The exact weak solution only requires $H^1$ regularity. -/
theorem equation_1_93 (hI : mesh.InteriorEdgesSubset)
    {ΓD : Set V} (hΓD : MeasurableSet ΓD) (f : L²[Ω])
    {gD : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓD)}
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    {u : H₁[Ω]} (hu : isWeakPoissonSolution Ω
      (poissonBoundaryTrace (mesh.traceFamily hI) ΓD)
      (poissonBoundaryTrace (mesh.traceFamily hI) ΓN[ΓD]) gD gN f u)
    (uh : H₁[Ω]) (w : ∀ T : mesh.elems, H₂[K°[T]])
    (hw : ∀ T, transportLowerOrder (w T) = triangulationRestrictH1 mesh T uh)
    (v : poissonHomogeneousTraceSpace Ω (poissonBoundaryTrace (mesh.traceFamily hI) ΓD)) :
    Elliptic.dirichletForm Ω (u - uh) v =
      poissonResidualAction mesh (poissonResiduals mesh ΓD f gN w) v := by
  rw [map_sub, sub_apply, hu.2 v]
  exact poissonResidualAction_eq_load_sub_form mesh hI hΓD f gN uh v w hw v.property

private def triangleVolumePartition : PoissonElementPartition Ω (0 : Measure V) mesh.elems :=
  PoissonElementPartition.ofTriangulation mesh (fun _ => ∅)
    (fun _ => empty_subset _) (fun _ => MeasurableSet.empty) (by simp)
    (by
      intro T S h
      change (0 : Measure V) ((∅ : Set V) ∩ ∅) = 0
      simp)

/-- The conforming triangular $P_1$ carrier supplies compatible cell $H^2$
functions with zero broken Laplacian. -/
theorem poissonP1_brokenH2_exists :
    ∃ w : ∀ T : mesh.elems, mesh.polySpace 2 1 → H₂[K°[T]],
      (∀ T uh, transportLowerOrder (w T uh) =
        triangulationRestrictH1 mesh T (uh : H₁[Ω])) ∧
      ∀ T uh, sobolevLaplacianL K°[T] (w T uh) = 0 := by
  obtain ⟨B, hB⟩ := streamlineDiffusion_lowOrderSpace mesh (triangleVolumePartition mesh)
    (fun _ => rfl)
  exact ⟨fun T uh => B.cellH2 T uh, B.compatible, hB⟩

/-- The physical broken $H^2$ realization of a conforming triangular $P_1$
function. -/
def poissonP1CellH2 (uh : mesh.polySpace 2 1) (T : mesh.elems) : H₂[K°[T]] :=
  (poissonP1_brokenH2_exists mesh).choose T uh

/-- The lower-order part of the cellwise $H^2$ representative is the restriction of the
finite element function. -/
theorem poissonP1CellH2_lower (uh : mesh.polySpace 2 1) (T : mesh.elems) :
    transportLowerOrder (poissonP1CellH2 mesh uh T) =
      triangulationRestrictH1 mesh T (uh : H₁[Ω]) :=
  (poissonP1_brokenH2_exists mesh).choose_spec.1 T uh

/-- The cellwise $H^2$ representative of a piecewise linear finite element function is
harmonic in the cell. -/
theorem poissonP1CellH2_laplacian (uh : mesh.polySpace 2 1) (T : mesh.elems) :
    sobolevLaplacianL K°[T] (poissonP1CellH2 mesh uh T) = 0 :=
  (poissonP1_brokenH2_exists mesh).choose_spec.2 T uh

/-- The residuals of a concrete conforming triangular $P_1$ trial function. -/
def poissonP1Residuals (ΓD : Set V) (f : L²[Ω])
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (uh : mesh.polySpace 2 1) : PoissonTriangleResiduals mesh :=
  poissonResiduals mesh ΓD f gN (poissonP1CellH2 mesh uh)

/-- The interior residual of a conforming triangular $P_1$ function is the body
force restricted to the cell. -/
theorem poissonP1Residuals_cell (ΓD : Set V) (f : L²[Ω])
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (uh : mesh.polySpace 2 1) (T : mesh.elems) :
    (poissonP1Residuals mesh ΓD f gN uh).cell T =
      Lp.monoMeasureL (μ := μ[Ω]) (ν := μ[K°[T]])
        (Measure.restrict_mono (mesh.K_subset T) le_rfl) f := by
  rw [poissonP1Residuals, poissonResiduals_cell, poissonP1CellH2_laplacian, add_zero]

private theorem poissonP1CellGradient_exists (uh : mesh.polySpace 2 1) (T : mesh.elems) :
    ∃ g : Fin 2 → ℝ, ∀ i,
      fn (partialDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 2 K°[T] volume i
        (poissonP1CellH2 mesh uh T)) =ᵐ[μ[K°[T]]] fun _ => g i := by
  obtain ⟨q, hq, hrepr⟩ := triangulationP1_cell_rep mesh T uh
  let e := (basisFun (Fin 2) ℝ).toBasis
  have hcell : fn (transportLowerOrder (poissonP1CellH2 mesh uh T)) =ᵐ[μ[K°[T]]]
      MvPolynomial.evalBasis e q := by
    rw [poissonP1CellH2_lower]
    exact ((fn_restrictL (mesh.Kopens_le T) (uh : H₁[Ω])).trans hrepr).mono
      fun x hx => hx.trans (MvPolynomial.evalBasis_basisFun q x).symm
  refine ⟨fun i => (MvPolynomial.pderiv i q).coeff 0, fun i => ?_⟩
  have hd : (MvPolynomial.pderiv i q).totalDegree ≤ 0 :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).1
      (MvPolynomial.mem_restrictTotalDegree_of_forall_degree_lt fun m hm =>
        Nat.lt_succ_of_le (MvPolynomial.degree_le_of_mem_support_pderiv (k := 0)
          (fun j hj => (MvPolynomial.le_totalDegree hj).trans hq) hm))
  have hconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd)
  have hderiv := SobolevEuclidean.weakDeriv_single_ae_eq_fderiv
    (transportLowerOrder (poissonP1CellH2 mesh uh T))
    ((MvPolynomial.contDiff_evalBasis e q).of_le (by simp)) hcell i
  rw [partialDerivL_apply, fn_partialDeriv]
  refine hderiv.mono fun x hx => hx.trans ?_
  change fderiv ℝ (MvPolynomial.evalBasis e q) x (single i 1) = (MvPolynomial.pderiv i q).coeff 0
  rw [show single i (1 : ℝ) = e i from (basisFun_toBasis_apply _).symm,
    MvPolynomial.fderiv_evalBasis_apply_basis]
  conv_lhs => rw [hconst]
  exact MvPolynomial.evalBasis_C e ((MvPolynomial.pderiv i q).coeff 0) x

/-- Coordinate derivatives of the physical affine polynomial on a triangle. -/
def poissonP1CellGradient (uh : mesh.polySpace 2 1) (T : mesh.elems) : Fin 2 → ℝ :=
  (poissonP1CellGradient_exists mesh uh T).choose

/-- Each physical edge sees the constant cell gradient paired with its own
outward unit normal. -/
theorem poissonP1OutwardFlux_ae_eq (uh : mesh.polySpace 2 1) (T : mesh.elems) (a : Fin 3) :
    triangulationOutwardFlux mesh (poissonP1CellH2 mesh uh) T =ᵐ[cellEdgeMeasure mesh T a]
      fun _ => ∑ i, edgeNormal (T.val a) (T.val (a + 1)) (T.val (a + 2)) i *
        poissonP1CellGradient mesh uh T i := by
  let B := mesh.elemBoundaryData T
  let F := mesh.elemTraceFamily T
  let d (i : Fin 2) := partialDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 2 K°[T] volume i
    (poissonP1CellH2 mesh uh T)
  have ht (i : Fin 2) : (F.traceL 2 p₂ (d i) : V → ℝ) =ᵐ[cellEdgeMeasure mesh T a]
      fun _ => poissonP1CellGradient mesh uh T i := by
    apply ae_mono (edgeMeasure_le_triangleBoundaryMeasure T.val a)
    exact F.traceL_ae_eq 2 p₂ (d i) _
      ((poissonP1CellGradient_exists mesh uh T).choose_spec i) continuousOn_const
  filter_upwards [ae_all_iff.2 ht, ae_mem_openSegment (mesh.vertex_ne_vertex_add_one T a)]
    with x hx hseg
  change (∑ i, B.ν x i * F.traceL 2 p₂ (d i) x) = _
  have hnormal : B.ν x = edgeNormal (T.val a) (T.val (a + 1)) (T.val (a + 2)) :=
    triangleNormal_eq_of_mem_openSegment_rot (mesh.li T) a hseg
  rw [hnormal]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun r => _ * r) (hx i)

/-- **Equation (1.92)** of [elman2014finite] for conforming triangular $P_1$.
The two outward normals are opposite, so the half jump is the constant
difference of the two cell gradients paired with the first outward normal. -/
theorem poissonP1Residuals_interior_ae_eq (ΓD : Set V) (f : L²[Ω])
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    (uh : mesh.polySpace 2 1) {T S : mesh.elems} {a b : Fin 3}
    (hp : mesh.IsPartner T a S b) :
    (poissonP1Residuals mesh ΓD f gN uh).edge T a =ᵐ[cellEdgeMeasure mesh T a]
      fun _ => (∑ i, edgeNormal (T.val a) (T.val (a + 1)) (T.val (a + 2)) i *
        (poissonP1CellGradient mesh uh T i - poissonP1CellGradient mesh uh S i)) / 2 := by
  have hm : cellEdgeMeasure mesh S b = cellEdgeMeasure mesh T a := hp.edgeMeasure_eq
  have hs := poissonP1OutwardFlux_ae_eq mesh uh S b
  rw [hm] at hs
  filter_upwards [poissonP1OutwardFlux_ae_eq mesh uh T a, hs] with x hxT hxS
  rw [poissonP1Residuals, poissonResiduals_interior mesh ΓD f gN _ hp x, hxT, hxS]
  simp only [hp.edgeNormal_eq, PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib,
    mul_add, mul_neg, Finset.sum_add_distrib, sub_eq_add_neg]

/-- **Equation (1.93)** of [elman2014finite] on the actual conforming triangular
$P_1$ space, with physical edge traces and a measurable essential boundary.
The discrete function can in particular be a Poisson Galerkin solution. -/
theorem equation_1_93_P1 (hI : mesh.InteriorEdgesSubset)
    {ΓD : Set V} (hΓD : MeasurableSet ΓD) (f : L²[Ω])
    {gD : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓD)}
    (gN : Lp ℝ 2 (mesh.boundaryMeasure.restrict ΓN[ΓD]))
    {u : H₁[Ω]} (hu : isWeakPoissonSolution Ω
      (poissonBoundaryTrace (mesh.traceFamily hI) ΓD)
      (poissonBoundaryTrace (mesh.traceFamily hI) ΓN[ΓD]) gD gN f u)
    (uh : mesh.polySpace 2 1)
    (v : poissonHomogeneousTraceSpace Ω (poissonBoundaryTrace (mesh.traceFamily hI) ΓD)) :
    Elliptic.dirichletForm Ω (u - (uh : H₁[Ω])) v =
      poissonResidualAction mesh (poissonP1Residuals mesh ΓD f gN uh) v :=
  equation_1_93 mesh hI hΓD f gN hu uh (poissonP1CellH2 mesh uh)
    (poissonP1CellH2_lower mesh uh) v

section Rectangular

variable {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)

local notation "τ" => M.triangulation
private abbrev TriangleIncidence := M.triangulation.elems × Fin 3
local notation "TriSide" => TriangleIncidence M
local notation "RectSide" => I × Fin 4
private abbrev physicalCell (i : I) := (M.cells i).cell
local notation "C°[" i "]" => physicalCell M i
local notation "λ△[" e "]" => cellEdgeMeasure τ (Prod.fst e) (Prod.snd e)

/-- A refinement incidence lies on the rectangular skeleton if it belongs to the
exterior or has a partner in a different rectangular cell. -/
def PoissonRectangleQ1Mesh.IsPhysicalIncidence (e : TriSide) : Prop :=
  M.triangulation.IsBoundaryEdge e.1 e.2 ∨
    ∃ S b, M.triangulation.IsPartner e.1 e.2 S b ∧ M.owner e.1 ≠ M.owner S

/-- A paired incidence lies on the rectangular skeleton exactly when its owners differ. -/
theorem poissonRectanglePhysicalIncidence_iff_of_partner {T S : M.triangulation.elems} {a b : Fin 3}
    (h : M.triangulation.IsPartner T a S b) :
    M.IsPhysicalIncidence (T, a) ↔ M.owner T ≠ M.owner S := by
  constructor
  · rintro (hB | ⟨R, c, hc, hdiff⟩)
    · exact (h.not_isBoundaryEdge hB).elim
    · rw [← (Triangulation.partner_unique hc h).1] at hdiff
      exact hdiff
  · exact fun hdiff => Or.inr ⟨S, b, h, hdiff⟩

/-- A refinement that leaves the rectangular sides whole. Its only additional
data identify each physical side incidence with one triangle edge of the same
owner. Triangles strictly inside a rectangle may be further refined. -/
structure PoissonRectangleSideRefinement where
  side : RectSide ≃ {e : TriSide // M.IsPhysicalIncidence e}
  owner_side (e : RectSide) : M.owner (side e).val.1 = e.1
  endpoints (e : RectSide) :
    let T := M.cells e.1
    let P := T.vertex (PoissonRectangle.edgeStart e.2)
    let Q := T.vertex (PoissonRectangle.edgeEnd e.2)
    let t := (side e).val
    (t.1.val t.2 = P ∧ t.1.val (t.2 + 1) = Q) ∨
      (t.1.val t.2 = Q ∧ t.1.val (t.2 + 1) = P)

variable (R : PoissonRectangleSideRefinement M)

private abbrev liftedSide (e : RectSide) : TriSide := (R.side e).val

/-- Arclength on the actual side between the physical rectangular endpoints. -/
def poissonRectangleSideMeasure (e : RectSide) : Measure V :=
  edgeMeasure ((M.cells e.1).vertex (PoissonRectangle.edgeStart e.2))
    ((M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2))

/-- The physical side measure is the arclength of its triangle incidence. -/
theorem poissonRectangleSideMeasure_eq_triangleEdge (e : RectSide) :
    let s := (R.side e).val
    edgeMeasure (s.1.val s.2) (s.1.val (s.2 + 1)) = poissonRectangleSideMeasure M e := by
  change λ△[liftedSide M R e] = poissonRectangleSideMeasure M e
  rcases R.endpoints e with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · unfold cellEdgeMeasure poissonRectangleSideMeasure
    rw [hP, hQ]
  · unfold cellEdgeMeasure poissonRectangleSideMeasure
    rw [hP, hQ, edgeMeasure_symm]

/-- Exterior rectangular incidence, detected by the physical refinement. -/
def poissonRectangleIsBoundarySide (e : RectSide) : Prop :=
  M.triangulation.IsBoundaryEdge (liftedSide M R e).1 (liftedSide M R e).2

private theorem partner_physical {T S : M.triangulation.elems} {a b : Fin 3}
    (h : M.triangulation.IsPartner T a S b) (hp : M.IsPhysicalIncidence (T, a)) :
    M.IsPhysicalIncidence (S, b) :=
  (poissonRectanglePhysicalIncidence_iff_of_partner M h.symm).mpr
    ((poissonRectanglePhysicalIncidence_iff_of_partner M h).mp hp).symm

/-- The other rectangular incidence across an interior whole side. -/
def poissonRectanglePartner (e : RectSide) (he : ¬ poissonRectangleIsBoundarySide M R e) :
    RectSide :=
  let t := liftedSide M R e
  let s := M.triangulation.partner t.1 t.2 he
  R.side.symm ⟨s, partner_physical M (M.triangulation.isPartner_partner t.1 t.2 he)
    (R.side e).property⟩

private theorem liftedSide_partner (e : RectSide) (he : ¬ poissonRectangleIsBoundarySide M R e) :
    liftedSide M R (poissonRectanglePartner M R e he) =
      M.triangulation.partner (liftedSide M R e).1 (liftedSide M R e).2 he := by
  unfold poissonRectanglePartner liftedSide
  rw [Equiv.apply_symm_apply]

/-- The actual test trace along a rectangular side, furnished by the single
triangle touching that side from inside the cell. -/
def poissonRectangleSideTrace (e : RectSide) (v : H₁[Ω]) : V → ℝ :=
  M.triangulation.elemTraceL 2 p₂ (liftedSide M R e).1 v

/-- Both incidences of an interior rectangular side carry the same Sobolev trace. -/
theorem poissonRectangleSideTrace_partner_ae_eq (hI : M.triangulation.InteriorEdgesSubset)
    (e : RectSide) (he : ¬ poissonRectangleIsBoundarySide M R e) (v : H₁[Ω]) :
    poissonRectangleSideTrace M R e v =ᵐ[poissonRectangleSideMeasure M e]
      poissonRectangleSideTrace M R (poissonRectanglePartner M R e he) v := by
  rw [← poissonRectangleSideMeasure_eq_triangleEdge M R e]
  let trace (s : TriSide) : V → ℝ := M.triangulation.elemTraceL 2 p₂ s.1 v
  change trace (liftedSide M R e) =ᵐ[λ△[liftedSide M R e]]
    trace (liftedSide M R (poissonRectanglePartner M R e he))
  rw [liftedSide_partner M R e he]
  exact M.triangulation.traceL_partner_ae_eq hI p₂ (M.triangulation.isPartner_partner _ _ he) v

/-- The open triangle of a rectangular refinement lies inside its owner rectangle. -/
theorem poissonRectangleTriangle_le_owner (t : M.triangulation.elems) :
    M.triangulation.Kopens t ≤ (M.cells (M.owner t)).cell := by
  let T := M.cells (M.owner t)
  let A : Set V := T.cell
  have hA : IsOpen A := T.cell.isOpen
  have hconv : Convex ℝ A := by
    have he : A = (((EuclideanSpace.proj 0 : V →L[ℝ] ℝ) ⁻¹'
        Ioo (T.center 0 - T.width / 2) (T.center 0 + T.width / 2)) ∩
        ((EuclideanSpace.proj 1 : V →L[ℝ] ℝ) ⁻¹'
          Ioo (T.center 1 - T.height / 2) (T.center 1 + T.height / 2))) := by
      ext x
      change x ∈ (T.cell : Set V) ↔ _
      simp only [PoissonRectangle.cell, EuclideanSpace.mem_rect, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_Ioo]
      tauto
    rw [he]
    exact ((convex_Ioo _ _).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo _ _).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hnon : (interior A).Nonempty := by
    rw [hA.interior_eq]
    refine ⟨T.center, ?_⟩
    change T.center ∈ (T.cell : Set V)
    simp only [PoissonRectangle.cell, EuclideanSpace.mem_rect]
    have hw := T.width_pos
    have hh := T.height_pos
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hregular :=
    (hconv.interior_closure_eq_interior_of_nonempty_interior hnon).trans hA.interior_eq
  change (M.triangulation.Kopens t : Set V) ⊆ A
  rw [← hregular]
  exact ((M.triangulation.Kopens t).isOpen.subset_interior_iff).mpr
    ((M.triangulation.K_subset_closedK t).trans (M.triangle_in_cell t))


/-- Coefficients of $a+bx+cy+dxy$ in physical coordinates. -/
structure PoissonQ1CellPolynomial where
  constant : ℝ
  horizontal : ℝ
  vertical : ℝ
  mixed : ℝ

/-- Evaluate the bilinear polynomial in physical coordinates. -/
def PoissonQ1CellPolynomial.eval (q : PoissonQ1CellPolynomial) : V → ℝ :=
  rectangularQ1 q.constant q.horizontal q.vertical q.mixed

private theorem PoissonQ1CellPolynomial.smooth (q : PoissonQ1CellPolynomial) {m : ℕ∞ω} :
    ContDiff ℝ m q.eval := by
  unfold PoissonQ1CellPolynomial.eval rectangularQ1
  have hx : ContDiff ℝ m (fun x : V => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hy : ContDiff ℝ m (fun x : V => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  exact ((contDiff_const.add (contDiff_const.mul hx)).add (contDiff_const.mul hy)).add
    (contDiff_const.mul (hx.mul hy))

private theorem q1CellPolynomial_exists (uh : M.q1Space) (i : I) :
    ∃ q : PoissonQ1CellPolynomial, fn (uh : H₁[Ω]) =ᵐ[μ[C°[i]]] q.eval := by
  obtain ⟨g, hg⟩ := uh.property
  change M.q1Interp g = (uh : H₁[Ω]) at hg
  obtain ⟨a, b, c, d, h⟩ := poissonRectangle_interpolate_eq_rectangularQ1 (M.cells i) g
  refine ⟨⟨a, b, c, d⟩, ?_⟩
  rw [← hg]
  exact (M.fn_q1Interp_on_cell g i).trans (Filter.EventuallyEq.of_eq h)

/-- The physical bilinear representative of a conforming $Q_1$ trial on a cell. -/
def poissonQ1CellPolynomial (uh : M.q1Space) (i : I) : PoissonQ1CellPolynomial :=
  (q1CellPolynomial_exists M uh i).choose

/-- On each open cell the global trial agrees almost everywhere with its bilinear polynomial. -/
theorem poissonQ1CellPolynomial_ae_eq (uh : M.q1Space) (i : I) :
    fn (uh : H₁[Ω]) =ᵐ[μ[C°[i]]] (poissonQ1CellPolynomial M uh i).eval :=
  (q1CellPolynomial_exists M uh i).choose_spec

private theorem triangleQ1H2_exists (uh : M.q1Space) (t : M.triangulation.elems) :
    ∃ w : H₂[M.triangulation.Kopens t],
      fn w =ᵐ[μ[M.triangulation.Kopens t]] (poissonQ1CellPolynomial M uh (M.owner t)).eval := by
  have hb : Bornology.IsBounded (M.triangulation.Kopens t : Set V) :=
    M.triangulation.isBounded.subset (M.triangulation.K_subset t)
  exact (((poissonQ1CellPolynomial M uh (M.owner t)).smooth (m := 2)).memSobolev_of_isBounded
    hb 2 |>.memSobolevMultiIndex (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex

private def triangleQ1H2 (uh : M.q1Space) (t : M.triangulation.elems) :
    H₂[M.triangulation.Kopens t] :=
  (triangleQ1H2_exists M uh t).choose

private theorem triangleQ1H2_fn (uh : M.q1Space) (t : M.triangulation.elems) :
    fn (triangleQ1H2 M uh t) =ᵐ[μ[M.triangulation.Kopens t]]
      (poissonQ1CellPolynomial M uh (M.owner t)).eval :=
  (triangleQ1H2_exists M uh t).choose_spec

private theorem triangleQ1H2_lower (uh : M.q1Space) (t : M.triangulation.elems) :
    transportLowerOrder (triangleQ1H2 M uh t) = triangulationRestrictH1 τ t (uh : H₁[Ω]) := by
  apply ext_of_fn_ae_eq
  have h := ae_restrict_of_ae_restrict_of_subset (poissonRectangleTriangle_le_owner M t)
    (poissonQ1CellPolynomial_ae_eq M uh (M.owner t))
  exact (triangleQ1H2_fn M uh t).trans
    ((fn_restrictL (M.triangulation.Kopens_le t) (uh : H₁[Ω])).trans h).symm

private theorem triangleQ1H2_laplacian (uh : M.q1Space) (t : M.triangulation.elems) :
    sobolevLaplacianL (M.triangulation.Kopens t) (triangleQ1H2 M uh t) = 0 := by
  let q := poissonQ1CellPolynomial M uh (M.owner t)
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  exact (poissonLaplacian_ae_eq (q.smooth.contDiffOn) (triangleQ1H2_fn M uh t)).trans
    (Filter.Eventually.of_forall
      (laplacian_rectangularQ1 q.constant q.horizontal q.vertical q.mixed))

private abbrev triangleSideNormal (e : TriSide) : V :=
  edgeNormal (e.1.val e.2) (e.1.val (e.2 + 1)) (e.1.val (e.2 + 2))

private def q1Flux (q : PoissonQ1CellPolynomial) (n x : V) : ℝ :=
  n 0 * (q.horizontal + q.mixed * x 1) + n 1 * (q.vertical + q.mixed * x 0)

private theorem triangleQ1_flux_ae (uh : M.q1Space) (e : TriSide) :
    triangulationOutwardFlux τ (triangleQ1H2 M uh) e.1 =ᵐ[λ△[e]]
      q1Flux (poissonQ1CellPolynomial M uh (M.owner e.1)) (triangleSideNormal M e) := by
  let t := e.1
  let q := poissonQ1CellPolynomial M uh (M.owner t)
  let T := M.triangulation.elemTraceFamily t
  let w := triangleQ1H2 M uh t
  let dw (i : Fin 2) :=
    partialDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 2 (M.triangulation.Kopens t) volume i w
  let g (i : Fin 2) : V → ℝ := fun x => fderiv ℝ q.eval x (single i 1)
  have hd (i : Fin 2) : fn (dw i) =ᵐ[μ[M.triangulation.Kopens t]] g i := by
    have h := SobolevEuclidean.weakDeriv_single_ae_eq_fderiv (transportLowerOrder w)
      q.smooth (triangleQ1H2_fn M uh t) i
    rw [show fn (dw i) = (weakDeriv w (MultiIndexLE.singleLE i) : V → ℝ) from
      by simp only [dw, partialDerivL_apply, fn_partialDeriv]]
    have hindex : (⟨(MultiIndexLE.single i : MultiIndexLE (Fin 2) 1).val, by simp⟩ :
        MultiIndexLE (Fin 2) 2) = MultiIndexLE.singleLE i := by
      apply Subtype.ext
      rfl
    rw [transportLowerOrder, toLowerOrderL_apply, weakDeriv_toLowerOrder, hindex] at h
    exact h
  have hg (i : Fin 2) : ContinuousOn (g i) (closure (M.triangulation.K t)) :=
    ((q.smooth (m := 2)).fderiv_right (m := 1) (by decide)).continuous.clm_apply
      continuous_const |>.continuousOn
  have ht (i : Fin 2) :
      (T.traceL 2 p₂ (dw i) : V → ℝ) =ᵐ[λ△[e]] g i :=
    ae_mono (edgeMeasure_le_triangleBoundaryMeasure t.val e.2)
      (T.traceL_ae_eq 2 p₂ (dw i) (g i) (hd i) (hg i))
  filter_upwards [ae_all_iff.2 ht,
    ae_mem_openSegment (M.triangulation.vertex_ne_vertex_add_one t e.2)]
    with x hx hs
  have hn : (M.triangulation.elemBoundaryData t).ν x = triangleSideNormal M e :=
    triangleNormal_eq_of_mem_openSegment_rot (M.triangulation.li t) e.2 hs
  change (∑ i, (M.triangulation.elemBoundaryData t).ν x i * T.traceL 2 p₂ (dw i) x) = _
  simp only [hn, hx, g, ← EuclideanSpace.gradient_apply]
  rw [show q.eval = rectangularQ1 q.constant q.horizontal q.vertical q.mixed from rfl,
    gradient_rectangularQ1, Fin.sum_univ_two]
  rfl

/-- The physical normal derivative of the numerical trial on a rectangular side.
It includes the mixed coefficient of the bilinear polynomial. -/
def poissonRectangleOutwardFlux (uh : M.q1Space) (e : RectSide) : V → ℝ :=
  q1Flux (poissonQ1CellPolynomial M uh e.1) (triangleSideNormal M (liftedSide M R e))

/-- The numerical normal flux is affine along the side, with its physical endpoint values. -/
theorem poissonRectangleOutwardFlux_lineMap (uh : M.q1Space) (e : RectSide) (s : ℝ) :
    let P := (M.cells e.1).vertex (PoissonRectangle.edgeStart e.2)
    let Q := (M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2)
    poissonRectangleOutwardFlux M R uh e (AffineMap.lineMap P Q s) =
      (1 - s) * poissonRectangleOutwardFlux M R uh e P +
        s * poissonRectangleOutwardFlux M R uh e Q := by
  dsimp only
  rw [AffineMap.lineMap_apply_module]
  simp only [poissonRectangleOutwardFlux, q1Flux, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem liftedSide_flux_ae (uh : M.q1Space) (e : RectSide) :
    triangulationOutwardFlux τ (triangleQ1H2 M uh) (liftedSide M R e).1 =ᵐ[λ△[liftedSide M R e]]
      poissonRectangleOutwardFlux M R uh e := by
  have h := triangleQ1_flux_ae M uh (liftedSide M R e)
  have howner : M.owner (liftedSide M R e).1 = e.1 := R.owner_side e
  rw [howner] at h
  exact h



/-- Restrict a global Sobolev test to a physical open rectangular cell. -/
def poissonRectangleRestrictH1 (i : I) (v : H₁[Ω]) : H₁[C°[i]] :=
  restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le i) v

/-- The $Q_1$ volume residual is the restriction of $f$, since the cell
Laplacian of a physical axis-aligned bilinear polynomial vanishes. -/
def poissonRectangleCellResidual (f : L²[Ω]) (i : I) : L²[C°[i]] :=
  Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) f

private theorem union_owner_ae_eq (i : I) :
    (⋃ t : {t : M.triangulation.elems // M.owner t = i}, (M.triangulation.Kopens t.val : Set V))
      =ᵐ[volume]
      (C°[i] : Set V) := by
  filter_upwards [M.triangulation.ae_eq_iUnion_K] with x hx
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp h
    have hcell : x ∈ (C°[M.owner t.val] : Set V) := poissonRectangleTriangle_le_owner M t.val ht
    rwa [t.property] at hcell
  · intro h
    have hΩ : x ∈ (Ω : Set V) := M.cell_le i h
    have hU : x ∈ ⋃ t : M.triangulation.elems, M.triangulation.K t := hx.mpr hΩ
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hU
    have ho := poissonRectangleTriangle_le_owner M t ht
    have he : M.owner t = i := by
      by_contra hn
      exact Set.disjoint_left.mp (M.pairwise_disjoint hn) ho h
    exact Set.mem_iUnion.mpr ⟨⟨t, he⟩, ht⟩

open Classical in
/-- Integration on a physical rectangle splits over its open refinement triangles. -/
theorem poissonRectangle_integral_eq_sum_owner (i : I) (g : V → ℝ)
    (hg : IntegrableOn g (C°[i] : Set V)) :
    (∫ x, g x ∂μ[C°[i]]) =
      ∑ t : {t : M.triangulation.elems // M.owner t = i}, ∫ x,
      g x ∂μ[M.triangulation.Kopens t.val] := by
  classical
  let J := {t : M.triangulation.elems // M.owner t = i}
  have hd : Pairwise (fun t s : J => AEDisjoint volume (M.triangulation.Kopens t.val : Set V)
      (M.triangulation.Kopens s.val : Set V)) := by
    intro t s h
    exact M.triangulation.pairwise_disjoint_K.aedisjoint (Subtype.val_injective.ne h)
  have hm : μ[C°[i]] = ∑ t : J, μ[M.triangulation.Kopens t.val] :=
    (Measure.restrict_congr_set (union_owner_ae_eq M i)).symm.trans
      ((Measure.restrict_iUnion_ae hd
        (fun t => (M.triangulation.Kopens t.val).isOpen.measurableSet.nullMeasurableSet)).trans
        (Measure.sum_fintype _))
  rw [hm]
  exact integral_finsetSum_measure (fun t _ =>
    hg.mono_set (by
      intro x hx
      have hcell := poissonRectangleTriangle_le_owner M t.val hx
      change x ∈ (M.cells (M.owner t.val)).cell at hcell
      rw [t.property] at hcell
      exact hcell))

variable [Fintype I]

open Classical in
/-- A sum over the fibers of the owner map partitions the sum over refinement triangles. -/
theorem poissonRectangle_sum_over_owners (g : M.triangulation.elems → ℝ) :
    (∑ i, ∑ t : {t : M.triangulation.elems // M.owner t = i}, g t.val) = ∑ t, g t := by
  classical
  let e : (Σ i, {t : M.triangulation.elems // M.owner t = i}) ≃ M.triangulation.elems :=
    ⟨fun t => t.2.val, fun t => ⟨M.owner t, ⟨t, rfl⟩⟩,
      fun ⟨i, ⟨t, ht⟩⟩ => by subst i; rfl, fun _ => rfl⟩
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem rectangle_load_sum (ΓD : Set V) (f : L²[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (uh : M.q1Space) (v : H₁[Ω]) :
    (∑ i, ⟪poissonRectangleCellResidual M f i,
      weakDeriv (poissonRectangleRestrictH1 M i v) 0⟫_ℝ) =
    ∑ t, ⟪(poissonResiduals τ ΓD f gN (triangleQ1H2 M uh)).cell t,
      weakDeriv (triangulationRestrictH1 τ t v) 0⟫_ℝ := by
  classical
  have hrect (i : I) :
      ⟪poissonRectangleCellResidual M f i, weakDeriv (poissonRectangleRestrictH1 M i v) 0⟫_ℝ =
        ∫ x, f x * fn v x ∂μ[C°[i]] := by
    rw [L2.inner_eq_integral_mul]
    exact integral_congr_ae ((Lp.coeFn_monoMeasureL _ _).mul (fn_restrictL (M.cell_le i) v))
  have htri (t : M.triangulation.elems) :
      ⟪(poissonResiduals τ ΓD f gN (triangleQ1H2 M uh)).cell t,
        weakDeriv (triangulationRestrictH1 τ t v) 0⟫_ℝ =
          ∫ x, f x * fn v x ∂μ[M.triangulation.Kopens t] := by
    rw [poissonResiduals_cell, triangleQ1H2_laplacian M uh t, add_zero, L2.inner_eq_integral_mul]
    exact integral_congr_ae
      ((Lp.coeFn_monoMeasureL _ _).mul (fn_restrictL (M.triangulation.Kopens_le t) v))
  have hi : IntegrableOn (fun x => f x * fn v x) (Ω : Set V) :=
    (Lp.memLp f).integrable_mul (Lp.memLp (weakDeriv v 0))
  simp only [hrect, htri]
  simp_rw [fun i => poissonRectangle_integral_eq_sum_owner M i _ (hi.mono_set (M.cell_le i))]
  exact poissonRectangle_sum_over_owners M (fun t => ∫ x, f x * fn v x ∂μ[M.triangulation.Kopens t])


/-- Each physical interior side carries half the sum of the two outward fluxes.
On the natural boundary the subtracted residual is the outward flux minus
the prescribed datum. The essential boundary contributes zero. -/
def poissonRectangleEdgeResidual (ΓD : Set V)
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (uh : M.q1Space) (e : RectSide) : V → ℝ := by
  classical
  exact if h : poissonRectangleIsBoundarySide M R e then
    ΓN[ΓD].indicator (fun x => poissonRectangleOutwardFlux M R uh e x - gN x)
  else fun x => (poissonRectangleOutwardFlux M R uh e x +
    poissonRectangleOutwardFlux M R uh (poissonRectanglePartner M R e h) x) / 2

omit [Fintype I] in
private theorem triangleQ1_flux_neg_of_same_owner (uh : M.q1Space)
    {t s : M.triangulation.elems} {a b : Fin 3} (hp : M.triangulation.IsPartner t a s b)
    (ho : M.owner t = M.owner s) :
    triangulationOutwardFlux τ (triangleQ1H2 M uh) s =ᵐ[λ△[(t, a)]]
      fun x => -triangulationOutwardFlux τ (triangleQ1H2 M uh) t x := by
  have hs := triangleQ1_flux_ae M uh (s, b)
  have hm : λ△[(s, b)] = λ△[(t, a)] := hp.edgeMeasure_eq
  rw [hm] at hs
  filter_upwards [triangleQ1_flux_ae M uh (t, a), hs] with x ht hs
  rw [ht, hs, ← ho]
  change q1Flux _ (edgeNormal (s.val b) (s.val (b + 1)) (s.val (b + 2))) x =
    -q1Flux _ (edgeNormal (t.val a) (t.val (a + 1)) (t.val (a + 2))) x
  rw [hp.edgeNormal_eq]
  simp only [q1Flux, PiLp.neg_apply]
  ring

omit [Fintype I] in
private theorem triangleQ1_edgeResidual_zero (ΓD : Set V) (f : L²[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD])) (uh : M.q1Space)
    (e : TriSide) (he : ¬ M.IsPhysicalIncidence e) :
    (poissonResiduals τ ΓD f gN (triangleQ1H2 M uh)).edge e.1 e.2 =ᵐ[λ△[e]]
      fun _ => 0 := by
  obtain ⟨t, a⟩ := e
  have hb : ¬ M.triangulation.IsBoundaryEdge t a := fun h => he (Or.inl h)
  let s := M.triangulation.partner t a hb
  have hp : M.triangulation.IsPartner t a s.1 s.2 :=
    M.triangulation.isPartner_partner t a hb
  have ho : M.owner t = M.owner s.1 := not_not.mp fun hn =>
    he ((poissonRectanglePhysicalIncidence_iff_of_partner M hp).mpr hn)
  filter_upwards [triangleQ1_flux_neg_of_same_owner M uh hp ho] with x hx
  rw [poissonResiduals_interior τ ΓD f gN _ hp x, hx, add_neg_cancel, zero_div]

omit [Fintype I] in
private theorem liftedSide_edgeResidual_ae (ΓD : Set V) (f : L²[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD])) (uh : M.q1Space)
    (e : RectSide) :
    (poissonResiduals τ ΓD f gN (triangleQ1H2 M uh)).edge
      (liftedSide M R e).1 (liftedSide M R e).2 =ᵐ[λ△[liftedSide M R e]]
      poissonRectangleEdgeResidual M R ΓD gN uh e := by
  classical
  by_cases he : poissonRectangleIsBoundarySide M R e
  · rw [poissonResiduals_boundary τ ΓD f gN _ he, poissonRectangleEdgeResidual, dite_eq_left he]
    filter_upwards [liftedSide_flux_ae M R uh e] with x hx
    by_cases hxN : x ∈ ΓN[ΓD]
    · simp only [Set.indicator_of_mem hxN, hx]
    · simp only [Set.indicator_of_notMem hxN]
  · let t := liftedSide M R e
    let s := M.triangulation.partner t.1 t.2 he
    have hp : M.triangulation.IsPartner t.1 t.2 s.1 s.2 :=
      M.triangulation.isPartner_partner t.1 t.2 he
    have hm : λ△[s] = λ△[t] := hp.edgeMeasure_eq
    have hs := liftedSide_flux_ae M R uh (poissonRectanglePartner M R e he)
    rw [liftedSide_partner M R e he] at hs
    change _ =ᵐ[λ△[s]] _ at hs
    rw [hm] at hs
    filter_upwards [liftedSide_flux_ae M R uh e, hs] with x ht hx
    rw [poissonResiduals_interior τ ΓD f gN _ hp x, poissonRectangleEdgeResidual, dite_eq_right he,
      ht, hx]

omit [Fintype I] in
/-- A physical refinement incidence is contained in the boundary of its
owner rectangle, whether it is exterior or paired across a cell interface. -/
theorem PoissonRectangleQ1Mesh.physicalIncidence_segment_subset_frontier
    {e : TriSide} (he : M.IsPhysicalIncidence e) :
    segment ℝ (e.1.val e.2) (e.1.val (e.2 + 1)) ⊆
      frontier ((M.cells (M.owner e.1)).cell : Set V) := by
  rcases e with ⟨t, a⟩
  intro x hx
  have ht := M.triangle_in_cell t (M.triangulation.segment_subset_closedK t a (a + 1) hx)
  rw [(M.cells (M.owner t)).cell.isOpen.frontier_eq]
  refine ⟨ht, ?_⟩
  rcases he with hb | ⟨s, b, hs, howner⟩
  · intro hcell
    have hfront := M.triangulation.segment_subset_frontier_of_isBoundaryEdge hb hx
    rw [Ω.isOpen.frontier_eq] at hfront
    exact hfront.2 (M.cell_le (M.owner t) hcell)
  · have heq : segment ℝ (t.val a) (t.val (a + 1)) =
        segment ℝ (s.val b) (s.val (b + 1)) := by
      rcases hs.2 with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · rw [h₀, h₁]
      · rw [h₀, h₁, segment_symm]
    have hxs := M.triangle_in_cell s
      (M.triangulation.segment_subset_closedK s b (b + 1) (heq ▸ hx))
    have hd := (M.pairwise_disjoint howner).closure_right (M.cells (M.owner t)).cell.isOpen
    exact fun hcell => Set.disjoint_left.mp hd hcell hxs

open scoped Classical in
omit [Fintype I] in
/-- A sum supported on physical incidences omits all internal refinement edges. -/
theorem poissonRectangle_sum_over_physical_incidences (g : TriSide → ℝ)
    (hg : ∀ e, ¬ M.IsPhysicalIncidence e → g e = 0) :
    ∑ e, g e = ∑ e ∈ Finset.univ.filter (M.IsPhysicalIncidence), g e := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (M.IsPhysicalIncidence)]
  rw [Finset.sum_eq_zero (fun e he => hg e (Finset.mem_filter.mp he).2), add_zero]

/-- The numerical normal derivative of the physical cell polynomial on a
refinement subedge, evaluated with its oriented unit normal. -/
def poissonRectangleSubedgeOutwardFlux (uh : M.q1Space) (e : TriSide) : V → ℝ :=
  q1Flux (poissonQ1CellPolynomial M uh (M.owner e.1)) (triangleSideNormal M e)

/-- The numerical flux residual on a refinement subedge of a physical rectangle.
The boundary datum and the partner flux use the actual subedge arclength. -/
def poissonRectangleSubedgeResidual (ΓD : Set V)
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (uh : M.q1Space) (e : TriSide) : V → ℝ := by
  classical
  exact if h : M.triangulation.IsBoundaryEdge e.1 e.2 then
    ΓN[ΓD].indicator (fun x => poissonRectangleSubedgeOutwardFlux M uh e x - gN x)
  else fun x => (poissonRectangleSubedgeOutwardFlux M uh e x +
    poissonRectangleSubedgeOutwardFlux M uh (M.triangulation.partner e.1 e.2 h) x) / 2

omit [Fintype I] in
/-- On a subdivided interior side, the two cells give the same trace of the
global Sobolev test function on each paired subedge. -/
theorem poissonRectangleSubedgeTrace_partner_ae_eq
    (hI : M.triangulation.InteriorEdgesSubset)
    {t s : M.triangulation.elems} {a b : Fin 3} (hp : M.triangulation.IsPartner t a s b)
    (v : H₁[Ω]) :
    (M.triangulation.elemTraceL 2 p₂ t v : V → ℝ) =ᵐ[edgeMeasure (t.val a) (t.val (a + 1))]
      (M.triangulation.elemTraceL 2 p₂ s v : V → ℝ) :=
  M.triangulation.traceL_partner_ae_eq hI p₂ hp v

omit [Fintype I] in
/-- The two outward normal fluxes contribute their average on each paired
interior refinement subedge. -/
theorem poissonRectangleSubedgeResidual_interior (ΓD : Set V)
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD])) (uh : M.q1Space)
    {t s : M.triangulation.elems} {a b : Fin 3} (hp : M.triangulation.IsPartner t a s b)
    (x : V) :
    poissonRectangleSubedgeResidual M ΓD gN uh (t, a) x =
      (poissonRectangleSubedgeOutwardFlux M uh (t, a) x +
        poissonRectangleSubedgeOutwardFlux M uh (s, b) x) / 2 := by
  have he := Triangulation.partner_unique hp
    (M.triangulation.isPartner_partner t a hp.not_isBoundaryEdge)
  have hpair : M.triangulation.partner t a hp.not_isBoundaryEdge = (s, b) :=
    Prod.ext he.1 he.2
  simp only [poissonRectangleSubedgeResidual, dite_eq_right hp.not_isBoundaryEdge, hpair]

omit [Fintype I] in
/-- The numerical outward flux minus the prescribed Neumann flux on each
exterior refinement subedge, restricted to its natural part. -/
theorem poissonRectangleSubedgeResidual_boundary (ΓD : Set V)
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD])) (uh : M.q1Space)
    {t : M.triangulation.elems} {a : Fin 3} (hb : M.triangulation.IsBoundaryEdge t a) :
    poissonRectangleSubedgeResidual M ΓD gN uh (t, a) =
      ΓN[ΓD].indicator (fun x => poissonRectangleSubedgeOutwardFlux M uh (t, a) x - gN x) := by
  simp only [poissonRectangleSubedgeResidual, dite_eq_left hb]

omit [Fintype I] in
private theorem poissonTriangleResidual_subedge_ae_eq (ΓD : Set V) (f : L²[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD])) (uh : M.q1Space)
    (e : TriSide) :
    (poissonResiduals τ ΓD f gN (triangleQ1H2 M uh)).edge e.1 e.2 =ᵐ[λ△[e]]
      poissonRectangleSubedgeResidual M ΓD gN uh e := by
  obtain ⟨t, a⟩ := e
  have ht : triangulationOutwardFlux τ (triangleQ1H2 M uh) t =ᵐ[λ△[(t, a)]]
      poissonRectangleSubedgeOutwardFlux M uh (t, a) := triangleQ1_flux_ae M uh (t, a)
  by_cases hb : M.triangulation.IsBoundaryEdge t a
  · rw [poissonResiduals_boundary τ ΓD f gN _ hb,
      poissonRectangleSubedgeResidual_boundary M ΓD gN uh hb]
    filter_upwards [ht] with x hx
    by_cases hn : x ∈ ΓN[ΓD] <;> simp [hn, hx]
  let s := M.triangulation.partner t a hb
  have hp := M.triangulation.isPartner_partner t a hb
  have hs : triangulationOutwardFlux τ (triangleQ1H2 M uh) s.1 =ᵐ[λ△[(t, a)]]
      poissonRectangleSubedgeOutwardFlux M uh s := by
    change _ =ᵐ[edgeMeasure (t.val a) (t.val (a + 1))] _
    rw [← hp.edgeMeasure_eq]
    exact triangleQ1_flux_ae M uh s
  filter_upwards [ht, hs] with x htx hsx
  rw [poissonResiduals_interior τ ΓD f gN _ hp x,
    poissonRectangleSubedgeResidual_interior M ΓD gN uh hp x, htx, hsx]

/-- Pair the subedge flux residual with the trace of a global test function
in physical arclength. -/
def poissonRectangleSubedgePairing (ΓD : Set V)
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD])) (uh : M.q1Space)
    (v : H₁[Ω]) (e : TriSide) : ℝ :=
  ∫ x, poissonRectangleSubedgeResidual M ΓD gN uh e x *
    M.triangulation.elemTraceL 2 p₂ e.1 v x ∂λ△[e]

omit [Fintype I] in
/-- Opposite incidences of an interior subedge contribute equal half-jump pairings. -/
theorem poissonRectangleSubedgePairing_partner_eq (hI : M.triangulation.InteriorEdgesSubset)
    (ΓD : Set V) (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (uh : M.q1Space) (v : H₁[Ω]) {t s : M.triangulation.elems} {a b : Fin 3}
    (hp : M.triangulation.IsPartner t a s b) :
    poissonRectangleSubedgePairing M ΓD gN uh v (t, a) =
      poissonRectangleSubedgePairing M ΓD gN uh v (s, b) := by
  have hm : λ△[(s, b)] = λ△[(t, a)] := hp.edgeMeasure_eq
  rw [poissonRectangleSubedgePairing, poissonRectangleSubedgePairing, hm]
  refine integral_congr_ae ?_
  filter_upwards [poissonRectangleSubedgeTrace_partner_ae_eq M hI hp v] with x hx
  rw [poissonRectangleSubedgeResidual_interior M ΓD gN uh hp,
    poissonRectangleSubedgeResidual_interior M ΓD gN uh hp.symm, hx, add_comm]

omit [Fintype I] in
private theorem poissonRectangleSubedgePairing_eq_zero (ΓD : Set V)
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD])) (uh : M.q1Space)
    (v : H₁[Ω]) (e : TriSide) (he : ¬ M.IsPhysicalIncidence e) :
    poissonRectangleSubedgePairing M ΓD gN uh v e = 0 := by
  have h := triangleQ1_edgeResidual_zero M ΓD 0 gN uh e he
  have hz := (poissonTriangleResidual_subedge_ae_eq M ΓD 0 gN uh e).symm.trans h
  calc
    _ = ∫ _ : V, (0 : ℝ) ∂λ△[e] := integral_congr_ae (hz.mono fun x hx => by rw [hx, zero_mul])
    _ = 0 := integral_zero V ℝ

/-- Rectangular cell volume loads with all physical refinement subedge flux
pairings. Incidences wholly internal to one rectangle are omitted. Each
paired interior subedge contributes twice, each time with half the outward jump. -/
def poissonRectangleSubedgeResidualAction (ΓD : Set V) (f : L²[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (uh : M.q1Space) (v : H₁[Ω]) : ℝ := by
  classical
  exact (∑ i, ⟪poissonRectangleCellResidual M f i,
      weakDeriv (poissonRectangleRestrictH1 M i v) 0⟫_ℝ) -
    ∑ e ∈ Finset.univ.filter (M.IsPhysicalIncidence), poissonRectangleSubedgePairing M ΓD gN uh v e

open scoped Classical in
omit [Fintype I] in
private theorem rectangle_subedge_sum (ΓD : Set V) (f : L²[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (uh : M.q1Space) (v : H₁[Ω]) :
    (∑ t, ∑ a : Fin 3, ∫ x, (poissonResiduals τ ΓD f gN (triangleQ1H2 M uh)).edge t a x *
      M.triangulation.elemTraceL 2 p₂ t v x ∂cellEdgeMeasure τ t a) =
    (∑ e ∈ Finset.univ.filter (M.IsPhysicalIncidence),
      poissonRectangleSubedgePairing M ΓD gN uh v e) := by
  classical
  rw [← Fintype.sum_prod_type']
  calc
    _ = ∑ e, poissonRectangleSubedgePairing M ΓD gN uh v e := by
      refine Finset.sum_congr rfl fun e _ => integral_congr_ae ?_
      exact (poissonTriangleResidual_subedge_ae_eq M ΓD f gN uh e).mul Filter.EventuallyEq.rfl
    _ = _ :=
      poissonRectangle_sum_over_physical_incidences M (poissonRectangleSubedgePairing M ΓD gN uh v)
      (poissonRectangleSubedgePairing_eq_zero M ΓD gN uh v)

/-- **Equation (1.93)** of [elman2014finite] on the physical rectangular cell
volumes and refining subedges. The conforming refinement may split a physical
side arbitrarily. The cancellation inside each original rectangle is exact. -/
theorem poissonRectangularResidualLocalization_subdividedSides
    (hI : M.triangulation.InteriorEdgesSubset)
    {ΓD : Set V} (hΓD : MeasurableSet ΓD) (f : L²[Ω])
    {gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓD)}
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    {u : H₁[Ω]} (hu : isWeakPoissonSolution Ω
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓD)
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓN[ΓD]) gD gN f u)
    (uh : M.q1Space)
    (v : poissonHomogeneousTraceSpace Ω
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓD)) :
    Elliptic.dirichletForm Ω (u - (uh : H₁[Ω])) v =
      poissonRectangleSubedgeResidualAction M ΓD f gN uh v := by
  classical
  rw [equation_1_93 τ hI hΓD f gN hu uh (triangleQ1H2 M uh) (triangleQ1H2_lower M uh) v]
  simp only [poissonResidualAction, poissonRectangleSubedgeResidualAction, Finset.sum_sub_distrib]
  rw [rectangle_load_sum M ΓD f gN uh v, rectangle_subedge_sum M ΓD f gN uh v]

private theorem sum_over_physical_sides (g : TriSide → ℝ)
    (hg : ∀ e, ¬ M.IsPhysicalIncidence e → g e = 0) :
    ∑ e, g e = ∑ e : RectSide, g (liftedSide M R e) := by
  classical
  rw [poissonRectangle_sum_over_physical_incidences M g hg, ← Finset.sum_subtype_eq_sum_filter,
    Finset.subtype_univ]
  exact (Fintype.sum_equiv R.side (fun e => g (liftedSide M R e))
    (fun e => g e.val) (fun _ => rfl)).symm

private theorem rectangle_edge_sum (ΓD : Set V) (f : L²[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (uh : M.q1Space) (v : H₁[Ω]) :
    (∑ e : RectSide, ∫ x, poissonRectangleEdgeResidual M R ΓD gN uh e x *
      poissonRectangleSideTrace M R e v x ∂poissonRectangleSideMeasure M e) =
    ∑ t, ∑ a : Fin 3, ∫ x, (poissonResiduals τ ΓD f gN (triangleQ1H2 M uh)).edge t a x *
      M.triangulation.elemTraceL 2 p₂ t v x ∂cellEdgeMeasure τ t a := by
  classical
  let g : TriSide → ℝ := fun e =>
    ∫ x, (poissonResiduals τ ΓD f gN (triangleQ1H2 M uh)).edge e.1 e.2 x *
      M.triangulation.elemTraceL 2 p₂ e.1 v x ∂λ△[e]
  rw [← Fintype.sum_prod_type']
  change _ = ∑ e, g e
  rw [sum_over_physical_sides M R g]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [← poissonRectangleSideMeasure_eq_triangleEdge M R e]
    exact integral_congr_ae ((liftedSide_edgeResidual_ae M R ΓD f gN uh e).symm.mul
      Filter.EventuallyEq.rfl)
  · intro e he
    unfold g
    have hz := triangleQ1_edgeResidual_zero M ΓD f gN uh e he
    calc
      _ = ∫ _ : V, (0 : ℝ) ∂λ△[e] := integral_congr_ae (hz.mono fun x hx => by rw [hx, zero_mul])
      _ = 0 := integral_zero V ℝ


/-- The rectangular residual paired against the restrictions and traces
of a global test function. Interior sides occur twice, each with a half jump. -/
def poissonRectangleResidualAction (ΓD : Set V) (f : L²[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (uh : M.q1Space) (v : H₁[Ω]) : ℝ :=
  ∑ i, (⟪poissonRectangleCellResidual M f i,
    weakDeriv (poissonRectangleRestrictH1 M i v) 0⟫_ℝ -
    ∑ a : Fin 4, ∫ x, poissonRectangleEdgeResidual M R ΓD gN uh (i, a) x *
      poissonRectangleSideTrace M R (i, a) v x ∂poissonRectangleSideMeasure M (i, a))

/-- With a whole-side refinement, the subedge pairing gives exactly the original
physical side pairing in (1.93). -/
theorem poissonRectangleSubedgeResidualAction_eq_wholeSides (ΓD : Set V) (f : L²[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    (uh : M.q1Space) (v : H₁[Ω]) :
    poissonRectangleSubedgeResidualAction M ΓD f gN uh v =
      poissonRectangleResidualAction M R ΓD f gN uh v := by
  classical
  simp only [poissonRectangleResidualAction, poissonRectangleSubedgeResidualAction,
    Finset.sum_sub_distrib]
  apply congrArg (fun x : ℝ => _ - x)
  simpa only [Fintype.sum_prod_type] using
    (rectangle_subedge_sum M ΓD f gN uh v).symm.trans (rectangle_edge_sum M R ΓD f gN uh v).symm

/-- **Equation (1.93)** of [elman2014finite] for the actual conforming $Q_1$
space on fitted axis-aligned rectangles, using a whole-side refinement.
The comparison trial may in particular be the Galerkin solution. -/
theorem poissonRectangularResidualLocalization (hI : M.triangulation.InteriorEdgesSubset)
    {ΓD : Set V} (hΓD : MeasurableSet ΓD) (f : L²[Ω])
    {gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓD)}
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    {u : H₁[Ω]} (hu : isWeakPoissonSolution Ω
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓD)
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓN[ΓD]) gD gN f u)
    (uh : M.q1Space)
    (v : poissonHomogeneousTraceSpace Ω
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓD)) :
    Elliptic.dirichletForm Ω (u - (uh : H₁[Ω])) v =
      poissonRectangleResidualAction M R ΓD f gN uh v := by
  exact (poissonRectangularResidualLocalization_subdividedSides M hI hΓD f gN hu uh v).trans
    (poissonRectangleSubedgeResidualAction_eq_wholeSides M R ΓD f gN uh v)


private def triangleFluxPairing (uh : M.q1Space) (v : H₁[Ω]) (e : TriSide) : ℝ :=
  ∫ x, triangulationOutwardFlux τ (triangleQ1H2 M uh) e.1 x *
    M.triangulation.elemTraceL 2 p₂ e.1 v x ∂λ△[e]

omit [Fintype I] in
private theorem triangleQ1_cellGreen (uh : M.q1Space) (v : H₁[Ω]) (t : M.triangulation.elems) :
    Elliptic.dirichletForm (M.triangulation.Kopens t)
      (triangulationRestrictH1 τ t (uh : H₁[Ω])) (triangulationRestrictH1 τ t v) =
      ∑ a : Fin 3, triangleFluxPairing M uh v (t, a) := by
  let F := M.triangulation.elemTraceFamily t
  let w := triangleQ1H2 M uh t
  let z := triangulationRestrictH1 τ t v
  let r : V → ℝ := F.normalTrace w
  let g : Lp ℝ 2 (M.triangulation.elemBoundaryData t).σ := F.traceL 2 p₂ z
  have h := greenPoisson_h2 F w z
  change Elliptic.dirichletForm (M.triangulation.Kopens t) (transportLowerOrder w) z = _ at h
  rw [triangleQ1H2_lower M uh t, poissonWeakLoad_apply, triangleQ1H2_laplacian M uh t, neg_zero,
    Elliptic.load_apply_inner, inner_zero_left, zero_add, L2.inner_eq_integral_mul] at h
  rw [h]
  have hpair :
    (∫ x, (F.memLp_normalTrace w).toLp r x * g x ∂(M.triangulation.elemBoundaryData t).σ) =
      ∫ x, r x * g x ∂(M.triangulation.elemBoundaryData t).σ :=
    integral_congr_ae ((F.memLp_normalTrace w).coeFn_toLp.mul Filter.EventuallyEq.rfl)
  change (∫ x, (F.memLp_normalTrace w).toLp r x * g x ∂(M.triangulation.elemBoundaryData t).σ) = _
  rw [hpair]
  have hi := (F.memLp_normalTrace w).integrable_mul (Lp.memLp g)
  have he (a : Fin 3) : Integrable (fun x => r x * g x) (cellEdgeMeasure τ t a) :=
    hi.mono_measure (edgeMeasure_le_triangleBoundaryMeasure t.val a)
  rw [Fin.sum_univ_three]
  exact integral_triangleBoundaryMeasure (he 0) (he 1) (he 2)

private def poissonEnergyDensity (uh v : H₁[Ω]) (x : V) : ℝ :=
  ∑ j : Fin 2, weakDeriv uh (MultiIndexLE.single j) x *
    weakDeriv v (MultiIndexLE.single j) x

private theorem poissonEnergyDensity_integrable (uh v : H₁[Ω]) :
    Integrable (poissonEnergyDensity uh v) μ[Ω] :=
  integrable_finsetSum _ fun j _ =>
    (Lp.memLp (weakDeriv uh (MultiIndexLE.single j))).integrable_mul
      (Lp.memLp (weakDeriv v (MultiIndexLE.single j)))

private theorem dirichletForm_restrict_eq_integral (uh v : H₁[Ω]) (D : Opens V) (hD : D ≤ Ω) :
    Elliptic.dirichletForm D
      (restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume hD uh)
      (restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume hD v) =
      ∫ x, poissonEnergyDensity uh v x ∂μ[D] := by
  rw [Elliptic.dirichletForm_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 (fun j : Fin 2 =>
    weakDeriv_restrictL hD uh (MultiIndexLE.single j)), ae_all_iff.2 (fun j : Fin 2 =>
    weakDeriv_restrictL hD v (MultiIndexLE.single j))] with x hu hv
  exact Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) (hu j) (hv j)

/-- **Equation (1.90)** of [elman2014finite]. The global energy pairing is the
sum of its restrictions to the actual open rectangular cells. -/
theorem poissonRectangleDirichletForm_eq_sum (uh v : H₁[Ω]) :
    Elliptic.dirichletForm Ω uh v = ∑ i,
      Elliptic.dirichletForm C°[i] (poissonRectangleRestrictH1 M i uh)
        (poissonRectangleRestrictH1 M i v) := by
  have hμ : μ[Ω] = ∑ i, μ[C°[i]] :=
    (Measure.restrict_congr_set M.ae_union).symm.trans
      ((Measure.restrict_iUnion_ae M.pairwise_disjoint.aedisjoint
        (fun i => (M.cells i).cell.isOpen.measurableSet.nullMeasurableSet)).trans
        (Measure.sum_fintype _))
  have hi := poissonEnergyDensity_integrable uh v
  have hp := integral_finsetSum_measure (μ := fun i => μ[C°[i]])
    (fun i (_ : i ∈ (Finset.univ : Finset I)) =>
      hi.mono_measure (Measure.restrict_mono (M.cell_le i) le_rfl))
  simp only [poissonRectangleRestrictH1, dirichletForm_restrict_eq_integral]
  rw [Elliptic.dirichletForm_apply]
  change (∫ x, poissonEnergyDensity uh v x ∂μ[Ω]) = _
  rw [hμ]
  exact hp

omit [Fintype I] in
open Classical in
private theorem rectangle_dirichletForm_eq_sum (uh v : H₁[Ω]) (i : I) :
    Elliptic.dirichletForm C°[i] (poissonRectangleRestrictH1 M i uh)
      (poissonRectangleRestrictH1 M i v) =
      ∑ t : {t : M.triangulation.elems // M.owner t = i},
        Elliptic.dirichletForm (M.triangulation.Kopens t.val)
          (triangulationRestrictH1 τ t.val uh) (triangulationRestrictH1 τ t.val v) := by
  simp only [poissonRectangleRestrictH1, triangulationRestrictH1,
    dirichletForm_restrict_eq_integral]
  exact poissonRectangle_integral_eq_sum_owner M i _
    ((poissonEnergyDensity_integrable uh v).mono_measure
      (Measure.restrict_mono (M.cell_le i) le_rfl))

omit [Fintype I] in
private theorem triangleFluxPairing_neg_of_same_owner (hI : M.triangulation.InteriorEdgesSubset)
    (uh : M.q1Space) (v : H₁[Ω]) {t s : M.triangulation.elems} {a b : Fin 3}
    (hp : M.triangulation.IsPartner t a s b) (ho : M.owner t = M.owner s) :
    triangleFluxPairing M uh v (s, b) = -triangleFluxPairing M uh v (t, a) := by
  unfold triangleFluxPairing
  have hm : λ△[(s, b)] = λ△[(t, a)] := hp.edgeMeasure_eq
  rw [hm, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [triangleQ1_flux_neg_of_same_owner M uh hp ho,
    M.triangulation.traceL_partner_ae_eq hI p₂ hp v] with x hflux htrace
  simp only [hflux, ← htrace, neg_mul]

omit [Fintype I] in
open Classical in
private theorem sum_owner_flux_eq_sum_sides [Finite I] (hI : M.triangulation.InteriorEdgesSubset)
    (uh : M.q1Space) (v : H₁[Ω]) (i : I) :
    (∑ t : {t : M.triangulation.elems // M.owner t = i}, ∑ a : Fin 3,
      triangleFluxPairing M uh v (t.val, a)) =
      ∑ a : Fin 4, triangleFluxPairing M uh v (liftedSide M R (i, a)) := by
  classical
  let _ := Fintype.ofFinite I
  let g : TriSide → ℝ := fun e => if M.owner e.1 = i then triangleFluxPairing M uh v e else 0
  let inside : TriSide → ℝ := fun e => if M.IsPhysicalIncidence e then 0 else g e
  let outside : TriSide → ℝ := fun e => if M.IsPhysicalIncidence e then g e else 0
  have hg : (∑ t : {t : M.triangulation.elems // M.owner t = i}, ∑ a : Fin 3,
      triangleFluxPairing M uh v (t.val, a)) = ∑ e, g e := by
    rw [Fintype.sum_prod_type]
    rw [← (Finset.sum_subtype (p := fun t : M.triangulation.elems => M.owner t = i)
      (Finset.univ.filter (fun t => M.owner t = i)) (by simp)
      (fun t => ∑ a : Fin 3, triangleFluxPairing M uh v (t, a))), Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : M.owner t = i <;> simp [g, ht]
  have hinside : ∑ e, inside e = 0 := by
    have hcancel := M.triangulation.sum_interior_eq_zero_of_add_partner
      (fun t a => inside (t, a)) (fun t a s b hp => by
        by_cases ho : M.owner t = M.owner s
        · have ht := (poissonRectanglePhysicalIncidence_iff_of_partner M hp).not.2 (not_not.mpr ho)
          have hs :=
            (poissonRectanglePhysicalIncidence_iff_of_partner M hp.symm).not.2 (not_not.mpr ho.symm)
          simp only [inside, ht, hs, ite_false, g]
          by_cases hi : M.owner s = i
          · rw [ho, ite_eq_left hi, ite_eq_left hi,
              triangleFluxPairing_neg_of_same_owner M hI uh v hp ho,
              add_neg_cancel]
          · simp [ho, hi]
        · simp [inside, (poissonRectanglePhysicalIncidence_iff_of_partner M hp).2 ho,
            (poissonRectanglePhysicalIncidence_iff_of_partner M hp.symm).2 (Ne.symm ho)])
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun e : TriSide => ¬ M.triangulation.IsBoundaryEdge e.1 e.2)]
    rw [hcancel, zero_add]
    refine Finset.sum_eq_zero fun e he => ?_
    have hb := not_not.mp (Finset.mem_filter.mp he).2
    exact ite_eq_left (Or.inl hb)
  have hsplit (e : TriSide) : g e = outside e + inside e := by
    by_cases hp : M.IsPhysicalIncidence e <;> simp [inside, outside, hp]
  rw [hg, Finset.sum_congr rfl (fun e _ => hsplit e), Finset.sum_add_distrib, hinside, add_zero]
  rw [sum_over_physical_sides M R outside (fun e he => ite_eq_right he), Fintype.sum_prod_type]
  have hout (j : I) (a : Fin 4) : outside (liftedSide M R (j, a)) =
      if j = i then triangleFluxPairing M uh v (liftedSide M R (j, a)) else 0 := by
    have hp := (R.side (j, a)).property
    unfold outside g
    rw [ite_eq_left hp, R.owner_side (j, a)]
  simp only [hout, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

omit [Fintype I] in
/-- **Equation (1.91)** of [elman2014finite] on each physical rectangular cell.
The $Q_1$ volume term vanishes, and the boundary pairings use the outward
flux and the trace of the global test on the four physical sides. -/
theorem poissonRectangleCellGreen [Finite I] (hI : M.triangulation.InteriorEdgesSubset)
    (uh : M.q1Space) (i : I) (v : H₁[Ω]) :
    Elliptic.dirichletForm C°[i] (poissonRectangleRestrictH1 M i (uh : H₁[Ω]))
      (poissonRectangleRestrictH1 M i v) =
      ∑ a : Fin 4, ∫ x, poissonRectangleOutwardFlux M R uh (i, a) x *
        poissonRectangleSideTrace M R (i, a) v x ∂poissonRectangleSideMeasure M (i, a) := by
  classical
  rw [rectangle_dirichletForm_eq_sum M (uh : H₁[Ω]) v i]
  simp only [triangleQ1_cellGreen]
  rw [sum_owner_flux_eq_sum_sides M R hI uh v i]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← poissonRectangleSideMeasure_eq_triangleEdge M R (i, a)]
  exact integral_congr_ae ((liftedSide_flux_ae M R uh (i, a)).mul Filter.EventuallyEq.rfl)

/-- **Equation (1.93)** of [elman2014finite] with the energy error pairing
written as a sum over the fitted rectangular cells. -/
theorem poissonRectangularResidualLocalization_cellwise (hI : M.triangulation.InteriorEdgesSubset)
    {ΓD : Set V} (hΓD : MeasurableSet ΓD) (f : L²[Ω])
    {gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓD)}
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN[ΓD]))
    {u : H₁[Ω]} (hu : isWeakPoissonSolution Ω
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓD)
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓN[ΓD]) gD gN f u)
    (uh : M.q1Space)
    (v : poissonHomogeneousTraceSpace Ω
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓD)) :
    (∑ i, Elliptic.dirichletForm C°[i] (poissonRectangleRestrictH1 M i (u - (uh : H₁[Ω])))
      (poissonRectangleRestrictH1 M i v)) = poissonRectangleResidualAction M R ΓD f gN uh v := by
  rw [← poissonRectangleDirichletForm_eq_sum M]
  exact poissonRectangularResidualLocalization M R hI hΓD f gN hu uh v
end Rectangular

end
end ElmanSilvesterWathen.Chapter01
