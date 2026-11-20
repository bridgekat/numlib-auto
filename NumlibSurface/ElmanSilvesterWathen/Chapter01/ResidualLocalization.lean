/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section03
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section04

/-!
# Poisson residuals on conforming triangular meshes

The residual localization of [elman2014finite], §1.5.2, uses the volume residual
$f+\Delta u_h$, its cell average, and the two outward half jumps on an interior edge.
For the actual conforming triangular $P_1$ space the cell Laplacian is zero.

## Deviations from the source

On the Neumann part, the flux subtracted from the volume residual is the outward
numerical flux minus the prescribed datum. This gives the sign of the natural
load in the weak equation. The formula includes the homogeneous case of the text.

## Not formalized

The quantitative bubble estimator reliability and patch efficiency estimates
require separate approximation and stability bounds.
-/

namespace ElmanSilvesterWathen.Chapter01

open Chapter06 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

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
  edgeMeasure (T.1 a) (T.1 (a + 1))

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

theorem poissonP1CellH2_lower (uh : mesh.polySpace 2 1) (T : mesh.elems) :
    transportLowerOrder (poissonP1CellH2 mesh uh T) =
      triangulationRestrictH1 mesh T (uh : H₁[Ω]) :=
  (poissonP1_brokenH2_exists mesh).choose_spec.1 T uh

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
      fun _ => ∑ i, edgeNormal (T.1 a) (T.1 (a + 1)) (T.1 (a + 2)) i *
        poissonP1CellGradient mesh uh T i := by
  let B := mesh.elemBoundaryData T
  let F := mesh.elemTraceFamily T
  let d (i : Fin 2) := partialDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 2 K°[T] volume i
    (poissonP1CellH2 mesh uh T)
  have ht (i : Fin 2) : (F.traceL 2 p₂ (d i) : V → ℝ) =ᵐ[cellEdgeMeasure mesh T a]
      fun _ => poissonP1CellGradient mesh uh T i := by
    apply ae_mono (edgeMeasure_le_triangleBoundaryMeasure T.1 a)
    exact F.traceL_ae_eq 2 p₂ (d i) _
      ((poissonP1CellGradient_exists mesh uh T).choose_spec i) continuousOn_const
  filter_upwards [ae_all_iff.2 ht, ae_mem_openSegment (mesh.vertex_ne_vertex_add_one T a)]
    with x hx hseg
  change (∑ i, B.ν x i * F.traceL 2 p₂ (d i) x) = _
  have hnormal : B.ν x = edgeNormal (T.1 a) (T.1 (a + 1)) (T.1 (a + 2)) :=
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
      fun _ => (∑ i, edgeNormal (T.1 a) (T.1 (a + 1)) (T.1 (a + 2)) i *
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

end
end ElmanSilvesterWathen.Chapter01
