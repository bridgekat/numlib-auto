/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.SegmentDomainCompactness
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleLipschitzGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section02

/-!
# Physical mixed convection–diffusion on fitted planar domains

The triangular refinement provides arclength, outward normals, Gauss–Green and the Sobolev
trace on the actual boundary. The segment property provides smooth density. Compactness is
the compact inclusion on a finite triangulation.
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter06

open Chapter01

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "H[" U "]" => SobolevEuclidean 2 1 2 U
local notation "μ[" U "]" => Measure.restrict (volume : Measure V) ((U : Opens V) : Set V)

/-- A bounded planar Lipschitz domain with a finite conforming triangulation has a unique
physical weak solution of (6.11) for positive diffusivity, divergence-free wind, positive
Dirichlet arclength and Dirichlet conditions on inflow. The data use the trace, normal and
arclength of the triangulated boundary. The admissible lift carries nonhomogeneous data. -/
theorem existsUnique_weakConvectionDiffusionSolution_lipschitzTriangulation
    {U : Opens V} (mesh : Triangulation U) (hLip : IsLipschitzDomain (d := 1) (U : Set V))
    (hc : IsPreconnected (U : Set V))
    {W : V → V} (hW₀ : ContinuousOn W (closure (U : Set V)))
    (hW : ContDiffOnClosure ℝ 1 W (U : Set V))
    (hdiv : EuclideanSpace.div W =ᵐ[μ[U]] 0)
    {ΓD : Set V} (hΓD : MeasurableSet ΓD) (hσ : mesh.boundaryData.σ ΓD ≠ 0)
    (hin : ∀ᵐ x ∂mesh.boundaryData.σ, ⟪W x, mesh.boundaryData.ν x⟫_ℝ < 0 → x ∈ ΓD)
    {ε : ℝ} (hε : 0 < ε) (gD : Lp ℝ 2 (mesh.boundaryData.σ.restrict ΓD))
    (gN : Lp ℝ 2 (mesh.boundaryData.σ.restrict (frontier (U : Set V) \ ΓD)))
    (f : Lp ℝ 2 μ[U]) (lift : H[U]) :
    let hI := mesh.interiorEdgesSubset_of_regularOpen
      (hLip.hasSegmentProperty.interior_closure_eq U.isOpen)
    poissonBoundaryTrace (mesh.traceFamily hI) ΓD lift = gD →
    ∃! u : H[U], IsWeakConvectionDiffusionSolution U (mesh.traceFamily hI) ΓD ε
      (closureWindLp mesh.boundaryData hW₀) gD gN f u := by
  dsimp only
  intro hlift
  exact existsUnique_weakConvectionDiffusionSolution
    (mesh.traceFamily (mesh.interiorEdgesSubset_of_regularOpen
      (hLip.hasSegmentProperty.interior_closure_eq U.isOpen)))
    (hLip.hasSmoothDensity mesh.isBounded ENNReal.ofNat_ne_top)
    hc mesh.isCompactEmbedding_fnL hW₀ hW hdiv hΓD hσ hin hε gD gN f lift hlift

/-- The mixed problem (6.11) on a connected fitted rectangular polygon with no pinched
vertices. The triangulation of the physical rectangles supplies the outward unit normal
and the bounded trace for both boundary conditions. -/
theorem existsUnique_weakConvectionDiffusionSolution_fittedRectangles
    {U : Opens V} {I : Type*} [Finite I] (M : PoissonRectangleQ1Mesh U I)
    (hfit : interior (⋃ i, closure ((M.cells i).cell : Set V)) = (U : Set V))
    (hno : PoissonRectangleNoPinchedVertices M) (hc : IsPreconnected (U : Set V))
    {W : V → V} (hW₀ : ContinuousOn W (closure (U : Set V)))
    (hW : ContDiffOnClosure ℝ 1 W (U : Set V))
    (hdiv : EuclideanSpace.div W =ᵐ[μ[U]] 0) {ΓD : Set V}
    (hΓD : MeasurableSet ΓD) (hσ : M.triangulation.boundaryData.σ ΓD ≠ 0)
    (hin : ∀ᵐ x ∂M.triangulation.boundaryData.σ,
      ⟪W x, M.triangulation.boundaryData.ν x⟫_ℝ < 0 → x ∈ ΓD)
    {ε : ℝ} (hε : 0 < ε) (gD : Lp ℝ 2 (M.triangulation.boundaryData.σ.restrict ΓD))
    (gN : Lp ℝ 2 (M.triangulation.boundaryData.σ.restrict (frontier (U : Set V) \ ΓD)))
    (f : Lp ℝ 2 μ[U]) (lift : H[U]) :
    let hI := M.triangulation.interiorEdgesSubset_of_regularOpen
      (M.toPoissonRectanglePartition.closure_eq_iUnion_closedCells.symm ▸ hfit)
    poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓD lift = gD →
    ∃! u : H[U], IsWeakConvectionDiffusionSolution U (M.triangulation.traceFamily hI) ΓD ε
      (closureWindLp M.triangulation.boundaryData hW₀) gD gN f u :=
  existsUnique_weakConvectionDiffusionSolution_lipschitzTriangulation M.triangulation
    (poissonRectangle_isLipschitzDomain_of_noPinchedVertices M hfit hno) hc
    hW₀ hW hdiv hΓD hσ hin hε gD gN f lift


/-- Surface almost-everywhere assertions for the polygon may be checked on its exterior
rectangular sides with their own physical arclength measures. -/
theorem poissonRectangle_ae_boundaryMeasure_iff_exteriorSides
    {U : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh U I)
    (R : PoissonRectangleSideRefinement M) {P : V → Prop} :
    (∀ᵐ x ∂M.triangulation.boundaryData.σ, P x) ↔
      ∀ e, poissonRectangleIsBoundarySide M R e →
        ∀ᵐ x ∂poissonRectangleSideMeasure M e, P x := by
  rw [Triangulation.boundaryData_σ, M.triangulation.ae_boundaryMeasure_iff]
  constructor
  · intro h e he
    let s := (R.side e).val
    have hs : s ∈ M.triangulation.boundaryEdges := Triangulation.mem_boundaryEdges.2 he
    rw [← poissonRectangleSideMeasure_eq_triangleEdge M R e]
    exact h s hs
  · intro h s hs
    let e := R.side.symm ⟨s, Or.inl (Triangulation.mem_boundaryEdges.1 hs)⟩
    have he : (R.side e).val = s := congrArg Subtype.val (R.side.apply_symm_apply _)
    have hb : poissonRectangleIsBoundarySide M R e := by
      change M.triangulation.IsBoundaryEdge (R.side e).val.1 (R.side e).val.2
      rw [he]
      exact Triangulation.mem_boundaryEdges.1 hs
    have hh := h e hb
    rw [← poissonRectangleSideMeasure_eq_triangleEdge M R e, he] at hh
    exact hh

end ElmanSilvesterWathen.Chapter06
