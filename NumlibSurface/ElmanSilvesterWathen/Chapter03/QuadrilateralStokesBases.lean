/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.FiniteElement.AffineNodalSobolev
import NumlibSurface.ElmanSilvesterWathen.Chapter01.QuadrilateralNodalAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section04

/-! # Conforming mapped quadrilateral Stokes bases

The same Sobolev realization applies to the affine and bilinear geometry
maps. Nodal support is determined by incidence, and the restrictions on
incident cells are the pullbacks of the tensor reference functions.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace MeasureTheory MvPolynomial Set
  SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "q₁" => quadrilateralTensorPolynomial q1Axis
local notation "q₂" => quadrilateralTensorPolynomial q2Axis

section Nodal

variable {Ω : Opens V} {I S J : Type*} [Finite I] [Finite S] [Fintype J]
  {P : AffineCellPartition Ω I S} (E : AffineNodalAssembly P J)

private def quadNodalSobolev (z : E.nodes) : H[Ω] :=
  E.sobolevInterpolate (by decide) 2 (E.nodeData (Pi.basisFun ℝ E.nodes z))

private theorem quadNodalSobolev_ae (z : E.nodes) :
    fn (quadNodalSobolev E z) =ᵐ[volume.restrict (Ω : Set V)] (E.physicalBasis z).val :=
  E.fn_sobolevInterpolate (by decide) 2 _

private theorem quadNodalSobolev_off_cell (i : I) (z : E.nodes)
    (hz : z ∉ range (E.nodeIndex i)) :
    fn (quadNodalSobolev E z) =ᵐ[volume.restrict (P.cell i : Set V)] 0 := by
  have hle : volume.restrict (P.cell i : Set V) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (P.cell_le i) le_rfl
  refine Filter.EventuallyEq.trans (ae_mono hle (quadNodalSobolev_ae E z)) ?_
  exact (ae_restrict_mem (P.cell i).isOpen.measurableSet).mono fun x hx =>
    E.physicalBasis_eqOn_zero i z hz (subset_closure hx)

end Nodal

variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I)

local notation "K[" e "]" => (M.partition.cell e : Set V)
local notation "μ[" e "]" => volume.restrict K[e]
local notation "Vtx" => M.vertex

/-- The fitted quadrilateral volume partition used to assemble Stokes terms. -/
def stokesQuadrilateralPartition : StokesElementPartition Ω I where
  cell := M.partition.cell
  cell_le := M.partition.cell_le
  cover := M.partition.iUnion_cell_ae_eq
  disjoint := M.partition.cell_disjoint.aedisjoint

/-- The physical volume pressure associated to a conforming mapped $Q_1$ node. -/
def stokesQuadrilateralQ1NodalPressure (z : M.q1Assembly.nodes) : StokesPressure Ω :=
  weakDeriv (quadNodalSobolev M.q1Assembly z) 0

/-- The physical scalar Sobolev function for each conforming mapped $Q_2$ velocity node. -/
def stokesQuadrilateralQ2NodalVelocity (z : M.q2Assembly.nodes) : H[Ω] :=
  quadNodalSobolev M.q2Assembly z

private theorem nodalSobolev_on_cell {k : ℕ} (G : PoissonRectangleNodalGrid k)
    (hrev : ∀ i, G.axis i.rev = -G.axis i) (e : I) (j : Fin 2 → Fin (k + 1)) :
    fn (quadNodalSobolev (M.assembly G hrev) ((M.assembly G hrev).nodeIndex e j)) =ᵐ[μ[e]]
      quadrilateralMappedPolynomial (M.strictConvex e)
        (quadrilateralTensorPolynomial G.axis j) := by
  let E := M.assembly G hrev
  have hle : μ[e] ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (M.partition.cell_le e) le_rfl
  refine Filter.EventuallyEq.trans (ae_mono hle (quadNodalSobolev_ae E (E.nodeIndex e j))) ?_
  refine (ae_restrict_mem (M.partition.cell e).isOpen.measurableSet).mono fun x hx => ?_
  have he : x ∈ closure K[e] := subset_closure hx
  have hc : x ∈ quadrilateralCell (Vtx e) := closure_quadrilateralOpenCell (M.strictConvex e) ▸ he
  rw [E.physicalBasis_eqOn_shape e j he]
  change M.shape G e j x = _
  rw [M.shape_apply_of_mem_cell G e j hc, quadrilateralMappedPolynomial,
    Function.comp_apply, evalBasis_basisFun,
    eval_quadrilateralTensorPolynomial]

/-- The pressure nodal function restricts to the mapped bilinear tensor shape
on an incident cell. -/
theorem stokesQuadrilateralQ1NodalPressure_onCell (e : I) (i : Fin 2 → Fin 2) :
    (stokesQuadrilateralQ1NodalPressure M (M.q1Assembly.nodeIndex e i) : V → ℝ) =ᵐ[μ[e]]
      quadrilateralMappedPolynomial (M.strictConvex e) (q₁ i) := by
  let G := PoissonRectangleNodalGrid.evenlySpaced (k := 1) (by decide)
  let E := M.assembly G (PoissonRectangleNodalGrid.evenlySpaced_axis_rev (by decide))
  change fn (quadNodalSobolev E (E.nodeIndex e i)) =ᵐ[μ[e]]
    quadrilateralMappedPolynomial (M.strictConvex e) (q₁ i)
  simpa only [G, PoissonRectangleNodalGrid.evenlySpaced_one_axis] using
    nodalSobolev_on_cell M G (PoissonRectangleNodalGrid.evenlySpaced_axis_rev (by decide)) e i

/-- The velocity nodal function restricts to the mapped biquadratic tensor
shape on an incident cell. -/
theorem stokesQuadrilateralQ2NodalVelocity_onCell (e : I) (j : Fin 2 → Fin 3) :
    fn (stokesQuadrilateralQ2NodalVelocity M (M.q2Assembly.nodeIndex e j)) =ᵐ[μ[e]]
      quadrilateralMappedPolynomial (M.strictConvex e) (q₂ j) := by
  let G := PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)
  let E := M.assembly G (PoissonRectangleNodalGrid.evenlySpaced_axis_rev (by decide))
  change fn (quadNodalSobolev E (E.nodeIndex e j)) =ᵐ[μ[e]]
    quadrilateralMappedPolynomial (M.strictConvex e) (q₂ j)
  simpa only [G, PoissonRectangleNodalGrid.evenlySpaced_two_axis] using
    nodalSobolev_on_cell M G (PoissonRectangleNodalGrid.evenlySpaced_axis_rev (by decide)) e j

/-- A pressure basis function vanishes on every cell that does not contain its node. -/
theorem stokesQuadrilateralQ1NodalPressure_offCell (e : I) (i : M.q1Assembly.nodes)
    (hi : i ∉ range (M.q1Assembly.nodeIndex e)) :
    (stokesQuadrilateralQ1NodalPressure M i : V → ℝ) =ᵐ[μ[e]] 0 :=
  quadNodalSobolev_off_cell M.q1Assembly e i hi

/-- A velocity basis function vanishes on every cell that does not contain its node. -/
theorem stokesQuadrilateralQ2NodalVelocity_offCell (e : I) (j : M.q2Assembly.nodes)
    (hj : j ∉ range (M.q2Assembly.nodeIndex e)) :
    fn (stokesQuadrilateralQ2NodalVelocity M j) =ᵐ[μ[e]] 0 :=
  quadNodalSobolev_off_cell M.q2Assembly e j hj

end

end ElmanSilvesterWathen.Chapter03
