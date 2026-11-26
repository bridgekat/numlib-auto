/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzKernel
import NumlibSurface.ElmanSilvesterWathen.Chapter02.PlanarP1Multigrid
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularRedConstruction

/-! # Physical homogeneous Dirichlet data on the constructed red sequence -/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V}

/-- Homogeneous Dirichlet data on all exterior edges of a physical
triangulation of a regular open domain. -/
def PoissonP1MeshData.fullDirichlet (T : Triangulation Ω)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) : PoissonP1MeshData Ω where
  mesh := T
  interiorEdges := T.interiorEdgesSubset_of_regularOpen hreg
  essentialEdges := T.boundaryEdges
  boundaryEdges _ he := Triangulation.mem_boundaryEdges.mp he

/-- The full triangulated weak trace has the same homogeneous space as
the canonical Lipschitz trace. -/
theorem PoissonP1MeshData.fullDirichlet_trace_ker (T : Triangulation Ω)
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V)) :
    (PoissonP1MeshData.fullDirichlet T hΩ.interior_closure_eq).traceD.ker =
      ((hΩ.traceFamily hb).traceL 2 ENNReal.ofNat_ne_top).ker := by
  let hreg := hΩ.interior_closure_eq
  let tr := T.traceFamily (T.interiorEdgesSubset_of_regularOpen hreg)
  let Γ := poissonP1EssentialEdges T T.boundaryEdges
  have hΓ : Γ = frontier (Ω : Set V) :=
    (T.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg).symm
  have hμ : T.boundaryData.σ.restrict Γ = T.boundaryData.σ := by
    rw [hΓ]
    exact Measure.restrict_eq_self_of_ae_mem T.boundaryData.ae_mem_frontier
  rw [hΩ.ker_traceL_eq_zero hb 2 ENNReal.ofNat_ne_top]
  change (poissonBoundaryTrace tr Γ).ker = SobolevEuclideanZero 2 1 2 Ω
  ext v
  constructor
  · intro hv
    have hz := Lp.eq_zero_iff_ae_eq_zero.mp (LinearMap.mem_ker.mp hv)
    have he := (poissonBoundaryTrace_ae_eq tr Γ v).symm.trans hz
    have htrace : tr.traceL 2 ENNReal.ofNat_ne_top v = 0 := by
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      rwa [hμ] at he
    exact hΩ.hasSegmentProperty.mem_zero_of_indicator_memSobolev hb ENNReal.ofNat_ne_top
      (tr.indicator_memSobolevMultiIndex_of_traceL_eq_zero 2 ENNReal.ofNat_ne_top htrace)
  · intro hv
    apply LinearMap.mem_ker.mpr
    change Lp.monoMeasureL (Measure.restrict_le_self (s := Γ))
      (tr.traceL 2 ENNReal.ofNat_ne_top v) = 0
    rw [tr.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top hv, map_zero]

/-- Construct a physical homogeneous Dirichlet hierarchy from one
nonempty triangulation of a bounded Lipschitz planar domain. The
geometric midpoint constructor supplies all levels and their shape
and size-comparability bounds. -/
def PoissonP1RedHierarchy.ofFullDirichlet (T : Triangulation Ω) (hT : Nonempty T.elems)
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V)) :
    PoissonP1RedHierarchy Ω ((hΩ.traceFamily hb).traceL 2 ENNReal.ofNat_ne_top).ker where
  level n := PoissonP1MeshData.fullDirichlet (Chapter03.stokesTriangleRedSequence T n)
    hΩ.interior_closure_eq
  red := Chapter03.stokesTriangleRedSequence_step T
  trace_ker n := PoissonP1MeshData.fullDirichlet_trace_ker _ hΩ hb
  initialCells := hT
  initialAngles := by
    obtain ⟨θ, hθ, ha⟩ := (Chapter03.stokesTriangleRedSequence_regular T).1
    exact ⟨θ, hθ, ha 0⟩
  initialSizes := by
    obtain ⟨ρ, hρ, ha⟩ := (Chapter03.stokesTriangleRedSequence_regular T).2.1
    exact ⟨ρ, hρ, ha 0⟩

end
end ElmanSilvesterWathen.Chapter02
