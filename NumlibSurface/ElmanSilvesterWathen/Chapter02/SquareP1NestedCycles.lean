/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleLipschitzGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter02.PlanarP1NestedCycles
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquarePoissonRegularity

/-! # Physical P₁ multigrid from an arbitrary triangulation of the unit square -/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Chapter07 Chapter11 EuclideanSpace MeasureTheory Multigrid Set TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "H" => SobolevEuclidean 2 1 2 G
local notation "TΓ" => rectangularCavity_traceFamily zero_lt_one zero_lt_one
local notation "ΓD" => BoundaryData.TraceFamily.traceL TΓ 2 ENNReal.ofNat_ne_top
local notation "ΓN" => (0 : H →L[ℝ] Lp ℝ 2 (0 : Measure V))
local notation "L" => Matrix.toEuclideanLin

private theorem unitSquare_domain_eq : G = EuclideanSpace.rect 0 1 0 1 := by
  ext x
  rw [EuclideanSpace.mem_rect]
  change (x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1) ↔ _
  simp only [Set.mem_Ioo]
  tauto

private theorem unitSquare_lipschitz : IsLipschitzDomain (G : Set V) := by
  let Q : PoissonRectangle := ⟨WithLp.toLp 2 (fun _ => 1 / 2), 1, 1, zero_lt_one, zero_lt_one⟩
  have hQ : (Q.cell : Set V) = (G : Set V) := by
    rw [unitSquare_domain_eq]
    norm_num [Q, PoissonRectangle.cell]
  rw [← hQ]
  exact Q.isLipschitzDomain_cell

private theorem unitSquare_traceKer :
    (ΓD).ker = SobolevEuclideanZero 2 1 2 G := by
  ext v
  constructor
  · intro hv
    exact unitSquare_lipschitz.hasSegmentProperty.mem_zero_of_indicator_memSobolev
      (rectangularCavityBoundaryData zero_lt_one zero_lt_one).isBounded ENNReal.ofNat_ne_top
      ((TΓ).indicator_memSobolevMultiIndex_of_traceL_eq_zero 2 ENNReal.ofNat_ne_top hv)
  · exact (TΓ).traceL_eq_zero_of_mem_zero (p := 2) ENNReal.ofNat_ne_top

private theorem unitSquare_h2Regular : definition_1_9 ΓD ΓN :=
  ⟨_, by positivity, poissonUnitSquare_dirichletH2 ΓN⟩

private theorem unitSquare_extension : IsSobolevExtensionDomainAll 2 G :=
  unitSquare_domain_eq.symm ▸ isSobolevExtensionDomainAll_unitSquare

/-- The physical unit-square hierarchy retaining every (r+1)-st red level of an
arbitrary seed triangulation, with all exterior nodes subject to Dirichlet data. -/
def poissonUnitSquareP1NestedHierarchy (T : Triangulation G) (hT : Nonempty T.elems) (r : ℕ) :
    PoissonP1NestedHierarchy G (ΓD).ker := by
  let hb := (rectangularCavityBoundaryData zero_lt_one zero_lt_one).isBounded
  let R := PoissonP1NestedHierarchy.ofFullDirichletStride T hT unitSquare_lipschitz hb r
  refine ⟨R.level, R.refines, fun n => ?_, R.nonempty_cells, R.shapeRegular,
    R.quasiUniform, R.coarseRatio⟩
  exact (R.trace_ker n).trans
    ((unitSquare_lipschitz.ker_traceL_eq_zero hb 2 ENNReal.ofNat_ne_top).trans
      unitSquare_traceKer.symm)

/-- Level zero uses exactly the supplied physical triangulation. -/
theorem poissonUnitSquareP1NestedHierarchy_initial (T : Triangulation G) (hT : Nonempty T.elems)
    (r : ℕ) : ((poissonUnitSquareP1NestedHierarchy T hT r).level 0).mesh = T := by
  change Chapter03.stokesTriangleRedSequence T (0 * (r + 1)) = T
  simp only [Nat.zero_mul, Chapter03.stokesTriangleRedSequence]

set_option maxHeartbeats 5000000 in
-- Specialize the estimates to the physical free nodes of the unit square.
/-- **Theorem 2.14** of [elman2014finite] on the fitted unit-square P₁ hierarchy.
The W-cycle contraction holds for every seed and refinement stride. -/
theorem theorem_2_14_unitSquareP1Nested_pointJacobi
    (T : Triangulation G) (hT : Nonempty T.elems) (r : ℕ) :
    let R := poissonUnitSquareP1NestedHierarchy T hT r
    ∃ ω : ℝ, 0 < ω ∧ ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ s n : ℕ, ∀ x u b : EuclideanSpace ℝ (R.level n).FreeNode,
        L (R.stiffness n) u = b →
          let A := L (R.stiffness n)
          let q := 5 / 3 * (C * Real.sqrt (D / ((k : ℝ) + 1)))
          energyNorm (𝕜 := ℝ) A (u - residualCorrection A (R.pointJacobiWCycle ω k s n) b x) ≤
            q * energyNorm (𝕜 := ℝ) A (u - x) ∧ q ≤ 1 / 3 :=
  theorem_2_14_planarP1Nested_pointJacobi (traceD := ΓD) (traceN := ΓN)
    (poissonUnitSquareP1NestedHierarchy T hT r) unitSquare_extension unitSquare_h2Regular

set_option maxHeartbeats 5000000 in
-- Specialize the estimates to the physical free nodes of the unit square.
/-- **Theorem 2.15** of [elman2014finite] on the fitted unit-square P₁ hierarchy.
The symmetric V-cycle contraction holds for every seed and refinement stride. -/
theorem theorem_2_15_unitSquareP1Nested_pointJacobi
    (T : Triangulation G) (hT : Nonempty T.elems) (r : ℕ) :
    let R := poissonUnitSquareP1NestedHierarchy T hT r
    ∃ ω : ℝ, 0 < ω ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ k n : ℕ, 0 < k →
      ∀ x u b : EuclideanSpace ℝ (R.level n).FreeNode,
        L (R.stiffness n) u = b →
          let A := L (R.stiffness n)
          energyNorm (𝕜 := ℝ) A (u - residualCorrection A (R.pointJacobiVCycle ω k n) b x) ≤
            K / (K + (k : ℝ)) * energyNorm (𝕜 := ℝ) A (u - x) ∧ K / (K + (k : ℝ)) < 1 :=
  theorem_2_15_planarP1Nested_pointJacobi (traceD := ΓD) (traceN := ΓN)
    (poissonUnitSquareP1NestedHierarchy T hT r) unitSquare_extension unitSquare_h2Regular

end
end ElmanSilvesterWathen.Chapter02
