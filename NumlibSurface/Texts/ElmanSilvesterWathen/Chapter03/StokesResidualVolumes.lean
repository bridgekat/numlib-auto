/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section04
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.ResidualLocalization

/-!
# Elman, Silvester and Wathen, Chapter 3: Volume restriction for the Stokes variational forms

This module accompanies Chapter 3 of [elman2014finite]. The velocity restriction from the fitted
conforming space to a cell.
-/

open MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I : Type*} [Fintype I]
  (M : PoissonRectangleQ1Mesh Ω I)

/-- The velocity restriction from the fitted conforming space to a cell. -/
def stokesRectangleRestrictVelocity (i : I) (u : StokesVelocity Ω) :
    StokesVelocity (M.cells i).cell :=
  WithLp.toLp 2 (fun k => poissonRectangleRestrictH1 M i (u k))

/-- Restriction to a cell of a pressure in the physical L² space. -/
def stokesRectangleRestrictPressure (i : I) (p : StokesPressure Ω) :
    StokesPressure (M.cells i).cell :=
  Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) p

omit [Fintype I] in
/-- Restriction to an open cell commutes with the weak divergence. -/
theorem stokesRectangleRestrictPressure_divergence (i : I) (u : StokesVelocity Ω) :
    stokesRectangleRestrictPressure M i (stokesDivergence Ω u) =
      stokesDivergence (M.cells i).cell (stokesRectangleRestrictVelocity M i u) := by
  rw [stokesDivergence_apply, stokesDivergence_apply, stokesRectangleRestrictPressure, map_sum]
  rfl

/-- The physical divergence pairing equals the sum of the cell pairings,
including for a discontinuous global pressure. -/
theorem stokesPressureForm_eq_sum_rectangles (p : StokesPressure Ω) (v : StokesVelocity Ω) :
    stokesPressureForm Ω p v =
      ∑ i, stokesPressureForm (M.cells i).cell (stokesRectangleRestrictPressure M i p)
        (stokesRectangleRestrictVelocity M i v) := by
  let P : StokesElementPartition Ω I :=
    ⟨fun i => (M.cells i).cell, M.cell_le, M.ae_union, M.pairwise_disjoint.aedisjoint⟩
  let d := stokesDivergence Ω v
  change ⟪p, d⟫_ℝ = _
  rw [L2.inner_eq_integral_mul, P.integral_mul_eq_sum p d]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∫ x in ((M.cells i).cell : Set V), p x * d x) =
    ⟪stokesRectangleRestrictPressure M i p,
      stokesDivergence (M.cells i).cell (stokesRectangleRestrictVelocity M i v)⟫_ℝ
  rw [← stokesRectangleRestrictPressure_divergence, L2.inner_eq_integral_mul]
  exact integral_congr_ae ((Lp.coeFn_monoMeasureL
    (Measure.restrict_mono (M.cell_le i) le_rfl) p).symm.mul
    (Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) d).symm)

/-- The viscous form equals the sum of the cell viscous forms. -/
theorem stokesVelocityForm_eq_sum_rectangles (u v : StokesVelocity Ω) :
    stokesVelocityForm Ω u v =
      ∑ i, stokesVelocityForm (M.cells i).cell (stokesRectangleRestrictVelocity M i u)
        (stokesRectangleRestrictVelocity M i v) := by
  simp only [stokesVelocityForm_apply, poissonRectangleDirichletForm_eq_sum M,
    stokesRectangleRestrictVelocity]
  rw [Finset.sum_comm]

end
end ElmanSilvesterWathen.Chapter03
