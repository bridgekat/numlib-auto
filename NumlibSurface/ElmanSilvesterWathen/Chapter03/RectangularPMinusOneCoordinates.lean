/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousPressureExpansion
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementMassConservation
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousMeshStability

/-! # Physical discontinuous affine pressure coefficients and cell flux -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Matrix MeasureTheory Set TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)

set_option maxHeartbeats 3100000 in
-- The physical row is applied to the global pressure expansion with finite cell incidences.
/-- **Equations (3.61)–(3.63)** on the fitted conforming velocity space.
A physical cell-center test acts by the signed local transpose matrix on
the three coefficients of that rectangle. -/
theorem stokesRectPhysicalPressureExpansion_centerRows (i : I) (a : Fin 2) :
    ∃ u : stokesZeroBoundaryVelocity Ω,
      (∀ k, (u : StokesVelocity Ω) k ∈
        M.tensorSpace (PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide))) ∧
      ∀ c : I → Fin 3 → ℝ,
        -stokesPressureForm Ω (stokesRectPhysicalPressureExpansion M c) u =
          (stokesRectPMinusOneDivergenceTranspose (M.cells i).width (M.cells i).height *ᵥ
            c i) a := by
  classical
  obtain ⟨u, _, hu, _, hrows⟩ := stokesRectDiscontinuousAssembledCellRows M i a
  refine ⟨u, hu, fun c => ?_⟩
  rw [stokesRectPhysicalPressureExpansion_pairing, ← Finset.sum_neg_distrib]
  simp_rw [← Finset.sum_neg_distrib, ← mul_neg, hrows]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct, mul_comm]
  · intro j _ hj
    simp [hj]
  · simp

/-- The three centered coefficients on every actual rectangle are unique
for the physical (L^2) pressure. -/
theorem stokesRectPhysicalPressureExpansion_injective :
    Function.Injective (stokesRectPhysicalPressureExpansion M) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro c hc
  funext i
  have hrow (a : Fin 2) : (stokesRectPMinusOneDivergenceTranspose (M.cells i).width
      (M.cells i).height *ᵥ c i) a = 0 := by
    obtain ⟨u, _, hu⟩ := stokesRectPhysicalPressureExpansion_centerRows M i a
    rw [← hu c, hc, map_zero, zero_apply, neg_zero]
  obtain ⟨h₁, h₂⟩ := (stokesRectPMinusOneDivergenceTranspose_kernel
    (M.cells i).width_pos (M.cells i).height_pos (c i)).1
        (by funext a; simpa only [Pi.zero_apply] using hrow a)
  have h₀ : c i 0 = 0 := by
    rw [← stokesRectPhysicalPressureExpansion_mean M c i, hc, map_zero]
  funext j
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂

/-- Every pressure in the physical discontinuous affine carrier has a
unique array of three coefficients per physical rectangle. -/
theorem existsUnique_stokesRectPhysicalPressureExpansion
    (p : stokesRectPhysicalPMinusOne M) :
    ∃! c : I → Fin 3 → ℝ, stokesRectPhysicalPressureExpansion M c = (p : StokesPressure Ω) := by
  obtain ⟨c, hc⟩ := (stokesRectPhysicalPressureExpansion_range M).ge p.property
  exact ⟨c, hc, fun d hd => stokesRectPhysicalPressureExpansion_injective M (hd.trans hc.symm)⟩

set_option maxHeartbeats 3300000 in
-- The gauge projection works in the same physical pressure space as the cell indicator.
omit [Fintype I] in
/-- **Equation (3.64)** in the enclosed mean-zero gauge. The cell
indicator after subtracting its volume mean is an admissible pressure
test. A velocity with zero total flux therefore has zero integrated
divergence in every physical rectangle. -/
theorem stokesRectPMinusOneMeanZero_cellDivergence_zero
    [Finite I] [IsFiniteMeasure (volume.restrict (Ω : Set V))] (u : StokesVelocity Ω)
    (hflux : (∫ x in (Ω : Set V), stokesDivergence Ω u x) = 0)
    (hdiv : ∀ q : stokesRectanglePMinusOneMeanZero M, stokesPressureForm Ω q u = 0) (i : I) :
    (∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω u x) = 0 := by
  let q := stokesRectanglePressureBasis M i
  let q₀ := stokesPressureMeanZeroProjection Ω q
  have hq₀ : q₀ ∈ stokesRectanglePMinusOneMeanZero M :=
    stokesRectCenteredCellIndicator_mem M i
  have hh := hdiv ⟨q₀, hq₀⟩
  change stokesPressureForm Ω q₀ u = 0 at hh
  rw [stokesPressureForm_meanZeroProjection_eq Ω q hflux] at hh
  exact (stokesRectanglePressureBasis_pressureForm_eq_cellIntegral (M := M) u i).symm.trans hh

end
end ElmanSilvesterWathen.Chapter03
