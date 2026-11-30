/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementBoundaryFlux

/-!
# Elman, Silvester and Wathen, Chapter 3: Macroelement mass conservation for jump-stabilized rectangular Stokes flow

This module accompanies Chapter 3 of [elman2014finite]. The pressure basis of a physical rectangle
tests the integrated divergence on that cell.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V} {I J : Type*} [Fintype I] [Fintype J]
  {M : PoissonRectangleQ1Mesh D I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

local notation "P" => StokesPressure D
local notation "U" => StokesVelocity D

omit [Fintype I] in
/-- The pressure basis of a physical rectangle tests the integrated divergence on that cell. -/
theorem stokesRectanglePressureBasis_pressureForm_eq_cellIntegral (u : U) (i : I) :
    stokesPressureForm D (stokesRectanglePressureBasis M i) u =
      ∫ x in ((M.cells i).cell : Set V), stokesDivergence D u x := by
  have h := stokesRectanglePressureMean_apply M (stokesDivergence D u) i
  let area := (M.cells i).width * (M.cells i).height
  change area⁻¹ * stokesPressureForm D (stokesRectanglePressureBasis M i) u = _ at h
  rw [inv_mul_eq_div] at h
  exact (div_left_inj' (mul_pos (M.cells i).width_pos (M.cells i).height_pos).ne').mp h

/-- **Equation (3.87)**. The stabilized continuity row tested with a
macroelement indicator gives zero integrated divergence in each macroelement. -/
theorem stokesMacroelementMassConservation (β : ℝ) (u : U) (p : P)
    (hcont : ∀ q ∈ LinearMap.range (stokesRectanglePZeroExpansion M),
      stokesPressureForm D q u - stokesRectangleMacroelementPressureForm A β p q = 0)
    (j : J) :
    (∑ i ∈ stokesRectangleMacroelementCells A j,
      ∫ x in ((M.cells i).cell : Set V), stokesDivergence D u x) = 0 := by
  classical
  let c (k : J) : ℝ := if k = j then 1 else 0
  let q := stokesRectanglePZeroExpansion M (c ∘ A.owner)
  have hq : q ∈ stokesRectangleMacroelementPressureSpace A := ⟨c, rfl⟩
  have hstab : stokesRectangleMacroelementPressureForm A β p q = 0 := by
    exact stokesRectangleMacroelementPressureForm_eq_zero_right_of_mem A β p hq
  have hz := hcont q ⟨c ∘ A.owner, rfl⟩
  rw [hstab, sub_zero] at hz
  change stokesPressureForm D (stokesRectanglePZeroExpansion M (c ∘ A.owner)) u = 0 at hz
  rw [stokesRectanglePZeroExpansion_apply] at hz
  simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, stokesRectanglePressureBasis_pressureForm_eq_cellIntegral,
    Function.comp_apply, c, ite_mul, one_mul, zero_mul, stokesRectangleMacroelementCells,
    Finset.sum_filter] using hz

/-- Subtracting the global mean from each macroelement indicator supplies a
legal pressure test in the enclosed homogeneous formulation. -/
theorem stokesMacroelementMassConservation_meanZero
    [IsFiniteMeasure (volume.restrict (D : Set V))]
    (β : ℝ) (u : U) (p : P)
    (hflux : (∫ x in (D : Set V), stokesDivergence D u x) = 0)
    (hcont : ∀ q : stokesRectanglePZeroMeanZero M,
      stokesPressureForm D q u - stokesRectangleMacroelementPressureForm A β p q = 0)
    (j : J) :
    (∑ i ∈ stokesRectangleMacroelementCells A j,
      ∫ x in ((M.cells i).cell : Set V), stokesDivergence D u x) = 0 := by
  apply stokesMacroelementMassConservation A β u p _ j
  intro q hq
  let q₀ := stokesPressureMeanZeroProjection D q
  have hconst : stokesConstantPressure D ∈ LinearMap.range (stokesRectanglePZeroExpansion M) :=
    stokesRectangleMacroelementPressureSpace_le A (stokesRectangleMacroelementPressureSpace_one A)
  have hq₀ : q₀ ∈ stokesRectanglePZeroMeanZero M := by
    refine ⟨?_, stokesPressureMeanZeroProjection_mem D q⟩
    simp only [q₀, stokesPressureMeanZeroProjection_eq_sub_average]
    exact Submodule.sub_mem _ hq (Submodule.smul_mem _ _ hconst)
  have hstab : stokesRectangleMacroelementPressureForm A β p (stokesConstantPressure D) = 0 := by
    exact stokesRectangleMacroelementPressureForm_eq_zero_right_of_mem A β p
      (stokesRectangleMacroelementPressureSpace_one A)
  have hz := hcont ⟨q₀, hq₀⟩
  change stokesPressureForm D q₀ u - stokesRectangleMacroelementPressureForm A β p q₀ = 0 at hz
  rw [stokesPressureForm_meanZeroProjection_eq D q hflux] at hz
  unfold q₀ at hz
  simpa only [stokesPressureMeanZeroProjection_eq_sub_average, map_sub, map_smul, smul_eq_mul,
    hstab, mul_zero, sub_zero] using hz

/-- The integrated weak divergence is zero on each physical coarse rectangle. -/
theorem stokesMacroelementMassConservation_coarseRectangle
    [IsFiniteMeasure (volume.restrict (D : Set V))]
    (G : StokesRectangleMacroelementGeometry A) (β : ℝ) (u : U) (p : P)
    (hcont : ∀ q ∈ LinearMap.range (stokesRectanglePZeroExpansion M),
      stokesPressureForm D q u - stokesRectangleMacroelementPressureForm A β p q = 0)
    (j : J) :
    (∫ x in ((G.coarse.cells j).cell : Set V), stokesDivergence D u x) = 0 := by
  have hi : IntegrableOn (stokesDivergence D u : V → ℝ) (D : Set V) :=
    (Lp.memLp (stokesDivergence D u)).integrable (by norm_num)
  rw [← setIntegral_congr_set (G.fine_cover j)]
  rw [integral_biUnion_finset _
    (fun i _ => (M.cells i).cell.isOpen.measurableSet)
    (fun i _ k _ h => M.pairwise_disjoint h) (fun i _ => hi.mono_set (M.cell_le i))]
  exact stokesMacroelementMassConservation A β u p hcont j

/-- **Equation (3.87)** in the physical nodal variables. The jump-stabilized
continuity rows imply zero sum of the oriented fluxes to neighboring
macroelements when exterior boundary flux is zero. -/
theorem stokesMacroelementMassConservation_q1_interfaceFlux
    (β : ℝ) (v : Fin 2 → V → ℝ) (p : P)
    (hboundary : ∀ e, poissonRectangleIsBoundarySide M R e → ∀ k,
      v k (poissonRectangleSideEndpoints M e).1 = 0 ∧
      v k (poissonRectangleSideEndpoints M e).2 = 0)
    (hcont : ∀ q ∈ LinearMap.range (stokesRectanglePZeroExpansion M),
      stokesPressureForm D q (WithLp.toLp 2 (fun k => M.q1Interp (v k))) -
        stokesRectangleMacroelementPressureForm A β p q = 0)
    (j : J) :
    (∑ e ∈ stokesRectangleMacroelementInterfaceSides A j,
      stokesRectangleSideFlux M (fun k => M.glued (v k)) e) = 0 := by
  rw [← stokesRectangleMacroelement_Q1_integral_divergence_eq_interfaceFlux A j v
    (fun e he => hboundary e he _)]
  exact stokesMacroelementMassConservation A β _ p hcont j

/-- **Equation (3.87)** for arbitrary fitted Q₁ velocity boundary data.
The total outward flux over the physical macroelement boundary vanishes,
including the sides that lie on the exterior boundary of the domain. -/
theorem stokesMacroelementMassConservation_q1_boundaryFlux
    (β : ℝ) (v : Fin 2 → V → ℝ) (p : P)
    (hcont : ∀ q ∈ LinearMap.range (stokesRectanglePZeroExpansion M),
      stokesPressureForm D q (WithLp.toLp 2 (fun k => M.q1Interp (v k))) -
        stokesRectangleMacroelementPressureForm A β p q = 0)
    (j : J) :
    (∑ e ∈ stokesRectangleMacroelementBoundarySides A j,
      stokesRectangleSideFlux M (fun k => M.glued (v k)) e) = 0 := by
  rw [← stokesRectangleMacroelement_Q1_integral_divergence_eq_boundaryFlux A j v]
  exact stokesMacroelementMassConservation A β _ p hcont j

end
end ElmanSilvesterWathen.Chapter03
