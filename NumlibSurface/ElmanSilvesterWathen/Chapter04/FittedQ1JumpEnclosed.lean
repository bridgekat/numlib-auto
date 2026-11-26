/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzRegularOpen
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedQ1JumpUngauged

/-! # Fitted four-cell jump compatibility and inertia for enclosed Stokes flow -/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 Chapter08 EuclideanSpace Matrix MeasureTheory Module Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "Q[" M "]" => LinearMap.range (stokesRectanglePZeroExpansion M)

set_option maxHeartbeats 9500000 in
-- The physical pressure kernel identifies both the lifted range and the single zero eigenvalue.
/-- On a fitted connected Lipschitz enclosure with the stated four-cell
macroelement condition, the full jump-stabilized Stokes matrix has one
hydrostatic zero eigenvalue. The assembled lifted system is compatible
exactly when the prescribed velocity lift has zero total outward flux. -/
theorem stokesFittedQ1P0Full_enclosed_kernel_load_inertia
    {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J] [Nonempty I]
    {M : PoissonRectangleQ1Mesh Ω I} {S : PoissonRectangleSideRefinement M}
    (D : StokesRectangleMacroelementPartition (J := J) M S)
    (G : StokesRectangleMacroelementGeometry D) (hG : StokesRectangleMacroelementConnectivity G)
    (refs : ∀ j, StokesRectangleMacroelementReference
      (id : Fin 4 → Fin 4) (fun i => i + 1) D j)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ) (hm : M.meshSize ≤ 1)
    {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
    (φ : Basis v ℝ (stokesRectangleQ1VelocityTestSpace M S
      (M.triangulation.interiorEdgesSubset_of_regularOpen hLipschitz.interior_closure_eq)))
    (ψ : Basis p ℝ Q[M]) :
    let C := stokesRectangleQ1P0JumpMatrix D ψ
    let K := stokesMatrixForms Ω φ ψ C
    let c := ψ.equivFun ⟨stokesConstantPressure Ω, stokesConstantPressure_mem_rectanglePZero D⟩
    ∃ (hA : K.velocity.PosDef) (hC : C.PosSemidef),
      K.pressureMass.PosDef ∧
      (Chapter04.stokesPressureSchur K.velocity K.divergence C).mulVecLin.ker = ℝ ∙ c ∧
      (discreteStokesMatrix_isHermitian hA.1 K.divergence hC.1).inertia =
        (Fintype.card p - 1, 1, Fintype.card v) ∧
      ∀ (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (lift : StokesVelocity Ω),
        WithLp.toLp 2 (mixedStokesLoad Ω φ ψ ℓ lift) ∈
          (discreteStokesMatrix K.velocity K.divergence C).toEuclideanLin.range ↔
          stokesBoundaryFlux Ω B T lift = 0 := by
  intro C K c
  have hreg := hLipschitz.interior_closure_eq
  let hI := M.triangulation.interiorEdgesSubset_of_regularOpen hreg
  have hcover : frontier (Ω : Set V) ⊆ M.essentialSides (poissonRectangleDirichletSides M S) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      M.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  have hX := stokesRectangleQ1VelocityTestSpace_le_zeroBoundary M S hI hcover
  have hA : K.velocity.PosDef :=
    stokesMatrixForms_velocity_posDef_of_zeroTrace Ω B.isBounded φ ψ C (fun u => hX u.property)
  have hC : C.PosSemidef := stokesRectangleQ1P0JumpMatrix_posSemidef D ψ
  have hQ : K.pressureMass.PosDef := stokesMatrixForms_pressureMass_posDef Ω φ ψ C
  let nodes := stokesRectangleMacroelementNodes_of_connectivity G hG
  obtain ⟨γ, hγ, hstab⟩ := stokesRectangleQ1PZero_enclosed_uniform_bStable
    (I := fun _ => I) (J := fun _ => J) hLipschitz B.isBounded hconn hreg
    (fun _ => M) (fun _ => S) (fun _ => D) (fun _ => nodes)
    (fun _ => refs) hρ (fun _ => ha) (fun _ => hm)
  have hker := stokesFittedQ1P0FullSchur_kernel_of_gaugedStability
    D φ ψ T hX hA hγ (hstab 0)
  have hc : (ψ.equivFun.symm c : StokesPressure Ω) = stokesConstantPressure Ω := by
    simp [c]
  have hvol : 0 < (volume (Ω : Set V)).toReal :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hconn.nonempty).ne'
      B.isBounded.measure_lt_top.ne
  have hpos : 0 < ⟪stokesConstantPressure Ω, stokesConstantPressure Ω⟫_ℝ := by
    rw [stokesConstantPressure_inner]
    have he : (∫ x in (Ω : Set V), stokesConstantPressure Ω x) = ∫ _ in (Ω : Set V), (1 : ℝ) :=
      integral_congr_ae (memLp_const (1 : ℝ)).coeFn_toLp
    rw [he]
    simpa [Measure.real] using hvol
  have hc₀ : c ≠ 0 := by
    intro h
    have hz : stokesConstantPressure Ω = 0 := by simpa [h] using hc.symm
    rw [hz, inner_zero_left] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  exact ⟨hA, hC, hQ, hker, stokesMatrix_inertia_enclosed hA K.divergence hC hc₀ hker,
    stokesMatrixForms_enclosed_load_iff_flux φ ψ T C hC hA c hker hc⟩

end

end ElmanSilvesterWathen.Chapter04
