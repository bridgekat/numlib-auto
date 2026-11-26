/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter04.PhysicalStokesSchurControls
import NumlibSurface.ElmanSilvesterWathen.Chapter04.TriangularTaylorHoodUngauged

/-! # Uniform triangular Taylor–Hood Schur comparison

The uniform physical inf–sup constant on a fitted three-cell cover
controls the full assembled pressure Schur form on the mass-orthogonal
gauge. The nonzero generalized spectrum lies in a common positive interval.
-/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 Matrix MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2

set_option maxHeartbeats 2600000 in
-- The actual velocity and pressure bases carry the homogeneous trace and gauge.
open scoped Classical in
/-- **Equations (4.9)–(4.11)** of [elman2014finite] for triangular Taylor–Hood.
The upper constant is one. The positive lower constant is uniform over
connected enclosed meshes with a fixed angle bound and at least three cells. -/
theorem stokesTriangleTaylorHoodFullSchur_uniform
    {D : Opens V} [IsFiniteMeasure (volume.restrict (D : Set V))]
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ β > 0, ∀ (M : Triangulation D) (hfront : M.FrontierSubsetEdges),
      (stokesTriangleDualGraph M).Connected → 3 ≤ Fintype.card M.elems →
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M i)) →
      let K := stokesTriangleTaylorHoodFullMatrices M hfront
      let S := Chapter04.stokesPressureSchur K.velocity K.divergence 0
      K.velocity.PosDef ∧ K.pressureMass.PosDef ∧
        (∀ q ∈ stokesSchurGauge S K.pressureMass,
          β ^ 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q)) ∧
        (∀ q, q ⬝ᵥ (S *ᵥ q) ≤ q ⬝ᵥ (K.pressureMass *ᵥ q)) ∧
        pencilSpectrum S K.pressureMass ⊆ {0} ∪ Icc (β ^ 2) 1 := by
  obtain ⟨β, hβ, hstab⟩ := stokesTriangleP2P1_uniformInfSup_of_edgeConnected hD hb hc hθ hθ'
  refine ⟨β, hβ, ?_⟩
  intro M hfront hconn hcard hangle
  let φ := stokesTriangleTaylorHoodFullVelocityBasis M hfront
  let ψ := stokesTriangleTaylorHoodFullPressureBasis M
  let K := stokesTriangleTaylorHoodFullMatrices M hfront
  let S := Chapter04.stokesPressureSchur K.velocity K.divergence 0
  obtain ⟨hA, hKer⟩ :=
    stokesTriangleTaylorHoodFullSchur_kernel M hfront hD hb hc hθ hθ' hconn hcard hangle
  have hQ : K.pressureMass.PosDef := stokesMatrixForms_pressureMass_posDef D φ ψ 0
  have hlo (q : _ → ℝ) (hq : q ∈ stokesSchurGauge S K.pressureMass) :
      β ^ 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) := by
    have hmean := stokesMatrixForms_gauge_mem_meanZero φ ψ 0 S 1 hKer
      (stokesTriangleTaylorHoodFullPressureBasis_one M) q hq
    let p : stokesTriangleP1MeanZero M := ⟨(ψ.equivFun.symm q).val,
      (ψ.equivFun.symm q).property, hmean⟩
    simpa only [S, K, stokesTriangleTaylorHoodFullMatrices, φ, ψ,
      Chapter04.stokesPressureSchur, Chapter03.stokesPressureSchur, add_zero] using
      (stokesMatrixForms_schur_lower_of_weakInfSup φ ψ 0 hA hβ.le q
        (hstab M hfront hconn hcard hangle p))
  have hhi (q : _ → ℝ) : q ⬝ᵥ (S *ᵥ q) ≤ q ⬝ᵥ (K.pressureMass *ᵥ q) := by
    simpa only [S, K, stokesTriangleTaylorHoodFullMatrices, φ, ψ,
      Chapter04.stokesPressureSchur, Chapter03.stokesPressureSchur, add_zero] using
      (stokesMatrixForms_schur_upper_dirichlet_dimension D φ ψ 0
        (fun u => stokesTriangleP2Velocity_le_zeroBoundary M hfront u.property) hA q)
  have hS : S.PosSemidef := Chapter04.stokesPressureSchur_posSemidef hA K.divergence
  exact ⟨hA, hQ, hlo, hhi,
    stokesSchurGauge_pencilSpectrum_subset_zero_union hS.isSymm hQ hlo (fun q _ => by
      simpa only [one_mul] using hhi q)⟩

end

end ElmanSilvesterWathen.Chapter04
