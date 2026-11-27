/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.VankaPressurePatch
import NumlibSurface.ElmanSilvesterWathen.Chapter09.SquareAugmentedOseenAuxiliaryPressure
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesTensorMappedAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TrapezoidPairMacroelement

/-! # Physical Vanka pressure patches on the dyadic Taylor–Hood square -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter02 Chapter03 Chapter04 Chapter11 Matrix MeasureTheory Module Set
  SobolevMultiIndex TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "h" => (zero_lt_one : (0 : ℝ) < 1)
local notation "M[" m "," l "]" => poissonSquareQ2VelocityMesh m l
local notation "N[" m "," l "]" => poissonSquareLevelSize m l
local notation "I₂[" m "," l "]" => (Fin (2 * N[m,l] + 1) × Fin (2 * N[m,l] + 1))
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance poissonSquareVankaFiniteMeasure :
    IsFiniteMeasure (volume.restrict (G : Set V)) :=
  isFiniteMeasure_restrict.mpr (rectangularCavityBoundaryData h h).isBounded.measure_lt_top.ne

/-- Stiffness, divergence and pressure mass in actual free Q₂ nodal velocity
coordinates and mean-zero Q₁ vertex pressure coordinates. -/
def poissonSquareVankaStokesForms (m l : ℕ) (anchor : (M[m,l]).Vertex) :
    StokesMatrixForms (I₂[m,l] × Fin 2) {v : (M[m,l]).Vertex // v ≠ anchor} :=
  stokesMatrixForms G (poissonSquareQ2NodalVelocityBasis m l)
    (stokesFittedTaylorHoodPressureBasis (M[m,l]) anchor) 0

set_option maxHeartbeats 2800000 in
-- The actual independently indexed velocity and pressure bases share the fitted Schur estimate.
/-- The physical square Taylor–Hood Stokes data have positive velocity
stiffness and an injective divergence transpose on the mean-zero gauge
at every level with at least two cells in each direction. -/
theorem poissonSquareVankaStokesForms_posDef_injective (m l : ℕ) (hn : 0 < N[m,l])
    (anchor : (M[m,l]).Vertex) :
    let K := poissonSquareVankaStokesForms m l anchor
    K.velocity.PosDef ∧ Function.Injective K.divergenceᵀ.mulVec := by
  classical
  let _ : Nontrivial (Fin (N[m,l] + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let φ := poissonSquareQ2NodalVelocityBasis m l
  let ψ := stokesFittedTaylorHoodPressureBasis (M[m,l]) anchor
  let K := poissonSquareVankaStokesForms m l anchor
  obtain ⟨hL, hReg, hConn⟩ := poissonSquareQ2Velocity_domainGeometry
  obtain ⟨β, hβ, hstable⟩ := stokesFittedTaylorHoodSchur G hL
    (rectangularCavityBoundaryData h h).isBounded hReg hConn (ρ := 1) le_rfl
  have hshape (i : Fin (N[m,l] + 1) × Fin (N[m,l] + 1)) :
      ((M[m,l]).cells i).aspect ≤ 1 := by
    rw [poissonSquareQ2VelocityMesh_cells]
    change max (poissonSquareLevelWidth m l 1 / poissonSquareLevelWidth m l 1)
      (poissonSquareLevelWidth m l 1 / poissonSquareLevelWidth m l 1) ≤ 1
    rw [div_self (poissonSquareLevelWidth_pos m l).ne', max_self]
  obtain ⟨hA, hQ, hSchur⟩ := hstable (M[m,l]) (poissonSquareQ2VelocitySideRefinement m l)
    hshape φ ψ
  refine ⟨hA, ?_⟩
  change Function.Injective K.divergenceᵀ.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  intro x hx
  change x = 0
  change K.divergenceᵀ *ᵥ x = 0 at hx
  by_contra hne
  have hQK : K.pressureMass.PosDef := hQ
  have hpx : 0 < x ⬝ᵥ (K.pressureMass *ᵥ x) := by
    simpa only [star_trivial] using hQK.dotProduct_mulVec_pos hne
  have hp := mul_pos (sq_pos_of_pos hβ) hpx
  have hlo := (hSchur x).1
  change β ^ 2 * (x ⬝ᵥ (K.pressureMass *ᵥ x)) ≤
    x ⬝ᵥ (Chapter04.stokesPressureSchur K.velocity K.divergence 0 *ᵥ x) at hlo
  simp only [Chapter04.stokesPressureSchur, add_zero, ← mulVec_mulVec, hx, mulVec_zero,
    dotProduct_zero] at hlo
  exact hp.not_ge hlo

set_option maxHeartbeats 3600000 in
-- Form the exact assembled row after eliminating the constant-pressure contribution.
/-- A coupled free Q₂ velocity coordinate lies on a physical cell
incident to the Q₁ pressure vertex. Subtracting the pressure mean
preserves this geometric locality because the velocity trace is zero. -/
theorem poissonSquareVankaStokesPatch_incidentCell (m l : ℕ) (anchor : (M[m,l]).Vertex)
    (q : {v : (M[m,l]).Vertex // v ≠ anchor}) (i : I₂[m,l]) (a : Fin 2)
    (hb : (poissonSquareVankaStokesForms m l anchor).divergence q (i, a) ≠ 0) :
    ∃ e, q.val ∈ range (poissonQ1MassNode (M[m,l]) e) ∧
      (poissonSquareQ2FreeNodeEquiv m l i).val ∈ range (stokesRectangleQ2Node (M[m,l]) e) := by
  classical
  let M := M[m,l]
  let φ := poissonSquareQ2NodalVelocityBasis m l
  let ψ := stokesFittedTaylorHoodPressureBasis M anchor
  let u : StokesVelocity G := φ (i, a)
  let p := stokesRectangleQ1NodalPressure M q.val
  let j := (poissonSquareQ2FreeNodeEquiv m l i).val
  have huv : stokesBoundaryTrace G (rectangularCavity_traceFamily h h) univ u = 0 :=
    cavityFittedVelocity_le_tests M h h (φ (i, a)).property
  have hp : (ψ q : StokesPressure G) = stokesPressureMeanZeroProjection G p := by
    rw [stokesFittedTaylorHoodPressureBasis_apply]
    congr 1
  have hB : (poissonSquareVankaStokesForms m l anchor).divergence q (i, a) =
      stokesComponentDivergence a (stokesRectangleQ1NodalPressure M)
        (stokesRectangleQ2NodalVelocity M) q.val j := by
    change -stokesPressureForm G (ψ q) u = _
    rw [hp, stokesPressureForm_meanZeroProjection_eq G p
      (stokesDivergence_integral_eq_zero_of_fullTrace G _ huv)]
    change -stokesPressureForm G p (φ (i, a)) = _
    rw [poissonSquareQ2NodalVelocityBasis_apply]
    rfl
  by_contra! hs
  apply hb
  rw [hB, stokesTensorMappedBasisAssembly M a trapezoidPair_simpson_exact, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro e _
  by_cases hq : q.val ∈ range (poissonQ1MassNode M e)
  · have hvel := hs e hq
    have hne k : j ≠ stokesRectangleQ2Node M e k := fun he => hvel ⟨k, he.symm⟩
    simp [Matrix.mul_apply, connectivity_apply, hne]
  · have hne k : q.val ≠ poissonQ1MassNode M e k := fun he => hq ⟨k, he.symm⟩
    simp [Matrix.mul_apply, connectivity_apply, hne]

/-- Each gauged Q₁ pressure coordinate and its coupled free Q₂ velocities
form a nonsingular physical Vanka patch throughout the dyadic hierarchy. -/
theorem poissonSquareVankaStokesPatch_isUnit (m l : ℕ) (hn : 0 < N[m,l])
    (anchor : (M[m,l]).Vertex) (q : {v : (M[m,l]).Vertex // v ≠ anchor}) :
    let F := poissonSquareVankaStokesForms m l anchor
    let K := fromBlocks F.velocity F.divergenceᵀ F.divergence 0
    let j := stokesVankaRowPatch F.divergence q
    IsUnit (K.submatrix j j) := by
  obtain ⟨hA, hB⟩ := poissonSquareVankaStokesForms_posDef_injective m l hn anchor
  exact stokesVankaRowPatch_isUnit_of_injective _ hA hB q

end

end ElmanSilvesterWathen.Chapter09
