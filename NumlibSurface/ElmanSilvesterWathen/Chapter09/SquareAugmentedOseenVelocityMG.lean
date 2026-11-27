/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PhysicalAugmentedVelocityGMRES
import NumlibSurface.ElmanSilvesterWathen.Chapter09.SquareQ2VelocityMultigrid

/-! # Refined bilinear V-cycle preconditioning of the square augmented velocity solve -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter02 Chapter03 Chapter04 Chapter08 Chapter11
open Matrix MeasureTheory SobolevMultiIndex
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

local notation "G" => rectangularCavity 1 1
local notation "h" => (zero_lt_one : (0 : ℝ) < 1)
local notation "M[" m "," l "]" => poissonSquareQ2VelocityMesh m l
local notation "E" => cavityL4Embedding h h

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance poissonSquareOseenFiniteMeasure :
    IsFiniteMeasure (volume.restrict (G : Set (FlowSpace 2))) :=
  isFiniteMeasure_restrict.mpr
    (rectangularCavityBoundaryData h h).isBounded.measure_lt_top.ne

set_option maxSynthPendingDepth 8 in
set_option maxHeartbeats 6200000 in
-- The fine bilinear hierarchy and the nodal Q₂ velocity use the same physical nodes.
/-- **Section 9.4**, discussion following (9.80) of [elman2014finite].
On the uniform dyadic unit square, applying the actual refined bilinear
V-cycle to each velocity component yields a common right-GMRES rate for
the physical augmented Oseen velocity system with exact pressure mass.
At fixed sweep count the rate is independent of level and initial grid count.
A pressure correction to this response also makes the rate independent of
the augmentation parameter. Its application uses one SPD auxiliary pressure
solve. The wind continuity constant is relative to the viscosity. -/
theorem poissonSquareQ2AugmentedOseenVelocity_gmres :
    ∃ α > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ m k, 0 < k → ∀ l (anchor : (M[m,l]).Vertex)
      (z : StokesVelocity G) (_hz : stokesDivergence G z = 0)
      {Z : ℝ} (_hZ : 0 ≤ Z) (_hzZ : ‖z‖ ≤ Z)
      {ν γ : ℝ} (_hν : 0 < ν) (_hγ : 0 ≤ γ),
      let φ := poissonSquareQ2NodalVelocityBasis m l
      let ψ := stokesFittedTaylorHoodPressureBasis (M[m,l]) anchor
      let N := poissonSquareLevelSize m l
      let I := Fin (2 * N + 1) × Fin (2 * N + 1)
      let B : Matrix I I ℝ := toEuclideanLin.symm (poissonSquareQ1VCycle m k (l + 1))
      let R := blockDiagonal (fun _ : Fin 2 => B)
      let q := C / (C + (k : ℝ))
      let a := (1 - q) / 3
      let b := 4 * (1 + q)
      let c := ‖navierStokesConvection G E‖ * Z / α
      let F := stokesMatrixForms G φ ψ 0
      let Pγ := ν • R⁻¹ + γ • (F.divergenceᵀ * F.pressureMass⁻¹ * F.divergence)
      let J := ν⁻¹ • R
      let S := F.pressureMass + γ • (F.divergence * J * F.divergenceᵀ)
      let K := augmentedOseenVelocityMatrix E φ ψ z ν γ
      PCDInexactOuterGMRESBound K (CFC.sqrt (R⁻¹))⁻¹ R
        (√(1 - ((ν * a) / ((ν + γ + c) * b)) ^ 2)) ∧
      PCDInexactOuterGMRESBound K (CFC.sqrt Pγ)⁻¹ Pγ⁻¹
        (√(1 - (min a 1 / ((1 + c / ν) * max b 1)) ^ 2)) ∧
      S.PosDef ∧ Pγ⁻¹ = J - γ • (J * F.divergenceᵀ * S⁻¹ * F.divergence * J) := by
  classical
  obtain ⟨α, hα, hphysical⟩ := physicalAugmentedOseenVelocity_gmres E
    (rectangularCavityBoundaryData h h).isBounded
  obtain ⟨C, hC, hcycle⟩ := poissonSquareQ2VelocityVCycle_bounds
  refine ⟨α, hα, C, hC, ?_⟩
  intro m k hk l anchor z hz Z hZ hzZ ν γ hν hγ φ ψ N I B R q a b c F Pγ J S K
  obtain ⟨hR, _, ha, hquad⟩ := hcycle m k hk l
  have hP : (R⁻¹).PosDef := hR.inv
  have hInv : (R⁻¹)⁻¹ = R :=
    nonsing_inv_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR.isUnit)
  have hq : 0 ≤ q := div_nonneg hC (add_nonneg hC (Nat.cast_nonneg _))
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hresult := hphysical φ ψ (fun u i => (u.property i).2) z hz hZ hzZ
    hν hγ hP ha hab hquad
  refine ⟨?_, hresult.2, ?_⟩
  · have hplain := hresult.1
    change PCDInexactOuterGMRESBound K (CFC.sqrt (R⁻¹))⁻¹ (R⁻¹)⁻¹
      (√(1 - ((ν * a) / ((ν + γ + c) * b)) ^ 2)) at hplain
    rwa [hInv] at hplain
  · have hJ : (ν • R⁻¹)⁻¹ = J := by
      dsimp only [J]
      have hs : (ν • R⁻¹)⁻¹ = ν⁻¹ • (R⁻¹)⁻¹ :=
        Matrix.inv_smul' _ (Units.mk0 ν hν.ne') ((isUnit_iff_isUnit_det _).mp hP.isUnit)
      rw [hs, hInv]
    have hT : F.pressureMass.PosDef := stokesMatrixForms_pressureMass_posDef G φ ψ 0
    have hmetric := augmentedVelocity_metricInverse (hP.smul hν) hT F.divergence hγ
    dsimp only at hmetric
    rw [hJ] at hmetric
    exact hmetric

end

end ElmanSilvesterWathen.Chapter09
