/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.AugmentedVelocityAuxiliaryPressure
import NumlibSurface.ElmanSilvesterWathen.Chapter09.SquareAugmentedOseenVelocityMG

/-! # The square augmented velocity correction has a uniformly conditioned pressure solve -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter02 Chapter03 Chapter04 Chapter11 Matrix MeasureTheory Set TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "h" => (zero_lt_one : (0 : ℝ) < 1)
local notation "M[" m "," l "]" => poissonSquareQ2VelocityMesh m l

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance poissonSquareAuxPressureVolumeFinite :
    IsFiniteMeasure (volume.restrict (G : Set V)) :=
  isFiniteMeasure_restrict.mpr (rectangularCavityBoundaryData h h).isBounded.measure_lt_top.ne

/-- The physical unit square is a connected, regular open Lipschitz domain. -/
theorem poissonSquareQ2Velocity_domainGeometry :
    IsLipschitzDomain (G : Set V) ∧ interior (closure (G : Set V)) = (G : Set V) ∧
      IsConnected (G : Set V) := by
  let R : PoissonRectangle := ⟨planeVector (1 / 2) (1 / 2), 1, 1, h, h⟩
  have he : R.cell = G := by
    ext x
    change x ∈ (R.cell : Set V) ↔ x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1
    rw [R.mem_cell_iff_coords, Fin.forall_fin_two]
    norm_num [R, PoissonRectangle.coordLower, PoissonRectangle.coordUpper,
      planeVector_zero_coord, planeVector_one_coord]
  have hc : R.center ∈ (R.cell : Set V) := by
    rw [he]
    change R.center 0 ∈ Ioo 0 1 ∧ R.center 1 ∈ Ioo 0 1
    norm_num [R, planeVector_zero_coord, planeVector_one_coord]
  rw [← he]
  exact ⟨R.isLipschitzDomain_cell, R.regularOpen_cell, R.convex_cell.isConnected ⟨R.center, hc⟩⟩

set_option maxSynthPendingDepth 8 in
set_option maxHeartbeats 4800000 in
-- The two physical nodal bases assemble the Schur matrix in the same gauge as the correction.
/-- The pressure solve for the corrected square V-cycle response has a
common PCG factor at fixed sweep count. The proof uses the actual gauged
pressure mass and actual refined bilinear cycles. The factor is independent
of refinement, initial grid count and the nonnegative shift $γ/ν$. -/
theorem poissonSquareQ2AugmentedOseen_auxiliaryPressure_pcg :
    ∃ β > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ m k, 0 < k → ∀ l (anchor : (M[m,l]).Vertex)
      {τ : ℝ} (_hτ : 0 ≤ τ)
      (f q₀ q : EuclideanSpace ℝ {v : (M[m,l]).Vertex // v ≠ anchor}) (j : ℕ),
      let φ := poissonSquareQ2NodalVelocityBasis m l
      let ψ := stokesFittedTaylorHoodPressureBasis (M[m,l]) anchor
      let F := stokesMatrixForms G φ ψ 0
      let N := poissonSquareLevelSize m l
      let I := Fin (2 * N + 1) × Fin (2 * N + 1)
      let B : Matrix I I ℝ := toEuclideanLin.symm (poissonSquareQ1VCycle m k (l + 1))
      let R := blockDiagonal (fun _ : Fin 2 => B)
      let S := F.pressureMass + τ • (F.divergence * R * F.divergenceᵀ)
      let D := (1 + τ) • F.pressureMass
      let ρ := C / (C + (k : ℝ))
      let κ := max 1 (4 * (1 + ρ)) / min 1 (((1 - ρ) / 3) * β ^ 2)
      S.toEuclideanLin q = f →
      let s := Krylov.PCG.iterate S.toEuclideanLin D⁻¹.toEuclideanLin f q₀ j
      energyNorm S.toEuclideanLin (q - s.x) ≤
        2 * ((√κ - 1) / (√κ + 1)) ^ j * energyNorm S.toEuclideanLin (q - q₀) := by
  classical
  obtain ⟨hL, hReg, hConn⟩ := poissonSquareQ2Velocity_domainGeometry
  obtain ⟨β, hβ, hstable⟩ := stokesFittedTaylorHoodSchur G hL
    (rectangularCavityBoundaryData h h).isBounded hReg hConn (ρ := 1) le_rfl
  obtain ⟨C, hC, hcycle⟩ := poissonSquareQ2VelocityVCycle_bounds
  refine ⟨β, hβ, C, hC, ?_⟩
  intro m k hk l anchor τ hτ f q₀ q j φ ψ F N I B R S D ρ κ hsolve s
  have hN : 0 < N := by cases l <;> simp [N, poissonSquareLevelSize]
  let _ : Nontrivial (Fin (N + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hshape (i : Fin (N + 1) × Fin (N + 1)) : ((M[m,l]).cells i).aspect ≤ 1 := by
    rw [poissonSquareQ2VelocityMesh_cells]
    change max (poissonSquareLevelWidth m l 1 / poissonSquareLevelWidth m l 1)
      (poissonSquareLevelWidth m l 1 / poissonSquareLevelWidth m l 1) ≤ 1
    rw [div_self (poissonSquareLevelWidth_pos m l).ne', max_self]
  obtain ⟨hA, hT, hB⟩ := hstable (M[m,l]) (poissonSquareQ2VelocitySideRefinement m l) hshape φ ψ
  have hschur (v : {v : (M[m,l]).Vertex // v ≠ anchor} → ℝ) :
      β ^ 2 * (v ⬝ᵥ (F.pressureMass *ᵥ v)) ≤
        v ⬝ᵥ ((F.divergence * F.velocity⁻¹ * F.divergenceᵀ) *ᵥ v) ∧
      v ⬝ᵥ ((F.divergence * F.velocity⁻¹ * F.divergenceᵀ) *ᵥ v) ≤
        v ⬝ᵥ (F.pressureMass *ᵥ v) := by
    simpa only [Chapter04.stokesPressureSchur, add_zero] using hB v
  obtain ⟨hR, _, ha, hquad⟩ := hcycle m k hk l
  have hP : (R⁻¹).PosDef := hR.inv
  have hInv : (R⁻¹)⁻¹ = R :=
    nonsing_inv_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR.isUnit)
  have hρ : 0 ≤ ρ := div_nonneg hC (add_nonneg hC (Nat.cast_nonneg _))
  have hb : 0 < 4 * (1 + ρ) := by linarith
  have hrate := augmentedVelocity_auxiliaryPressure_pcg hA hP hT F.divergence
    ha hb (sq_pos_of_pos hβ) hτ hquad hschur f q₀ q j
  dsimp only at hrate
  rw [hInv] at hrate
  exact hrate hsolve

end

end ElmanSilvesterWathen.Chapter09
