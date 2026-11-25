/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorMixedLoads
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorCellData

/-! # The oscillation-corrected estimator for the assembled Q₁–P₀ pair -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T

set_option maxHeartbeats 5200000 in
-- The exact gauge, macroelement pressure form, and cell representatives are dependent.
/-- Oscillation-corrected global reliability for the assembled Q₁–P₀
pair with the pressure jump of (3.131) and parameter (1/4).
The reconstructed volume momentum residual is exactly the restricted body
force, since the discrete Laplacian and discrete pressure gradient vanish. -/
theorem theorem_3_18_q1pzero_with_oscillation (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (A : StokesRectangleMacroelementPartition (J := J) M R)
      (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4)),
      (∀ e ∈ D, poissonRectangleIsBoundarySide M R e) →
      (∀ i a, PoissonRectangleAveragingSideChain M R D i a) →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily),
      (∀ i, (B i).σ = ∑ a : Fin 4, poissonRectangleSideMeasure M (i, a)) →
      ∀ (hσs : ∀ e : I × Fin 4,
          (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
        (f : Fin 2 → StokesPressure Ω)
        (n : ∀ e, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e))
        (u w : StokesVelocity Ω) (p : StokesPressure Ω) (q₀ : I → ℝ),
      (∀ k, w k ∈ M.q1Space) →
      ∀ (Q : Submodule ℝ (StokesPressure Ω)) {γ : ℝ}, 0 < γ →
      let tg := M.triangulation.traceFamily hI
      let T_D := stokesBoundaryTrace Ω tg (M.essentialSides D)
      let X := T_D.ker
      let ph := stokesRectanglePZeroExpansion M q₀
      let Qh := LinearMap.range (stokesRectanglePZeroExpansion M) ⊓ Q
      let ℓ := stokesRectangleMixedMomentumLoad R D f n
      let c := stokesRectangleMacroelementPressureForm A (1 / 4)
      stokesBStability Ω X Q γ →
      T_D u = T_D w → ph ∈ Q → (p - ph) ∈ Q →
      (∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ v) →
      stokesDivergence Ω u = 0 →
      (∀ (v : StokesVelocity Ω), (∀ k, v k ∈ M.q1TestSpace tg D) → ∀ q : Qh,
        stabilizedStokesMixedForm Ω c (w, ph) (v, q) = stokesMixedLoad Ω ℓ (v, q)) →
      ∃ (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell]),
        (∀ i, stokesRectangleRestrictVelocity M i w =
          stokesVelocityOfH2 (M.cells i).cell (wT i)) ∧
        (∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0) ∧
        let r (k : Fin 2) (i : I) := stokesRectangleRestrictPressure M i (f k)
        let s := stokesRectangleMixedStress R B tr D wT pT hσs n
        Real.sqrt (∑ k : Fin 2, gradNorm ((u - w) k) ^ 2) + ‖p - ph‖ ≤
          (C / γ) * Real.sqrt (stokesRectangleForcedEstimatorSq M R D r s w +
            stokesRectangleResidualOscillationSq M r s) := by
  obtain ⟨C, hC, hrel⟩ := theorem_3_18_reliability_with_oscillation ρ hρ
  refine ⟨C, hC, ?_⟩
  intro Ω I J _ _ M R A hI D hD hchain ha B tr hσ hσs f n u w p q₀ hQ₁ Q γ hγ
    tg T_D X ph Qh ℓ c hstable htrace _ hgauge hweak hDiv hdisc
  obtain ⟨wT, pT, hw, hp, hpoly, hconst⟩ := exists_stokesRectangleQ1PZeroCellData M w hQ₁ q₀
  refine ⟨wT, pT, hw, hp, ?_⟩
  have hr : stokesRectangleForcedMomentum M f wT pT =
      fun k i => stokesRectangleRestrictPressure M i (f k) := by
    funext k i
    obtain ⟨a, b, c, d, h⟩ := hpoly i
    rw [stokesRectangleForcedMomentum,
      stokesCellMomentum_eq_zero_of_q1_pzero (wT i) (pT i) a b c d (q₀ i) h (hconst i), add_zero]
  have h := hrel M R hI D hD hchain ha B tr hσ hσs f n u w p ph wT pT hw hp Q Qh c
    hγ hstable htrace hgauge hweak hDiv hdisc
  dsimp only at h ⊢
  simpa only [hr] using h

end

end ElmanSilvesterWathen.Chapter03
