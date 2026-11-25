/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorMixedSideComparison
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorCellData

/-! # The unaugmented fitted Stokes reliability bound with natural traction -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T

set_option maxHeartbeats 7000000 in
-- The macroelement pressure test and the two physical side trace spaces are dependent.
/-- **Equation (3.147)** of [elman2014finite] for the assembled fitted
rectangular Q₁–P₀ pair with zero volume force and sidewise constant
prescribed traction on natural sides. This includes zero outflow
traction. The estimate uses the actual solved Poisson corrections and
the divergence residual in (3.146), with the same Dirichlet trace,
pressure gauge, and positive continuous B-stability as the mixed equations. -/
theorem theorem_3_18_reliability_mixed_constant_traction_of_stability (ρ : ℝ) (hρ : 0 ≤ ρ) :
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
          (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e),
      (∀ (e : I × Fin 4) (j : Fin 2),
        (fun x => (B e.1).ν x j) =ᵐ[poissonRectangleSideMeasure M e]
          fun _ => if j = stokesRectSideNormalCoord e.2 then
            poissonRectangleSideNormalSign e.2 else 0) →
      ∀ (n : ∀ e, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e)),
      StokesRectangleConstantNaturalTraction R D n →
      ∀ (u w : StokesVelocity Ω) (p : StokesPressure Ω) (q₀ : I → ℝ),
      (∀ k, w k ∈ M.q1Space) →
      ∀ (Q : Submodule ℝ (StokesPressure Ω)) {γ : ℝ}, 0 < γ →
      let tg := M.triangulation.traceFamily hI
      let T_D := stokesBoundaryTrace Ω tg (M.essentialSides D)
      let X := T_D.ker
      let ph := stokesRectanglePZeroExpansion M q₀
      let Qh := LinearMap.range (stokesRectanglePZeroExpansion M) ⊓ Q
      let ℓ := stokesRectangleMixedMomentumLoad R D 0 n
      let c := stokesRectangleMacroelementPressureForm A (1 / 4)
      (stokesBStability Ω X Q γ ∨ stokesGradientBStability Ω X Q γ) →
      T_D u = T_D w → ph ∈ Q → (p - ph) ∈ Q →
      (∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ v) →
      stokesDivergence Ω u = 0 →
      (∀ (v : StokesVelocity Ω), (∀ k, v k ∈ M.q1TestSpace tg D) → ∀ q : Qh,
        stabilizedStokesMixedForm Ω c (w, ph) (v, q) = stokesMixedLoad Ω ℓ (v, q)) →
      ∃ (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell]),
        (∀ i, stokesRectangleRestrictVelocity M i w =
          stokesVelocityOfH2 (M.cells i).cell (wT i)) ∧
        (∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0) ∧
        let s := stokesRectangleMixedStress R B tr D wT pT hσs n
        Real.sqrt (∑ k : Fin 2, gradNorm ((u - w) k) ^ 2) + ‖p - ph‖ ≤
          (C / γ) * Real.sqrt (stokesRectangleForcedEstimatorSq M R D 0 s w) := by
  obtain ⟨C, hC, hrel⟩ := theorem_3_18_reliability_with_oscillation_of_stability ρ hρ
  let K := 1 + 16 * ρ ^ 3
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨C * Real.sqrt K, mul_pos hC (Real.sqrt_pos.2 hK), ?_⟩
  intro Ω I J _ _ M R A hI D hD hchain ha B tr hσ hσs hν n hN u w p q₀ hQ₁ Q γ hγ
    tg T_D X ph Qh ℓ c hstable htrace _ hgauge hweak hDiv hdisc
  obtain ⟨wT, pT, hw, hp, hpoly, hconst⟩ := exists_stokesRectangleQ1PZeroCellData M w hQ₁ q₀
  refine ⟨wT, pT, hw, hp, ?_⟩
  choose a b c₁ d hwPoly using hpoly
  have hr : stokesRectangleForcedMomentum M (0 : Fin 2 → StokesPressure Ω) wT pT = 0 := by
    funext k i
    rw [stokesRectangleForcedMomentum]
    change stokesRectangleRestrictPressure M i 0 +
      (stokesAposterioriResiduals (wT i) (pT i)).1 k = 0
    rw [show stokesRectangleRestrictPressure M i 0 = 0 from
        map_zero (Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl)),
      stokesCellMomentum_eq_zero_of_q1_pzero (wT i) (pT i)
        (a i) (b i) (c₁ i) (d i) (q₀ i) (hwPoly i) (hconst i), add_zero]
  let s := stokesRectangleMixedStress R B tr D wT pT hσs n
  let E := stokesRectangleForcedEstimatorSq M R D 0 s w
  let O := stokesRectangleResidualOscillationSq M 0 s
  have habs : E + O ≤ K * E :=
    stokesRectangleMixedForcedEstimator_oscillation_le R B tr D wT pT hσs n hρ ha hD
      hN a b c₁ d q₀ hwPoly hconst hν w hw
  have h := hrel M R hI D hD hchain ha B tr hσ hσs 0 n u w p ph wT pT hw hp Q Qh c
    hγ hstable htrace hgauge hweak hDiv hdisc
  dsimp only at h
  rw [hr] at h
  have hroot := Real.sqrt_le_sqrt habs
  rw [Real.sqrt_mul hK.le] at hroot
  change _ ≤ (C * Real.sqrt K / γ) * Real.sqrt E
  calc
    _ ≤ (C / γ) * Real.sqrt (E + O) := h
    _ ≤ (C / γ) * (Real.sqrt K * Real.sqrt E) :=
      mul_le_mul_of_nonneg_left hroot (div_nonneg hC.le hγ.le)
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
-- The stability wrapper elaborates the full dependent fitted mesh data.
/-- The same bound in the full Sobolev sum norm. -/
theorem theorem_3_18_reliability_mixed_constant_traction (ρ : ℝ) (hρ : 0 ≤ ρ) :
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
          (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e),
      (∀ (e : I × Fin 4) (j : Fin 2),
        (fun x => (B e.1).ν x j) =ᵐ[poissonRectangleSideMeasure M e]
          fun _ => if j = stokesRectSideNormalCoord e.2 then
            poissonRectangleSideNormalSign e.2 else 0) →
      ∀ (n : ∀ e, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e)),
      StokesRectangleConstantNaturalTraction R D n →
      ∀ (u w : StokesVelocity Ω) (p : StokesPressure Ω) (q₀ : I → ℝ),
      (∀ k, w k ∈ M.q1Space) →
      ∀ (Q : Submodule ℝ (StokesPressure Ω)) {γ : ℝ}, 0 < γ →
      let tg := M.triangulation.traceFamily hI
      let T_D := stokesBoundaryTrace Ω tg (M.essentialSides D)
      let X := T_D.ker
      let ph := stokesRectanglePZeroExpansion M q₀
      let Qh := LinearMap.range (stokesRectanglePZeroExpansion M) ⊓ Q
      let ℓ := stokesRectangleMixedMomentumLoad R D 0 n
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
        let s := stokesRectangleMixedStress R B tr D wT pT hσs n
        Real.sqrt (∑ k : Fin 2, gradNorm ((u - w) k) ^ 2) + ‖p - ph‖ ≤
          (C / γ) * Real.sqrt (stokesRectangleForcedEstimatorSq M R D 0 s w) := by
  obtain ⟨C, hC, h⟩ := theorem_3_18_reliability_mixed_constant_traction_of_stability ρ hρ
  refine ⟨C, hC, ?_⟩
  intro Ω I J _ _ M R A hI D hD hchain ha B tr hσ hσs hν n hN u w p q₀ hQ₁ Q γ hγ
    tg T_D X ph Qh ℓ c hstable
  exact h M R A hI D hD hchain ha B tr hσ hσs hν n hN u w p q₀ hQ₁ Q hγ (.inl hstable)

set_option maxHeartbeats 4000000 in
-- The stability wrapper elaborates the full dependent fitted mesh data.
/-- Equation (3.147) with the book's continuous gradient-pressure stability constant. -/
theorem theorem_3_18_reliability_mixed_constant_traction_gradient (ρ : ℝ) (hρ : 0 ≤ ρ) :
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
          (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e),
      (∀ (e : I × Fin 4) (j : Fin 2),
        (fun x => (B e.1).ν x j) =ᵐ[poissonRectangleSideMeasure M e]
          fun _ => if j = stokesRectSideNormalCoord e.2 then
            poissonRectangleSideNormalSign e.2 else 0) →
      ∀ (n : ∀ e, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e)),
      StokesRectangleConstantNaturalTraction R D n →
      ∀ (u w : StokesVelocity Ω) (p : StokesPressure Ω) (q₀ : I → ℝ),
      (∀ k, w k ∈ M.q1Space) →
      ∀ (Q : Submodule ℝ (StokesPressure Ω)) {γ : ℝ}, 0 < γ →
      let tg := M.triangulation.traceFamily hI
      let T_D := stokesBoundaryTrace Ω tg (M.essentialSides D)
      let X := T_D.ker
      let ph := stokesRectanglePZeroExpansion M q₀
      let Qh := LinearMap.range (stokesRectanglePZeroExpansion M) ⊓ Q
      let ℓ := stokesRectangleMixedMomentumLoad R D 0 n
      let c := stokesRectangleMacroelementPressureForm A (1 / 4)
      stokesGradientBStability Ω X Q γ →
      T_D u = T_D w → ph ∈ Q → (p - ph) ∈ Q →
      (∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ v) →
      stokesDivergence Ω u = 0 →
      (∀ (v : StokesVelocity Ω), (∀ k, v k ∈ M.q1TestSpace tg D) → ∀ q : Qh,
        stabilizedStokesMixedForm Ω c (w, ph) (v, q) = stokesMixedLoad Ω ℓ (v, q)) →
      ∃ (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell]),
        (∀ i, stokesRectangleRestrictVelocity M i w =
          stokesVelocityOfH2 (M.cells i).cell (wT i)) ∧
        (∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0) ∧
        let s := stokesRectangleMixedStress R B tr D wT pT hσs n
        Real.sqrt (∑ k : Fin 2, gradNorm ((u - w) k) ^ 2) + ‖p - ph‖ ≤
          (C / γ) * Real.sqrt (stokesRectangleForcedEstimatorSq M R D 0 s w) := by
  obtain ⟨C, hC, h⟩ := theorem_3_18_reliability_mixed_constant_traction_of_stability ρ hρ
  refine ⟨C, hC, ?_⟩
  intro Ω I J _ _ M R A hI D hD hchain ha B tr hσ hσs hν n hN u w p q₀ hQ₁ Q γ hγ
    tg T_D X ph Qh ℓ c hstable
  exact h M R A hI D hD hchain ha B tr hσ hσs hν n hN u w p q₀ hQ₁ Q hγ (.inr hstable)

end
end ElmanSilvesterWathen.Chapter03
