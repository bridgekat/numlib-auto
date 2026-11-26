/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearH2Continuity
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesParallelogramSolvedComparison

/-! # Reliability of the solved affine parallelogram Stokes estimator -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" j "," Ω "]" => SobolevEuclidean 2 j 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)

private theorem essentialSide_eq_of_midpoint_eq
    {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I)
    (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (hinside : M.SharedOpenSidesInDomain) (D : M.EssentialBoundarySides)
    (e g : I × Fin 4) (hg : g ∈ D.sides)
    (hm : poissonParallelogramSideMidpoint M g = poissonParallelogramSideMidpoint M e) :
    e = g := by
  obtain ⟨i, a⟩ := e
  obtain ⟨j, b⟩ := g
  by_cases hij : i = j
  · subst j
    exact Prod.ext rfl ((poissonParallelogramMidpointSide_eq M hpar (i, a) i a rfl).symm.trans
      (poissonParallelogramMidpointSide_eq M hpar (i, a) i b hm))
  · have hs : M.IsSharedSide j i b a :=
      ⟨fun h => hij h.symm,
        poissonParallelogramSide_endpoints_of_midpoint_eq M hpar (j, b) (i, a) hm⟩
    have hx : poissonParallelogramSideMidpoint M (j, b) ∈
        openSegment ℝ (M.vertex j b) (M.vertex j (b + 1)) := by
      simpa [poissonParallelogramSideMidpoint, affineEdgePoint, midpoint, invOf_eq_inv]
        using (midpoint_mem_openSegment (𝕜 := ℝ) (M.vertex j b) (M.vertex j (b + 1)))
    have hf := D.subset_frontier (j, b) hg (openSegment_subset_segment ℝ _ _ hx)
    exact False.elim ((Ω.isOpen.frontier_eq ▸ hf).2 (hinside hs hx))

set_option maxHeartbeats 1400000 in
-- The reliability and comparison theorems use dependent trace and residual spaces.
/-- Global physical reliability of the center and active midpoint corrections
for the unit-viscosity mixed Stokes problem on fitted affine parallelograms.
The uniform constant depends on the chart condition bound and the Q₁
averaging path and overlap bounds. The ambient gradient-pressure B-stability
constant appears as a separate denominator. The oscillation uses the physical
cell and side residuals. The shared-side hypothesis is provided by
`PoissonConvexQuadrilateralMesh.sharedOpenSidesInDomain_of_interior_closure`
on regular open domains. This is the affine analogue of (3.147) in
**Theorem 3.18** of [elman2014finite]. -/
theorem theorem_3_18_reliability_mixed_parallelogram_q1pzero
    {ρ : ℝ} (hρ : 0 ≤ ρ) (N L : ℕ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonConvexQuadrilateralMesh Ω I)
      (F : NavierStokesParallelogramSidePairing M)
      (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
      {B : BoundaryData Ω} {BT : ∀ i, BoundaryData (quadrilateralOpenCell (M.vertex i))}
      (tg : B.TraceFamily) (t : ∀ i, (BT i).TraceFamily)
      (hσ : B.σ = ∑ e ∈ F.exterior, poissonParallelogramSideMeasure M e)
      (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a))
      (D : M.EssentialBoundarySides),
      SobolevEuclidean.HasSmoothDensity 2 2 Ω →
      ParallelogramQ1AveragingPaths M F D N L →
      M.SharedOpenSidesInDomain →
      (∀ i, let A := parallelogramLinearPart (M.strictConvex i)
        ‖(A.symm : V →L[ℝ] V)‖ * ‖(A : V →L[ℝ] V)‖ ≤ ρ) →
      ∀ (f : Fin 2 → StokesPressure Ω),
      let Γ := frontier (Ω : Set V) \ D.carrier
      ∀ (n : StokesBoundaryValues (B.σ.restrict Γ))
        (u uh : StokesVelocity Ω) (p ph : StokesPressure Ω) (pc : I → ℝ)
        (Q Qh : Submodule ℝ (StokesPressure Ω))
        (c : StokesPressure Ω →L[ℝ] StokesPressure Ω →L[ℝ] ℝ) {γ : ℝ}, 0 < γ →
      let T := stokesBoundaryTrace Ω tg D.carrier
      let ℓ := navierStokesLoad Ω f + stokesWeakLoad Ω (stokesBoundaryTrace Ω tg Γ) n
      stokesGradientBStability Ω T.ker Q γ →
      T u = T uh → p - ph ∈ Q → stokesDivergence Ω u = 0 →
      (∀ v : T.ker, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ v) →
      (∀ k, uh k ∈ LinearMap.range M.q1SobolevInterpolate) →
      (∀ i, (ph : V → ℝ) =ᵐ[μ[quadrilateralOpenCell (M.vertex i)]] fun _ => pc i) →
      (∀ (v : StokesVelocity Ω), (∀ k, v k ∈ M.q1EssentialTestSpace D) → ∀ q : Qh,
        stabilizedStokesMixedForm Ω c (uh, ph) (v, q) = stokesMixedLoad Ω ℓ (v, q)) →
      let n₀ := navierStokesParallelogramExtendTraction Γ
        (measurableSet_frontier.diff D.measurableSet_carrier) n
      ∃ (wT : ∀ i, Fin 2 → H[2,quadrilateralOpenCell (M.vertex i)])
        (pT : ∀ i, H[1,quadrilateralOpenCell (M.vertex i)]),
        (∀ i, stokesParallelogramRestrictVelocity M i uh =
          stokesVelocityOfH2 (quadrilateralOpenCell (M.vertex i)) (wT i)) ∧
        (∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (pT i) 0) ∧
        (∀ i, fn (pT i) =ᵐ[μ[quadrilateralOpenCell (M.vertex i)]] fun _ => pc i) ∧
        let r := stokesParallelogramForcedMomentum M f wT pT
        let s := navierStokesParallelogramTractionResidual M F hpar t hσ hσT D 1 n₀ wT pT
        stokesVelocityGradientNorm (u - uh) + ‖p - ph‖ ≤ (C / γ) * Real.sqrt
          (stokesParallelogramSolvedEstimatorSq M hpar t D r s uh +
            stokesParallelogramResidualOscillationSq M r s) := by
  obtain ⟨K, hK, hrel⟩ := theorem_3_18_explicitReliability_mixed_parallelogram_q1pzero hρ N L
  obtain ⟨A, hA, hcmp⟩ := theorem_3_18_parallelogram_explicit_le_solved_oscillation hρ
  have hA' : 0 < A := zero_lt_one.trans_le hA
  refine ⟨K * Real.sqrt A, mul_pos hK (Real.sqrt_pos.2 hA'), ?_⟩
  intro Ω I _ M F hpar B BT tg t hσ hσT D hd G hinside hshape f Γ n u uh p ph pc Q Qh c γ hγ
    T ℓ hstable htrace hq hdiv hMom hQ1 hP0 hdisc n₀
  obtain ⟨wT, pT, hw, hp, herr⟩ := hrel M F hpar tg t hσ hσT D hd G hshape
    f n u uh p ph pc Q Qh c hγ hstable htrace hq hdiv hMom hQ1 hP0 hdisc
  have hpT (i : I) : fn (pT i) =ᵐ[μ[quadrilateralOpenCell (M.vertex i)]] fun _ => pc i := by
    rw [← weakDeriv_zero, ← hp i]
    exact (Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) ph).trans (hP0 i)
  refine ⟨wT, pT, hw, hp, hpT, ?_⟩
  intro r s
  let E := stokesParallelogramSolvedEstimatorSq M hpar t D r s uh +
    stokesParallelogramResidualOscillationSq M r s
  have hsq : stokesParallelogramExplicitEstimatorSq M F hpar t hσ hσT D f n₀ uh wT pT ≤
      A * E := hcmp M F hpar t hσ hσT D (essentialSide_eq_of_midpoint_eq M hpar hinside D)
        hshape f n₀ uh wT pT
  have hroot := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul hA'.le] at hroot
  calc
    _ ≤ (K / γ) * Real.sqrt
        (stokesParallelogramExplicitEstimatorSq M F hpar t hσ hσT D f n₀ uh wT pT) := herr
    _ ≤ (K / γ) * (Real.sqrt A * Real.sqrt E) :=
      mul_le_mul_of_nonneg_left hroot (div_nonneg hK.le hγ.le)
    _ = _ := by
      change (K / γ) * (Real.sqrt A * Real.sqrt E) = (K * Real.sqrt A / γ) * Real.sqrt E
      ring

end
end ElmanSilvesterWathen.Chapter03
