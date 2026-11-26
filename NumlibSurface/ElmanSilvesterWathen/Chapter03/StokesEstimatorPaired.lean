/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzRegularOpen
import Numlib.Analysis.Sobolev.LipschitzStarShapedCover
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleMixedVertexPaths
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorMixedPatchEfficiency
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorTractionOscillation

/-! # Paired global reliability and local efficiency for rectangular Q₁–P₀ Stokes -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Metric MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T

section AffineTraction

private abbrev sideStart (T : PoissonRectangle) (a : Fin 4) : V :=
  T.vertex (PoissonRectangle.edgeStart a)

private abbrev sideEnd (T : PoissonRectangle) (a : Fin 4) : V :=
  T.vertex (PoissonRectangle.edgeEnd a)

local notation "λ[" T "," a "]" => edgeMeasure (sideStart T a) (sideEnd T a)
local notation "L[" T "," a "]" => poissonRectangleSideLength T a

set_option maxHeartbeats 1400000 in
-- The side polynomial must be realized in its physical L² arclength space.
/-- Every physical rectangle side admits a nonzero, odd affine traction
component with zero midpoint moment. Its arclength energy is explicit. -/
theorem exists_stokesRectangleAffineTraction_zero_midpointMoment
    (T : PoissonRectangle) (a : Fin 4) :
    ∃ (n : Lp ℝ 2 λ[T,a]) (F : V → ℝ), Continuous F ∧ (n : V → ℝ) =ᵐ[λ[T,a]] F ∧
      (∀ t : ℝ, F (AffineMap.lineMap (sideStart T a) (sideEnd T a) t) = 2 * t - 1) ∧
      rectangleMidpointResidualMoment T a n = 0 ∧ L[T,a] * ‖n‖ ^ 2 = L[T,a] ^ 2 / 3 := by
  let P := sideStart T a
  let Q := sideEnd T a
  let k := poissonRectangleSideTangent a
  let F (x : V) : ℝ := 2 * ((x k - P k) / L[T,a]) - 1
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hL := poissonRectangleSideLength_pos T a
  have hc : Q - P = L[T,a] • EuclideanSpace.single k 1 :=
    poissonRectangle_side_chord_eq_tangent T a
  have hline (t : ℝ) : F (AffineMap.lineMap P Q t) = 2 * t - 1 := by
    dsimp only [F]
    rw [AffineMap.lineMap_apply_module', hc]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_eq_same, mul_one]
    field_simp [hL.ne']
    ring
  let : IsFiniteMeasure λ[T,a] := isFiniteMeasure_edgeMeasure P Q
  have hmem : MemLp F 2 λ[T,a] := by
    have hcompact : IsCompact (closure (segment ℝ P Q)) :=
      (isCompact_segment P Q).closure
    have h := hF.memLp_restrict_of_isCompact_closure (μ := λ[T,a]) (p := 2) hcompact
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem_segment P Q)] at h
  let n := hmem.toLp F
  have hn : (n : V → ℝ) =ᵐ[λ[T,a]] F := hmem.coeFn_toLp
  have hrow (t : ℝ) : F (AffineMap.lineMap P Q t) = 0 + 1 * (2 * t - 1) := by
    simpa only [zero_add, one_mul] using hline t
  have hm : rectangleMidpointResidualMoment T a n = 0 := by
    rw [rectangleMidpointResidualMoment_eq_of_affine T a F hF 0 1 hrow n hn]
    ring
  refine ⟨n, F, hF, hn, hline, hm, ?_⟩
  have h := stokesRectangleAffineSide_scaledNorm_sq T a F hF 0 1 hrow n hn
  change L[T,a] * ‖n‖ ^ 2 = (9 / 4) * rectangleMidpointResidualMoment T a n ^ 2 +
    (L[T,a] * 1) ^ 2 / 3 at h
  simpa [hm] using h

end AffineTraction

section Estimator

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))
  (s : Fin 2 → ∀ e, Lp ℝ 2 (poissonRectangleSideMeasure M e)) (w : StokesVelocity Ω)

/-- The physical cell indicator in (3.146) at zero volume momentum residual.
Its two velocity components are solved Poisson corrections and its
pressure component is the physical cell divergence. -/
def stokesRectangleSolvedLocalEstimator (i : I) : ℝ :=
  Real.sqrt ((∑ k : Fin 2, gradNorm
    (stokesRectangleMomentumCorrection M R D 0 (s k) i : H[(M.cells i).cell]) ^ 2) +
    ‖stokesRectangleRestrictPressure M i (stokesDivergence Ω w)‖ ^ 2)

/-- Summing the physical cell indicators gives the solved global indicator squared. -/
theorem stokesRectangleForcedEstimatorSq_eq_sum_solvedLocalEstimator_sq [Fintype I] :
    stokesRectangleForcedEstimatorSq M R D 0 s w =
      ∑ i, stokesRectangleSolvedLocalEstimator M R D s w i ^ 2 := by
  unfold stokesRectangleForcedEstimatorSq
  simp only [stokesRectangleSolvedLocalEstimator,
    Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)),
    Finset.sum_add_distrib, Pi.zero_apply]
  rw [Finset.sum_comm]

end Estimator

set_option maxHeartbeats 1200000 in
-- The arclength and restricted-trace realizations use definitionally different measures.
/-- The cell indicator is the original fitted trace-based Stokes
indicator of (3.146) with the same physical traction and local fields. -/
theorem stokesRectangleSolvedLocalEstimator_eq_fitted
    {Ω : Opens V} {I : Type*} {M : PoissonRectangleQ1Mesh Ω I}
    (R : PoissonRectangleSideRefinement M)
    (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
    (D : Finset (I × Fin 4))
    (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell])
    (hσs : ∀ e : I × Fin 4,
      (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
    (n : ∀ e, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e))
    (w : StokesVelocity Ω) (i : I)
    (hw : stokesRectangleRestrictVelocity M i w = stokesVelocityOfH2 (M.cells i).cell (wT i)) :
    let s := stokesRectangleMixedStress R B tr D wT pT hσs n
    let j := stokesRectangleLocalStressJump R B tr wT pT D
      (fun e k => (n e k : V → ℝ)) hσs (fun e k => Lp.memLp (n e k)) i
    stokesRectangleSolvedLocalEstimator M R D s w i =
      stokesLocalEstimator (M.cells i) (poissonRectangleActiveBubbleSides D i) (tr i) j (wT i) := by
  intro s j
  unfold stokesRectangleSolvedLocalEstimator stokesLocalEstimator
    Chapter08.navierStokesPoissonIndicator
  rw [stokesRectangleRestrictPressure_divergence, hw]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc := stokesRectangleMomentumCorrection_eq_fitted_of_zero R B tr D wT pT hσs n i k
  change stokesRectangleMomentumCorrection M R D 0 (s k) i =
    stokesLocalVelocityCorrection (M.cells i)
      (poissonRectangleActiveBubbleSides D i) (tr i) j k at hc
  rw [hc]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
-- The side data live in incidence-indexed arclength spaces.
/-- For affine natural traction the data oscillation is exactly the
sum of the squared odd affine coefficients with physical side weights.
The constant coefficient of each component is captured by its midpoint row. -/
theorem stokesRectangleNaturalTractionOscillationSq_eq_affine
    {Ω : Opens V} {I : Type*} [Fintype I] {M : PoissonRectangleQ1Mesh Ω I}
    (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))
    (n : ∀ e, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e))
    (d : (I × Fin 4) → Fin 2 → ℝ)
    (hN : ∀ e, poissonRectangleIsBoundarySide M R e → e ∉ D → ∀ k,
      ∃ (F : V → ℝ) (c : ℝ), Continuous F ∧
        (n e k : V → ℝ) =ᵐ[poissonRectangleSideMeasure M e] F ∧
        ∀ t : ℝ, F (AffineMap.lineMap (poissonRectangleSideEndpoints M e).1
          (poissonRectangleSideEndpoints M e).2 t) = c + d e k * (2 * t - 1)) :
    stokesRectangleNaturalTractionOscillationSq R D n =
      ∑ k : Fin 2, ∑ e : I × Fin 4, by
        classical
        exact if poissonRectangleIsBoundarySide M R e ∧ e ∉ D then
          (poissonRectangleSideLength (M.cells e.1) e.2 * d e k) ^ 2 / 3 else 0 := by
  classical
  unfold stokesRectangleNaturalTractionOscillationSq
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
  let z : Lp ℝ 2 (poissonRectangleSideMeasure M e) :=
    if poissonRectangleIsBoundarySide M R e ∧ e ∉ D then n e k else 0
  let p : Lp ℝ 2 (poissonRectangleSideMeasure M e) :=
    rectangleMidpointWeightedProjection (M.cells e.1) e.2 z
  change (Real.sqrt (poissonRectangleSideLength (M.cells e.1) e.2) * ‖z - p‖) ^ 2 = _
  dsimp only [p]
  by_cases he : poissonRectangleIsBoundarySide M R e ∧ e ∉ D
  · obtain ⟨F, c, hF, hn, hline⟩ := hN e he.1 he.2 k
    rw [show z = n e k from ite_eq_left he, ite_eq_left he]
    exact rectangleMidpointDefect_sq_of_affine (M.cells e.1) e.2 F hF c (d e k)
      hline (n e k) hn
  · rw [show z = 0 from ite_eq_right he, ite_eq_right he]
    simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using
      rectangleMidpointDefect_sq_of_affine (M.cells e.1) e.2 (fun _ => 0) continuous_const 0 0
        (by simp) 0 (Lp.coeFn_zero ℝ 2 (poissonRectangleSideMeasure M e))

private theorem noPinchedVertices_of_isLipschitzDomain
    {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
    (hΩ : IsLipschitzDomain (d := 1) (Ω : Set V)) : PoissonRectangleNoPinchedVertices M := by
  apply poissonRectangle_noPinchedVertices_of_locally_preconnected
  intro z hz r hr
  obtain ⟨δ, hδ, hgraph⟩ := hΩ.isBoundaryOfClass z.val hz
  obtain ⟨U, hU, hzU, hUr, c, ε, hε, hb, hs⟩ :=
    hgraph.exists_starShaped_neighborhood_subset_ball Ω.isOpen hz hδ hr
  exact ⟨U, hU, hzU, hUr, ((hs c (mem_ball_self hε)).isPathConnected
    (hb (mem_ball_self hε))).isConnected.isPreconnected⟩

set_option maxHeartbeats 4400000 in
-- The two bounds share the dependent physical cell and arclength spaces.
/-- Equations (3.147) and (3.148) of **Theorem 3.18** of [elman2014finite]
for the same solved indicator on fitted, axis-aligned Q₁–P₀ rectangles
with zero body force. For general natural traction the upper bound includes
only the prescribed traction oscillation. For sidewise constant traction
it has the form (3.147). The efficiency patch consists of the cell and its
whole-side neighbors. The local velocity space is (1.96), and the pressure
jump stabilization uses parameter 1/4 as in (3.131). The subtraction in
(3.144) uses the discrete outward stress minus the prescribed traction on
natural sides. The positive constants depend only on the rectangle aspect
bound. -/
theorem theorem_3_18_rectangular_q1pzero (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C > 0, ∃ Ceff > 0, ∀ {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (A : StokesRectangleMacroelementPartition (J := J) M R)
      (hΩ : IsLipschitzDomain (d := 1) (Ω : Set V)) (D : Finset (I × Fin 4)),
      (∀ e ∈ D, poissonRectangleIsBoundarySide M R e) →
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
      ∀ (u w : StokesVelocity Ω) (p : StokesPressure Ω) (q₀ : I → ℝ),
      (∀ k, w k ∈ M.q1Space) →
      ∀ (Q : Submodule ℝ (StokesPressure Ω)) {γ : ℝ}, 0 < γ →
      let hI := M.triangulation.interiorEdgesSubset_of_regularOpen hΩ.interior_closure_eq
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
        let η := stokesRectangleSolvedLocalEstimator M R D s w
        (stokesVelocityGradientNorm (u - w) + ‖p - ph‖ ≤ (C / γ) * Real.sqrt
          ((∑ i, η i ^ 2) + stokesRectangleNaturalTractionOscillationSq R D n)) ∧
        (∀ i, η i ≤ Ceff * (stokesRectanglePatchGradientNorm M i (u - w) +
          stokesRectanglePatchPressureNorm M i (p - ph))) ∧
        (StokesRectangleConstantNaturalTraction R D n →
          stokesVelocityGradientNorm (u - w) + ‖p - ph‖ ≤
            (C / γ) * Real.sqrt (∑ i, η i ^ 2)) := by
  obtain ⟨C, hC, hrel⟩ := theorem_3_18_reliability_with_oscillation_of_stability ρ hρ
  obtain ⟨Ceff, hCeff, heff⟩ := theorem_3_18_localEfficiency_mixed_zero_volume ρ hρ
  let K := 2 + 32 * ρ ^ 3
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨C * Real.sqrt K, mul_pos hC (Real.sqrt_pos.2 hK), Ceff, hCeff, ?_⟩
  intro Ω I J _ _ M R A hΩ D hD ha B tr hσ hσs hν n u w p q₀ hQ₁ Q γ hγ
    hI tg T_D X ph Qh ℓ c hstable htrace _ hgauge hweak hDiv hdisc
  have hchain := poissonRectangleAveragingSideChain_mixedDirichlet M R
    (noPinchedVertices_of_isLipschitzDomain M hΩ) D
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
  intro s η
  let E := stokesRectangleForcedEstimatorSq M R D 0 s w
  have hη : E = ∑ i, η i ^ 2 :=
    stokesRectangleForcedEstimatorSq_eq_sum_solvedLocalEstimator_sq M R D s w
  have hE : 0 ≤ E := by
    rw [hη]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := hrel M R hI D hD hchain ha B tr hσ hσs 0 n u w p ph wT pT hw hp Q Qh c
    hγ (.inr hstable) htrace hgauge hweak hDiv hdisc
  dsimp only at h
  rw [hr] at h
  have hscale (x : ℝ) (hx : E + stokesRectangleResidualOscillationSq M 0 s ≤ K * x) :
      stokesVelocityGradientNorm (u - w) + ‖p - ph‖ ≤
        (C * Real.sqrt K / γ) * Real.sqrt x := by
    have hroot := Real.sqrt_le_sqrt hx
    rw [Real.sqrt_mul hK.le] at hroot
    calc
      _ ≤ (C / γ) * Real.sqrt (E + stokesRectangleResidualOscillationSq M 0 s) := h
      _ ≤ (C / γ) * (Real.sqrt K * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hroot (div_nonneg hC.le hγ.le)
      _ = _ := by ring
  refine ⟨?_, heff R B tr hI D hD ha hσ hσs n u w p ph wT pT hw hp hr hweak hDiv, ?_⟩
  · rw [← hη]
    let O := stokesRectangleNaturalTractionOscillationSq R D n
    have hO : 0 ≤ O := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hd :
        (∑ i, ‖stokesRectangleRestrictPressure M i (stokesDivergence Ω w)‖ ^ 2) ≤ E :=
      le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hres := stokesRectangleMixedOscillationSq_le_divergence_traction R B tr D wT pT hσs n
      hρ ha hD a b c₁ d q₀ hwPoly hconst hν w hw
    apply hscale
    calc
      _ ≤ E + (32 * ρ ^ 3 * E + 2 * O) :=
        add_le_add le_rfl (hres.trans (add_le_add
          (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 32 * ρ ^ 3)) le_rfl))
      _ ≤ K * (E + O) := by
        dsimp only [K]
        nlinarith only [hE, mul_nonneg (pow_nonneg hρ 3) hO]
  · intro hN
    rw [← hη]
    refine hscale _ ((stokesRectangleMixedForcedEstimator_oscillation_le R B tr D wT pT hσs n
      hρ ha hD hN a b c₁ d q₀ hwPoly hconst hν w hw).trans ?_)
    apply mul_le_mul_of_nonneg_right _ hE
    dsimp only [K]
    linarith only [pow_nonneg hρ 3]

end
end ElmanSilvesterWathen.Chapter03
