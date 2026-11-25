/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorMixedMoments
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorPatchEfficiency

/-! # Local efficiency of the fitted mixed-boundary Stokes estimator -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T

set_option maxHeartbeats 7000000 in
-- Both stress realizations carry cell- and side-dependent measures.
/-- Equation (3.148) of [elman2014finite] on fitted mixed-boundary meshes
with zero cell momentum residual, including the assembled Q₁–P₀ case
with zero volume force. The estimator uses the solved local corrections
with the given natural load. -/
theorem theorem_3_18_localEfficiency_mixed_zero_volume (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      {M : PoissonRectangleQ1Mesh Ω I} (R : PoissonRectangleSideRefinement M)
      (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
      (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4)),
      (∀ e ∈ D, poissonRectangleIsBoundarySide M R e) →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      (∀ i, (B i).σ = ∑ a : Fin 4, poissonRectangleSideMeasure M (i, a)) →
      ∀ (hσs : ∀ e : I × Fin 4,
          (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
        (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e))
        (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
        (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell]),
      (∀ i, stokesRectangleRestrictVelocity M i w =
        stokesVelocityOfH2 (M.cells i).cell (wT i)) →
      (∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0) →
      stokesRectangleForcedMomentum M (0 : Fin 2 → StokesPressure Ω) wT pT = 0 →
      (∀ v : (stokesBoundaryTrace Ω (M.triangulation.traceFamily hI)
        (M.essentialSides D)).ker,
        stokesVelocityForm Ω u v - stokesPressureForm Ω p v =
          stokesRectangleMixedMomentumLoad R D 0 n v) →
      stokesDivergence Ω u = 0 →
      ∀ i : I,
      let s := stokesRectangleMixedStress R B tr D wT pT hσs n
      Real.sqrt ((∑ k : Fin 2, gradNorm
        (stokesRectangleMomentumCorrection M R D 0 (s k) i : H[(M.cells i).cell]) ^ 2) +
        ‖stokesRectangleRestrictPressure M i (stokesDivergence Ω w)‖ ^ 2) ≤
      C * (stokesRectanglePatchGradientNorm M i (u - w) +
        stokesRectanglePatchPressureNorm M i (p - ph)) := by
  obtain ⟨C₀, hC₀, hcoor⟩ := exists_poissonRectangleBubble_coordinates_le
  let K := 16 * C₀ * ρ
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨2 * K + 2, by positivity, ?_⟩
  intro Ω I _ M R B tr hI D hD ha hσ hσs n u w p ph wT pT hw hp hvol hMom hDiv i
  classical
  let T := M.cells i
  let A := poissonRectangleActiveBubbleSides D i
  let s := stokesRectangleMixedStress R B tr D wT pT hσs n
  let v (k : Fin 2) := gradNorm
    (stokesRectangleMomentumCorrection M R D 0 (s k) i : H[T.cell])
  let F := stokesRectanglePatchGradientNorm M i (u - w)
  let P := stokesRectanglePatchPressureNorm M i (p - ph)
  let X := F + P
  let S := poissonRectangleEdgePatch M i
  let div := ‖stokesRectangleRestrictPressure M i (stokesDivergence Ω w)‖
  let m := stokesRectangleStressMoment R B tr wT pT D (fun e k => (n e k : V → ℝ))
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hX : 0 ≤ X := add_nonneg hF hP
  have hPj (j : I) (hj : j ∈ S) :
      ‖stokesRectangleRestrictPressure M j (p - ph)‖ ≤ P := by
    apply (sq_le_sq₀ (norm_nonneg _) hP).mp
    change ‖stokesRectangleRestrictPressure M j (p - ph)‖ ^ 2 ≤ (Real.sqrt (∑ a ∈ S,
      ‖stokesRectangleRestrictPressure M a (p - ph)‖ ^ 2)) ^ 2
    have hsum : 0 ≤ ∑ a ∈ S, ‖stokesRectangleRestrictPressure M a (p - ph)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sq_sqrt hsum]
    exact Finset.single_le_sum
      (f := fun a : I => ‖stokesRectangleRestrictPressure M a (p - ph)‖ ^ 2)
      (fun _ _ => sq_nonneg _) hj
  have hErr (j : I) (hj : j ∈ S) (k : Fin 2) :
      gradNorm (stokesRectangleRestrictVelocity M j (u - w) k) +
        ‖stokesRectangleRestrictPressure M j (p - ph)‖ ≤ X :=
    add_le_add (stokesRectanglePatchGradientNorm_le M hj (u - w) k) (hPj j hj)
  have hMoment (a : Fin 4) (ha' : a ∈ A) (k : Fin 2) :
      |m (i, a) k| ≤ 4 * (Real.sqrt ρ * X) := by
    let e : I × Fin 4 := (i, a)
    let J := poissonRectangleIncidentCells M e
    have he : e ∉ D := (Finset.mem_filter.mp ha').2
    have h := stokesRectangle_mixedStressMoment_efficiency R B tr hI D hD hσ hσs n
      u w p ph wT pT hw hp hvol hMom e he k
    change |rectangleMidpointResidualMoment T a (s k e)| ≤ _ at h
    have hm : rectangleMidpointResidualMoment T a (s k e) = m e k := by
      dsimp only [m]
      unfold rectangleMidpointResidualMoment stokesRectangleStressMoment
      exact integral_congr_ae ((MemLp.coeFn_toLp _).mul Filter.EventuallyEq.rfl)
    rw [hm] at h
    refine h.trans ?_
    have hj (j : I) (hj : j ∈ J) :
        2 * Real.sqrt (M.cells j).aspect *
          (gradNorm (stokesRectangleRestrictVelocity M j (u - w) k) +
            ‖stokesRectangleRestrictPressure M j (p - ph)‖) ≤ 2 * (Real.sqrt ρ * X) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt (ha j))
          (hErr j (poissonRectangleIncidentCells_subset_edgePatch M i a hj) k)
          (add_nonneg (gradNorm_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _))
        zero_le_two
    have hc : (J.card : ℝ) ≤ 2 := by
      exact_mod_cast poissonRectangleIncidentCells_card_le M R e
    calc
      _ ≤ ∑ _j ∈ J, 2 * (Real.sqrt ρ * X) := Finset.sum_le_sum fun j => hj j
      _ = (J.card : ℝ) * (2 * (Real.sqrt ρ * X)) := by simp [nsmul_eq_mul]
      _ ≤ 2 * (2 * (Real.sqrt ρ * X)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have hV (k : Fin 2) : v k ≤ K * X := by
    have hg := stokesRectangleVelocityCorrection_gradNorm_le_moments R B tr wT pT D
      (fun e k => (n e k : V → ℝ)) hσs (fun e k => Lp.memLp (n e k)) hC₀.le hcoor i k
    have hc := stokesRectangleMomentumCorrection_eq_fitted_of_zero R B tr D wT pT hσs n i k
    have hs : (∑ a ∈ A, |m (i, a) k|) ≤ 16 * (Real.sqrt ρ * X) := by
      have hc' : (A.card : ℝ) ≤ 4 := by
        exact_mod_cast (Finset.card_le_univ A : A.card ≤ Fintype.card (Fin 4))
      calc
        _ ≤ ∑ _a ∈ A, 4 * (Real.sqrt ρ * X) := Finset.sum_le_sum fun a ha' => hMoment a ha' k
        _ = (A.card : ℝ) * (4 * (Real.sqrt ρ * X)) := by simp [nsmul_eq_mul]
        _ ≤ 4 * (4 * (Real.sqrt ρ * X)) := mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = _ := by ring
    change gradNorm (stokesRectangleMomentumCorrection M R D 0 (s k) i : H[T.cell]) ≤ _
    rw [hc]
    refine hg.trans ?_
    calc
      _ ≤ C₀ * Real.sqrt ρ * (16 * (Real.sqrt ρ * X)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ha i)) hC₀.le) hs
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = K * X := by
        calc
          _ = 16 * C₀ * (Real.sqrt ρ) ^ 2 * X := by ring
          _ = _ := by rw [Real.sq_sqrt hρ]
  have hi : i ∈ S := Finset.mem_insert_self _ _
  have hDivLocal : div ≤ 2 * X := by
    have he : stokesDivergence T.cell (stokesRectangleRestrictVelocity M i (u - w)) =
        -stokesRectangleRestrictPressure M i (stokesDivergence Ω w) := by
      rw [← stokesRectangleRestrictPressure_divergence, map_sub, hDiv, zero_sub]
      exact map_neg (Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl)) _
    calc
      div = ‖stokesDivergence T.cell (stokesRectangleRestrictVelocity M i (u - w))‖ := by
        rw [he, norm_neg]
      _ ≤ ∑ k : Fin 2, gradNorm (stokesRectangleRestrictVelocity M i (u - w) k) := by
        rw [stokesDivergence_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
          norm_weakDeriv_single_le_gradNorm (stokesRectangleRestrictVelocity M i (u - w) k) k)
      _ ≤ ∑ _k : Fin 2, F := Finset.sum_le_sum fun k _ =>
        stokesRectanglePatchGradientNorm_le M hi (u - w) k
      _ = 2 * F := by simp [two_mul]
      _ ≤ 2 * X := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hP) zero_le_two
  change Real.sqrt ((∑ k : Fin 2, v k ^ 2) + div ^ 2) ≤ (2 * K + 2) * X
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)),
    Fin.sum_univ_two]
  calc
    _ ≤ (K * X) ^ 2 + (K * X) ^ 2 + (2 * X) ^ 2 :=
      add_le_add (add_le_add (pow_le_pow_left₀ (gradNorm_nonneg _) (hV 0) 2)
        (pow_le_pow_left₀ (gradNorm_nonneg _) (hV 1) 2))
        (pow_le_pow_left₀ (norm_nonneg _) hDivLocal 2)
    _ ≤ _ := by nlinarith only [sq_nonneg (K * X), mul_nonneg (mul_nonneg hK hX) hX]

end
end ElmanSilvesterWathen.Chapter03
