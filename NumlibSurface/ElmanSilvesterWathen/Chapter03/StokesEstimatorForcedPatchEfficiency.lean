/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorForcedMomentumEfficiency
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorCellData
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorPatchEfficiency

/-!
# Local efficiency of the forced fitted rectangular Stokes estimator

The physical center and midpoint tests bound the solved local corrections
by the weak momentum error on the cell and its whole-side neighbors, plus
center-moment volume oscillation. The cell divergence is controlled by the
velocity gradient error. For the assembled $Q_1$–$P_0$ pair the cell momentum
residual is the restricted body force.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T

/-- The scaled unresolved volume norm on the cell and its whole-side
neighbors, summed in squares over both momentum components. -/
def stokesRectanglePatchVolumeOscillation {Ω : Opens V} {I : Type*} [Fintype I]
    (M : PoissonRectangleQ1Mesh Ω I) (i : I)
    (r : Fin 2 → ∀ j, StokesPressure (M.cells j).cell) : ℝ :=
  Real.sqrt (∑ j ∈ poissonRectangleEdgePatch M i, ∑ k : Fin 2,
    ((M.cells j).size * ‖r k j - rectangleCenterWeightedProjection (M.cells j) (r k j)‖) ^ 2)

set_option maxHeartbeats 11000000 in
-- The correction, center residual, and stress moments carry dependent physical measures.
/-- The local efficiency bound (3.148) of [elman2014finite] extends to
the mixed fitted estimator with a volume force. The right-hand side
contains the cell-and-neighbors velocity-gradient and pressure errors
and the patch center-moment volume oscillation. The stress moment uses
the given natural traction. -/
theorem theorem_3_18_localEfficiency_mixed_with_volume_oscillation (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      {M : PoissonRectangleQ1Mesh Ω I} (R : PoissonRectangleSideRefinement M)
      (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
      (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4)),
      (∀ e ∈ D, poissonRectangleIsBoundarySide M R e) →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      (∀ i, (B i).σ = ∑ a : Fin 4, poissonRectangleSideMeasure M (i, a)) →
      ∀ (hσs : ∀ e : I × Fin 4,
          (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
        (f : Fin 2 → StokesPressure Ω)
        (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e))
        (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
        (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell]),
      (∀ i, stokesRectangleRestrictVelocity M i w =
        stokesVelocityOfH2 (M.cells i).cell (wT i)) →
      (∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0) →
      (∀ v : (stokesBoundaryTrace Ω (M.triangulation.traceFamily hI)
        (M.essentialSides D)).ker,
        stokesVelocityForm Ω u v - stokesPressureForm Ω p v =
          stokesRectangleMixedMomentumLoad R D f n v) →
      stokesDivergence Ω u = 0 →
      ∀ i : I,
      let r := stokesRectangleForcedMomentum M f wT pT
      let s := stokesRectangleMixedStress R B tr D wT pT hσs n
      Real.sqrt ((∑ k : Fin 2, gradNorm
        (stokesRectangleMomentumCorrection M R D (r k) (s k) i : H[(M.cells i).cell]) ^ 2) +
        ‖stokesRectangleRestrictPressure M i (stokesDivergence Ω w)‖ ^ 2) ≤
      C * (stokesRectanglePatchGradientNorm M i (u - w) +
        stokesRectanglePatchPressureNorm M i (p - ph) +
        stokesRectanglePatchVolumeOscillation M i r) := by
  obtain ⟨C₀, hC₀, hcoor⟩ := exists_poissonRectangleBubble_coordinates_le
  let B₀ := (9 / 4 * Real.sqrt (256 / 45)) * ρ + 1
  let A₀ := 2 * Real.sqrt ρ + B₀
  let K := C₀ * Real.sqrt ρ * (8 * A₀) + 5 * C₀ * Real.sqrt ρ * B₀
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨2 * K + 2, by positivity, ?_⟩
  intro Ω I _ M R B tr hI D hD ha hσ hσs f n u w p ph wT pT hw hp hMom hDiv i
  classical
  let T := M.cells i
  let A := poissonRectangleActiveBubbleSides D i
  let s := stokesRectangleMixedStress R B tr D wT pT hσs n
  let r := stokesRectangleForcedMomentum M f wT pT
  let v (k : Fin 2) := gradNorm
    (stokesRectangleMomentumCorrection M R D (r k) (s k) i : H[T.cell])
  let F := stokesRectanglePatchGradientNorm M i (u - w)
  let P := stokesRectanglePatchPressureNorm M i (p - ph)
  let o (j : I) (k : Fin 2) := (M.cells j).size *
    ‖r k j - rectangleCenterWeightedProjection (M.cells j) (r k j)‖
  let O := stokesRectanglePatchVolumeOscillation M i r
  let X := F + P + O
  let S := poissonRectangleEdgePatch M i
  let div := ‖stokesRectangleRestrictPressure M i (stokesDivergence Ω w)‖
  let m := stokesRectangleStressMoment R B tr wT pT D (fun e k => (n e k : V → ℝ))
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hO : 0 ≤ O := Real.sqrt_nonneg _
  have hX : 0 ≤ X := add_nonneg (add_nonneg hF hP) hO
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
        ‖stokesRectangleRestrictPressure M j (p - ph)‖ ≤ F + P :=
    add_le_add (stokesRectanglePatchGradientNorm_le M hj (u - w) k) (hPj j hj)
  have ho (j : I) (hj : j ∈ S) (k : Fin 2) : o j k ≤ O := by
    have h₀ : 0 ≤ o j k := mul_nonneg
      ((M.cells j).width_pos.le.trans (le_max_left _ _)) (norm_nonneg _)
    apply (sq_le_sq₀ h₀ hO).mp
    change o j k ^ 2 ≤ (Real.sqrt (∑ j ∈ S, ∑ k : Fin 2, o j k ^ 2)) ^ 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun a : Fin 2 => o j a ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun a : I => ∑ k : Fin 2, o a k ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hj)
  have hR (j : I) (hj : j ∈ S) (k : Fin 2) :
      (M.cells j).size * ‖r k j‖ ≤ B₀ * X := by
    let b := 9 / 4 * Real.sqrt (256 / 45)
    have hb : 0 ≤ b := by dsimp only [b]; positivity
    have h := stokesRectangle_forcedMomentum_cell_efficiency R B tr hI D hD hσ hσs
      f n u w p ph wT pT hw hp hMom j k
    refine h.trans ?_
    change b * (M.cells j).aspect * _ + o j k ≤ _
    have hshape : b * (M.cells j).aspect ≤ b * ρ :=
      mul_le_mul_of_nonneg_left (ha j) hb
    have he : _ ≤ X := (hErr j hj k).trans (le_add_of_nonneg_right hO)
    calc
      _ ≤ (b * ρ) * X + O := add_le_add
        (mul_le_mul hshape he (add_nonneg (gradNorm_nonneg _) (norm_nonneg _))
          (mul_nonneg hb hρ)) (ho j hj k)
      _ ≤ (b * ρ) * X + X := by
        exact add_le_add le_rfl (le_add_of_nonneg_left (add_nonneg hF hP))
      _ = _ := by dsimp only [B₀, b]; ring
  have hMoment (a : Fin 4) (ha' : a ∈ A) (k : Fin 2) :
      |m (i, a) k| ≤ 2 * (A₀ * X) := by
    let e : I × Fin 4 := (i, a)
    let J := poissonRectangleIncidentCells M e
    have he : e ∉ D := (Finset.mem_filter.mp ha').2
    have h := stokesRectangle_mixedStressMoment_efficiency_of_forced R B tr hI D hD hσ hσs
      f n u w p ph wT pT hw hp hMom e he k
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
            ‖stokesRectangleRestrictPressure M j (p - ph)‖) +
          (M.cells j).size * ‖r k j‖ ≤ A₀ * X := by
      have hPj := poissonRectangleIncidentCells_subset_edgePatch M i a hj
      rw [show A₀ * X = (2 * Real.sqrt ρ) * X + B₀ * X by exact add_mul _ _ _]
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ha j)) zero_le_two)
          ((hErr j hPj k).trans (le_add_of_nonneg_right hO))
          (add_nonneg (gradNorm_nonneg _) (norm_nonneg _)) (by positivity))
        (hR j hPj k)
    have hc : (J.card : ℝ) ≤ 2 := by
      exact_mod_cast poissonRectangleIncidentCells_card_le M R e
    calc
      _ ≤ ∑ _j ∈ J, A₀ * X := Finset.sum_le_sum fun j => hj j
      _ = (J.card : ℝ) * (A₀ * X) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg hA₀ hX)
  have hV (k : Fin 2) : v k ≤ K * X := by
    have hg := stokesRectangleVelocityCorrection_gradNorm_le_moments R B tr wT pT D
      (fun e k => (n e k : V → ℝ)) hσs (fun e k => Lp.memLp (n e k)) hC₀.le hcoor i k
    have hc := stokesRectangleMomentumCorrection_eq_fitted_of_zero R B tr D wT pT hσs n i k
    have hs : (∑ a ∈ A, |m (i, a) k|) ≤ (8 * A₀) * X := by
      have hc' : (A.card : ℝ) ≤ 4 := by
        exact_mod_cast (Finset.card_le_univ A : A.card ≤ Fintype.card (Fin 4))
      calc
        _ ≤ ∑ _a ∈ A, 2 * (A₀ * X) := Finset.sum_le_sum fun a ha' => hMoment a ha' k
        _ = (A.card : ℝ) * (2 * (A₀ * X)) := by simp [nsmul_eq_mul]
        _ ≤ 4 * (2 * (A₀ * X)) := mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = _ := by ring
    have hbase : gradNorm (stokesRectangleMomentumCorrection M R D 0 (s k) i : H[T.cell]) ≤
        C₀ * Real.sqrt ρ * ((8 * A₀) * X) := by
      rw [hc]
      exact hg.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ha i)) hC₀.le) hs
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
    have hforce := stokesRectangleMomentumCorrection_gradNorm_le_zero_add_volume M R D
      hC₀.le hcoor (r k) (s k) i
    refine hforce.trans ?_
    have hi : i ∈ S := Finset.mem_insert_self _ _
    have hv : 5 * C₀ * Real.sqrt T.aspect * (T.size * ‖r k i‖) ≤
        5 * C₀ * Real.sqrt ρ * (B₀ * X) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ha i)) (by positivity)
      · exact hR i hi k
      · exact mul_nonneg (T.width_pos.le.trans (le_max_left _ _)) (norm_nonneg _)
      · positivity
    exact (add_le_add hbase hv).trans_eq (by dsimp only [K]; ring)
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
      _ ≤ 2 * X := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right hP).trans (le_add_of_nonneg_right hO)) zero_le_two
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

set_option maxHeartbeats 5800000 in
-- The cell realizations identify the abstract residual with the restricted body load.
/-- Local efficiency of the solved physical rectangular $Q_1$–$P_0$ estimator
with $L^2$ body force and $L^2$ natural traction. The cell momentum residual
is precisely the restricted body force. The bound uses the local velocity
gradient and pressure errors plus volume oscillation on the whole-side
patch. The weak continuous balance suffices for this local lower bound. -/
theorem theorem_3_18_localEfficiency_q1pzero_with_oscillation (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
      (hI : M.triangulation.InteriorEdgesSubset) (D : Finset (I × Fin 4)),
      (∀ e ∈ D, poissonRectangleIsBoundarySide M R e) →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      (∀ i, (B i).σ = ∑ a : Fin 4, poissonRectangleSideMeasure M (i, a)) →
      ∀ (hσs : ∀ e : I × Fin 4,
          (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
        (f : Fin 2 → StokesPressure Ω)
        (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e))
        (u w : StokesVelocity Ω) (p : StokesPressure Ω) (q₀ : I → ℝ),
      (∀ k, w k ∈ M.q1Space) →
      (∀ v : (stokesBoundaryTrace Ω (M.triangulation.traceFamily hI)
        (M.essentialSides D)).ker,
        stokesVelocityForm Ω u v - stokesPressureForm Ω p v =
          stokesRectangleMixedMomentumLoad R D f n v) →
      stokesDivergence Ω u = 0 →
      let ph := stokesRectanglePZeroExpansion M q₀
      ∃ (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell]),
        (∀ i, stokesRectangleRestrictVelocity M i w =
          stokesVelocityOfH2 (M.cells i).cell (wT i)) ∧
        (∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0) ∧
        let r (k : Fin 2) (i : I) := stokesRectangleRestrictPressure M i (f k)
        let s := stokesRectangleMixedStress R B tr D wT pT hσs n
        ∀ i : I,
          Real.sqrt ((∑ k : Fin 2, gradNorm
            (stokesRectangleMomentumCorrection M R D (r k) (s k) i : H[(M.cells i).cell]) ^ 2) +
            ‖stokesRectangleRestrictPressure M i (stokesDivergence Ω w)‖ ^ 2) ≤
          C * (stokesRectanglePatchGradientNorm M i (u - w) +
            stokesRectanglePatchPressureNorm M i (p - ph) +
            stokesRectanglePatchVolumeOscillation M i r) := by
  obtain ⟨C, hC, heff⟩ := theorem_3_18_localEfficiency_mixed_with_volume_oscillation ρ hρ
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M R B tr hI D hD ha hσ hσs f n u w p q₀ hQ₁ hMom hDiv ph
  obtain ⟨wT, pT, hw, hp, hpoly, hconst⟩ := exists_stokesRectangleQ1PZeroCellData M w hQ₁ q₀
  refine ⟨wT, pT, hw, hp, ?_⟩
  have hr : stokesRectangleForcedMomentum M f wT pT =
      fun k i => stokesRectangleRestrictPressure M i (f k) := by
    funext k i
    obtain ⟨a, b, c, d, h⟩ := hpoly i
    rw [stokesRectangleForcedMomentum,
      stokesCellMomentum_eq_zero_of_q1_pzero (wT i) (pT i) a b c d (q₀ i) h (hconst i), add_zero]
  intro r s i
  have h := heff R B tr hI D hD ha hσ hσs f n u w p ph wT pT hw hp hMom hDiv i
  dsimp only at h ⊢
  simpa only [hr] using h

end
end ElmanSilvesterWathen.Chapter03
