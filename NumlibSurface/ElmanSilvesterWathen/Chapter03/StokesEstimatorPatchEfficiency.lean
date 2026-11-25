/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorEfficiency
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorFittedMoments
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorCellData
import Mathlib.Algebra.Order.Chebyshev

/-! # Local efficiency on the fitted cell and its whole-side neighbors -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)

variable {Ω : Opens V} {I : Type*}

/-- The cellwise gradient error on the cell and its whole-side neighbors. -/
def stokesRectanglePatchGradientNorm [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
    (i : I) (u : StokesVelocity Ω) : ℝ :=
  Real.sqrt (∑ j ∈ poissonRectangleEdgePatch M i, ∑ k : Fin 2,
    gradNorm (stokesRectangleRestrictVelocity M j u k) ^ 2)

/-- The physical L² pressure norm on the cell and its whole-side neighbors. -/
def stokesRectanglePatchPressureNorm [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
    (i : I) (p : StokesPressure Ω) : ℝ :=
  Real.sqrt (∑ j ∈ poissonRectangleEdgePatch M i, ‖stokesRectangleRestrictPressure M j p‖ ^ 2)

private theorem le_sqrt_sum_sq {E : Type*} (s : Finset E) (g : E → ℝ)
    (e : E) (he : e ∈ s) (hg : 0 ≤ g e) : g e ≤ Real.sqrt (∑ f ∈ s, g f ^ 2) := by
  apply (sq_le_sq₀ hg (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) he

/-- The gradient norm of one cell and one component is bounded by the patch norm. -/
theorem stokesRectanglePatchGradientNorm_le [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
    {i j : I} (hj : j ∈ poissonRectangleEdgePatch M i)
    (u : StokesVelocity Ω) (k : Fin 2) :
    gradNorm (stokesRectangleRestrictVelocity M j u k) ≤
      stokesRectanglePatchGradientNorm M i u := by
  let g (j : I) (k : Fin 2) := gradNorm (stokesRectangleRestrictVelocity M j u k)
  apply (sq_le_sq₀ (gradNorm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hk : g j k ^ 2 ≤ ∑ a : Fin 2, g j a ^ 2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  exact hk.trans (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hj)

private theorem norm_divergence_le_sum_gradNorm {T : Opens V} (u : StokesVelocity T) :
    ‖stokesDivergence T u‖ ≤ ∑ k : Fin 2, gradNorm (u k) := by
  rw [stokesDivergence_apply]
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum fun k _ => norm_weakDeriv_single_le_gradNorm (u k) k

set_option maxHeartbeats 6500000 in
-- The physical local correction and the global weak solution use different trace subtypes.
/-- The local efficiency inequality (3.148) of [elman2014finite] on
fitted enclosed rectangular meshes. The two velocity corrections solve
the physical bubble problems, and the pressure correction is the weak
divergence of the bilinear cell velocity. The constant is uniform at a
fixed aspect bound. The momentum equation has no volume or natural load. -/
theorem theorem_3_18_localEfficiency_enclosed (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      {M : PoissonRectangleQ1Mesh Ω I} (R : PoissonRectangleSideRefinement M)
      (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
      (_hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
      (_hσ : ∀ i, (B i).σ = ∑ a : Fin 4, poissonRectangleSideMeasure M (i, a))
      (hσs : ∀ e : I × Fin 4,
        (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ)
      (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
      (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell])
      (_hw : ∀ i, stokesRectangleRestrictVelocity M i w =
        stokesVelocityOfH2 (M.cells i).cell (wT i))
      (_hp : ∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0)
      (_hQ1 : ∀ i, ∃ a b c d : Fin 2 → ℝ, ∀ k,
        fn (wT i k) =ᵐ[μ[(M.cells i).cell]] Chapter06.rectangularQ1 (a k) (b k) (c k) (d k))
      (_hP0 : ∀ i, ∃ c : ℝ, fn (pT i) =ᵐ[μ[(M.cells i).cell]] fun _ => c)
      (_hMom : ∀ v ∈ stokesZeroBoundaryVelocity Ω,
        stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0)
      (_hDiv : stokesDivergence Ω u = 0)
      (hs : ∀ (e : I × Fin 4) (k : Fin 2),
        MemLp ((0 : (I × Fin 4) → Fin 2 → V → ℝ) e k) 2 (poissonRectangleSideMeasure M e))
      (i : I),
      let j := stokesRectangleLocalStressJump R B tr wT pT (poissonRectangleDirichletSides M R)
        0 hσs hs i
      stokesLocalEstimator (M.cells i)
        (poissonRectangleActiveBubbleSides (poissonRectangleDirichletSides M R) i) (B := B i) (tr i)
        j (wT i) ≤
      C * (stokesRectanglePatchGradientNorm M i (u - w) +
        stokesRectanglePatchPressureNorm M i (p - ph)) := by
  obtain ⟨C₀, hC₀, hcoor⟩ := exists_poissonRectangleBubble_coordinates_le
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  let K := 8 * C₀ * ρ
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨2 * K + 2, by positivity, ?_⟩
  intro Ω I _ M R B tr hreg hσ hσs ha u w p ph wT pT hw hp hQ1 hP0 hMom hDiv hs i
  classical
  let D := poissonRectangleDirichletSides M R
  let T := M.cells i
  let A := poissonRectangleActiveBubbleSides D i
  let jump := stokesRectangleLocalStressJump R B tr wT pT D 0 hσs hs i
  let Z (k : Fin 2) := stokesLocalVelocityCorrection T A (B := B i) (tr i) jump k
  let v (k : Fin 2) := gradNorm (Z k : H[T.cell])
  let F := stokesRectanglePatchGradientNorm M i (u - w)
  let P := stokesRectanglePatchPressureNorm M i (p - ph)
  let X := F + P
  let S := poissonRectangleEdgePatch M i
  let div := ‖stokesDivergence T.cell (stokesVelocityOfH2 T.cell (wT i))‖
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hX : 0 ≤ X := add_nonneg hF hP
  have hvol (j : I) (k : Fin 2) : (stokesAposterioriResiduals (wT j) (pT j)).1 k = 0 := by
    obtain ⟨a, b, c, d, h⟩ := hQ1 j
    obtain ⟨c₀, h'⟩ := hP0 j
    exact stokesCellMomentum_eq_zero_of_q1_pzero (wT j) (pT j) a b c d c₀ h h' k
  have hErr (j : I) (hj : j ∈ S) (k : Fin 2) :
      gradNorm (stokesRectangleRestrictVelocity M j (u - w) k) +
        ‖stokesRectangleRestrictPressure M j (p - ph)‖ ≤ X :=
    add_le_add (stokesRectanglePatchGradientNorm_le M hj (u - w) k)
      (le_sqrt_sum_sq S (fun a => ‖stokesRectangleRestrictPressure M a (p - ph)‖)
        j hj (norm_nonneg _))
  have hi : i ∈ S := Finset.mem_insert_self _ _
  have hMoment (a : Fin 4) (ha' : a ∈ A) (k : Fin 2) :
      |stokesRectangleStressMoment R B tr wT pT D 0 (i, a) k| ≤ 2 * (Real.sqrt ρ * X) := by
    have he : ¬ poissonRectangleIsBoundarySide M R (i, a) := by
      simpa [A, D, poissonRectangleActiveBubbleSides, poissonRectangleDirichletSides] using ha'
    let f := poissonRectanglePartner M R (i, a) he
    have hf : f.1 ∈ S := by
      apply poissonRectangleIncidentCells_subset_edgePatch M i a
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        f.2, (poissonRectanglePartner_endpoints M R (i, a) he).1⟩
    have h₁ := stokesRectangle_stressMoment_efficiency R B tr wT pT hreg hσ hσs u w p ph
      hw hp hvol hMom (i, a) he k
    have hfactor (j : I) (hj : j ∈ S) :
        Real.sqrt (M.cells j).aspect *
          (gradNorm (stokesRectangleRestrictVelocity M j (u - w) k) +
            ‖stokesRectangleRestrictPressure M j (p - ph)‖) ≤ Real.sqrt ρ * X :=
      mul_le_mul (Real.sqrt_le_sqrt (ha j)) (hErr j hj k)
        (add_nonneg (gradNorm_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)
    exact h₁.trans ((add_le_add (hfactor i hi) (hfactor f.1 hf)).trans_eq (by ring))
  have hV (k : Fin 2) : v k ≤ K * X := by
    have hg := stokesRectangleVelocityCorrection_gradNorm_le_moments R B tr wT pT D 0
      hσs hs hC₀.le hcoor i k
    have hS : (∑ a ∈ A, |stokesRectangleStressMoment R B tr wT pT D 0 (i, a) k|) ≤
        8 * (Real.sqrt ρ * X) := by
      have hc : (A.card : ℝ) ≤ 4 := by
        exact_mod_cast (Finset.card_le_univ A : A.card ≤ Fintype.card (Fin 4))
      calc
        _ ≤ ∑ _a ∈ A, 2 * (Real.sqrt ρ * X) := Finset.sum_le_sum fun a ha' => hMoment a ha' k
        _ = (A.card : ℝ) * (2 * (Real.sqrt ρ * X)) := by simp [nsmul_eq_mul]
        _ ≤ 4 * (2 * (Real.sqrt ρ * X)) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring
    refine hg.trans ?_
    calc
      _ ≤ C₀ * Real.sqrt ρ * (8 * (Real.sqrt ρ * X)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ha i)) hC₀.le) hS
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = K * X := by
        have hr := Real.sq_sqrt hρ₀
        dsimp only [K]
        calc
          _ = 8 * C₀ * (Real.sqrt ρ) ^ 2 * X := by ring
          _ = _ := by rw [hr]
  have hDivLocal : div ≤ 2 * X := by
    have he : stokesDivergence T.cell (stokesRectangleRestrictVelocity M i (u - w)) =
        -stokesDivergence T.cell (stokesVelocityOfH2 T.cell (wT i)) := by
      rw [← stokesRectangleRestrictPressure_divergence, map_sub, hDiv, zero_sub]
      change (Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl))
        (-stokesDivergence Ω w) = _
      rw [map_neg]
      change -stokesRectangleRestrictPressure M i (stokesDivergence Ω w) = _
      rw [stokesRectangleRestrictPressure_divergence, hw i]
    have hbound := norm_divergence_le_sum_gradNorm
      (stokesRectangleRestrictVelocity M i (u - w))
    rw [he, norm_neg] at hbound
    refine hbound.trans ?_
    calc
      _ ≤ ∑ _k : Fin 2, F := Finset.sum_le_sum fun k _ =>
        stokesRectanglePatchGradientNorm_le M hi (u - w) k
      _ = 2 * F := by simp [two_mul]
      _ ≤ 2 * X := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hP) zero_le_two
  let η := stokesLocalEstimator T A (B := B i) (tr i) jump (wT i)
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  change η ≤ (2 * K + 2) * X
  apply (sq_le_sq₀ hη (by positivity)).mp
  have hsquare := stokesLocalEstimator_sq T A (tr i) jump (wT i)
  change η ^ 2 = (∑ k, v k ^ 2) + div ^ 2 at hsquare
  rw [hsquare, Fin.sum_univ_two]
  have h₁ := pow_le_pow_left₀ (gradNorm_nonneg _) (hV 0) 2
  have h₂ := pow_le_pow_left₀ (gradNorm_nonneg _) (hV 1) 2
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) hDivLocal 2
  calc
    _ ≤ ((K * X) ^ 2 + (K * X) ^ 2) + (2 * X) ^ 2 := add_le_add (add_le_add h₁ h₂) h₃
    _ ≤ _ := by nlinarith only [sq_nonneg (K * X), mul_nonneg (mul_nonneg hK hX) hX]

end

end ElmanSilvesterWathen.Chapter03
