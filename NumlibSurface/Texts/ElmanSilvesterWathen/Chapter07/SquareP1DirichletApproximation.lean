/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquareP1Nodal

/-!
# Elman, Silvester and Wathen, Chapter 7: Approximation by the square Dirichlet P₁ spaces

This module accompanies Chapter 7 of [elman2014finite]. The free physical P₁ spaces approximate
every homogeneous Dirichlet function strongly in (H^1) as the width of the fitted triangulation
tends to zero.
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal Topology

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02

noncomputable section

local notation "V" => FlowSpace 2

set_option maxHeartbeats 2200000 in
-- Approximate a dense smooth test function using the actual fitted P₁ interpolants.
/-- The free physical P₁ spaces approximate every homogeneous Dirichlet
function strongly in (H^1) as the width of the fitted triangulation tends to zero. -/
theorem squareP1DirichletNodal_approximation {Ω : Opens V}
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (n : ℕ → ℕ) (h : ℕ → ℝ) (hpos : ∀ j, 0 < h j) (hlim : Tendsto h atTop (𝓝 0))
    (D : ∀ j, poissonUniformSquareDomain (n j) (h j) = Ω)
    (u : SobolevEuclideanZero 2 1 2 Ω) {δ : ℝ} (hδ : 0 < δ) :
    let U (j : ℕ) : (Fin (n j) × Fin (n j) → ℝ) →ₗ[ℝ] SobolevEuclideanZero 2 1 2 Ω :=
      D j ▸ squareP1DirichletNodalMap (n := n j) (hpos j)
    ∀ᶠ j in atTop, ∃ x, ‖u - U j x‖ < δ := by
  intro U
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let T := testFunctions ℝ B 1 2 Ω volume
  have hu : u.val ∈ closure (T : Set (SobolevEuclidean 2 1 2 Ω)) := u.property
  obtain ⟨v, hv, huv⟩ := Metric.mem_closure_iff.1 hu (δ / 2) (half_pos hδ)
  have hvzero : v ∈ SobolevEuclideanZero 2 1 2 Ω := subset_closure hv
  obtain ⟨g, hg⟩ := mem_testFunctions.1 hv
  obtain ⟨w, _, hw⟩ := g.exists_mem_sobolevMultiIndex_testFunctions (b := B) (k := 2)
    (p := 2) (μ := volume)
  have hwv : poissonH2ToH1 w = v := ext_of_fn_ae_eq (hw.trans hg.symm)
  have hboundary : EqOn (g : V → ℝ) 0 (frontier (Ω : Set V)) := by
    intro x hx
    change g x = 0
    by_contra hn
    exact (Ω.isOpen.frontier_eq ▸ hx).2 (g.tsupport_subset (subset_closure hn))
  obtain ⟨C, hC, hI⟩ := poissonP1Interpolation_gradNorm_le
  let θ : ℝ := 1 / 4
  have hθ : 0 < θ := by norm_num [θ]
  have hθ' : θ ≤ Real.pi / 3 := by dsimp [θ]; linarith [Real.pi_gt_three]
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.le
    (hθ'.trans (by linarith [Real.pi_pos]))
  have hGrad (j : ℕ) :
      ∃ x, gradNorm (v - (U j x).val) ≤
        C / Real.sin θ * (2 * h j) * Real.sqrt (poissonHessianSq w) := by
    have hlocal (Z : Opens V) (hZ : poissonUniformSquareDomain (n j) (h j) = Z)
        (z : SobolevEuclidean 2 2 2 Z) (f : V → ℝ)
        (hf : fn z =ᵐ[volume.restrict (Z : Set V)] f)
        (hfc : ContinuousOn f (closure (Z : Set V)))
        (hf0 : EqOn f 0 (frontier (Z : Set V))) :
        let L : (Fin (n j) × Fin (n j) → ℝ) →ₗ[ℝ] SobolevEuclideanZero 2 1 2 Z :=
          hZ ▸ squareP1DirichletNodalMap (n := n j) (hpos j)
        ∃ x, gradNorm (poissonH2ToH1 z - (L x).val) ≤
          C / Real.sin θ * (2 * h j) * Real.sqrt (poissonHessianSq z) := by
      subst Z
      dsimp only
      let T := poissonUniformSquareTriangulation (n j) (hpos j)
      refine ⟨fun i => f (squareP1InteriorEmbedding (hpos j) i).val, ?_⟩
      rw [squareP1DirichletNodalMap_interpolate (hpos j) f hf0]
      refine (hI T z f hf hfc θ hθ hθ'
        (poissonUniformSquareTriangulation_minAngle (hpos j))).trans ?_
      gcongr
      exact poissonUniformSquareTriangulation_meshSize_le (hpos j)
    simpa only [hwv, U] using
      hlocal Ω (D j) w g hw g.contDiff.continuous.continuousOn hboundary
  obtain ⟨R, hR⟩ := hbounded.subset_ball (0 : V)
  let Q := max R 1
  have hQ : 0 ≤ Q := zero_le_one.trans (le_max_right R 1)
  have hball : (Ω : Set V) ⊆ Metric.ball 0 Q :=
    hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  let P := Real.sqrt (1 + (2 * Q) ^ 2)
  have ht : Tendsto
      (fun j => P * (C / Real.sin θ * (2 * h j) * Real.sqrt (poissonHessianSq w)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((((hlim.const_mul 2).const_mul (C / Real.sin θ)).mul_const
        (Real.sqrt (poissonHessianSq w))).const_mul P)
  filter_upwards [ht.eventually (Iio_mem_nhds (half_pos hδ))] with j hj
  obtain ⟨x, hx⟩ := hGrad j
  let v₀ : SobolevEuclideanZero 2 1 2 Ω := ⟨v, hvzero⟩
  have hP := SobolevEuclideanZero.norm_le_gradNorm (p := 2) ENNReal.ofNat_ne_top hQ hball
    (v₀ - U j x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow] at hP
  change ‖v - (U j x).val‖ ≤ P * gradNorm (v - (U j x).val) at hP
  refine ⟨x, ?_⟩
  change ‖u.val - (U j x).val‖ < δ
  have hclose : ‖u.val - v‖ < δ / 2 := by simpa only [dist_eq_norm] using huv
  have herror : ‖v - (U j x).val‖ < δ / 2 :=
    (hP.trans (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))).trans_lt hj
  exact (norm_sub_le_norm_sub_add_norm_sub u.val v (U j x).val).trans_lt (by linarith)

end
end ElmanSilvesterWathen.Chapter07
