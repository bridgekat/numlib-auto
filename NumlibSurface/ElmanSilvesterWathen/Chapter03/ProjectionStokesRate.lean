/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ProjectionLinearRate
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ProjectionPressureApproximation

/-!
# Elman, Silvester and Wathen, Chapter 3: First-order convergence of the enclosed pressure-projected method

This module accompanies Chapter 3 of [elman2014finite]. The approximation and consistency part of
Theorem 3.14 for an enclosed fitted family with uniform stability and componentwise approximation
bounds.
-/

open MeasureTheory Module SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08
open scoped Chapter08

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "Pair" => StokesDiscretePair Ω

set_option synthInstance.maxHeartbeats 200000 in
-- The conforming embedding uses Sobolev and pressure subtype instances.
set_option maxHeartbeats 8500000 in
-- The estimates for the two gauged spaces share one isometric mixed embedding.
/-- The approximation and consistency part of Theorem 3.14 for an enclosed
fitted family with uniform stability and componentwise approximation bounds. -/
theorem theorem_3_14_enclosed_of_bStable
    {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n)) (R : ∀ n, PoissonRectangleSideRefinement (M n))
    (Xh : ℕ → Submodule ℝ U) [∀ n, FiniteDimensional ℝ (Xh n)] (hX : ∀ n, Xh n ≤ X)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ n (z : Pair (Xh n) (stokesRectangleQ1MeanZero (M n))),
      γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω (Xh n) (stokesRectangleQ1MeanZero (M n)) -
        stokesRectanglePressureProjectionPenalty (M n) (Xh n) (stokesRectangleQ1MeanZero (M n))) z‖)
    (u : Fin 2 → SobolevEuclidean 2 2 2 Ω) (p : SobolevEuclidean 2 1 2 Ω)
    (hu : stokesVelocityOfH2 Ω u ∈ X) (hp : weakDeriv p 0 ∈ Q)
    (f : Fin 2 → V → ℝ)
    (hI : ∀ n, stokesRectangleQ1VelocityInterpolant (M n) f ∈ Xh n)
    {Cv : ℝ} (hCv : 0 < Cv)
    (hvApprox : ∀ n, ‖stokesVelocityOfH2 Ω u - stokesRectangleQ1VelocityInterpolant (M n) f‖ ≤
      Cv * (M n).meshSize * Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a)))
    {Cp : ℝ} (hpApprox : ∀ n, ∃ qI : stokesRectangleQ1MeanZero (M n),
      ‖weakDeriv p 0 - (qI : P)‖ ≤ Cp * (M n).meshSize * gradNorm p)
    (ℓ : U →L[ℝ] ℝ)
    (hweak : ∀ (v : X) (q : Q),
      stokesMixedForms Ω (stokesVelocityOfH2 Ω u, weakDeriv p 0) (v, q) = ℓ v) :
    ∃ C > 0, ∀ n, ∃ y : Pair (Xh n) (stokesRectangleQ1MeanZero (M n)),
      (∀ z : Pair (Xh n) (stokesRectangleQ1MeanZero (M n)),
        stabilizedStokesMixedForm Ω (stokesRectanglePressureProjectionForm (M n))
          (y.fst, y.snd) (z.fst, z.snd) = ℓ z.fst) ∧
      stokesVelocityGradientNorm (stokesVelocityOfH2 Ω u - y.fst.val) +
        ‖weakDeriv p 0 - (y.snd : P)‖ ≤ C * (M n).meshSize *
          (Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a)) + gradNorm p) := by
  obtain ⟨C0, hC0, h0⟩ := piecewiseConstantPressureApproximation
  let A := stokesDiscreteMixedForm Ω X Q
  let K := 1 + (‖A‖ + 1) / γ
  let G := max Cv Cp
  let H := Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a))
  let q := weakDeriv p 0
  let x : Pair X Q := WithLp.toLp 1 (⟨stokesVelocityOfH2 Ω u, hu⟩, ⟨q, hp⟩)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hG : 0 < G := hCv.trans_le (le_max_left _ _)
  refine ⟨K * G + C0 / γ, by positivity, fun n => ?_⟩
  let Qh := stokesRectangleQ1MeanZero (M n)
  let i := stokesConformingPair Ω (hX n) (show Qh ≤ Q from inf_le_right)
  obtain ⟨y, hy, he, _⟩ := existsUnique_stokesRectangleProjection_linear_error (M n) (hX n)
    hγ (hB n) x
  obtain ⟨qI, hqI⟩ := hpApprox n
  let w : Pair (Xh n) Qh := WithLp.toLp 1 (⟨stokesRectangleQ1VelocityInterpolant (M n) f, hI n⟩, qI)
  have hw : ‖i w - x‖ ≤ G * (M n).meshSize * (H + gradNorm p) := by
    have hvI := hvApprox n
    have hmesh : 0 ≤ (M n).meshSize := by
      obtain ⟨j⟩ := (inferInstance : Nonempty (I n))
      exact (((M n).cells j).width_pos.le.trans (le_max_left _ _)).trans ((M n).size_le_meshSize j)
    rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]
    change ‖stokesRectangleQ1VelocityInterpolant (M n) f - stokesVelocityOfH2 Ω u‖ +
      ‖(qI : P) - q‖ ≤ _
    rw [norm_sub_rev (stokesRectangleQ1VelocityInterpolant (M n) f), norm_sub_rev (qI : P), mul_add]
    refine add_le_add (hvI.trans ?_) (hqI.trans ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hmesh)
        (Real.sqrt_nonneg _)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hmesh)
        (gradNorm_nonneg p)
  have herr := (he w).trans (add_le_add (mul_le_mul_of_nonneg_left hw hK.le)
    (div_le_div_of_nonneg_right (h0 (M n) (R n) p) hγ.le))
  rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd] at herr
  change ‖(y.fst : U) - stokesVelocityOfH2 Ω u‖ + ‖(y.snd : P) - q‖ ≤ _ at herr
  rw [norm_sub_rev (y.fst : U), norm_sub_rev (y.snd : P)] at herr
  refine ⟨y, ?_, (add_le_add (stokesVelocityGradientNorm_le _) le_rfl).trans (herr.trans ?_)⟩
  · intro z
    rw [stabilizedStokesMixedForm_apply]
    exact (hy z).trans (hweak (Submodule.inclusion (hX n) z.fst)
      (Submodule.inclusion (show Qh ≤ Q from inf_le_right) z.snd))
  · have hh' : 0 ≤ (M n).meshSize := by
      obtain ⟨j⟩ := (inferInstance : Nonempty (I n))
      exact (((M n).cells j).width_pos.le.trans (le_max_left _ _)).trans ((M n).size_le_meshSize j)
    have hterm : (C0 * (M n).meshSize * gradNorm p) / γ ≤
        ((C0 / γ) * (M n).meshSize) * (H + gradNorm p) := calc
      _ = ((C0 / γ) * (M n).meshSize) * gradNorm p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (by positivity)
    refine (add_le_add le_rfl hterm).trans_eq ?_
    ring

set_option synthInstance.maxHeartbeats 200000 in
-- The projection stability estimate and the rate use the same gauged spaces.
set_option maxHeartbeats 10000000 in
-- The estimates for the two gauged spaces share one isometric mixed embedding.
/-- The pressure-projected method of **Theorem 3.14** has the physical
first-order error estimate on a uniform rectangular family whose vertex
patches are side connected, on a domain admitting H¹ extension. -/
theorem theorem_3_14_enclosed
    {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n)) (R : ∀ n, PoissonRectangleSideRefinement (M n))
    (Xh : ℕ → Submodule ℝ U) [∀ n, FiniteDimensional ℝ (Xh n)] (hX : ∀ n, Xh n ≤ X)
    {B : BoundaryData Ω} (tr : B.TraceFamily)
    (hmem : ∀ n (v : U),
      (∀ a, v a ∈ (M n).q1TestSpace tr (poissonRectangleDirichletSides (M n) (R n))) → v ∈ Xh n)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    (hh : ∀ n, (M n).meshSize ≤ 1) (hs : ∀ n i, ((M n).cells i).size = (M n).meshSize)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r)
    (hdiv : ∀ p : Q, ∃ u : X, ‖u‖ ≤ L * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : P) u)
    (u : Fin 2 → SobolevEuclidean 2 2 2 Ω) (p : SobolevEuclidean 2 1 2 Ω)
    (hu : stokesVelocityOfH2 Ω u ∈ X) (hp : weakDeriv p 0 ∈ Q)
    (f : Fin 2 → V → ℝ)
    (hf : ∀ k, fn (u k) =ᵐ[volume.restrict (Ω : Set V)] f k)
    (hcont : ∀ k, ContinuousOn (f k) (closure (Ω : Set V)))
    (hI : ∀ n, stokesRectangleQ1VelocityInterpolant (M n) f ∈ Xh n)
    (hExt : HasSobolevExtensionOn (⊤ : Submodule ℝ (SobolevEuclidean 2 1 2 Ω)))
    (hpatch : ∀ n, PoissonRectangleAveragingVertexConnectivity (M n) (R n))
    (ℓ : U →L[ℝ] ℝ)
    (hweak : ∀ (v : X) (q : Q),
      stokesMixedForms Ω (stokesVelocityOfH2 Ω u, weakDeriv p 0) (v, q) = ℓ v) :
    ∃ C > 0, ∀ n, ∃ y : Pair (Xh n) (stokesRectangleQ1MeanZero (M n)),
      (∀ z : Pair (Xh n) (stokesRectangleQ1MeanZero (M n)),
        stabilizedStokesMixedForm Ω (stokesRectanglePressureProjectionForm (M n))
          (y.fst, y.snd) (z.fst, z.snd) = ℓ z.fst) ∧
      stokesVelocityGradientNorm (stokesVelocityOfH2 Ω u - y.fst.val) +
        ‖weakDeriv p 0 - (y.snd : P)‖ ≤ C * (M n).meshSize *
          (Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a)) + gradNorm p) := by
  obtain ⟨γ, hγ, hB⟩ := exists_stokesRectangleQ1Projection_bStable M R Xh hX tr hmem hρ ha hh hs
    hL hr hΩ hdiv
  obtain ⟨Cv, hCv, hV⟩ := exists_stokesRectangleQ1VelocityInterpolant_error_le
  obtain ⟨Cp, _, hP⟩ := exists_stokesRectangleQ1MeanZero_error_le
  exact theorem_3_14_enclosed_of_bStable M R Xh hX hγ hB u p hu hp f hI
    (mul_pos hCv (zero_lt_one.trans_le hρ)) (fun n => hV (M n) u f hf hcont ρ hρ (hh n) (ha n))
    (fun n => hP hExt (M n) (R n) (hpatch n) hρ (ha n) p hp) ℓ hweak

end
end ElmanSilvesterWathen.Chapter03
