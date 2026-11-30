/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Galerkin.Stabilized.StabilizedGalerkin
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinForms
import NumlibSurface.ElmanSilvesterWathen.Chapter08.RectangularQ2Q1Approximation

/-!
# Elman, Silvester and Wathen, Chapter 3: The enclosed rectangular Taylor–Hood a priori estimate

This module accompanies Chapter 3 of [elman2014finite]. for homogeneous enclosed flow, given a
positive uniform pressure inf–sup constant. The conforming physical Taylor–Hood solution exists
uniquely, and its error is second order in the velocity gradient and the mean-zero pressure.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)

set_option maxHeartbeats 9500000 in
-- Transport the Galerkin form between two mixed products with separate component subtypes.
set_option synthInstance.maxHeartbeats 260000 in
-- The mixed product carries the sum norm while the two components carry Hilbert norms.
/-- **Theorem 3.6** of [elman2014finite] for homogeneous enclosed
flow, given a positive uniform pressure inf–sup constant. The conforming
physical Taylor–Hood solution exists uniquely, and its error is second
order in the velocity gradient and the mean-zero pressure. -/
theorem theorem_3_6_enclosed_of_infSup
    {Ω : Opens V} [IsFiniteMeasure μ[Ω]]
    {r : ℝ} (hr : 0 ≤ r) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r)
    {ρ β : ℝ} (hρ : 1 ≤ ρ) (hβ : 0 < β) :
    ∃ C > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) →
      frontier (Ω : Set V) ⊆ M.essentialSides (poissonRectangleDirichletSides M R) →
      (∀ q : stokesRectangleQ1MeanZero M, β * ‖q‖ ≤
        ‖(stokesPressureForm Ω (q : StokesPressure Ω)).comp
          (stokesRectangleQ2ZeroBoundarySpace M).subtypeL‖) →
      ∀ (u : Fin 2 → H[3,Ω]) (p : H[2,Ω])
        (f : Fin 2 → V → ℝ) (g : V → ℝ),
      H3to1 (WithLp.toLp 2 u) ∈ stokesZeroBoundaryVelocity Ω →
      weakDeriv p 0 ∈ stokesMeanZeroPressure Ω →
      (∀ a, fn (u a) =ᵐ[μ[Ω]] f a) → fn p =ᵐ[μ[Ω]] g →
      (∀ a, ContinuousOn (f a) (closure (Ω : Set V))) →
      ContinuousOn g (closure (Ω : Set V)) →
      (∀ a, EqOn (f a) 0 (frontier (Ω : Set V))) →
      ∀ ℓ : StokesVelocity Ω →L[ℝ] ℝ,
      (∀ (v : stokesZeroBoundaryVelocity Ω) (q : stokesMeanZeroPressure Ω),
        stokesMixedForms Ω (H3to1 (WithLp.toLp 2 u), weakDeriv p 0) (v, q) = ℓ v) →
      ∃! y : StokesDiscretePair Ω (stokesRectangleQ2ZeroBoundarySpace M)
          (stokesRectangleQ1MeanZero M),
        (∀ z : StokesDiscretePair Ω (stokesRectangleQ2ZeroBoundarySpace M)
            (stokesRectangleQ1MeanZero M),
          stokesMixedForms Ω (y.fst, y.snd) (z.fst, z.snd) = ℓ z.fst) ∧
        stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) - y.fst.val) +
          ‖weakDeriv p 0 - (y.snd : StokesPressure Ω)‖ ≤ C * M.meshSize ^ 2 *
            (Real.sqrt (∑ a : Fin 2, poissonTopDerivativeSq (u a)) +
              Real.sqrt (poissonHessianSq p)) := by
  let X := stokesZeroBoundaryVelocity Ω
  let Q := stokesMeanZeroPressure Ω
  let A := stokesDiscreteMixedForm Ω X Q
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr hΩ
  obtain ⟨Cv, hCv, hv⟩ := exists_stokesRectangleQ2Velocity_secondOrder_infDist_le
  obtain ⟨Cp, hCp, hp⟩ := exists_stokesRectangleQ1MeanZero_secondOrder_error_le
  let γ := stokesBStabilityConstant α β ‖stokesVelocityForm Ω‖
  have hγ : 0 < γ := stokesBStabilityConstant_pos hα hβ (norm_nonneg _)
  let S := max (Cv * ρ / Real.sqrt α) Cp + 1
  have hS : 0 < S := by dsimp [S]; linarith [le_max_right (Cv * ρ / Real.sqrt α) Cp]
  let K := 1 + ‖A‖ / γ
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K * S, mul_pos hK hS, ?_⟩
  intro I _ _ M R ha hcover hdiv u p f g hu₀ hp₀ hf hg hfc hgc hf₀ ℓ hweak
  let Xh := stokesRectangleQ2ZeroBoundarySpace M
  let Qh := stokesRectangleQ1MeanZero M
  let Y := StokesDiscretePair Ω Xh Qh
  let hX := stokesRectangleQ2ZeroBoundarySpace_le M
  let hQ : Qh ≤ Q := inf_le_right
  let i := stokesConformingPair Ω hX hQ
  let x : StokesDiscretePair Ω X Q :=
    WithLp.toLp 1 (⟨H3to1 (WithLp.toLp 2 u), hu₀⟩, ⟨weakDeriv p 0, hp₀⟩)
  let : FiniteDimensional ℝ Qh := finiteDimensional_stokesRectangleQ1MeanZero M
  let : FiniteDimensional ℝ Y := (WithLp.linearEquiv 1 ℝ (Xh × Qh)).symm.finiteDimensional
  have hB : stokesBStability Ω Xh Qh γ :=
    lemma_3_2 Ω Xh Qh hα hβ (norm_nonneg _)
      (fun v w => (stokesVelocityForm Ω).le_opNorm₂ v w)
      (fun v => hcoer v (hX v.property)) hdiv
  have hA : A.bilinearComp i.toContinuousLinearMap i.toContinuousLinearMap =
      stokesDiscreteMixedForm Ω Xh Qh := by
    ext y z
    rfl
  obtain ⟨y, hy, herr, hyunique⟩ :=
    NonlinearGalerkin.existsUnique_stabilized_linearGalerkin_isometric i A 0
      (LinearMap.range i.toLinearMap) le_rfl (fun _ => zero_apply _) hγ
      (fun z => by rw [sub_zero, hA]; exact hB z) x
  have hrow (z : Y) : A x (i z) = ℓ z.fst :=
    hweak (Submodule.inclusion hX z.fst) (Submodule.inclusion hQ z.snd)
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · intro z
    rw [← stokesDiscreteMixedForm_apply Ω Xh Qh, ← hA]
    change A (i y) (i z) = ℓ z.fst
    simpa only [zero_apply, sub_zero, hrow] using hy z
  · have hdist := stokesConformingPair_infDist Ω hX hQ x
    change Metric.infDist x (LinearMap.range i.toLinearMap : Set _) =
      Metric.infDist x.fst (Set.range (Submodule.inclusion hX)) +
        Metric.infDist x.snd (Set.range (Submodule.inclusion hQ)) at hdist
    have hvel := hv M R hcover hα (fun v => hcoer v v.property)
      u hu₀ f hf hfc hf₀ ρ (zero_le_one.trans hρ) ha
    obtain ⟨q, hq⟩ := hp M p g hp₀ hg hgc
    have hpDist : Metric.infDist x.snd (Set.range (Submodule.inclusion hQ)) ≤
        Cp * M.meshSize ^ 2 * Real.sqrt (poissonHessianSq p) := by
      have hqMem : Submodule.inclusion hQ q ∈ Set.range (Submodule.inclusion hQ) := ⟨q, rfl⟩
      refine (Metric.infDist_le_dist_of_mem hqMem).trans ?_
      rw [dist_eq_norm]
      exact hq
    have hDist : Metric.infDist x (LinearMap.range i.toLinearMap : Set _) ≤
        S * M.meshSize ^ 2 * (Real.sqrt (∑ a : Fin 2, poissonTopDerivativeSq (u a)) +
          Real.sqrt (poissonHessianSq p)) := by
      rw [hdist]
      refine (add_le_add hvel hpDist).trans ?_
      rw [mul_add]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _))
          (Real.sqrt_nonneg _)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _))
          (Real.sqrt_nonneg _)
    refine (add_le_add (stokesVelocityGradientNorm_le _) le_rfl).trans ?_
    rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd] at herr
    change ‖(y.fst : StokesVelocity Ω) - H3to1 (WithLp.toLp 2 u)‖ +
      ‖(y.snd : StokesPressure Ω) - weakDeriv p 0‖ ≤ K * _ at herr
    rw [norm_sub_rev (H3to1 (WithLp.toLp 2 u)), norm_sub_rev (weakDeriv p 0)]
    simpa only [mul_assoc] using herr.trans (mul_le_mul_of_nonneg_left hDist hK.le)
  · intro w hw
    apply hyunique w
    intro z
    simp only [zero_apply, sub_zero, hrow]
    change ((A.bilinearComp i.toContinuousLinearMap i.toContinuousLinearMap) w) z = _
    rw [hA, stokesDiscreteMixedForm_apply]
    exact hw.1 z

end
end ElmanSilvesterWathen.Chapter03
