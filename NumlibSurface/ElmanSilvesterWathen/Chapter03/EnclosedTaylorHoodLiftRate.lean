/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.RegularOpen
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularOutletTaylorHoodRate

/-!
# Elman, Silvester and Wathen, Chapter 3: Nonhomogeneous essential data in the enclosed Taylor–Hood estimate

This module accompanies Chapter 3 of [elman2014finite]. with prescribed velocity on the entire
boundary of a bounded connected planar Lipschitz domain. The physical fitted rectangular Galerkin
velocity uses the nodal lift of the specified trace, and the pressure uses the mean-zero gauge. The
gradient and pressure errors are of order two under the aspect bound.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)

set_option maxHeartbeats 12000000 in
-- Combine the gauged stability bound with interpolation of the nonhomogeneous trace.
/-- **Theorem 3.6** of [elman2014finite] with prescribed velocity on the
entire boundary of a bounded connected planar Lipschitz domain. The physical
fitted rectangular Galerkin velocity uses the nodal lift of the specified
trace, and the pressure uses the mean-zero gauge. The gradient and pressure
errors are of order two under the aspect bound. -/
theorem theorem_3_6_enclosed_nonhomogeneous_lipschitz
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hconnected : IsConnected (Ω : Set V)) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    letI := B.isFiniteMeasure_volume_restrict
    ∃ C > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ (u : Fin 2 → H[3,Ω]) (p : H[2,Ω])
        (wD : StokesBoundaryValues (B.σ.restrict univ)) (ℓ : StokesVelocity Ω →L[ℝ] ℝ),
      stokesBoundaryTrace Ω T univ (H3to1 (WithLp.toLp 2 u)) = wD →
      weakDeriv p 0 ∈ stokesMeanZeroPressure Ω →
      (∀ (v : stokesZeroBoundaryVelocity Ω) (q : stokesMeanZeroPressure Ω),
        stokesMixedForms Ω (H3to1 (WithLp.toLp 2 u), weakDeriv p 0) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ,
        (∀ a, fn (u a) =ᵐ[μ[Ω]] f a) ∧
        (∀ a, ContinuousOn (f a) (closure (Ω : Set V))) ∧
        (∀ a, (wD a : V → ℝ) =ᵐ[B.σ.restrict univ] f a) ∧
        let lift := stokesRectangleQ2VelocityInterpolant M f
        ∃! y : StokesDiscretePair Ω (stokesRectangleQ2ZeroBoundarySpace M)
            (stokesRectangleQ1MeanZero M),
          mixedStokesGalerkin Ω ℓ lift y.fst y.snd ∧
          stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) - (lift + y.fst.val)) +
            ‖weakDeriv p 0 - (y.snd : StokesPressure Ω)‖ ≤ C * M.meshSize ^ 2 *
              (Real.sqrt (∑ a : Fin 2, poissonTopDerivativeSq (u a)) +
                Real.sqrt (poissonHessianSq p)) := by
  let := B.isFiniteMeasure_volume_restrict
  obtain ⟨L, hL, G, hGnorm, hG⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain hLipschitz B.isBounded hconnected
  have hdiv (q : stokesMeanZeroPressure Ω) : ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) v := by
    let v := G q
    refine ⟨v, (G.le_opNorm q).trans (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg _)), ?_⟩
    change ‖q‖ ^ 2 ≤ ⟪(q : StokesPressure Ω), stokesDivergence Ω v⟫_ℝ
    have hv : stokesDivergence Ω v = (q : StokesPressure Ω) := congrArg Subtype.val (hG q)
    rw [hv]
    exact (real_inner_self_eq_norm_sq (q : StokesPressure Ω)).ge
  have hreg := hLipschitz.interior_closure_eq
  obtain ⟨β, hβ, hstab⟩ := stokesRectQ2Q1UniformInfSup_connected Ω B.isBounded hreg
    hconnected.isPreconnected hρ hL.le hdiv
  obtain ⟨r, hr, hΩ⟩ := B.isBounded.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hΩ
  obtain ⟨Cv, hCv, hvel⟩ := exists_stokesRectangleQ2VelocityInterpolation_gradNorm_le
  obtain ⟨Cp, hCp, hpres⟩ := exists_stokesRectangleQ1MeanZero_secondOrder_error_le
  let γ := stokesBStabilityConstant α β ‖stokesVelocityForm Ω‖
  have hγ : 0 < γ := stokesBStabilityConstant_pos hα hβ (norm_nonneg _)
  let K := max (Cv * ρ) Cp + 1
  have hK : 0 < K := by dsimp only [K]; linarith only [le_max_right (Cv * ρ) Cp, hCp]
  refine ⟨(1 + 2 / γ) * K, by positivity, ?_⟩
  intro I _ _ M S ha u p wD ℓ hw hp hweak
  let u₂ (a : Fin 2) : H[2,Ω] :=
    toLowerOrder ℝ (basisFun (Fin 2) ℝ).toBasis 2 Ω volume (by decide : 2 ≤ 3) (u a)
  have hin := M.triangulation.interiorEdgesSubset_of_regularOpen hreg
  have hno := poissonRectangle_noPinchedVertices_of_isLipschitzDomain M hLipschitz
  choose f hf hfc using fun a =>
    poissonRectangle_H2_exists_continuous_representative_of_noPinch M S hin hno (u₂ a)
  obtain ⟨g, hg, hgc⟩ :=
    poissonRectangle_H2_exists_continuous_representative_of_noPinch M S hin hno p
  let U := H3to1 (WithLp.toLp 2 u)
  have hwf (a : Fin 2) : (wD a : V → ℝ) =ᵐ[B.σ.restrict univ] f a := by
    have hwa : wD a = poissonBoundaryTrace T univ (U a) := by
      rw [← hw, stokesBoundaryTrace_apply]
    rw [hwa]
    exact (poissonBoundaryTrace_ae_eq T univ (U a)).trans
      (ae_restrict_of_ae (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top (U a) (f a) (hf a) (hfc a)))
  refine ⟨f, hf, hfc, hwf, ?_⟩
  let X := stokesRectangleQ2ZeroBoundarySpace M
  let Q := stokesRectangleQ1MeanZero M
  let lift := stokesRectangleQ2VelocityInterpolant M f
  let hX := stokesRectangleQ2ZeroBoundarySpace_le M
  let : FiniteDimensional ℝ Q := finiteDimensional_stokesRectangleQ1MeanZero M
  have hB : stokesBStability Ω X Q γ := lemma_3_2 Ω X Q hα hβ (norm_nonneg _)
    (fun a b => (stokesVelocityForm Ω).le_opNorm₂ a b)
    (fun v => hcoer v (hX v.property)) (hstab M S ha)
  obtain ⟨y, hy, hunique⟩ := mixedStokes_existsUnique_of_BStability Ω X Q ℓ lift hγ hB
  refine ⟨y, ⟨hy, ?_⟩, fun z hz => hunique z hz.1⟩
  obtain ⟨q, hq⟩ := hpres M p g hp hg hgc
  have hv := hvel M u f hf hfc ρ (zero_le_one.trans hρ) ha
  have happrox : stokesVelocityGradientNorm (U - lift) + ‖weakDeriv p 0 - (q : StokesPressure Ω)‖ ≤
      K * M.meshSize ^ 2 * (Real.sqrt (∑ a : Fin 2, poissonTopDerivativeSq (u a)) +
        Real.sqrt (poissonHessianSq p)) := by
    rw [mul_add]
    apply add_le_add
    · refine hv.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _))
        (Real.sqrt_nonneg _)
    · refine hq.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _))
        (Real.sqrt_nonneg _)
  have herror := stokesMixed_liftApproximation_gradNorm Ω hγ hB ℓ U lift (weakDeriv p 0)
    (fun v q => hweak ⟨v, hX v.property⟩ ⟨q, q.property.2⟩) y hy q
  exact herror.trans ((mul_le_mul_of_nonneg_left happrox (by positivity)).trans_eq (by ring))

end
end ElmanSilvesterWathen.Chapter03
