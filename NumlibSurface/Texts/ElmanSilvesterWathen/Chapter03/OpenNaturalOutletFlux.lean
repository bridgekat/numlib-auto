/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.SmoothNaturalOutletFlux
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesNaturalBoundaryFlux

/-!
# Elman, Silvester and Wathen, Chapter 3: Fitted outlet lifts on an exposed natural boundary region

This module accompanies Chapter 3 of [elman2014finite]. A positive-measure open region meeting only
the natural boundary supplies a smooth ambient velocity with strictly positive total flux.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)

set_option maxHeartbeats 3400000 in
-- The signed smooth test pairs with the same physical normal before and after taking traces.
/-- A positive-measure open region meeting only the natural boundary
supplies a smooth ambient velocity with strictly positive total flux. -/
theorem exists_stokesSmoothNaturalOutletFlux_of_open
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    {Γ O : Set V} (hO : IsOpen O) (hΓO : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hmeasure : B.σ O ≠ 0) :
    ∃ (u : Fin 2 → SobolevEuclidean 2 3 2 Ω) (f : Fin 2 → V → ℝ),
      (∀ i, fn (u i) =ᵐ[volume.restrict (Ω : Set V)] f i) ∧
      (∀ i, ContinuousOn (f i) (closure (Ω : Set V))) ∧
      (∀ i, EqOn (f i) 0 (frontier (Ω : Set V) ∩ Γ)) ∧
      (∀ i, ∀ x ∉ O, f i x = 0) ∧
      0 < stokesBoundaryFlux Ω B T (H3to1 (WithLp.toLp 2 u)) := by
  obtain ⟨k, g, hgs, hgO, hginter⟩ :=
    exists_smooth_normal_pairing_ne_zero (B := B) hO hmeasure
  have hgzero (x : V) (hx : x ∉ O) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hs => hx (hgO hs)
  let J := ∫ x, B.ν x k * g x ∂B.σ
  have hJ : J ≠ 0 := by
    have he : (∫ x in O, B.ν x k * g x ∂B.σ) = J := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [hgzero x hx, mul_zero]
    exact he ▸ hginter
  let g₀ : V → ℝ := if 0 < J then g else -g
  have hg₀ : ContDiff ℝ ∞ g₀ := by
    by_cases hJ' : 0 < J
    · simpa only [g₀, ite_eq_left hJ'] using hgs
    · change ContDiff ℝ ∞ (if 0 < J then g else -g)
      rw [ite_eq_right hJ']
      exact hgs.neg
  have hg₀zero (x : V) (hx : x ∉ O) : g₀ x = 0 := by
    by_cases hJ' : 0 < J <;> simp [g₀, hJ', hgzero x hx]
  have hg₀pos : 0 < ∫ x, B.ν x k * g₀ x ∂B.σ := by
    by_cases hJ' : 0 < J
    · simpa only [g₀, ite_eq_left hJ'] using hJ'
    · simp only [g₀, ite_eq_right hJ', Pi.neg_apply, mul_neg, integral_neg]
      change 0 < -J
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hJ') hJ)
  let f : Fin 2 → V → ℝ := Pi.single k g₀
  have hsm (i : Fin 2) : ContDiff ℝ ∞ (f i) := by
    by_cases hi : i = k
    · subst i
      simpa [f] using hg₀
    · have he : f i = (0 : V → ℝ) := by simp [f, Pi.single_eq_of_ne hi]
      rw [he]
      change ContDiff ℝ ∞ (fun _ : V => (0 : ℝ))
      exact contDiff_const
  have hfO (i : Fin 2) (x : V) (hx : x ∉ O) : f i x = 0 := by
    by_cases hi : i = k
    · subst i
      simpa [f] using hg₀zero x hx
    · simp [f, Pi.single_eq_of_ne hi]
  choose u hu using fun i => SobolevEuclidean.exists_fn_ae_eq_of_contDiff
    (k := 3) (p := 2) B.isBounded (hsm i)
  have hf (i : Fin 2) : ContinuousOn (f i) (closure (Ω : Set V)) :=
    (hsm i).continuous.continuousOn
  refine ⟨u, f, hu, hf, ?_, hfO, ?_⟩
  · intro i x hx
    exact hfO i x fun h => (hΓO ⟨hx.1, h⟩) hx.2
  · let W := H3to1 (WithLp.toLp 2 u)
    have hp (i : Fin 2) : (∫ x, T.traceL 2 ENNReal.ofNat_ne_top (W i) x * B.ν x i ∂B.σ) =
        ∫ x, f i x * B.ν x i ∂B.σ :=
      integral_congr_ae ((T.traceL_ae_eq 2 ENNReal.ofNat_ne_top (W i) (f i)
        (hu i) (hf i)).mul EventuallyEq.rfl)
    change 0 < ∑ i, ∫ x, T.traceL 2 ENNReal.ofNat_ne_top (W i) x * B.ν x i ∂B.σ
    simp_rw [hp]
    rw [Finset.sum_eq_single k]
    · simpa only [f, Pi.single_eq_same, mul_comm] using hg₀pos
    · intro j _ hj
      simp [f, Pi.single_eq_of_ne hj]
    · simp

set_option maxHeartbeats 4900000 in
-- Interpolate the compactly supported physical flux test on the exact fitted sides.
/-- A positive-measure open natural region on a bounded connected
Lipschitz domain yields a full-pressure inf–sup bound for fitted
rectangular Taylor–Hood. The domain and patch are fixed while the
aspect-bounded meshes refine. -/
theorem stokesRectQ2Q1MixedUniformInfSup_of_openNaturalOutlet
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {Γ : Set V} (hΓ : MeasurableSet Γ) (hessential : B.σ Γ ≠ 0)
    {O : Set V} (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hmeasure : B.σ O ≠ 0)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ ε > 0, ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ p : stokesRectangleQ1PressureSpace M,
        β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp
          (stokesRectangleQ2MixedTestSpace M T Γ).subtypeL‖ := by
  obtain ⟨u, f, hrep, hfc, hzero, _, hflux⟩ :=
    exists_stokesSmoothNaturalOutletFlux_of_open T hO hnatural hmeasure
  have htrace := stokesVelocityOfH3_trace_eq_zero_of_eqOn T hΓ u f hrep hfc hzero
  exact stokesRectQ2Q1MixedUniformInfSup_of_smoothField T hLipschitz hconn hreg
    hΓ hessential hρ u f hrep hfc hzero htrace hflux

set_option maxHeartbeats 4200000 in
-- The first-order lifted boundary interpolation uses the same smooth test.
/-- An exposed physical natural region yields a uniformly bounded
bilinear fitted velocity lift with strictly positive flux. -/
theorem stokesQ1_exists_uniform_fluxLift_of_openNaturalOutlet
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    {Γ : Set V} (hΓ : MeasurableSet Γ)
    {O : Set V} (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hmeasure : B.σ O ≠ 0)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ K ≥ 0, ∃ δ > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∃ w : stokesRectangleQ1MixedTestSpace M T Γ,
        ‖w‖ ≤ K ∧ δ ≤ stokesBoundaryFlux Ω B T (w : StokesVelocity Ω) := by
  obtain ⟨u, f, hrep, hfc, hzero, _, hflux⟩ :=
    exists_stokesSmoothNaturalOutletFlux_of_open T hO hnatural hmeasure
  let u₂ (i : Fin 2) : SobolevEuclidean 2 2 2 Ω :=
    toLowerOrder ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 Ω volume
      (by decide : 2 ≤ 3) (u i)
  exact stokesQ1_exists_uniform_fluxLift_of_smoothField T hΓ hρ u₂ f hrep hfc hzero hflux

end

end ElmanSilvesterWathen.Chapter03
