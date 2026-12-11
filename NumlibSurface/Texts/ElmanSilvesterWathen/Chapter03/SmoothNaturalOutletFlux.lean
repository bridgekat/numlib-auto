/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1RectangularOutletFlux

/-!
# Elman, Silvester and Wathen, Chapter 3: A smooth fixed flux lift on a local natural boundary patch

This module accompanies Chapter 3 of [elman2014finite]. A natural boundary ball with a uniformly
outward coordinate and a positive-measure inner ball supplies a smooth flux lift. The assumptions
are local to the outlet, so the surrounding domain can have other boundary components and corners.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)

set_option maxHeartbeats 4400000 in
-- An outward component positive on a fixed ball controls a smooth physical flux test.
/-- A natural boundary ball with a uniformly outward coordinate and a
positive-measure inner ball supplies a smooth flux lift. The assumptions
are local to the outlet, so the surrounding domain can have other
boundary components and corners. -/
theorem exists_stokesSmoothNaturalOutletFlux
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    {Γ : Set V} (x₀ : V) {r : ℝ} (hr : 0 < r)
    (hΓ : frontier (Ω : Set V) ∩ Metric.ball x₀ r ⊆ Γᶜ)
    (hmeasure : 0 < B.σ (Metric.ball x₀ (r / 2)))
    (k : Fin 2) (s : ℝ) {η : ℝ} (hη : 0 < η)
    (hnormal : ∀ᵐ x ∂B.σ.restrict (Metric.ball x₀ r), η ≤ s * B.ν x k) :
    ∃ (u : Fin 2 → SobolevEuclidean 2 3 2 Ω) (f : Fin 2 → V → ℝ),
      (∀ i, fn (u i) =ᵐ[volume.restrict (Ω : Set V)] f i) ∧
      (∀ i, ContDiff ℝ ∞ (f i)) ∧
      (∀ i, EqOn (f i) 0 (frontier (Ω : Set V) ∩ Γ)) ∧
      0 < stokesBoundaryFlux Ω B T (H3to1 (WithLp.toLp 2 u)) := by
  let χ : ContDiffBump x₀ := ⟨r / 2, r, by positivity, by linarith⟩
  let f₀ (x : V) : ℝ := s * χ x
  have hf₀ : ContDiff ℝ ∞ f₀ := contDiff_const.mul χ.contDiff
  obtain ⟨u₀, hu₀⟩ := SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 3) (p := 2)
    B.isBounded hf₀
  let u : Fin 2 → SobolevEuclidean 2 3 2 Ω := Pi.single k u₀
  let f : Fin 2 → V → ℝ := Pi.single k f₀
  have hf (i : Fin 2) : fn (u i) =ᵐ[volume.restrict (Ω : Set V)] f i := by
    by_cases hi : i = k
    · subst i
      simpa [u, f] using hu₀
    · simp [u, f, Pi.single_eq_of_ne hi, SobolevMultiIndex.fn_zero]
  have hsm (i : Fin 2) : ContDiff ℝ ∞ (f i) := by
    by_cases hi : i = k
    · subst i
      simpa [f] using hf₀
    · have he : f i = (0 : V → ℝ) := by simp [f, Pi.single_eq_of_ne hi]
      rw [he]
      change ContDiff ℝ ∞ (fun _ : V => (0 : ℝ))
      exact contDiff_const
  have hχ (x : V) (hx : x ∉ Metric.ball x₀ r) : χ x = 0 := by
    have hnot : x ∉ Function.support (χ : V → ℝ) := by
      rw [χ.support_eq]
      exact hx
    exact Function.notMem_support.mp hnot
  refine ⟨u, f, hf, hsm, ?_, ?_⟩
  · intro i x hx
    have hx' : x ∉ Metric.ball x₀ r := fun hx' => (hΓ ⟨hx.1, hx'⟩) hx.2
    by_cases hi : i = k
    · subst i
      simp [f, f₀, hχ x hx']
    · simp [f, Pi.single_eq_of_ne hi]
  · let U := H3to1 (WithLp.toLp 2 u)
    let q (i : Fin 2) := T.traceL 2 ENNReal.ofNat_ne_top (U i)
    have htr (i : Fin 2) : (q i : V → ℝ) =ᵐ[B.σ] f i :=
      T.traceL_ae_eq 2 ENNReal.ofNat_ne_top (U i) (f i) (hf i) (hsm i).continuous.continuousOn
    have he (i : Fin 2) : (∫ x, q i x * B.ν x i ∂B.σ) = ∫ x, f i x * B.ν x i ∂B.σ :=
      integral_congr_ae ((htr i).mul EventuallyEq.rfl)
    change 0 < ∑ i, ∫ x, q i x * B.ν x i ∂B.σ
    simp_rw [he]
    rw [Finset.sum_eq_single k]
    · simp only [f, Pi.single_eq_same]
      let g (x : V) := f₀ x * B.ν x k
      change 0 < ∫ x, g x ∂B.σ
      have htrk : (q k : V → ℝ) =ᵐ[B.σ] f₀ := by
        simpa only [f, Pi.single_eq_same] using htr k
      have hg : Integrable g B.σ :=
        (B.integrable_mul_ν_apply ((Lp.memLp (q k)).integrable (by norm_num)) k).congr
          (htrk.mul EventuallyEq.rfl)
      have hn : ∀ᵐ x ∂B.σ, x ∈ Metric.ball x₀ r → η ≤ s * B.ν x k :=
        (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hnormal
      have hg₀ : 0 ≤ᵐ[B.σ] g := by
        filter_upwards [hn] with x hx
        by_cases hb : x ∈ Metric.ball x₀ r
        · change 0 ≤ s * χ x * B.ν x k
          rw [mul_right_comm]
          exact mul_nonneg (hη.le.trans (hx hb)) χ.nonneg
        · simp [g, f₀, hχ x hb]
      apply (integral_pos_iff_support_of_nonneg_ae hg₀ hg).2
      apply hmeasure.trans_le
      apply measure_mono_ae
      filter_upwards [hn] with x hx hxsmall
      have hb : x ∈ Metric.ball x₀ r :=
        Metric.ball_subset_ball (show r / 2 ≤ r by linarith) hxsmall
      have hχone : χ x = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hxsmall)
      change g x ≠ 0
      exact (show 0 < g x by simpa [g, f₀, hχone] using hη.trans_le (hx hb)).ne'
    · intro i _ hi
      simp [f, Pi.single_eq_of_ne hi]
    · simp

set_option maxHeartbeats 2500000 in
-- Restrict the physical Sobolev trace of each continuous component to the essential part.
/-- Continuous representatives vanishing on the essential frontier give
a homogeneous essential trace for the corresponding Sobolev velocity. -/
theorem stokesVelocityOfH3_trace_eq_zero_of_eqOn
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    {Γ : Set V} (hΓ : MeasurableSet Γ)
    (u : Fin 2 → SobolevEuclidean 2 3 2 Ω) (f : Fin 2 → V → ℝ)
    (hrep : ∀ i, fn (u i) =ᵐ[volume.restrict (Ω : Set V)] f i)
    (hfc : ∀ i, ContinuousOn (f i) (closure (Ω : Set V)))
    (hzero : ∀ i, EqOn (f i) 0 (frontier (Ω : Set V) ∩ Γ)) :
    H3to1 (WithLp.toLp 2 u) ∈ (stokesBoundaryTrace Ω T Γ).ker := by
  change stokesBoundaryTrace Ω T Γ (H3to1 (WithLp.toLp 2 u)) = 0
  apply PiLp.ext
  intro i
  rw [stokesBoundaryTrace_apply, PiLp.zero_apply]
  apply Lp.ext
  have he := poissonBoundaryTrace_ae_eq T Γ ((H3to1 (WithLp.toLp 2 u)) i)
  have htr := T.traceL_ae_eq 2 ENNReal.ofNat_ne_top
    ((H3to1 (WithLp.toLp 2 u)) i) (f i) (hrep i) (hfc i)
  have htrΓ : (T.traceL 2 ENNReal.ofNat_ne_top ((H3to1 (WithLp.toLp 2 u)) i) : V → ℝ)
      =ᵐ[B.σ.restrict Γ] f i := ae_restrict_of_ae htr
  refine he.trans (htrΓ.trans ?_)
  filter_upwards [ae_restrict_of_ae B.ae_mem_frontier, ae_restrict_mem hΓ,
    Lp.coeFn_zero ℝ 2 (B.σ.restrict Γ)] with x hx hxΓ hx₀
  exact (hzero i ⟨hx, hxΓ⟩).trans hx₀.symm

set_option maxHeartbeats 4900000 in
-- Interpolate the compactly supported physical flux test on the exact fitted sides.
/-- A positive-measure outward natural patch on a bounded connected
Lipschitz domain yields a full-pressure inf–sup bound for fitted
rectangular Taylor–Hood. The domain and patch are fixed while the
aspect-bounded meshes refine. -/
theorem stokesRectQ2Q1MixedUniformInfSup_of_naturalOutletPatch
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {Γ : Set V} (hΓ : MeasurableSet Γ) (hessential : B.σ Γ ≠ 0)
    (x₀ : V) {r : ℝ} (hr : 0 < r)
    (hnatural : frontier (Ω : Set V) ∩ Metric.ball x₀ r ⊆ Γᶜ)
    (hmeasure : 0 < B.σ (Metric.ball x₀ (r / 2)))
    (k : Fin 2) (s : ℝ) {η : ℝ} (hη : 0 < η)
    (hnormal : ∀ᵐ x ∂B.σ.restrict (Metric.ball x₀ r), η ≤ s * B.ν x k)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ ε > 0, ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ p : stokesRectangleQ1PressureSpace M,
        β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp
          (stokesRectangleQ2MixedTestSpace M T Γ).subtypeL‖ := by
  obtain ⟨u, f, hrep, hsm, hzero, hflux⟩ :=
    exists_stokesSmoothNaturalOutletFlux T x₀ hr hnatural hmeasure k s hη hnormal
  have hfc (i : Fin 2) : ContinuousOn (f i) (closure (Ω : Set V)) :=
    (hsm i).continuous.continuousOn
  have htrace := stokesVelocityOfH3_trace_eq_zero_of_eqOn T hΓ u f hrep hfc hzero
  exact stokesRectQ2Q1MixedUniformInfSup_of_smoothField T hLipschitz hconn hreg
    hΓ hessential hρ u f hrep hfc hzero htrace hflux

set_option maxHeartbeats 4200000 in
-- The first-order lifted boundary interpolation uses the same smooth test.
/-- The same local physical outlet patch yields a uniformly bounded
bilinear fitted velocity lift with strictly positive flux. -/
theorem stokesQ1_exists_uniform_fluxLift_of_naturalOutletPatch
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    {Γ : Set V} (hΓ : MeasurableSet Γ)
    (x₀ : V) {r : ℝ} (hr : 0 < r)
    (hnatural : frontier (Ω : Set V) ∩ Metric.ball x₀ r ⊆ Γᶜ)
    (hmeasure : 0 < B.σ (Metric.ball x₀ (r / 2)))
    (k : Fin 2) (s : ℝ) {η : ℝ} (hη : 0 < η)
    (hnormal : ∀ᵐ x ∂B.σ.restrict (Metric.ball x₀ r), η ≤ s * B.ν x k)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ K ≥ 0, ∃ δ > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∃ w : stokesRectangleQ1MixedTestSpace M T Γ,
        ‖w‖ ≤ K ∧ δ ≤ stokesBoundaryFlux Ω B T (w : StokesVelocity Ω) := by
  obtain ⟨u, f, hrep, hsm, hzero, hflux⟩ :=
    exists_stokesSmoothNaturalOutletFlux T x₀ hr hnatural hmeasure k s hη hnormal
  let u₂ (i : Fin 2) : SobolevEuclidean 2 2 2 Ω :=
    toLowerOrder ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 Ω volume
      (by decide : 2 ≤ 3) (u i)
  exact stokesQ1_exists_uniform_fluxLift_of_smoothField T hΓ hρ u₂ f hrep
    (fun i => (hsm i).continuous.continuousOn) hzero hflux

end

end ElmanSilvesterWathen.Chapter03
