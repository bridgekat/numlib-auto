/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinError
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedNavierStokesConformingNorms
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section04
import Numlib.Analysis.Variational.Galerkin.Mixed.UniformMixedGalerkin

/-!
# Elman, Silvester and Wathen, Chapter 8: Enclosed Navier–Stokes Galerkin branches on a regular Reynolds range

A conforming, uniformly Stokes-stable Galerkin family approximates a compact part of a regular
enclosed Navier–Stokes branch and an open neighborhood of it. The pressure in the returned solution
and in (8.55) is physical pressure. This material accompanies Chapter 8 of [elman2014finite].
-/

open Filter TopologicalSpace MeasureTheory Module
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 NonlinearGalerkin
open scoped Chapter08

private def scalePressure {V M : Type*} [SMul ℝ M] (s : ℝ) (z : WithLp 1 (V × M)) :
    WithLp 1 (V × M) :=
  WithLp.toLp 1 (z.fst, s • z.snd)

private theorem scalePressure_scalePressure {V M : Type*} [AddCommMonoid M] [Module ℝ M]
    (s t : ℝ) (z : WithLp 1 (V × M)) :
    scalePressure s (scalePressure t z) = scalePressure (s * t) z := by
  exact congrArg (fun p => WithLp.toLp 1 (z.fst, p)) (smul_smul s t z.snd)

private theorem scalePressure_one {V M : Type*} [AddCommMonoid M] [Module ℝ M]
    (z : WithLp 1 (V × M)) : scalePressure 1 z = z := by
  exact (congrArg (fun p => WithLp.toLp 1 (z.fst, p)) (one_smul ℝ z.snd)).trans rfl

private theorem scalePressure_contDiffOn {V M : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {s : Set ℝ} {a : ℝ → ℝ} {z : ℝ → WithLp 1 (V × M)}
    (ha : ContDiffOn ℝ 1 a s) (hz : ContDiffOn ℝ 1 z s) :
    ContDiffOn ℝ 1 (fun t => scalePressure (a t) (z t)) s :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ V M).symm.contDiff.comp_contDiffOn
    (((WithLp.fstL 1 ℝ V M).contDiff.comp_contDiffOn hz).prodMk
      (ha.smul ((WithLp.sndL 1 ℝ V M).contDiff.comp_contDiffOn hz)))

private theorem le_mul_sum_iInf {V M : Type*} [Nonempty V] [Nonempty M]
    {a C : ℝ} (hC : 0 < C) (f : V → ℝ) (g : M → ℝ)
    (h : ∀ v q, a ≤ C * (f v + g q)) :
    a ≤ C * ((⨅ v, f v) + (⨅ q, g q)) := by
  have hg (v : V) : a / C - f v ≤ ⨅ q, g q := by
    apply le_ciInf
    intro q
    linarith only [(div_le_iff₀' hC).2 (h v q)]
  have hf : a / C - (⨅ q, g q) ≤ ⨅ v, f v := by
    apply le_ciInf
    intro v
    linarith only [hg v]
  exact (div_le_iff₀' hC).1 (by linarith only [hf])

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {d : ℕ} (Ω : Opens (FlowSpace d)) (E : NavierStokesL4Embedding Ω)
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Pair" => StokesDiscretePair Ω
local notation "Dual[" T "]" => (T →L[ℝ] ℝ)
local notation "L" => ℝ ∙ stokesConstantPressure Ω

set_option synthInstance.maxHeartbeats 200000 in
-- Synthesize the norm and scalar-action instances for the mixed Sobolev spaces.
set_option maxHeartbeats 28000000 in
-- Elaborate the continuous, conforming range, and discrete Sobolev duals.
/-- **Theorem 8.2** of [elman2014finite], on a common open Reynolds neighborhood
of a compact part of a regular enclosed branch. The discrete pressure is mean
zero and physical, and the error is measured in the velocity gradient norm and
the pressure quotient norm as in (8.55). The nearby solution is unique in a
uniform tube measured with pressure divided by viscosity. -/
theorem theorem_8_2_enclosed_compact_reynolds
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace d)))]
    (ℓ : U →L[ℝ] ℝ) {S O : Set ℝ} (hS : IsCompact S) (hO : IsOpen O)
    (hSO : S ⊆ O) (hOpos : O ⊆ Set.Ioi 0)
    (x : ℝ → Pair X Q) (hx : ContinuousOn x O)
    (hexact : ∀ R ∈ O, IsEnclosedNavierStokesSolution Ω E R⁻¹ ℓ (x R).fst (x R).snd)
    (hE : IsCompactOperator E.toL4)
    (hNewton : ∀ R ∈ O,
      (scaledNavierStokesMixedJacobian Ω E X Q R⁻¹ (x R).fst).IsInvertible)
    (Xh : ℕ → Submodule ℝ U) (Qh : ℕ → Submodule ℝ P)
    [∀ n, FiniteDimensional ℝ (Xh n)] [∀ n, FiniteDimensional ℝ (Qh n)]
    (hu : ∀ n, Xh n ≤ X) (hp : ∀ n, Qh n ≤ Q)
    (hdu : ∀ u : X, Tendsto (fun n => Metric.infDist u (Set.range (Submodule.inclusion (hu n))))
      atTop (𝓝 0))
    (hdp : ∀ p : Q, Tendsto (fun n => Metric.infDist p (Set.range (Submodule.inclusion (hp n))))
      atTop (𝓝 0))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcoer : ∀ v : X, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (hinf : ∀ n, ∀ p : Qh n, β * ‖p‖ ≤ ‖(stokesPressureForm Ω p).comp (Xh n).subtypeL‖) :
    ∃ W, IsOpen W ∧ S ⊆ W ∧ W ⊆ O ∧
      ∃ C > 0, ∃ ρ > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ ψ : ℝ → Pair (Xh n) (Qh n),
        ContDiffOn ℝ 1 ψ W ∧ ∀ R ∈ W,
          let gradError := fun v : U => stokesVelocityGradientNorm (((x R).fst : U) - v)
          let presError := fun q : P =>
            ‖(Submodule.Quotient.mk (((x R).snd : P) - q) : P ⧸ L)‖
          let tubeError := fun z : Pair (Xh n) (Qh n) =>
            ‖((x R).fst : U) - (z.fst : U)‖ + R * ‖((x R).snd : P) - (z.snd : P)‖
          IsEnclosedNavierStokesSolution Ω E R⁻¹ ℓ (ψ R).fst (ψ R).snd ∧
          (scaledNavierStokesMixedJacobian Ω E (Xh n) (Qh n) R⁻¹ (ψ R).fst).IsInvertible ∧
          gradError (ψ R).fst + presError (ψ R).snd ≤
            C * ((⨅ v : Xh n, gradError v) + (⨅ q : Qh n, presError q)) ∧
          tubeError (ψ R) < ρ ∧
          ∀ z : Pair (Xh n) (Qh n), tubeError z ≤ ρ →
            IsEnclosedNavierStokesSolution Ω E R⁻¹ ℓ z.fst z.snd → z = ψ R := by
  have hclosedQ : IsClosed (Q : Set P) := (innerSL ℝ (stokesConstantPressure Ω)).isClosed_ker
  let : CompleteSpace X := (isClosed_stokesZeroBoundaryVelocity Ω).completeSpace_coe
  let : CompleteSpace Q := hclosedQ.completeSpace_coe
  obtain ⟨W, hW, hSW, hWO, hK⟩ := exists_open_between_and_isCompact_closure hS hO hSO
  have hpos (R : ℝ) (hR : R ∈ closure W) : 0 < R := hOpos (hWO hR)
  have hInvCont : ContinuousOn (fun R : ℝ => R⁻¹) (closure W) :=
    continuousOn_id.inv₀ (fun R hR => (hpos R hR).ne')
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hInvCont
  let M := max 1 (max M₁ M₂)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound (R : ℝ) (hR : R ∈ closure W) : max 1 R ≤ M := by
    apply max_le (le_max_left _ _)
    exact ((Real.le_norm_self R).trans (hM₁ R hR)).trans
      ((le_max_left M₁ M₂).trans (le_max_right _ _))
  have hboundInv (R : ℝ) (hR : R ∈ closure W) : max 1 R⁻¹ ≤ M := by
    apply max_le (le_max_left _ _)
    exact ((Real.le_norm_self R⁻¹).trans (hM₂ R hR)).trans
      ((le_max_right M₁ M₂).trans (le_max_right _ _))
  let A₀ := stokesDiscreteMixedForm Ω X Q
  let D := scaledMixedLiftForm Ω E X Q 1 0
  let B := scaledMixedConvection Ω E X Q 1
  let f₀ := -((stokesMixedForms Ω (0, 0)).comp (stokesMixedPairInclusion Ω X Q))
  let f₁ := (ℓ - navierStokesConvection Ω E 0 0).comp (stokesMixedPairVelocity Ω X Q)
  let i (n : ℕ) := stokesConformingPair Ω (hu n) (hp n)
  let V (n : ℕ) := LinearMap.range (i n).toLinearMap
  let e (n : ℕ) := (i n).equivRange
  let : ∀ n, FiniteDimensional ℝ (Pair (Xh n) (Qh n)) := fun n =>
    (WithLp.prodContinuousLinearEquiv 1 ℝ (Xh n) (Qh n)).symm.toLinearEquiv.finiteDimensional
  let : ∀ n, FiniteDimensional ℝ (V n) := fun n => (e n).toLinearEquiv.finiteDimensional
  have hV (z : Pair X Q) :
      Tendsto (fun n => Metric.infDist z (V n : Set (Pair X Q))) atTop (𝓝 0) := by
    simpa only [V, i, stokesConformingPair_infDist, add_zero] using (hdu z.fst).add (hdp z.snd)
  let γ := stokesBStabilityConstant α β ‖stokesVelocityForm Ω‖
  have hγ : 0 < γ := stokesBStabilityConstant_pos hα hβ (norm_nonneg _)
  have hVstab (n : ℕ) (z : V n) : γ * ‖z‖ ≤
      ‖(A₀.bilinearComp (V n).subtypeL (V n).subtypeL) z‖ := by
    have hB : stokesBStability Ω (Xh n) (Qh n) γ :=
      lemma_3_2 Ω (Xh n) (Qh n) hα hβ (norm_nonneg _)
        (stokesVelocityForm Ω).le_opNorm₂
        (fun v => hcoer (Submodule.inclusion (hu n) v)) (hinf n)
    exact stokesConformingPair_stokesBStability Ω (hu n) (hp n) hB z
  obtain ⟨A, hA⟩ := stokesMixedForm_isInvertible_of_BStability Ω X Q hγ
    (le_norm_of_bStable_dense_approximation A₀ V hV hVstab)
  let F := parameterizedQuadraticResidual (A : Pair X Q →L[ℝ] Dual[Pair X Q]) D B f₀ f₁
  have hF (R : ℝ) (z : Pair X Q) : F (R, z) = reynoldsMixedResidual Ω E X Q 0 ℓ (R, z) := by
    unfold F
    rw [hA]
    rfl
  have hLift (R : ℝ) (z : Pair X Q) : scaledMixedLiftForm Ω E X Q R⁻¹ z.fst =
      R • (D + (B z + B.flip z)) := by
    simpa only [zero_add] using scaledMixedLiftForm_reynolds_linearization Ω E X Q R 0 z
  have hJ (R : ℝ) (z : Pair X Q) :
      (A : Pair X Q →L[ℝ] Dual[Pair X Q]) + R • (D + (B z + B.flip z)) =
        scaledNavierStokesMixedJacobian Ω E X Q R⁻¹ z.fst :=
    congrArg₂ (· + ·) hA (hLift R z).symm
  let u (R : ℝ) := scalePressure R (x R)
  have huCont : ContinuousOn u (closure W) :=
    (WithLp.prodContinuousLinearEquiv 1 ℝ X Q).symm.continuous.comp_continuousOn
      (((WithLp.fstL 1 ℝ X Q).continuous.comp_continuousOn (hx.mono hWO)).prodMk
        (continuousOn_id.smul ((WithLp.sndL 1 ℝ X Q).continuous.comp_continuousOn
          (hx.mono hWO))))
  have hroot (R : ℝ) (hR : R ∈ closure W) : F (R, u R) = 0 := by
    rw [hF]
    apply (reynoldsMixedResidual_eq_zero_iff Ω E X Q 0 ℓ (hpos R hR).ne' _).2
    have hs : scalePressure R⁻¹ (u R) = x R := by
      change scalePressure R⁻¹ (scalePressure R (x R)) = x R
      rw [scalePressure_scalePressure, inv_mul_cancel₀ (hpos R hR).ne', scalePressure_one]
    have hsol : IsEnclosedNavierStokesSolution Ω E R⁻¹ ℓ
        (scalePressure R⁻¹ (u R)).fst (scalePressure R⁻¹ (u R)).snd := by
      rw [hs]
      exact hexact R (hWO hR)
    exact (isEnclosedNavierStokesSolution_iff_discrete Ω E R⁻¹ ℓ _ _).1 hsol
  have hcomp (R : ℝ) (_ : R ∈ closure W) :
      IsCompactOperator (R • (D + (B (u R) + B.flip (u R)))) := by
    rw [← hLift]
    exact scaledMixedLiftForm_compact Ω E X Q R⁻¹ _ hE
  have hInv (R : ℝ) (hR : R ∈ closure W) :
      ((A : Pair X Q →L[ℝ] Dual[Pair X Q]) + R • (D + (B (u R) + B.flip (u R)))).IsInvertible := by
    rw [hJ]
    exact hNewton R (hWO hR)
  have hAstab (n : ℕ) (z : V n) : γ * ‖z‖ ≤
      ‖((A : Pair X Q →L[ℝ] Dual[Pair X Q]).bilinearComp (V n).subtypeL (V n).subtypeL) z‖ := by
    rw [hA]
    exact hVstab n z
  obtain ⟨C, hC, ρ, hρ, N, hN⟩ := exists_bStable_quadraticGalerkin_contDiffOn_of_isCompact
    A D B f₀ f₁ hK huCont hroot hcomp hInv V hV hγ hAstab
  let Cphys := M * C * M
  have hCphys : 0 < Cphys := mul_pos (mul_pos hM hC) hM
  let Cgrad := Cphys * max 1 (Real.sqrt α)⁻¹
  have hCgrad : 0 < Cgrad := mul_pos hCphys (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨W, hW, hSW, subset_closure.trans hWO, Cgrad, hCgrad, ρ, hρ, N, fun n hn => ?_⟩
  obtain ⟨y, hyDiff, hy⟩ := hN n hn
  let yn (R : ℝ) := (e n).symm (y R)
  have hyEq (R : ℝ) : i n (yn R) = (y R : Pair X Q) :=
    congrArg Subtype.val ((e n).apply_symm_apply (y R))
  let ψ (R : ℝ) := scalePressure R⁻¹ (yn R)
  have hψDiff : ContDiffOn ℝ 1 ψ W :=
    scalePressure_contDiffOn (contDiffOn_id.inv fun R hR => (hpos R (subset_closure hR)).ne')
      ((e n).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (hyDiff.mono subset_closure))
  have hrow (R : ℝ) (z w : Pair (Xh n) (Qh n)) :
      F (R, e n z) (e n w) = reynoldsMixedResidual Ω E (Xh n) (Qh n) 0 ℓ (R, z) w := by
    rw [hF]
    rfl
  have hweak (R : ℝ) (hR : R ≠ 0) (z : Pair (Xh n) (Qh n)) :
      (∀ w : V n, F (R, e n z) w = 0) ↔
        IsEnclosedNavierStokesSolution Ω E R⁻¹ ℓ z.fst (R⁻¹ • z.snd) := by
    rw [isEnclosedNavierStokesSolution_iff_discrete,
      ← reynoldsMixedResidual_eq_zero_iff Ω E (Xh n) (Qh n) 0 ℓ hR z]
    constructor
    · intro hz
      ext w
      exact (hrow R z w).symm.trans (hz (e n w))
    · intro hz w
      obtain ⟨v, rfl⟩ := (e n).surjective w
      simp only [hrow, hz, zero_apply]
  have htube (R : ℝ) (hR : 0 < R) (z : Pair (Xh n) (Qh n)) :
      ‖i n (scalePressure R z) - u R‖ =
        ‖((x R).fst : U) - (z.fst : U)‖ + R * ‖((x R).snd : P) - (z.snd : P)‖ := by
    rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]
    change ‖(z.fst : U) - ((x R).fst : U)‖ +
      ‖R • (z.snd : P) - R • ((x R).snd : P)‖ = _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le,
      norm_sub_rev (z.fst : U), norm_sub_rev (z.snd : P)]
  refine ⟨ψ, hψDiff, ?_⟩
  intro R hRW
  have hRK : R ∈ closure W := subset_closure hRW
  have hR := hpos R hRK
  obtain ⟨hyRoot, hyNear, hyBest, hyJac, hyUnique⟩ := hy R hRK
  have hψRoot : IsEnclosedNavierStokesSolution Ω E R⁻¹ ℓ (ψ R).fst (ψ R).snd := by
    apply (hweak R hR.ne' (yn R)).1
    simpa only [yn, (e n).apply_symm_apply] using hyRoot
  have hψJac : (scaledNavierStokesMixedJacobian Ω E (Xh n) (Qh n) R⁻¹
      (ψ R).fst).IsInvertible := by
    rw [hJ] at hyJac
    have hvel : ((y R : Pair X Q).fst : U) = ((ψ R).fst : U) :=
      congrArg (fun z : Pair X Q => (z.fst : U)) (hyEq R).symm
    rw [hvel] at hyJac
    apply conformingJacobian_isInvertible Ω E (hu n) (hp n) R⁻¹ (ψ R).fst
    change ∀ δ : V n, (∀ w : V n,
      scaledNavierStokesMixedJacobian Ω E X Q R⁻¹ (ψ R).fst δ w = 0) → δ = 0
    intro δ hδ
    let J := (scaledNavierStokesMixedJacobian Ω E X Q R⁻¹ (ψ R).fst).bilinearComp
      (V n).subtypeL (V n).subtypeL
    have hInj : Function.Injective J := hyJac.injective
    apply (injective_iff_map_eq_zero J).1 hInj
    exact ContinuousLinearMap.ext fun w => hδ w
  let Vh := LinearMap.range (Submodule.inclusion (hu n))
  let Ph := LinearMap.range (Submodule.inclusion (hp n))
  have hbest : ‖(x R).fst - (i n (ψ R)).fst‖ + ‖(x R).snd - (i n (ψ R)).snd‖ ≤
      Cphys * (Metric.infDist (x R).fst (Vh : Set X) + Metric.infDist (x R).snd (Ph : Set Q)) := by
    rw [← hyEq R, WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd] at hyBest
    rw [show V n = LinearMap.range (stokesConformingPair Ω (hu n) (hp n)).toLinearMap from rfl,
      stokesConformingPair_infDist] at hyBest
    have hnorm : ‖(u R).fst - (i n (yn R)).fst‖ + ‖(u R).snd - (i n (yn R)).snd‖ ≤
        C * (Metric.infDist (u R).fst (Vh : Set X) + Metric.infDist (u R).snd (Ph : Set Q)) := by
      rwa [norm_sub_rev, norm_sub_rev (u R).snd]
    have hscaled := sum_approximation_error_unscale_pressure Vh Ph (inv_pos.2 hR) hC.le
      (u R).fst (i n (yn R)).fst (u R).snd (i n (yn R)).snd hnorm
    have hphys : R⁻¹ • (u R).snd = (x R).snd := by
      change R⁻¹ • (R • (x R).snd) = (x R).snd
      rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    rw [hphys, inv_inv] at hscaled
    refine hscaled.trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg))
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hboundInv R hRK) hC.le) (hbound R hRK)
      (zero_le_one.trans (le_max_left _ _)) (mul_nonneg hM.le hC.le)
  have herror := enclosedNavierStokes_gradient_quotient_error_le Ω X Vh Ph hα hCphys.le hcoer
    (x R).fst (i n (ψ R)).fst (x R).snd (i n (ψ R)).snd hbest
  refine ⟨hψRoot, hψJac, ?_, ?_, ?_⟩
  · apply le_mul_sum_iInf hCgrad
    intro v q
    exact herror ⟨Submodule.inclusion (hu n) v, ⟨v, rfl⟩⟩
      ⟨Submodule.inclusion (hp n) q, ⟨q, rfl⟩⟩
  · have hψNorm : scalePressure R (ψ R) = yn R := by
      change scalePressure R (scalePressure R⁻¹ (yn R)) = yn R
      rw [scalePressure_scalePressure, mul_inv_cancel₀ hR.ne', scalePressure_one]
    have he := htube R hR (ψ R)
    rw [hψNorm, hyEq] at he
    exact he.symm.trans_lt hyNear
  · intro z hz hsol
    let zn := scalePressure R z
    have hzn : scalePressure R⁻¹ zn = z := by
      change scalePressure R⁻¹ (scalePressure R z) = z
      rw [scalePressure_scalePressure, inv_mul_cancel₀ hR.ne', scalePressure_one]
    have hrootz : ∀ w : V n, F (R, e n zn) w = 0 := by
      apply (hweak R hR.ne' zn).2
      have hsol' : IsEnclosedNavierStokesSolution Ω E R⁻¹ ℓ
          (scalePressure R⁻¹ zn).fst (scalePressure R⁻¹ zn).snd := by
        rwa [hzn]
      exact hsol'
    have hnearz : ‖(e n zn : Pair X Q) - u R‖ ≤ ρ := (htube R hR z).trans_le hz
    have hsame := hyUnique (e n zn) hnearz hrootz
    rw [← hzn]
    have hsame' : zn = yn R := (e n).injective (hsame.trans ((e n).apply_symm_apply _).symm)
    exact congrArg (scalePressure R⁻¹) hsame'

end ElmanSilvesterWathen.Chapter08
