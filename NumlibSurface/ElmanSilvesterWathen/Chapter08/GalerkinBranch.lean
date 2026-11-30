/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinForms
import Numlib.Analysis.Variational.Nonlinear.Quadratic.QuadraticBranch

/-!
# Elman, Silvester and Wathen, Chapter 8: Local discrete Navier–Stokes branches in Reynolds number

The viscosity-normalized residual is polynomial in the Reynolds number and the discrete mixed state.
An invertible mixed Newton derivative gives a locally unique continuously differentiable solution
branch. This material accompanies Chapter 8 of [elman2014finite].
-/

open Filter TopologicalSpace MeasureTheory Module
open scoped Topology ContDiff NNReal ENNReal

noncomputable section

namespace ElmanSilvesterWathen.Chapter08

open Chapter03
open scoped Chapter08

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {d : ℕ} (Ω : Opens (FlowSpace d))
local notation "U" => (StokesVelocity Ω)
local notation "Pair" => StokesDiscretePair Ω
local notation "Dual[" T "]" => (T →L[ℝ] ℝ)

section LocalBranch

variable (E : NavierStokesL4Embedding Ω)
variable (X : Submodule ℝ (StokesVelocity Ω)) (Q : Submodule ℝ (StokesPressure Ω))
set_option synthInstance.maxHeartbeats 200000 in
-- Synthesize the norm and scalar-action instances for the mixed Sobolev spaces.
set_option maxHeartbeats 1800000 in
-- Elaborate the Sobolev mixed state and its dual.
/-- The mixed weak residual in the Reynolds number and the viscosity-normalized pressure. -/
def reynoldsMixedResidual (lift : U) (ℓ : U →L[ℝ] ℝ)
    (z : ℝ × Pair X Q) : Dual[Pair X Q] :=
  NonlinearGalerkin.parameterizedQuadraticResidual (stokesDiscreteMixedForm Ω X Q)
    (scaledMixedLiftForm Ω E X Q 1 lift) (scaledMixedConvection Ω E X Q 1)
    (-((stokesMixedForms Ω (lift, 0)).comp (stokesMixedPairInclusion Ω X Q)))
    ((ℓ - navierStokesConvection Ω E lift lift).comp (stokesMixedPairVelocity Ω X Q)) z

set_option synthInstance.maxHeartbeats 200000 in
-- Synthesize the norm and scalar-action instances for the mixed Sobolev spaces.
set_option maxHeartbeats 6500000 in
-- The mixed lift form has nested continuous-linear-map coefficients.
private theorem scaledMixedLiftForm_reynolds (R : ℝ) (u : U) :
    scaledMixedLiftForm Ω E X Q R⁻¹ u = R • scaledMixedLiftForm Ω E X Q 1 u := by
  simp only [scaledMixedLiftForm, inv_inv, inv_one, one_smul]

set_option synthInstance.maxHeartbeats 200000 in
-- Synthesize the norm and scalar-action instances for the mixed Sobolev spaces.
set_option maxHeartbeats 6500000 in
-- The trilinear form uses the nested mixed Sobolev dual spaces.
private theorem scaledMixedConvection_reynolds (R : ℝ) :
    scaledMixedConvection Ω E X Q R⁻¹ = R • scaledMixedConvection Ω E X Q 1 := by
  simp only [scaledMixedConvection, inv_inv, inv_one, one_smul]

set_option synthInstance.maxHeartbeats 200000 in
-- Synthesize the norm and scalar-action instances for the mixed Sobolev spaces.
set_option maxHeartbeats 6500000 in
-- The scalar equations use nested Sobolev dual spaces.
/-- The normalized residual vanishes precisely when the weak equations hold at the
physical pressure obtained by multiplying by viscosity. -/
theorem reynoldsMixedResidual_eq_zero_iff (lift : U) (ℓ : U →L[ℝ] ℝ)
    {R : ℝ} (hR : R ≠ 0) (z : Pair X Q) :
    reynoldsMixedResidual Ω E X Q lift ℓ (R, z) = 0 ↔
      IsDiscreteNavierStokes Ω E ℓ R⁻¹ lift z.fst (R⁻¹ • z.snd) := by
  let A := stokesDiscreteMixedForm Ω X Q
  let D := scaledMixedLiftForm Ω E X Q 1 lift
  let N := scaledMixedConvection Ω E X Q 1
  let g := (stokesMixedForms Ω (lift, 0)).comp (stokesMixedPairInclusion Ω X Q)
  let f := (ℓ - navierStokesConvection Ω E lift lift).comp (stokesMixedPairVelocity Ω X Q)
  have hf : scaledMixedLoad Ω E X Q R⁻¹ lift ℓ = -g + R • f := by
    change (R⁻¹)⁻¹ • f - g = -g + R • f
    rw [inv_inv, sub_eq_add_neg, add_comm]
  have hd : scaledMixedLiftForm Ω E X Q R⁻¹ lift z = R • D z :=
    DFunLike.congr_fun (scaledMixedLiftForm_reynolds Ω E X Q R lift) z
  have hn : scaledMixedConvection Ω E X Q R⁻¹ z z = R • N z z :=
    DFunLike.congr_fun (DFunLike.congr_fun (scaledMixedConvection_reynolds Ω E X Q R) z) z
  have hsum : scaledMixedLiftForm Ω E X Q R⁻¹ lift z +
      scaledMixedConvection Ω E X Q R⁻¹ z z = R • (D z + N z z) :=
    (congrArg₂ (· + ·) hd hn).trans (smul_add R (D z) (N z z)).symm
  have heq : reynoldsMixedResidual Ω E X Q lift ℓ (R, z) =
      A z + (scaledMixedLiftForm Ω E X Q R⁻¹ lift z + scaledMixedConvection Ω E X Q R⁻¹ z z) -
        scaledMixedLoad Ω E X Q R⁻¹ lift ℓ :=
    congrArg₂ (· - ·) (congrArg (A z + ·) hsum.symm) hf.symm
  have hiff := scaledNavierStokesMixed_iff Ω E X Q R⁻¹ (inv_ne_zero hR) lift ℓ z
  constructor
  · intro hh
    have hz := sub_eq_zero.mp (heq.symm.trans hh)
    exact hiff.mp fun w => DFunLike.congr_fun hz w
  · intro hh
    apply heq.trans
    exact sub_eq_zero.mpr (ContinuousLinearMap.ext (hiff.mpr hh))

set_option synthInstance.maxHeartbeats 200000 in
-- Synthesize the norm and scalar-action instances for the mixed Sobolev spaces.
set_option maxHeartbeats 4000000 in
-- The Reynolds identity uses nested continuous-linear-map coefficients.
/-- The Reynolds polynomial's convective linearization at a normalized state is
the viscosity-scaled lift form based at the total velocity. -/
theorem scaledMixedLiftForm_reynolds_linearization (R : ℝ) (lift : U) (z : Pair X Q) :
    scaledMixedLiftForm Ω E X Q R⁻¹ (lift + z.fst) =
      R • (scaledMixedLiftForm Ω E X Q 1 lift +
        (scaledMixedConvection Ω E X Q 1 z + (scaledMixedConvection Ω E X Q 1).flip z)) := by
  calc
    _ = R • scaledMixedLiftForm Ω E X Q 1 (lift + z.fst) :=
      scaledMixedLiftForm_reynolds Ω E X Q R _
    _ = _ := congrArg (R • ·) (scaledMixedLiftForm_add Ω E X Q 1 lift z)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Q]

set_option synthInstance.maxHeartbeats 200000 in
-- Synthesize the norm and scalar-action instances for the mixed Sobolev spaces.
set_option maxHeartbeats 6500000 in
-- The implicit-function chart uses the finite-dimensional mixed pair and its dual.
/-- The Galerkin weak equations determine a locally unique $C^1$ branch
near each nonsingular discrete Navier–Stokes solution at positive Reynolds
number. Differentiability also holds for the physical pressure. This is the
local branch conclusion of Theorem 8.2 of [elman2014finite]. -/
theorem navierStokesGalerkin_exists_contDiff_branch (lift : U) (ℓ : U →L[ℝ] ℝ)
    {R : ℝ} (hR : 0 < R) (z : Pair X Q)
    (hsol : IsDiscreteNavierStokes Ω E ℓ R⁻¹ lift z.fst (R⁻¹ • z.snd))
    (hJ : (scaledNavierStokesMixedJacobian Ω E X Q R⁻¹ (lift + z.fst)).IsInvertible) :
    ∃ ψ : ℝ → Pair X Q, ψ R = z ∧ ContDiffAt ℝ 1 ψ R ∧
      ContDiffAt ℝ 1 (fun s => s⁻¹ • (ψ s).snd) R ∧
      (∀ᶠ s in 𝓝 R, IsDiscreteNavierStokes Ω E ℓ s⁻¹ lift (ψ s).fst (s⁻¹ • (ψ s).snd)) ∧
      ∀ᶠ q : ℝ × Pair X Q in 𝓝 (R, z),
        IsDiscreteNavierStokes Ω E ℓ q.1⁻¹ lift q.2.fst (q.1⁻¹ • q.2.snd) ↔ ψ q.1 = q.2 := by
  let A := stokesDiscreteMixedForm Ω X Q
  let D := scaledMixedLiftForm Ω E X Q 1 lift
  let N := scaledMixedConvection Ω E X Q 1
  let f₀ := -((stokesMixedForms Ω (lift, 0)).comp (stokesMixedPairInclusion Ω X Q))
  let f₁ := (ℓ - navierStokesConvection Ω E lift lift).comp (stokesMixedPairVelocity Ω X Q)
  have hroot : NonlinearGalerkin.parameterizedQuadraticResidual A D N f₀ f₁ (R, z) = 0 :=
    (reynoldsMixedResidual_eq_zero_iff Ω E X Q lift ℓ hR.ne' z).mpr hsol
  have hsum : scaledMixedLiftForm Ω E X Q R⁻¹ (lift + z.fst) =
      R • (D + (N z + N.flip z)) :=
    scaledMixedLiftForm_reynolds_linearization Ω E X Q R lift z
  have hlin : scaledNavierStokesMixedJacobian Ω E X Q R⁻¹ (lift + z.fst) =
      A + R • (D + (N z + N.flip z)) := congrArg (A + ·) hsum
  have hJ' : (A + R • (D + (N z + N.flip z))).IsInvertible := hlin ▸ hJ
  let : FiniteDimensional ℝ (Pair X Q) :=
    (WithLp.prodContinuousLinearEquiv 1 ℝ X Q).symm.toLinearEquiv.finiteDimensional
  obtain ⟨ψ, hψ, hC, hroot', huniq⟩ :=
    NonlinearGalerkin.parameterizedQuadraticResidual_exists_contDiff A D N f₀ f₁ hroot hJ'
  have hp : ContDiffAt ℝ 1 (fun s => s⁻¹ • (ψ s).snd) R :=
    (contDiffAt_id.inv hR.ne').smul ((WithLp.sndL 1 ℝ X Q).contDiff.contDiffAt.comp R hC)
  have hpos : ∀ᶠ s in 𝓝 R, 0 < s := eventually_gt_nhds hR
  refine ⟨ψ, hψ, hC, hp, ?_, ?_⟩
  · filter_upwards [hpos, hroot'] with s hs hr
    exact (reynoldsMixedResidual_eq_zero_iff Ω E X Q lift ℓ hs.ne' _).mp hr
  · have hpos' : ∀ᶠ q : ℝ × Pair X Q in 𝓝 (R, z), 0 < q.1 :=
      continuous_fst.continuousAt.tendsto.eventually hpos
    filter_upwards [hpos', huniq] with q hq hu
    exact (reynoldsMixedResidual_eq_zero_iff Ω E X Q lift ℓ hq.ne' _).symm.trans hu

end LocalBranch

end ElmanSilvesterWathen.Chapter08
