/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Variational.QuadraticSymmetryConforming
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinSymmetryPhysicalRows

/-! # Uniform physical Galerkin approximation at a simple symmetry breaking -/

open Filter MeasureTheory Module TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 NonlinearGalerkin ContinuousLinearMap
open scoped Chapter08

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {d : ℕ} (Ω : Opens (FlowSpace d)) (E : NavierStokesL4Embedding Ω)
variable [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace d)))]

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Pair" => StokesDiscretePair Ω
local notation "Y" => Pair X Q
local notation "A" => navierStokesPhysicalCoupling Ω X Q
local notation "D" => navierStokesPhysicalViscosityForm Ω X Q
local notation "B" => scaledMixedConvection Ω E X Q 1
local notation "F[" ℓ "]" => ContinuousLinearMap.comp ℓ (stokesMixedPairVelocity Ω X Q)
local notation "Even[" S "]" => involutionEven S
local notation "Odd[" S "]" => involutionOdd S
local notation "State[" S "]" => SymmetryState (Even[S]) (Odd[S])
local notation "Data[" S "]" => involutionQuadraticData S A D B
local notation "i[" hu "," hp "]" => stokesConformingPair Ω hu hp
local notation "V[" hu "," hp "]" =>
  LinearMap.range (LinearIsometry.toLinearMap (stokesConformingPair Ω hu hp))

set_option synthInstance.maxHeartbeats 250000 in
-- Identify the residual on the full mixed Sobolev space and its continuous dual.
set_option maxHeartbeats 3500000 in
-- The weak form uses physical viscosity and pressure.
private theorem physicalResidual_eq_zero_iff
    (ℓ : U →L[ℝ] ℝ) (ν : ℝ) (x : Y) :
    involutionFullResidual A D B F[ℓ] ν x = 0 ↔
      IsEnclosedNavierStokesSolution Ω E ν ℓ x.fst x.snd :=
  sub_eq_zero.trans (navierStokesPhysicalQuadratic_eq_iff Ω E X Q ℓ ν x)

set_option synthInstance.maxHeartbeats 320000 in
-- Infer the augmented dual and the physical conforming mixed norms.
set_option maxHeartbeats 26000000 in
-- The continuous and discrete physical reconstructions use dependent mixed spaces.
/-- **Remark 8.3** of [elman2014finite], simple symmetry-breaking case.
Under equivariance, conforming density and uniform augmented stability at
the exact crossing, the physical Galerkin solutions have a common
signed-amplitude interval and a viscosity lower bound equal to half the
crossing viscosity. The velocity gradient, pressure quotient and Reynolds
errors are bounded by the state and normalized null-vector best-approximation
distances at the same amplitude. The involution exchanges the two signs. -/
theorem remark_8_3_enclosed_symmetry_breaking_uniform
    (Xh : ℕ → Submodule ℝ U) (Qh : ℕ → Submodule ℝ P)
    (hu : ∀ n, Xh n ≤ X) (hp : ∀ n, Qh n ≤ Q)
    [∀ n, FiniteDimensional ℝ (Xh n)] [∀ n, FiniteDimensional ℝ (Qh n)]
    (hdu : ∀ u : X, Tendsto (fun n => Metric.infDist u (Set.range (Submodule.inclusion (hu n))))
      atTop (𝓝 0))
    (hdp : ∀ p : Q, Tendsto (fun n => Metric.infDist p (Set.range (Submodule.inclusion (hp n))))
      atTop (𝓝 0))
    (ℓ : U →L[ℝ] ℝ) (S : Y →L[ℝ] Y) (hS : IsQuadraticInvolution S A D B F[ℓ])
    (hInv : ∀ n, ∀ u ∈ V[hu n,hp n], S u ∈ V[hu n,hp n])
    (l : Odd[S] →L[ℝ] ℝ) (z₀ : State[S]) (hν : 0 < z₀.1)
    (hroot : IsEnclosedNavierStokesSolution Ω E z₀.1 ℓ z₀.2.1.val.fst z₀.2.1.val.snd)
    (hsimple : (Data[S]).IsSimpleAt l z₀)
    {γ : ℝ} (hγ : 0 < γ)
    (hstab : ∀ n, ∀ z : involutionAmplitudeTrial S (V[hu n,hp n]), γ * ‖z‖ ≤
      ‖(((Data[S]).jacobian l z₀).bilinearComp
        (involutionAmplitudeTrial S (V[hu n,hp n])).subtypeL
        (involutionAmplitudeTrial S (V[hu n,hp n])).subtypeL) z‖) :
    ∃ x : ℝ → State[S], x 0 = z₀ ∧ ContDiffAt ℝ 1 x 0 ∧ (∀ s, x (-s) = x s) ∧
      ∃ ε > 0, ∃ C > 0,
      (∀ s : ℝ, |s| ≤ ε →
        let u := symmetryBreakingState Ω (S := S) s (x s)
        z₀.1 / 2 ≤ (x s).1 ∧ l (x s).2.2 = 1 ∧
        IsEnclosedNavierStokesSolution Ω E (x s).1 ℓ u.fst u.snd ∧
        S u = symmetryBreakingState Ω (S := S) (-s) (x (-s)) ∧ (s ≠ 0 → u ∉ Even[S])) ∧
      ∀ᶠ n in atTop, ∃ (y : ℝ → State[S]) (uₕ : ℝ → Pair (Xh n) (Qh n)),
        (∀ s, y (-s) = y s) ∧ ∀ s : ℝ, |s| ≤ ε →
          let u := symmetryBreakingState Ω (S := S) s (x s)
          let uₙ := i[hu n,hp n] (uₕ s)
          z₀.1 / 2 ≤ (y s).1 ∧ l (y s).2.2 = 1 ∧
          uₙ = symmetryBreakingState Ω (S := S) s (y s) ∧
          IsEnclosedNavierStokesSolution Ω E (y s).1 ℓ (uₕ s).fst (uₕ s).snd ∧
          S uₙ = i[hu n,hp n] (uₕ (-s)) ∧ (s ≠ 0 → uₙ ∉ Even[S]) ∧
          |(y s).1⁻¹ - (x s).1⁻¹| + symmetryBreakingPhysicalError Ω uₙ u ≤
            C * (Metric.infDist (x s).2.1.val (V[hu n,hp n] : Set Y) +
              Metric.infDist (x s).2.2.val (V[hu n,hp n] : Set Y)) := by
  let : CompleteSpace X := (isClosed_stokesZeroBoundaryVelocity Ω).completeSpace_coe
  let : CompleteSpace Q := (innerSL ℝ (stokesConstantPressure Ω)).isClosed_ker.completeSpace_coe
  let I (n : ℕ) : Pair (Xh n) (Qh n) →ₗᵢ[ℝ] Y := i[hu n,hp n]
  let V (n : ℕ) : Submodule ℝ Y := V[hu n,hp n]
  let : ∀ n, FiniteDimensional ℝ (Pair (Xh n) (Qh n)) := fun n =>
    (WithLp.prodContinuousLinearEquiv 1 ℝ (Xh n) (Qh n)).symm.toLinearEquiv.finiteDimensional
  let : ∀ n, FiniteDimensional ℝ (V n) := fun n =>
    (I n).equivRange.toLinearEquiv.finiteDimensional
  have hd (u : Y) : Tendsto (fun n => Metric.infDist u (V n : Set Y)) atTop (𝓝 0) := by
    simpa only [V, stokesConformingPair_infDist, add_zero] using (hdu u.fst).add (hdp u.snd)
  have hres : involutionFullResidual A D B F[ℓ] z₀.1 z₀.2.1.val = 0 :=
    (physicalResidual_eq_zero_iff Ω E ℓ z₀.1 z₀.2.1.val).2 hroot
  obtain ⟨x, hx, hxC, hxS, ε, hε, hε₁, K, hK, hcont, hdisc⟩ :=
    exists_uniform_involutionAmplitudeBranch hS l z₀ hν hres hsimple V hInv hd hγ hstab
  let b := z₀.1 / 2
  have hb : 0 < b := half_pos hν
  let M := 1 / b ^ 2 + 2
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨x, hx, hxC, hxS, ε, hε, M * K, mul_pos hM hK, ?_, ?_⟩
  · intro s hs
    obtain ⟨hxs, hnorm, hfull⟩ := hcont s hs
    let u := symmetryBreakingState Ω (S := S) s (x s)
    have hweak := (physicalResidual_eq_zero_iff Ω E ℓ (x s).1 u).1 hfull
    obtain ⟨hreflect, hodd⟩ := involution_reconstruct (x s).2.1 (x s).2.2 l s hnorm
    refine ⟨hxs, hnorm, hweak, ?_, hodd⟩
    rw [hxS]
    exact hreflect
  · filter_upwards [hdisc] with n hn
    obtain ⟨y, hyS, hy⟩ := hn
    let approx (s : ℝ) : ℝ := Metric.infDist (x s).2.1.val (V n : Set Y) +
      Metric.infDist (x s).2.2.val (V n : Set Y)
    have hpoint (s : ℝ) (hs : |s| ≤ ε) :
        ∃ uₙ : Pair (Xh n) (Qh n),
          I n uₙ = symmetryBreakingState Ω (S := S) s (y s) ∧
          IsEnclosedNavierStokesSolution Ω E (y s).1 ℓ uₙ.fst uₙ.snd ∧
          |(y s).1⁻¹ - (x s).1⁻¹| + symmetryBreakingPhysicalError Ω (I n uₙ)
            (symmetryBreakingState Ω (S := S) s (x s)) ≤ M * K * approx s := by
      obtain ⟨hys, hstate, hnull, _, he, ho, herr⟩ := hy s hs
      obtain ⟨uₙ, huₙ, hweak, heₙ⟩ := enclosedNavierStokes_of_involutionRows_with_error
        Ω E (hu n) (hp n) ℓ S hS (hInv n) s (x s) (y s) hb (hcont s hs).1 hys
        hstate hnull he ho herr
      refine ⟨uₙ, huₙ, hweak, heₙ.trans ?_⟩
      have hfactor : 1 / b ^ 2 + 1 + |s| ≤ M := by
        dsimp only [M]
        linarith only [hs.trans hε₁]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hfactor
        (mul_nonneg hK.le (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg))
    classical
    let uₕ (s : ℝ) : Pair (Xh n) (Qh n) :=
      if hs : |s| ≤ ε then (hpoint s hs).choose else 0
    have huₕ (s : ℝ) (hs : |s| ≤ ε) :
        I n (uₕ s) = symmetryBreakingState Ω (S := S) s (y s) ∧
        IsEnclosedNavierStokesSolution Ω E (y s).1 ℓ (uₕ s).fst (uₕ s).snd ∧
        |(y s).1⁻¹ - (x s).1⁻¹| + symmetryBreakingPhysicalError Ω (I n (uₕ s))
          (symmetryBreakingState Ω (S := S) s (x s)) ≤ M * K * approx s := by
      simpa only [uₕ, dite_eq_left hs] using (hpoint s hs).choose_spec
    refine ⟨y, uₕ, hyS, fun s hs => ?_⟩
    obtain ⟨hpos, _, _, hnorm, _, _, _⟩ := hy s hs
    obtain ⟨hstate, hweak, herr⟩ := huₕ s hs
    obtain ⟨hreflect, hodd⟩ := involution_reconstruct (y s).2.1 (y s).2.2 l s hnorm
    refine ⟨hpos, hnorm, hstate, hweak, ?_, ?_, herr⟩
    · have hneg : |-s| ≤ ε := by simpa only [abs_neg] using hs
      change S (I n (uₕ s)) = I n (uₕ (-s))
      rw [hstate, (huₕ (-s) hneg).1, hyS]
      exact hreflect
    · change s ≠ 0 → I n (uₕ s) ∉ Even[S]
      rw [hstate]
      exact hodd

end ElmanSilvesterWathen.Chapter08
