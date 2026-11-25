/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Variational.QuadraticInvolution
import Numlib.Variational.QuadraticSymmetryBranches
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinSimpleFold

/-!
# Symmetry-breaking branches for enclosed Navier–Stokes

The involution acts on the physical velocity and mean-zero pressure pair.
The signed odd amplitude determines two reflected solutions of the same
weak problem. Viscosity is the parameter of the quadratic equation.
-/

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
local notation "Y" => StokesDiscretePair Ω X Q
local notation "A" => navierStokesPhysicalCoupling Ω X Q
local notation "D" => navierStokesPhysicalViscosityForm Ω X Q
local notation "B" => scaledMixedConvection Ω E X Q 1
local notation "F[" ℓ "]" => ContinuousLinearMap.comp ℓ (stokesMixedPairVelocity Ω X Q)
local notation "L" => ℝ ∙ stokesConstantPressure Ω

local notation "Even[" S "]" => involutionEven S
local notation "Odd[" S "]" => involutionOdd S
local notation "T[" S "]" => SymmetryState (Even[S]) (Odd[S])
local notation "Data[" S "]" => involutionQuadraticData S A D B

/-- The physical mixed state error measures the velocity gradient and
pressure modulo constants. -/
def symmetryBreakingPhysicalError (x y : Y) : ℝ :=
  stokesVelocityGradientNorm ((x.fst : U) - (y.fst : U)) +
    ‖(Submodule.Quotient.mk ((x.snd : P) - (y.snd : P)) : P ⧸ L)‖

/-- The signed amplitude adds the normalized odd component to the even state. -/
def symmetryBreakingState {S : Y →L[ℝ] Y} (s : ℝ) (z : T[S]) : Y :=
  (z.2.1 : Y) + s • (z.2.2 : Y)

set_option synthInstance.maxHeartbeats 250000 in
-- Evaluate operators on the physical Sobolev pair and its dual.
set_option maxHeartbeats 16000000 in
-- Identify the reconstructed weak solution with the original momentum and continuity equations.
/-- The even and odd continuous branches of the physical enclosed equations
meet at the specified symmetry-breaking point. The signed amplitude yields
reflected solutions with the same viscosity and nonzero odd part. -/
theorem enclosedNavierStokes_symmetryBreaking_branches
    (ℓ : U →L[ℝ] ℝ) (S : Y →L[ℝ] Y) (hS : IsQuadraticInvolution S A D B F[ℓ])
    (l : Odd[S] →L[ℝ] ℝ) (z₀ : T[S]) (hν : 0 < z₀.1)
    (hroot : IsEnclosedNavierStokesSolution Ω E z₀.1 ℓ z₀.2.1.val.fst z₀.2.1.val.snd)
    (hsimple : Data[S].IsSimpleAt l z₀) :
    (∃ e : ℝ → Even[S], e z₀.1 = z₀.2.1 ∧ ContDiffAt ℝ 1 e z₀.1 ∧
      ∀ᶠ ν in 𝓝 z₀.1, 0 < ν ∧
        IsEnclosedNavierStokesSolution Ω E ν ℓ (e ν).val.fst (e ν).val.snd) ∧
    ∃ ψ : ℝ → T[S], ψ 0 = z₀ ∧ ContDiffAt ℝ 1 ψ 0 ∧ (∀ s, ψ (-s) = ψ s) ∧
      ∀ᶠ s in 𝓝 0,
        let y := symmetryBreakingState Ω s (ψ s)
        0 < (ψ s).1 ∧ IsEnclosedNavierStokesSolution Ω E (ψ s).1 ℓ y.fst y.snd ∧
        S y = symmetryBreakingState Ω (-s) (ψ (-s)) ∧ (s ≠ 0 → y ∉ Even[S]) := by
  let : CompleteSpace X := (isClosed_stokesZeroBoundaryVelocity Ω).completeSpace_coe
  let : CompleteSpace Q := (innerSL ℝ (stokesConstantPressure Ω)).isClosed_ker.completeSpace_coe
  let f := F[ℓ].comp (Even[S]).subtypeL
  let d := Data[S]
  have he : d.evenEquation z₀.1 z₀.2.1 = f := by
    have heq := (navierStokesPhysicalQuadratic_eq_iff Ω E X Q ℓ z₀.1 z₀.2.1.val).mpr hroot
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun heq v.val
  have hz₀ : d.residual l f 0 z₀ = 0 :=
    (d.residual_eq_zero_iff l f 0 z₀).mpr ⟨hsimple.normalized, by simpa using he, hsimple.null⟩
  obtain ⟨e, he₀, heC, heq, _⟩ := d.exists_evenBranch f z₀.1 z₀.2.1 he hsimple.even_invertible
  obtain ⟨ψ, hψ, hψC, hsign, hψq⟩ := d.exists_amplitudeBranch l f z₀ hz₀ hsimple
  have full (ν s : ℝ) (x : Even[S]) (k : Odd[S])
      (hp : ∀ v : Even[S], (d.evenEquation ν x + s ^ 2 • d.oddQuadratic k k) v = f v)
      (hm : ∀ w : Odd[S], d.oddJacobian ν x k w = 0) :
      IsEnclosedNavierStokesSolution Ω E ν ℓ (symmetryBreakingState Ω s (ν, x, k)).fst
        (symmetryBreakingState Ω s (ν, x, k)).snd := by
    apply (navierStokesPhysicalQuadratic_eq_iff Ω E X Q ℓ ν _).mp
    apply ContinuousLinearMap.ext
    intro v
    have h := (involutionFullResidual_galerkin hS ⊤ (fun _ _ => Submodule.mem_top)
      ν s x k Submodule.mem_top Submodule.mem_top (fun w _ => hp w) (fun w _ => hm w)).2
      ⟨v, Submodule.mem_top⟩
    exact sub_eq_zero.mp h
  constructor
  · refine ⟨e, he₀, heC, ?_⟩
    filter_upwards [heq, eventually_gt_nhds hν] with ν h hpos
    refine ⟨hpos, ?_⟩
    simpa only [symmetryBreakingState, zero_smul, add_zero] using
      full ν 0 (e ν) 0 (fun v => by simpa using DFunLike.congr_fun h v)
        (fun w => by simp)
  · have hpos : ∀ᶠ s in 𝓝 0, 0 < (ψ s).1 := by
      have hc := continuous_fst.continuousAt.comp hψC.continuousAt
      exact hc.eventually (eventually_gt_nhds (by change 0 < (ψ 0).1; rwa [hψ]))
    refine ⟨ψ, hψ, hψC, hsign, ?_⟩
    filter_upwards [hψq, hpos] with s hs hp
    obtain ⟨hl, hEven, hOdd⟩ := (d.residual_eq_zero_iff l f s (ψ s)).mp hs
    refine ⟨hp, full _ s _ _ (fun v => DFunLike.congr_fun hEven v)
      (fun w => DFunLike.congr_fun hOdd w), ?_, ?_⟩
    · rw [hsign]
      exact (involution_reconstruct (ψ s).2.1 (ψ s).2.2 l s hl).1
    · exact (involution_reconstruct (ψ s).2.1 (ψ s).2.2 l s hl).2


end ElmanSilvesterWathen.Chapter08
