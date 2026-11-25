/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SymmetryBreakingError

/-!
# Physical reconstruction of an invariant mixed Galerkin state

The parity-restricted augmented rows give the usual momentum and
continuity equations on the original conforming pair.
-/

open MeasureTheory TopologicalSpace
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

local notation "Vel[" hu "," hp "]" => stokesConformingPair Ω hu hp
local notation "Range[" hu "," hp "]" =>
  LinearMap.range (LinearIsometry.toLinearMap (stokesConformingPair Ω hu hp))

set_option synthInstance.maxHeartbeats 200000 in
-- Infer the two mixed test spaces and their duals.
set_option maxHeartbeats 4500000 in
-- Convert the full mixed weak residual to the conforming physical tests.
/-- The reconstructed even and odd rows give the original momentum and
continuity equations on a symmetry-invariant conforming pair. -/
theorem enclosedNavierStokes_of_involutionRows
    {Xh : Submodule ℝ U} {Qh : Submodule ℝ P}
    (hu : Xh ≤ X) (hp : Qh ≤ Q)
    (ℓ : U →L[ℝ] ℝ) (S : Y →L[ℝ] Y) (hS : IsQuadraticInvolution S A D B F[ℓ])
    (hInv : ∀ y ∈ Range[hu,hp], S y ∈ Range[hu,hp])
    (ν s : ℝ) (x : Even[S]) (k : Odd[S])
    (hx : x.val ∈ Range[hu,hp]) (hk : k.val ∈ Range[hu,hp])
    (he : ∀ v : Even[S], v.val ∈ Range[hu,hp] →
      (Data[S].evenEquation ν x + s ^ 2 • Data[S].oddQuadratic k k) v = F[ℓ] v.val)
    (ho : ∀ v : Odd[S], v.val ∈ Range[hu,hp] → Data[S].oddJacobian ν x k v = 0) :
    ∃ yₕ : StokesDiscretePair Ω Xh Qh,
      Vel[hu,hp] yₕ = x.val + s • k.val ∧
      IsEnclosedNavierStokesSolution Ω E ν ℓ yₕ.fst yₕ.snd := by
  let I := Vel[hu,hp]
  let V := Range[hu,hp]
  obtain ⟨hmem, hq⟩ := involutionFullResidual_galerkin
    (S := S) hS V hInv ν s x k hx hk he ho
  obtain ⟨yₕ, hyₕ⟩ := hmem
  change I yₕ = x.val + s • k.val at hyₕ
  refine ⟨yₕ, hyₕ, (navierStokesPhysicalQuadratic_eq_iff Ω E Xh Qh ℓ ν yₕ).mp ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hv := hq (I.equivRange v)
  change involutionFullResidual A D B F[ℓ] ν (x.val + s • k.val) (I v) = 0 at hv
  rw [← hyₕ] at hv
  exact sub_eq_zero.mp hv

set_option synthInstance.maxHeartbeats 200000 in
-- Infer the two physical mixed spaces and their parity subspaces.
set_option maxHeartbeats 4500000 in
-- Combine physical test reconstruction and the reciprocal-viscosity estimate.
/-- Physical Galerkin reconstruction and error transfer at a signed amplitude. -/
theorem enclosedNavierStokes_of_involutionRows_with_error
    {Xh : Submodule ℝ U} {Qh : Submodule ℝ P}
    (hu : Xh ≤ X) (hp : Qh ≤ Q)
    (ℓ : U →L[ℝ] ℝ) (S : Y →L[ℝ] Y) (hS : IsQuadraticInvolution S A D B F[ℓ])
    (hInv : ∀ y ∈ Range[hu,hp], S y ∈ Range[hu,hp])
    (s : ℝ) (x z : T[S]) {b δ : ℝ} (hb : 0 < b) (hx : b ≤ x.1) (hz : b ≤ z.1)
    (hstate : z.2.1.val ∈ Range[hu,hp]) (hnull : z.2.2.val ∈ Range[hu,hp])
    (he : ∀ v : Even[S], v.val ∈ Range[hu,hp] →
      (Data[S].evenEquation z.1 z.2.1 + s ^ 2 • Data[S].oddQuadratic z.2.2 z.2.2) v =
        F[ℓ] v.val)
    (ho : ∀ v : Odd[S], v.val ∈ Range[hu,hp] → Data[S].oddJacobian z.1 z.2.1 z.2.2 v = 0)
    (herror : ‖z - x‖ ≤ δ) :
    ∃ yₕ : StokesDiscretePair Ω Xh Qh,
      Vel[hu,hp] yₕ = symmetryBreakingState Ω (S := S) s z ∧
      IsEnclosedNavierStokesSolution Ω E z.1 ℓ yₕ.fst yₕ.snd ∧
      |z.1⁻¹ - x.1⁻¹| +
        symmetryBreakingPhysicalError Ω (Vel[hu,hp] yₕ) (symmetryBreakingState Ω (S := S) s x) ≤
        (1 / b ^ 2 + 1 + |s|) * δ := by
  obtain ⟨yₕ, hy, hsol⟩ := enclosedNavierStokes_of_involutionRows
    Ω E hu hp ℓ S hS hInv z.1 s z.2.1 z.2.2 hstate hnull he ho
  change Vel[hu,hp] yₕ = symmetryBreakingState Ω (S := S) s z at hy
  refine ⟨yₕ, hy, hsol, ?_⟩
  rw [hy]
  exact (symmetryBreakingState_reynolds_error_le Ω (S := S) s x z hb hx hz).trans
    (mul_le_mul_of_nonneg_left herror (by positivity))

end ElmanSilvesterWathen.Chapter08
