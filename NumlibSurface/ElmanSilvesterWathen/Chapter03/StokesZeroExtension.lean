/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Zero.ZeroExtensionWithin
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesZeroBoundaryVelocity

/-!
# Elman, Silvester and Wathen, Chapter 3: Extension of the physical homogeneous Stokes velocity and divergence

This module accompanies Chapter 3 of [elman2014finite]. Extend a homogeneous Stokes velocity by zero
into a containing open set.
-/

open MeasureTheory Set TopologicalSpace SobolevMultiIndex
open scoped ENNReal

noncomputable section

namespace ElmanSilvesterWathen.Chapter03

variable {n : ℕ} {U Ω : Opens (FlowSpace n)}
local notation "V" => FlowSpace n
local notation "μ[" Ω "]" => Measure.restrict (volume : Measure V) (Ω : Set V)

private def zeroBoundaryComponent (v : stokesZeroBoundaryVelocity U) (i : Fin n) :
    SobolevEuclideanZero n 1 2 U :=
  ⟨(v : StokesVelocity U) i, v.property i⟩

set_option maxHeartbeats 1400000 in
-- The two nested subtypes carry the componentwise Sobolev space.
private def stokesZeroExtensionLinear (h : U ≤ Ω) :
    stokesZeroBoundaryVelocity U →ₗ[ℝ] stokesZeroBoundaryVelocity Ω where
  toFun v := ⟨WithLp.toLp 2 (fun i ↦
    (SobolevEuclideanZero.extendZeroWithin ENNReal.ofNat_ne_top h
      (zeroBoundaryComponent v i) : SobolevEuclidean n 1 2 Ω)), fun i ↦
    (SobolevEuclideanZero.extendZeroWithin ENNReal.ofNat_ne_top h
      (zeroBoundaryComponent v i)).property⟩
  map_add' v w := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext i
    change (↑(SobolevEuclideanZero.extendZeroWithin ENNReal.ofNat_ne_top h
      (zeroBoundaryComponent v i + zeroBoundaryComponent w i)) : SobolevEuclidean n 1 2 Ω) = _
    rw [map_add, Submodule.coe_add]
    rfl
  map_smul' c v := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext i
    change (↑(SobolevEuclideanZero.extendZeroWithin ENNReal.ofNat_ne_top h
      (c • zeroBoundaryComponent v i)) : SobolevEuclidean n 1 2 Ω) = _
    rw [map_smul, Submodule.coe_smul]
    rfl

private theorem norm_stokesZeroExtensionLinear_apply_le (h : U ≤ Ω)
    (v : stokesZeroBoundaryVelocity U) :
    ‖stokesZeroExtensionLinear h v‖ ≤ ‖v‖ := by
  change ‖(stokesZeroExtensionLinear h v : StokesVelocity Ω)‖ ≤ ‖(v : StokesVelocity U)‖
  exact PiLp.norm_le_norm_of_forall_norm_le fun i ↦
    SobolevEuclideanZero.norm_extendZeroWithin_le ENNReal.ofNat_ne_top h
      (zeroBoundaryComponent v i)

/-- Extend a homogeneous Stokes velocity by zero into a containing open set. -/
def stokesZeroExtension (h : U ≤ Ω) :
    stokesZeroBoundaryVelocity U →L[ℝ] stokesZeroBoundaryVelocity Ω :=
  (stokesZeroExtensionLinear h).mkContinuous 1 fun v ↦
    (norm_stokesZeroExtensionLinear_apply_le h v).trans_eq (one_mul _).symm

/-- The norm of a homogeneous Stokes velocity does not increase under
extension by zero. -/
theorem norm_stokesZeroExtension_apply_le (h : U ≤ Ω) (v : stokesZeroBoundaryVelocity U) :
    ‖stokesZeroExtension h v‖ ≤ ‖v‖ :=
  norm_stokesZeroExtensionLinear_apply_le h v

set_option maxHeartbeats 1400000 in
-- Reconcile the scalar zero extensions with the vector weak derivative.
/-- The divergence of the extended homogeneous velocity is the extension
by zero of its weak divergence. -/
theorem stokesDivergence_zeroExtension (h : U ≤ Ω) (v : stokesZeroBoundaryVelocity U) :
    (⇑(stokesDivergence Ω (stokesZeroExtension h v)) : V → ℝ) =ᵐ[μ[Ω]]
      (U : Set V).indicator (stokesDivergence U v) := by
  rw [stokesDivergence_apply, stokesDivergence_apply]
  refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
  have hU :
      (U : Set V).indicator (⇑(∑ i : Fin n,
        weakDeriv ((v : StokesVelocity U) i) (MultiIndexLE.single i))) =ᵐ[μ[Ω]]
      (U : Set V).indicator (fun x ↦ ∑ i : Fin n,
        weakDeriv ((v : StokesVelocity U) i) (MultiIndexLE.single i) x) := by
    apply (ae_eq_restrict_iff_indicator_ae_eq U.isOpen.measurableSet).1
    rw [Measure.restrict_restrict_of_subset h]
    exact Lp.coeFn_fun_finsetSum Finset.univ _
  refine Filter.EventuallyEq.trans ?_ hU.symm
  have hd (i : Fin n) := SobolevEuclideanZero.weakDeriv_extendZeroWithin_single
    ENNReal.ofNat_ne_top h (zeroBoundaryComponent v i) i
  filter_upwards [ae_all_iff.2 hd] with x hx
  by_cases hxU : x ∈ (U : Set V)
  · rw [indicator_of_mem hxU]
    exact Finset.sum_congr rfl fun i _ ↦ (hx i).trans (indicator_of_mem hxU _)
  · rw [indicator_of_notMem hxU]
    exact Finset.sum_eq_zero fun i _ ↦ (hx i).trans (indicator_of_notMem hxU _)

end ElmanSilvesterWathen.Chapter03
