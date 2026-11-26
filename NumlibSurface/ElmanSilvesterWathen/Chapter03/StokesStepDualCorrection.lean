/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepCornerMode
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesStepWeakSolution

/-!
# Finite-energy dual correction and weak inlet load on the backward-facing step

The cutoff of the reciprocal singular Stokes pair has a physical square-integrable
force supported in the corner annulus. The mixed Stokes problem supplies a unique
finite-energy correction with the opposite force and homogeneous boundary data.
Its weak conormal load on the prescribed inlet trace equals the work of the
cutoff force against the prescribed weak velocity.

## Deviations from the source

* **Remark 3.10** of [elman2014finite]. The correction and its weak conormal
  load are defined on the physical step. Identifying this load with the
  excision-arc flux and certifying its nonzero value remain open.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 ContinuousLinearMap InnerProductSpace MeasureTheory Set SobolevMultiIndex
open scoped Gradient InnerProductSpace Laplacian Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "Ω" => stokesStepOpenDomain
local notation "B" => stokesStepBoundaryData
local notation "T" => stokesStepTraceFamily
local notation "Γ[" a "]" => StokesReferenceData.essentialBoundary (example_3_1_2 a)
local notation "trace[" a "]" => stokesBoundaryTrace Ω T Γ[a]
private abbrev dualHomogeneousVelocity (a : ℝ) := (stokesBoundaryTrace Ω T Γ[a]).ker
local notation "X[" a "]" => dualHomogeneousVelocity a
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "μ" => volume.restrict (Ω : Set V)

/-- The region supporting the reciprocal cutoff force, with the same radii
as the physical stream cutoff. -/
def stokesStepDualCutoffAnnulus : Set V :=
  stepDomain ∩ {x | (1 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1 / 2}

private theorem cutoff_component_memLp (α : ℝ) (i : Fin 2) :
    MemLp (fun x ↦ stokesStepCutoffForce (-α) x i) 2 μ := by
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj i
  exact L.comp_memLp' (stokesStepCutoffForce_memLp (-α))

/-- With the Green normalization, the reciprocal cutoff pair solves Stokes
with the negative-exponent cutoff force multiplied by minus one. -/
theorem stokesStepDualCutoff_stokesEquations (α : ℝ) :
    StokesEquations stepDomain (-stokesStepCutoffVelocity (-α))
      (-stokesStepCutoffPressure (-α)) (-stokesStepCutoffForce (-α)) := by
  let u := stokesStepCutoffVelocity (-α)
  let p := stokesStepCutoffPressure (-α)
  have hg : ∇ (-p) = -(∇ p) := by
    funext x
    simp [gradient, fderiv_neg]
  intro x hx
  have hs := stokesStepCutoff_stokesEquations (-α) x hx
  change -Δ (-u) x + ∇ (-p) x = (-stokesStepCutoffForce (-α)) x ∧
    EuclideanSpace.div (-u) x = 0
  simp only [laplacian_neg, hg, Pi.neg_apply, EuclideanSpace.div_neg]
  exact ⟨(neg_add _ _).symm.trans (congrArg Neg.neg hs.1), by rw [hs.2, neg_zero]⟩

/-- The load of the normalized reciprocal cutoff pair. The sign is the same
as in the reciprocal stream used in the local Green pairing. -/
def stokesStepDualCutoffLoad (α : ℝ) : U →L[ℝ] ℝ :=
  -(∑ i : Fin 2, (Elliptic.load Ω
    ((cutoff_component_memLp α i).toLp (fun x ↦ stokesStepCutoffForce (-α) x i))).comp
      (PiLp.proj 2 (fun _ : Fin 2 ↦ SobolevEuclidean 2 1 2 Ω) i))

/-- The dual cutoff load is a physical volume observation of the weak velocity.
Each component integral is supported on the actual corner annulus. -/
theorem stokesStepDualCutoffLoad_apply (α : ℝ) (u : U) :
    stokesStepDualCutoffLoad α u =
      -(∑ i : Fin 2, ∫ x in stokesStepDualCutoffAnnulus,
        stokesStepCutoffForce (-α) x i * fn (u i) x) := by
  unfold stokesStepDualCutoffLoad
  rw [neg_apply, sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change Elliptic.load Ω
      ((cutoff_component_memLp α i).toLp (fun x ↦ stokesStepCutoffForce (-α) x i)) (u i) = _
  rw [Elliptic.load_apply]
  calc
    _ = ∫ x in stepDomain, stokesStepCutoffForce (-α) x i * fn (u i) x := by
      apply integral_congr_ae
      filter_upwards [(cutoff_component_memLp α i).coeFn_toLp] with x hx
      rw [hx]
    _ = _ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_stepDomain.measurableSet
        inter_subset_left
      intro x hx
      have hh : ‖x‖ < 1 / 4 ∨ 1 / 2 < ‖x‖ := by
        have h := hx.2
        change ¬ (x ∈ stepDomain ∧ ((1 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1 / 2)) at h
        have h' : ¬ ((1 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1 / 2) := fun h' ↦ h ⟨hx.1, h'⟩
        simpa only [not_and_or, not_le] using h'
      rw [stokesStepCutoffForce_eq_zero (-α) hx.1 hh, PiLp.zero_apply, zero_mul]

/-- A lift supported in the inlet strip does no work against the annular
cutoff force. The statement uses the volume representatives of the components. -/
theorem stokesStepDualCutoffLoad_zero_of_localLift (α : ℝ) {w : U}
    (hw : ∀ i : Fin 2, fn (w i) =ᵐ[(μ).restrict {x : V | -(3 / 4 : ℝ) ≤ x 0}] 0) :
    stokesStepDualCutoffLoad α w = 0 := by
  let S : Set V := {x : V | -(3 / 4 : ℝ) ≤ x 0}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet
  have hμ : volume.restrict stokesStepDualCutoffAnnulus ≤ (μ).restrict S := by
    rw [Measure.restrict_restrict hS]
    apply Measure.restrict_mono ?_ le_rfl
    intro x hx
    have h₀ : |x 0| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
    have hr : ‖x‖ ≤ 1 / 2 := hx.2.2
    refine ⟨?_, hx.1⟩
    change -(3 / 4 : ℝ) ≤ x 0
    linarith only [h₀, hr, neg_le_abs (x 0)]
  rw [stokesStepDualCutoffLoad_apply, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro i _
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(hw i).filter_mono (ae_mono hμ)] with x hx
  rw [hx, Pi.zero_apply, mul_zero]

/-- The weak mixed-boundary correction cancels the body force of the normalized
reciprocal cutoff. Its pressure is in the full physical pressure space. -/
def IsStokesStepDualCorrection (a α : ℝ) (z : U) (π : P) : Prop :=
  trace[a] z = 0 ∧ stokesDivergence Ω z = 0 ∧
    ∀ v : X[a], stokesVelocityForm Ω z v - stokesPressureForm Ω π v =
      -(stokesStepDualCutoffLoad α v)

/-- The physical mixed Stokes operator gives a unique finite-energy velocity
and full-pressure correction to the reciprocal cutoff pair. -/
theorem stokesStep_existsUnique_dualCorrection (a α : ℝ) :
    ∃! s : U × P, IsStokesStepDualCorrection a α s.1 s.2 := by
  simpa only [IsStokesStepDualCorrection, neg_apply] using
    stokesStep_existsUnique_homogeneousTrace_forcedSolution a (-stokesStepDualCutoffLoad α)

/-- The correction's weak conormal functional on velocity lifts. It is the
viscous and pressure pairing minus the correction's body-force load. -/
def stokesStepDualWeakConormal (α : ℝ) (z : U) (π : P) : U →L[ℝ] ℝ :=
  stokesVelocityForm Ω z - stokesPressureForm Ω π + stokesStepDualCutoffLoad α

/-- The weak conormal depends only on the essential trace of the chosen lift. -/
theorem stokesStepDualWeakConormal_eq_of_trace_eq {a α : ℝ} {z : U} {π : P}
    (hz : IsStokesStepDualCorrection a α z π) {w₁ w₂ : U}
    (hw : trace[a] w₁ = trace[a] w₂) :
    stokesStepDualWeakConormal α z π w₁ = stokesStepDualWeakConormal α z π w₂ := by
  let v : X[a] := ⟨w₁ - w₂, by
    change trace[a] (w₁ - w₂) = 0
    rw [map_sub, hw, sub_self]⟩
  have he := hz.2.2 v
  have hzero : stokesStepDualWeakConormal α z π (w₁ - w₂) = 0 := by
    change (stokesVelocityForm Ω z v - stokesPressureForm Ω π v) +
      stokesStepDualCutoffLoad α v = 0
    rw [he, neg_add_cancel]
  rwa [map_sub, sub_eq_zero] at hzero

private theorem stokesPressureForm_zero_of_divergence_zero (q : P) {u : U}
    (hu : stokesDivergence Ω u = 0) : stokesPressureForm Ω q u = 0 := by
  change ⟪q, stokesDivergence Ω u⟫_ℝ = 0
  rw [hu, inner_zero_right]

/-- For the prescribed weak solution, the correction's weak conormal evaluated
on any lift of its essential trace equals the cutoff force work against the
actual primal velocity. This uses full-pressure incompressibility on both pairs. -/
theorem stokesStepDualWeakConormal_eq_cutoffLoad {a α : ℝ} {z : U} {π : P}
    (hz : IsStokesStepDualCorrection a α z π) {u : U} {p : P}
    (hdiv : stokesDivergence Ω u = 0)
    (hmom : ∀ v : X[a], stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0)
    {w : U} (hw : trace[a] w = trace[a] u) :
    stokesStepDualWeakConormal α z π w = stokesStepDualCutoffLoad α u := by
  rw [stokesStepDualWeakConormal_eq_of_trace_eq hz hw]
  have hvel := hmom ⟨z, hz.1⟩
  change stokesVelocityForm Ω u z - stokesPressureForm Ω p z = 0 at hvel
  rw [stokesPressureForm_zero_of_divergence_zero p hz.2.1, sub_zero] at hvel
  change stokesVelocityForm Ω z u - stokesPressureForm Ω π u +
    stokesStepDualCutoffLoad α u = stokesStepDualCutoffLoad α u
  rw [stokesVelocityForm_symmetric Ω z u, hvel, stokesPressureForm_zero_of_divergence_zero π hdiv,
    sub_zero, zero_add]

/-- For Example 3.1.2 the reciprocal cutoff correction exists, and its weak
inlet load evaluated on any lift of the stated parabolic inlet and zero walls
is the annular cutoff-force observation of the actual weak solution. -/
theorem example_3_1_2_dualWeakInletLoad (a α : ℝ) :
    ∃ (u : U) (p : P) (z : U) (π : P),
      (∀ i : Fin 2, ((trace[a] u i) : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
        fun x ↦ (example_3_1_2 a).wallVelocity x i) ∧
      stokesDivergence Ω u = 0 ∧
      (∀ v : X[a], stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0) ∧
      IsStokesStepDualCorrection a α z π ∧
      ∀ w : U, (∀ i : Fin 2, ((trace[a] w i) : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
        fun x ↦ (example_3_1_2 a).wallVelocity x i) →
        stokesStepDualWeakConormal α z π w = stokesStepDualCutoffLoad α u := by
  obtain ⟨⟨u, p⟩, ⟨hu, hdiv, hmom⟩, _⟩ := example_3_1_2_existsUnique_weakSolution a
  obtain ⟨⟨z, π⟩, hz, _⟩ := stokesStep_existsUnique_dualCorrection a α
  refine ⟨u, p, z, π, hu, hdiv, hmom, hz, fun w hw ↦ ?_⟩
  apply stokesStepDualWeakConormal_eq_cutoffLoad hz hdiv hmom
  apply PiLp.ext
  intro i
  exact Lp.ext ((hw i).trans (hu i).symm)

/-- The prescribed weak inlet observer can be evaluated entirely on the
inlet-supported lift using the viscous and pressure pairings of the correction.
The cutoff force makes no contribution on that lift. -/
theorem stokesStepDual_exists_localInletObserver {a α : ℝ} {z : U} {π : P}
    (hz : IsStokesStepDualCorrection a α z π) {u : U} {p : P}
    (htrace : ∀ i : Fin 2, ((trace[a] u i) : V → ℝ) =ᵐ[(B).σ.restrict Γ[a]]
      fun x ↦ (example_3_1_2 a).wallVelocity x i)
    (hdiv : stokesDivergence Ω u = 0)
    (hmom : ∀ v : X[a], stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0) :
    ∃ w : U, trace[a] w = trace[a] u ∧
      (∀ i : Fin 2, fn (w i) =ᵐ[(μ).restrict {x : V | -(3 / 4 : ℝ) ≤ x 0}] 0) ∧
      stokesVelocityForm Ω z w - stokesPressureForm Ω π w = stokesStepDualCutoffLoad α u := by
  obtain ⟨w, hw, hlocal⟩ := exists_stokesStep_localInletLift a
  have htw : trace[a] w = trace[a] u := by
    apply PiLp.ext
    intro i
    exact Lp.ext ((hw i).trans (htrace i).symm)
  have h := stokesStepDualWeakConormal_eq_cutoffLoad hz hdiv hmom htw
  change stokesVelocityForm Ω z w - stokesPressureForm Ω π w +
    stokesStepDualCutoffLoad α w = stokesStepDualCutoffLoad α u at h
  rw [stokesStepDualCutoffLoad_zero_of_localLift α hlocal, add_zero] at h
  exact ⟨w, htw, hlocal, h⟩

end

end ElmanSilvesterWathen.Chapter03
