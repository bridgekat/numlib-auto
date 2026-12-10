/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.PressureGradient

/-!
# Elman, Silvester and Wathen, Chapter 9: Physical pressure Poisson equation in a fractional step

This module accompanies Chapter 9 of [elman2014finite]. The pressure correction gradient has Sobolev
velocity components when the correction potential has two square-integrable weak derivatives.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter03 EuclideanSpace Filter MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

noncomputable section

variable {d : ℕ} (Ω : Opens (FlowSpace d))

local notation "H[" k "]" => SobolevEuclidean d k 2 Ω
local notation "U" => StokesVelocity Ω
local notation "b" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin d) ℝ)
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)
local notation "lower" => toLowerOrderL ℝ b 2 Ω volume (by decide : 1 ≤ 2)

/-- The pressure correction gradient has Sobolev velocity components when
the correction potential has two square-integrable weak derivatives. -/
def fractionalStepPressureGradient (p : H[2]) : U :=
  WithLp.toLp 2 fun i => partialDerivL ℝ b 2 Ω volume i p

/-- The weak divergence of the correction gradient is the weak Laplacian. -/
theorem fractionalStepPressureGradient_divergence (p : H[2]) :
    stokesDivergence Ω (fractionalStepPressureGradient Ω p) = sobolevLaplacianL Ω p := by
  rw [stokesDivergence_apply, sobolevLaplacianL_apply]
  exact Finset.sum_congr rfl fun i _ => weakDeriv_partialDerivL i p _

/-- The pressure-gradient form against the correction gradient is the
physical scalar Dirichlet form. -/
theorem fractionalStepPressureGradient_form (p : H[2]) (q : H[1]) :
    pressureGradientForm Ω q (fractionalStepPressureGradient Ω p) =
      Elliptic.dirichletForm Ω (lower p) q := by
  rw [pressureGradientForm_apply, Elliptic.dirichletForm_apply_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fractionalStepPressureGradient, PiLp.toLp_apply, fnL_partialDerivL,
    weakDeriv_toLowerOrderL_single]
  exact real_inner_comm _ _

variable {Ω} {B : BoundaryData Ω} (T : B.TraceFamily)

local notation "NT" => pressureGradientNormalTrace T Set.univ

set_option maxHeartbeats 1000000 in
-- Compare the physical normal trace component by component.
/-- The normal component of the correction gradient is the physical
normal derivative of its potential. -/
theorem fractionalStepPressureGradient_normalTrace (p : H[2]) :
    (NT (fractionalStepPressureGradient Ω p) : FlowSpace d → ℝ) =ᵐ[B.σ] T.normalTrace p := by
  let w := fractionalStepPressureGradient Ω p
  have ht : (NT w : FlowSpace d → ℝ) =ᵐ[B.σ]
      (fun x => ∑ i, B.ν x i * (T.traceL 2 p₂ (w i)) x) := by
    simpa only [Measure.restrict_univ] using (pressureGradientNormalTrace_ae_eq T Set.univ w)
  refine ht.trans (Eventually.of_forall fun x => ?_)
  simp only [BoundaryData.TraceFamily.normalTrace, w, fractionalStepPressureGradient,
    PiLp.toLp_apply]

set_option maxHeartbeats 1300000 in
-- Apply the linear weak divergence and normal trace to the same velocity correction.
/-- The physical correction specifies the pressure Poisson equation and its
Neumann datum. The datum is the normal velocity removed by the correction,
divided by the time step. -/
theorem fractionalStepPressure_poisson_and_normal
    {k : ℝ} (hk : k ≠ 0) (v u : U) (p : H[2])
    (hc : v - u = k • fractionalStepPressureGradient Ω p)
    (hdiv : stokesDivergence Ω u = 0) :
    sobolevLaplacianL Ω p = k⁻¹ • stokesDivergence Ω v ∧
      T.normalTrace p =ᵐ[B.σ] fun x => k⁻¹ * (NT v x - NT u x) := by
  constructor
  · have h := congrArg (stokesDivergence Ω) hc
    rw [map_sub, hdiv, sub_zero, map_smul, fractionalStepPressureGradient_divergence] at h
    rw [h, smul_smul, inv_mul_cancel₀ hk, one_smul]
  · have h := congrArg NT hc
    rw [map_sub, map_smul] at h
    let s := NT (fractionalStepPressureGradient Ω p)
    have h' : s = k⁻¹ • (NT v - NT u) := by
      rw [h, smul_smul, inv_mul_cancel₀ hk, one_smul]
    refine (fractionalStepPressureGradient_normalTrace T p).symm.trans ?_
    change (s : FlowSpace d → ℝ) =ᵐ[B.σ] _
    rw [h']
    simpa only [Measure.restrict_univ] using
      ((Lp.coeFn_smul k⁻¹ (NT v - NT u)).trans
        ((Lp.coeFn_sub (NT v) (NT u)).mono fun x hx => by
          rw [Pi.smul_apply, smul_eq_mul, hx]; rfl))

/-- Identical intermediate and corrected normal velocities yield the
homogeneous Neumann condition for the correction potential. -/
theorem fractionalStepPressure_homogeneousNeumann
    {k : ℝ} (hk : k ≠ 0) (v u : U) (p : H[2])
    (hc : v - u = k • fractionalStepPressureGradient Ω p)
    (hdiv : stokesDivergence Ω u = 0) (hN : NT v = NT u) :
    T.normalTrace p =ᵐ[B.σ] 0 := by
  simpa only [hN, sub_self, mul_zero, Pi.zero_def] using
    (fractionalStepPressure_poisson_and_normal T hk v u p hc hdiv).2

set_option maxHeartbeats 1600000 in
-- The corrected velocity is orthogonal to every weak gradient by Green's formula.
/-- The physical weak pressure equation for a correction with a
solenoidal, impermeable final velocity. -/
theorem fractionalStepPressure_weakNeumann
    (k : ℝ) (v u : U) (p : H[2])
    (hc : v - u = k • fractionalStepPressureGradient Ω p)
    (hdiv : stokesDivergence Ω u = 0) (hN : NT u = 0) (q : H[1]) :
    k * Elliptic.dirichletForm Ω (lower p) q = pressureGradientForm Ω q v := by
  have hD : pressureGradientNormalTrace T (∅ : Set (FlowSpace d))ᶜ u = 0 := by
    exact Eq.mpr (congrArg (fun Γ : Set (FlowSpace d) =>
      pressureGradientNormalTrace T Γ u = 0)
      (Set.compl_empty : (∅ : Set (FlowSpace d))ᶜ = Set.univ)) hN
  have hu := pressureGradientForm_green T MeasurableSet.empty q u hD
  have hz : pressureGradientBoundaryForm T (∅ : Set (FlowSpace d)) q u = 0 := by
    simp [pressureGradientBoundaryForm_apply]
  rw [conformingPressureDivergenceForm_apply] at hu
  change pressureGradientForm Ω q u = -⟪weakDeriv q 0, stokesDivergence Ω u⟫_ℝ + _ at hu
  rw [hdiv, inner_zero_right, neg_zero, hz, add_zero] at hu
  have h := congrArg (pressureGradientForm Ω q) hc
  rw [map_sub, hu, sub_zero, map_smul, smul_eq_mul, fractionalStepPressureGradient_form] at h
  exact h.symm

end

end ElmanSilvesterWathen.Chapter09
