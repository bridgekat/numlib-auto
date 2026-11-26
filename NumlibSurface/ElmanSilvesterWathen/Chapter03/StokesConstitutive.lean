/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Introduction

/-! # Stress-divergence and pressure forms of Stokes

The discussion following §3.5 of [elman2014finite] relates the symmetric
gradient law to the Stokes momentum equation and to the Lamé penalty.
The physical traction is the total stress applied to the outward normal.
A pressure shift changes this traction by the corresponding normal force.
-/

namespace ElmanSilvesterWathen.Chapter03

open EuclideanSpace Matrix Set ContinuousLinearMap Filter TopologicalSpace
open scoped Gradient Laplacian Matrix

noncomputable section

variable {n : ℕ}
local notation "V" => FlowSpace n
local notation "T" => Matrix (Fin n) (Fin n) ℝ

/-- The total Stokes stress, including the isotropic pressure contribution. -/
def stokesStress (μ : ℝ) (u : V → V) (p : V → ℝ) (x : V) : T :=
  (2 * μ) • rateOfStrain u x - p x • 1

/-- The natural force prescribed by the stress formulation is the total
stress applied to the physical outward normal. -/
def stokesPhysicalTraction (μ : ℝ) (u : V → V) (p : V → ℝ) (x N : V) : V :=
  WithLp.toLp 2 (stokesStress μ u p x *ᵥ N.ofLp)

private theorem stokesStress_shear_part_eq (μ : ℝ) (u : V → V) :
    newtonianShearStress μ 0 u = (2 * μ) • strain u := by
  funext x
  simp [newtonianShearStress]

private theorem tensorDivergence_pressure (p : V → ℝ) {x : V}
    (hp : DifferentiableAt ℝ p x) :
    tensorDivergence (fun y => p y • (1 : T)) x = ∇ p x := by
  let L : ℝ →L[ℝ] T := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : T)
  have hd := (L.hasFDerivAt.comp x hp.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => p y • (1 : T)) x = _ at hd
  ext i
  rw [tensorDivergence_apply, hd, EuclideanSpace.gradient_apply]
  simp only [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  simp

/-- With constant viscosity, the stress divergence is the viscous vector
Laplacian plus the gradient of velocity divergence, minus the pressure gradient. -/
theorem constitutiveStokesForms {Ω : Set V} (hΩ : IsOpen Ω)
    (μ : ℝ) {u : V → V} {p : V → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hp : DifferentiableOn ℝ p Ω) {x : V} (hx : x ∈ Ω) :
    tensorDivergence (stokesStress μ u p) x =
      μ • (Δ u x + ∇ (EuclideanSpace.div u) x) - ∇ p x := by
  let S : V → Fin n → Fin n → ℝ := (2 * μ) • strain u
  let P : V → Fin n → Fin n → ℝ := fun y => p y • (1 : T)
  have hs : DifferentiableAt ℝ S x := by
    have h := contDiffOn_newtonianShearStress hΩ μ 0 hu
    rw [show (fun (x : V) (i j : Fin n) => newtonianShearStress μ 0 u x i j) =
        S from stokesStress_shear_part_eq μ u] at h
    exact (h.differentiableOn one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)
  have hpx := hp.differentiableAt (hΩ.mem_nhds hx)
  let L : ℝ →L[ℝ] (Fin n → Fin n → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : T)
  have hdP : DifferentiableAt ℝ P x := L.differentiableAt.comp x hpx
  have hd : fderiv ℝ (stokesStress μ u p) x = fderiv ℝ S x - fderiv ℝ P x := by
    change fderiv ℝ (fun y => S y - P y) x = _
    exact fderiv_fun_sub hs hdP
  have hsplit : tensorDivergence (stokesStress μ u p) x =
      tensorDivergence S x - tensorDivergence P x := by
    ext i
    change (∑ j, fderiv ℝ (stokesStress μ u p) x (EuclideanSpace.single j 1) i j) =
      (∑ j, fderiv ℝ S x (EuclideanSpace.single j 1) i j) -
        ∑ j, fderiv ℝ P x (EuclideanSpace.single j 1) i j
    rw [hd, ← Finset.sum_sub_distrib]
    rfl
  rw [hsplit, tensorDivergence_pressure p hpx]
  change tensorDivergence ((2 * μ) • strain u) x - ∇ p x = _
  rw [tensorDivergence_const_smul, tensorDivergence_strain (hu.contDiffAt (hΩ.mem_nhds hx)),
    smul_smul, show 2 * μ * (1 / 2) = μ by ring]
  rfl

/-- For an incompressible velocity, the stress-divergence momentum balance
is equivalent to the unforced steady Stokes momentum balance. -/
theorem stokesStress_divergence_eq_zero_iff {Ω : Set V} (hΩ : IsOpen Ω) (μ : ℝ)
    {u : V → V} {p : V → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hp : DifferentiableOn ℝ p Ω)
    (hdiv : EqOn (EuclideanSpace.div u) 0 Ω) :
    EqOn (tensorDivergence (stokesStress μ u p)) 0 Ω ↔
      EqOn (fun x => -μ • Δ u x + ∇ p x) 0 Ω := by
  have hg (x : V) (hx : x ∈ Ω) : ∇ (EuclideanSpace.div u) x = 0 := by
    have hN : ∀ᶠ y in nhds x, y ∈ Ω := hΩ.mem_nhds hx
    have h : EuclideanSpace.div u =ᶠ[nhds x] (0 : V → ℝ) :=
      hN.mono fun y hy => hdiv hy
    rw [gradient, h.fderiv_eq (𝕜 := ℝ)]
    simp
  have he (x : V) (hx : x ∈ Ω) : tensorDivergence (stokesStress μ u p) x =
      -(-μ • Δ u x + ∇ p x) := by
    rw [constitutiveStokesForms hΩ μ hu hp hx, hg x hx, add_zero]
    simp [neg_smul, sub_eq_add_neg, add_comm]
  constructor <;> intro h x hx
  · exact neg_eq_zero.mp ((he x hx).symm.trans (h hx))
  · have hz : -μ • Δ u x + ∇ p x = 0 := h hx
    rw [he x hx, hz, neg_zero]
    rfl

/-- Eliminating the pressure from the compressible constraint gives
the constitutive law with volumetric Lamé stress. -/
theorem stokesStress_eq_lame (μ lam : ℝ) (hlam : lam ≠ 0)
    {u : V → V} {p : V → ℝ} {x : V} (hc : EuclideanSpace.div u x + p x / lam = 0) :
    stokesStress μ u p x =
      (2 * μ) • rateOfStrain u x + (lam * EuclideanSpace.div u x) • (1 : T) := by
  have hp : -p x = lam * EuclideanSpace.div u x := by
    have h := (div_eq_iff hlam).mp (eq_neg_of_add_eq_zero_right hc)
    rw [h]
    ring
  rw [stokesStress, sub_eq_add_neg, ← neg_smul, hp]

/-- Shifting pressure by a scalar potential changes the physical traction
by the corresponding inward normal force. -/
theorem stokesPhysicalTraction_pressure_shift (μ : ℝ) (u : V → V) (p Ξ : V → ℝ) (x N : V) :
    stokesPhysicalTraction μ u (p + Ξ) x N =
      stokesPhysicalTraction μ u p x N - Ξ x • N := by
  have hs : stokesStress μ u (p + Ξ) x =
      stokesStress μ u p x - Ξ x • (1 : T) := by
    simp only [stokesStress, Pi.add_apply, add_smul, sub_add_eq_sub_sub]
  rw [stokesPhysicalTraction, hs, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

end

end ElmanSilvesterWathen.Chapter03
