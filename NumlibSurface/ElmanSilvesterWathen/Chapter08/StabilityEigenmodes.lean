/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section03
import Numlib.Analysis.Matrix.Function.Stability
import Numlib.Analysis.ODE.LinearSystem
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Linearized Navier–Stokes stability in §8.2.1

Equation (8.22) on the complexified weak spaces is represented by
real and imaginary velocity and pressure components. The exponential
ansatz has an exact spatial mass norm, and the steady Jacobian kernel
gives a zero-frequency mode. For finite-dimensional Galerkin spaces,
the mass-weighted generator evolves all solenoidal velocity
coefficients by the matrix exponential.
-/

open Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 Chapter10

variable {d : ℕ} (Ω : Opens (FlowSpace d))

section Eigenpair

set_option synthInstance.maxSize 512
variable (E : NavierStokesL4Embedding Ω) {σD : Measure (FlowSpace d)}
  (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
  (Q : Submodule ℝ (StokesPressure Ω)) (ν : ℝ)

local notation "V₀" => homogeneousVelocitySpace Ω traceD

/-- The complex stability eigenproblem (8.22) of [elman2014finite].
The two velocity and pressure components are real and imaginary parts.
Testing against real velocities specifies the complexified relation by
linearity. Pressure components lie in the chosen pressure gauge and both
velocity components have zero weak divergence. -/
def IsNavierStokesStabilityEigenpair (u : StokesVelocity Ω) (μ : ℂ)
    (w : V₀ × V₀) (p : Q × Q) : Prop :=
  w ≠ 0 ∧ stokesDivergence Ω w.1 = 0 ∧ stokesDivergence Ω w.2 = 0 ∧
    ∀ v : V₀,
      let momentum (z : V₀) (q : Q) :=
        ν * stokesVelocityForm Ω z v + navierStokesConvection Ω E u z v +
          navierStokesConvection Ω E z u v - stokesPressureForm Ω q v
      Complex.mk (momentum w.1 p.1) (momentum w.2 p.2) =
        -μ * Complex.mk (velocityMassPairing Ω w.1 v) (velocityMassPairing Ω w.2 v)

/-- A nonzero velocity in the kernel of the steady weak Jacobian gives a
zero stability eigenvalue, provided the divergence lies in the test gauge. -/
theorem zero_stability_eigenvalue_of_singular (u : StokesVelocity Ω)
    (hdiv : ∀ v : V₀, stokesDivergence Ω v ∈ Q)
    (w : V₀) (p : Q) (hw : w ≠ 0)
    (hJ : navierStokesWeakJacobian Ω E traceD Q ν u (w, p) = 0) :
    IsNavierStokesStabilityEigenpair Ω E traceD Q ν u 0 (w, 0) (p, 0) := by
  have hc := congrArg (fun r => r.2 (⟨stokesDivergence Ω w, hdiv w⟩ : Q)) hJ
  rw [navierStokesWeakJacobian_continuity] at hc
  have hd : stokesDivergence Ω w = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    exact hc
  refine ⟨fun h => hw (congrArg Prod.fst h), hd, by simp, fun v => ?_⟩
  have hm := congrArg (fun r => r.1 v) hJ
  rw [navierStokesWeakJacobian_momentum] at hm
  simp only [neg_zero, zero_mul]
  apply Complex.ext
  · exact hm
  · simp

end Eigenpair

/-- The spatial complex $L^2$ norm, written in real and imaginary components. -/
noncomputable def navierStokesModeNorm (w : StokesVelocity Ω × StokesVelocity Ω) : ℝ :=
  Real.sqrt (‖velocityToL2 Ω w.1‖ ^ 2 + ‖velocityToL2 Ω w.2‖ ^ 2)

/-- The velocity perturbation $e^{t\lambda}w$ in real and imaginary components. -/
noncomputable def navierStokesModeVelocity (μ : ℂ)
    (w : StokesVelocity Ω × StokesVelocity Ω) (t : ℝ) :
    StokesVelocity Ω × StokesVelocity Ω :=
  let z := Complex.exp (t * μ)
  (z.re • w.1 - z.im • w.2, z.im • w.1 + z.re • w.2)

private theorem navierStokesModeNorm_scale (z : ℂ)
    (w : StokesVelocity Ω × StokesVelocity Ω) :
    navierStokesModeNorm Ω (z.re • w.1 - z.im • w.2, z.im • w.1 + z.re • w.2) =
      ‖z‖ * navierStokesModeNorm Ω w := by
  let u := velocityToL2 Ω w.1
  let v := velocityToL2 Ω w.2
  simp only [navierStokesModeNorm, map_sub, map_add, map_smul]
  change Real.sqrt (‖z.re • u - z.im • v‖ ^ 2 + ‖z.im • u + z.re • v‖ ^ 2) =
    ‖z‖ * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2)
  have he : ‖z.re • u - z.im • v‖ ^ 2 + ‖z.im • u + z.re • v‖ ^ 2 =
      ‖z‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_add_sq_real, Complex.sq_norm, Complex.normSq_apply]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The exponential factor in the linear stability ansatz changes the
velocity norm by exactly $e^{t\operatorname{Re}\lambda}$. -/
theorem navierStokesModeNorm_at (μ : ℂ) (w : StokesVelocity Ω × StokesVelocity Ω) (t : ℝ) :
    navierStokesModeNorm Ω (navierStokesModeVelocity Ω μ w t) =
      Real.exp (μ.re * t) * navierStokesModeNorm Ω w := by
  rw [navierStokesModeVelocity, navierStokesModeNorm_scale, Complex.norm_exp,
    Complex.re_ofReal_mul, mul_comm t]

private theorem navierStokesModeNorm_pos (w : StokesVelocity Ω × StokesVelocity Ω)
    (hw : w ≠ 0) : 0 < navierStokesModeNorm Ω w := by
  rw [navierStokesModeNorm, Real.sqrt_pos]
  have h (v : StokesVelocity Ω) (hv : v ≠ 0) : 0 < ‖velocityToL2 Ω v‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr
      (fun hz => hv ((Chapter10.velocityToL2_injective Ω) (hz.trans (map_zero _).symm))))
  rcases eq_or_ne w.1 0 with h₁ | h₁
  · have h₂ : w.2 ≠ 0 := fun h₂ => hw (Prod.ext h₁ h₂)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (h _ h₂)
  · exact add_pos_of_pos_of_nonneg (h _ h₁) (sq_nonneg _)

/-- A nonzero velocity mode tends to zero exactly when the eigenvalue has
negative real part. In the neutral case its norm is constant, and for a
positive real part its norm strictly increases to infinity. -/
theorem navierStokes_mode_decay (μ : ℂ) (w : StokesVelocity Ω × StokesVelocity Ω)
    (hw : w ≠ 0) :
    let f := fun t => navierStokesModeNorm Ω (navierStokesModeVelocity Ω μ w t)
    (Tendsto f atTop (𝓝 0) ↔ μ.re < 0) ∧
      (μ.re = 0 → ∀ t, f t = navierStokesModeNorm Ω w) ∧
      (0 < μ.re → StrictMono f ∧ Tendsto f atTop atTop) := by
  dsimp only
  simp_rw [navierStokesModeNorm_at]
  let K := navierStokesModeNorm Ω w
  have hK : 0 < K := navierStokesModeNorm_pos Ω w hw
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro hlim
    by_contra h
    have hμ : 0 ≤ μ.re := le_of_not_gt h
    have he : ∀ᶠ t : ℝ in atTop, K ≤ Real.exp (μ.re * t) * K := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact le_mul_of_one_le_left hK.le (Real.one_le_exp (mul_nonneg hμ ht))
    exact hK.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hlim he)
  · intro h
    have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h)
    simpa only [Function.comp_apply, id_eq, zero_mul] using he.mul_const K
  · intro h t
    simp [h]
  · intro h
    refine ⟨fun s t hst => ?_, ?_⟩
    · exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hst h)) hK
    · exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop h)).atTop_mul_const hK

open scoped Matrix.Norms.L2Operator

section FiniteStability

set_option synthInstance.maxSize 512
variable {d n : ℕ} (Ω : Opens (FlowSpace d))
  {solenoidal : Submodule ℝ (StokesVelocity Ω)}

local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- The (L^2) mass matrix on the chosen solenoidal Galerkin velocity space. -/
noncomputable def navierStokesStabilityMass (φ : Module.Basis (Fin n) ℝ solenoidal) : Mat :=
  Matrix.gram ℝ (fun i => velocityToL2 Ω (φ i))

/-- The velocity mass matrix in an independent basis is positive definite. -/
theorem navierStokesStabilityMass_posDef (φ : Module.Basis (Fin n) ℝ solenoidal) :
    (navierStokesStabilityMass Ω φ).PosDef := by
  apply Matrix.posDef_gram_of_linearIndependent
  exact φ.linearIndependent.map'
    ((velocityToL2 Ω).toLinearMap.comp solenoidal.subtype)
    (LinearMap.ker_eq_bot.mpr
      ((Chapter10.velocityToL2_injective Ω).comp Subtype.val_injective))

/-- The viscous term and both convection derivatives restricted to the
solenoidal Galerkin velocity space. -/
noncomputable def navierStokesStabilityStiffness (E : NavierStokesL4Embedding Ω)
    (ν : ℝ) (u : StokesVelocity Ω) (φ : Module.Basis (Fin n) ℝ solenoidal) : Mat :=
  SesqForm.gramMatrix (navierStokesLinearizedVelocityForm Ω E ν u u)
    (fun i => (φ i : StokesVelocity Ω))

/-- The generator of the mass-weighted finite-dimensional velocity evolution. -/
noncomputable def navierStokesStabilityGenerator (E : NavierStokesL4Embedding Ω)
    (ν : ℝ) (u : StokesVelocity Ω) (φ : Module.Basis (Fin n) ℝ solenoidal) :
    Matrix (Fin n) (Fin n) ℂ :=
  -((navierStokesStabilityMass Ω φ).complexify⁻¹ *
    (navierStokesStabilityStiffness Ω E ν u φ).complexify)

/-- The generator solves the velocity pencil (M G = -K) of (8.22). -/
theorem navierStokesStabilityGenerator_spec (E : NavierStokesL4Embedding Ω)
    (ν : ℝ) (u : StokesVelocity Ω) (φ : Module.Basis (Fin n) ℝ solenoidal) :
    (navierStokesStabilityMass Ω φ).complexify * navierStokesStabilityGenerator Ω E ν u φ =
      -(navierStokesStabilityStiffness Ω E ν u φ).complexify := by
  have hM := (Matrix.isUnit_complexify_iff (navierStokesStabilityMass Ω φ)).mpr
    (navierStokesStabilityMass_posDef Ω φ).isUnit
  rw [navierStokesStabilityGenerator, Matrix.mul_neg, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.one_mul]

/-- The exponential trajectory has the prescribed initial coefficients and
solves the mass-weighted Galerkin momentum equation at every time. -/
theorem navierStokes_finiteLinearEvolution_solves (E : NavierStokesL4Embedding Ω)
    (ν : ℝ) (u : StokesVelocity Ω) (φ : Module.Basis (Fin n) ℝ solenoidal) (x : Fin n → ℂ) :
    let G := navierStokesStabilityGenerator Ω E ν u φ
    let y := fun t : ℝ => Matrix.mulVec (NormedSpace.exp (t • G)) x
    y 0 = x ∧ ∀ t : ℝ,
      (navierStokesStabilityMass Ω φ).complexify.mulVec (deriv y t) =
        -((navierStokesStabilityStiffness Ω E ν u φ).complexify.mulVec (y t)) := by
  intro G y
  refine ⟨by simp [y], fun t => ?_⟩
  have h := (ODE.hasDerivAt_exp_smul_mulVec G x t).deriv
  change deriv y t = G.mulVec (y t) at h
  rw [h, Matrix.mulVec_mulVec, navierStokesStabilityGenerator_spec, Matrix.neg_mulVec]

/-- The solenoidal Galerkin velocity evolution decays in operator norm
exactly when its mass-weighted generator has strict left-half-plane spectrum. -/
theorem navierStokes_finiteLinearStability (E : NavierStokesL4Embedding Ω)
    (ν : ℝ) (u : StokesVelocity Ω) (φ : Module.Basis (Fin n) ℝ solenoidal) :
    let G := navierStokesStabilityGenerator Ω E ν u φ
    Tendsto (fun t : ℝ => NormedSpace.exp (t • G)) atTop (𝓝 0) ↔
      ∀ z ∈ spectrum ℂ G, z.re < 0 :=
  Matrix.tendsto_exp_smul_zero_iff_spectrum_re_neg _

/-- Every initial coefficient velocity decays when the Galerkin generator
has strict left-half-plane spectrum. -/
theorem navierStokes_finiteLinearEvolution_tendsto_zero (E : NavierStokesL4Embedding Ω)
    (ν : ℝ) (u : StokesVelocity Ω) (φ : Module.Basis (Fin n) ℝ solenoidal)
    (h : ∀ z ∈ spectrum ℂ (navierStokesStabilityGenerator Ω E ν u φ), z.re < 0)
    (x : EuclideanSpace ℂ (Fin n)) :
    Tendsto (fun t : ℝ =>
      Matrix.toEuclideanLin (NormedSpace.exp (t • navierStokesStabilityGenerator Ω E ν u φ)) x)
      atTop (𝓝 0) := by
  have hG := (navierStokes_finiteLinearStability Ω E ν u φ).mpr h
  refine squeeze_zero_norm (fun t => Matrix.norm_toEuclideanLin_apply_le _ _) ?_
  simpa only [norm_zero, zero_mul] using hG.norm.mul_const ‖x‖

end FiniteStability

end ElmanSilvesterWathen.Chapter08
