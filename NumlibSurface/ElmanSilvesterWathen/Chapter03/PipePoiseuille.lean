/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section01

/-! # Poiseuille flow in a circular pipe

The discussion following §3.5 of [elman2014finite] describes fully developed
flow in a pipe with circular cross-section. The two transverse coordinates
give a radial quadratic velocity and a transverse Laplacian of minus four
times its coefficient. The pressure falls linearly along the pipe.
-/

namespace ElmanSilvesterWathen.Chapter03

open EuclideanSpace Set ContinuousLinearMap
open scoped Gradient Laplacian

noncomputable section

local notation "V" => FlowSpace 3

/-- The infinite straight pipe with circular cross-section and axial coordinate zero. -/
def circularPipe (R : ℝ) : Set V := {x | x 1 ^ 2 + x 2 ^ 2 < R ^ 2}

/-- The cylindrical wall of the circular pipe, as a level set of the transverse radius. -/
def circularPipeWall (R : ℝ) : Set V := {x | x 1 ^ 2 + x 2 ^ 2 = R ^ 2}

/-- The pressure-driven velocity in a circular pipe at viscosity $\nu$. -/
def pipePoiseuilleVelocity (R ν G : ℝ) (x : V) : V :=
  (G / (4 * ν) * (R ^ 2 - x 1 ^ 2 - x 2 ^ 2)) • EuclideanSpace.single 0 1

/-- The pressure with axial drop $G$ and reference value $p_0$. -/
def pipePoiseuillePressure (G p₀ : ℝ) (x : V) : ℝ := p₀ - G * x 0

private def pipeProfile (R a : ℝ) (x : V) : ℝ :=
  a * (R ^ 2 - x 1 ^ 2 - x 2 ^ 2)

private theorem pipeProfile_contDiff {R a : ℝ} : ContDiff ℝ 2 (pipeProfile R a) := by
  unfold pipeProfile
  fun_prop

private theorem pipeProfile_fderiv (R a : ℝ) (x y : V) :
    fderiv ℝ (pipeProfile R a) x y = -2 * a * (x 1 * y 1 + x 2 * y 2) := by
  let f (i : Fin 3) := (EuclideanSpace.proj i : V →L[ℝ] ℝ)
  have h (i : Fin 3) :=
    ((f i).hasFDerivAt (x := x)).pow 2
  have hd := (((hasFDerivAt_const (R ^ 2) x).sub (h 1)).sub (h 2)).const_mul a
  have hv := congrArg (fun D : V →L[ℝ] ℝ => D y) hd.fderiv
  change fderiv ℝ (pipeProfile R a) x y = _ at hv
  rw [hv]
  simp [f, smul_eq_mul]
  ring

private theorem pipeProfile_laplacian (R a : ℝ) (x : V) :
    Δ (pipeProfile R a) x = -4 * a := by
  rw [EuclideanSpace.laplacian_eq_sum_fderiv_fderiv_single]
  have hd : DifferentiableAt ℝ (fderiv ℝ (pipeProfile R a)) x :=
    ((pipeProfile_contDiff.contDiffAt (x := x)).fderiv_right (m := 1)
      (by decide)).differentiableAt one_ne_zero
  have h (i : Fin 3) :
      fderiv ℝ (fderiv ℝ (pipeProfile R a)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y => fderiv ℝ (pipeProfile R a) y (EuclideanSpace.single i 1))
          x (EuclideanSpace.single i 1) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  simp_rw [h, pipeProfile_fderiv]
  rw [Fin.sum_univ_three]
  simp only [EuclideanSpace.single, PiLp.single_apply]
  norm_num
  change -(fderiv ℝ (fun y => 2 * a * (EuclideanSpace.proj 1 : V →L[ℝ] ℝ) y) x)
      (EuclideanSpace.single 1 1) +
    -(fderiv ℝ (fun y => 2 * a * (EuclideanSpace.proj 2 : V →L[ℝ] ℝ) y) x)
      (EuclideanSpace.single 2 1) = _
  have hproj (i : Fin 3) :
      fderiv ℝ (fun y => 2 * a * (EuclideanSpace.proj i : V →L[ℝ] ℝ) y) x =
        (2 * a) • EuclideanSpace.proj i :=
    (((EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul (2 * a)).fderiv
  rw [hproj 1, hproj 2]
  simp [smul_eq_mul]
  ring

private theorem pipePoiseuilleVelocity_laplacian (R ν G : ℝ) (x : V) :
    Δ (pipePoiseuilleVelocity R ν G) x =
      (-4 * (G / (4 * ν))) • EuclideanSpace.single 0 1 := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ) : V)
  have h := (pipeProfile_contDiff (R := R) (a := G / (4 * ν))).contDiffAt (x := x)
  change Δ (L ∘ pipeProfile R (G / (4 * ν))) x = _
  rw [h.laplacian_CLM_comp_left, Function.comp_apply, pipeProfile_laplacian]
  rfl

private theorem pipePoiseuilleVelocity_div (R ν G : ℝ) (x : V) :
    EuclideanSpace.div (pipePoiseuilleVelocity R ν G) x = 0 := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ) : V)
  have h := ((pipeProfile_contDiff (R := R) (a := G / (4 * ν))).differentiable
    (by decide) x).hasFDerivAt
  have hd := (L.hasFDerivAt.comp x h).fderiv
  change fderiv ℝ (pipePoiseuilleVelocity R ν G) x = _ at hd
  rw [EuclideanSpace.div, hd]
  simp only [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, pipeProfile_fderiv, Fin.sum_univ_three,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  norm_num

private theorem pipePoiseuillePressure_gradient (G p₀ : ℝ) (x : V) :
    ∇ (pipePoiseuillePressure G p₀) x = (-G) • EuclideanSpace.single 0 1 := by
  ext i
  rw [EuclideanSpace.gradient_apply]
  let f := (EuclideanSpace.proj 0 : V →L[ℝ] ℝ)
  have hd := ((hasFDerivAt_const p₀ x).sub (f.hasFDerivAt.const_mul G)).fderiv
  change fderiv ℝ (pipePoiseuillePressure G p₀) x = _ at hd
  rw [hd]
  simp [f, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, eq_comm]

/-- In a circular pipe the radial parabolic profile and axial linear pressure
satisfy the unforced steady Stokes equations and vanish in velocity on the wall.
The viscous term uses the physical viscosity $\nu>0$. -/
theorem pipePoiseuille (R ν G p₀ : ℝ) (hν : 0 < ν) :
    (∀ x ∈ circularPipe R,
      -ν • Δ (pipePoiseuilleVelocity R ν G) x + ∇ (pipePoiseuillePressure G p₀) x = 0 ∧
        EuclideanSpace.div (pipePoiseuilleVelocity R ν G) x = 0) ∧
      EqOn (pipePoiseuilleVelocity R ν G) 0 (circularPipeWall R) := by
  constructor
  · intro x _
    refine ⟨?_, pipePoiseuilleVelocity_div R ν G x⟩
    rw [pipePoiseuilleVelocity_laplacian, pipePoiseuillePressure_gradient, smul_smul, ← add_smul]
    have h : -ν * (-4 * (G / (4 * ν))) + -G = 0 := by
      field_simp [hν.ne']
      ring
    rw [h, zero_smul]
  · intro x hx
    change x 1 ^ 2 + x 2 ^ 2 = R ^ 2 at hx
    have h : R ^ 2 - x 1 ^ 2 - x 2 ^ 2 = 0 := by linarith only [hx]
    simp [pipePoiseuilleVelocity, h]

/-- The same axial profile solves the unforced steady Navier–Stokes equations
because its convective derivative vanishes. -/
theorem pipePoiseuille_steadyNavierStokes (R ν G p₀ : ℝ) (hν : 0 < ν) :
    SteadyNavierStokesEquations (circularPipe R) ν (pipePoiseuilleVelocity R ν G)
      (pipePoiseuillePressure G p₀) 0 := by
  let u := pipePoiseuilleVelocity R ν G
  have hc (x : V) : VectorField.transportDeriv u u x = 0 := by
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ) : V)
    have h := ((pipeProfile_contDiff (R := R) (a := G / (4 * ν))).differentiable
      (by decide) x).hasFDerivAt
    have hd := (L.hasFDerivAt.comp x h).fderiv
    change fderiv ℝ u x = _ at hd
    rw [VectorField.transportDeriv, hd, ContinuousLinearMap.comp_apply, pipeProfile_fderiv]
    simp [u, pipePoiseuilleVelocity, L, PiLp.smul_apply]
  intro x hx
  have h := (pipePoiseuille R ν G p₀ hν).1 x hx
  rw [hc, add_zero, ← neg_smul]
  exact h

end

end ElmanSilvesterWathen.Chapter03
