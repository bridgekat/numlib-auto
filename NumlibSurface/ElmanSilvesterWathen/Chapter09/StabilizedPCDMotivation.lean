/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PressureGradient

/-!
# Motivation for stabilized pressure convection–diffusion preconditioning

The commutator in (9.13) of [elman2014finite] gives an exact resolvent defect
for the two compositions in (9.19). The operator norm bound depends on the
two inverse norms. It is stated for bounded isomorphisms with divergence
acting between their domains. A boundary-value application requires those
realizations and the corresponding divergence domain mapping. At interior
points the differential defect consists of derivatives of the wind. The
discrete identity in (9.20) uses separate velocity and pressure masses. The
stabilized Schur block includes the
additional term $Q_p^{-1} C$. The continuous formulas use divergence,
and the discrete block $B$ uses the negative-divergence convention on
both sides of the comparison.

## Deviations from the source

* **Equations (9.19)–(9.20)** (reading). The approximate equalities are
  expressed as exact defects. The stabilized defect also exhibits the effect
  of replacing the discrete divergence–gradient product by $A_p$.
-/

namespace ElmanSilvesterWathen.Chapter09

open ContinuousLinearMap Matrix MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal Laplacian Topology

set_option autoImplicit false

section BoundedRealizations

variable {U₀ U P₀ P X : Type*}
  [NormedAddCommGroup U₀] [NormedSpace ℝ U₀]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For bounded invertible realizations $L_v$ and $L_p$, let
$E=D L_v-L_p D_0$, where $D_0$ acts between the operator domains and $D$
acts between their target spaces. The difference in (9.19), composed on the
right with the pressure gradient $G$, is $-L_p^{-1} E L_v^{-1} G$. The domain
norms may differ from the target norms. -/
theorem pressureResolvent_defect (Lv : U₀ ≃L[ℝ] U) (Lp : P₀ ≃L[ℝ] P)
    (D₀ : U₀ →L[ℝ] P₀) (D : U →L[ℝ] P) (G : X →L[ℝ] U) :
    let E := D.comp Lv.toContinuousLinearMap - Lp.toContinuousLinearMap.comp D₀
    let V := Lv.symm.toContinuousLinearMap.comp G
    D₀.comp V - Lp.symm.toContinuousLinearMap.comp (D.comp G) =
      -(Lp.symm.toContinuousLinearMap.comp (E.comp V)) := by
  ext p
  simp

/-- The norm of the defect in (9.19) is bounded by
$\|L_p^{-1}\|\|E\|\|L_v^{-1}\|\|G\|$ for the chosen operator norms. -/
theorem pressureResolvent_defect_norm_le (Lv : U₀ ≃L[ℝ] U) (Lp : P₀ ≃L[ℝ] P)
    (D₀ : U₀ →L[ℝ] P₀) (D : U →L[ℝ] P) (G : X →L[ℝ] U) :
    let E := D.comp Lv.toContinuousLinearMap - Lp.toContinuousLinearMap.comp D₀
    let V := Lv.symm.toContinuousLinearMap.comp G
    ‖D₀.comp V - Lp.symm.toContinuousLinearMap.comp (D.comp G)‖ ≤
      ‖Lp.symm.toContinuousLinearMap‖ *
        (‖E‖ * (‖Lv.symm.toContinuousLinearMap‖ * ‖G‖)) := by
  dsimp only
  rw [pressureResolvent_defect, norm_neg]
  exact (opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left
      ((opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)))
      (norm_nonneg _))

end BoundedRealizations

section ClassicalComposition

variable {d : ℕ} {x : FlowSpace d} {p : FlowSpace d → ℝ}
  {w u : FlowSpace d → FlowSpace d}

/-- The interior differential identity behind (9.19) of [elman2014finite].
If the velocity solution
satisfies $L_v u=\nabla p$ near an interior point, then
$L_p(\operatorname{div} u)=\Delta p-Eu$ at that point. The correction $Eu$
is the sum of the first-derivative products in (9.13). -/
theorem stabilizedPressureConvectionDiffusion_motivation (ν : ℝ)
    (hu : ContDiffAt ℝ 3 u x) (hw : DifferentiableAt ℝ w x)
    (hLu : pressureConvectionDiffusionOperator ν w u =ᶠ[𝓝 x] gradient p) :
    pressureConvectionDiffusionOperator ν w (EuclideanSpace.div u) x =
      (Δ p) x -
        ∑ i : Fin d, (fderiv ℝ u x (fderiv ℝ w x (EuclideanSpace.single i 1))) i := by
  have hdiv : EuclideanSpace.div (pressureConvectionDiffusionOperator ν w u) x = (Δ p) x := by
    rw [← EuclideanSpace.div_gradient_eq_laplacian]
    simp only [EuclideanSpace.div, hLu.fderiv_eq]
  have hE := pressureCommutator_eq_sum ν hu hw
  rw [pressureConvectionDiffusionCommutator, Pi.sub_apply, hdiv] at hE
  linarith only [hE]

/-- Let $u$ solve $L_v u=\nabla p$ locally and let $q$ satisfy $L_p q=\Delta p$
at the point. The pressure error between the two compositions in (9.19) satisfies
$L_p(\operatorname{div}u-q)=-Eu$ at the interior point. -/
theorem stabilizedPressureConvectionDiffusion_pressureError (ν : ℝ) {q : FlowSpace d → ℝ}
    (hu : ContDiffAt ℝ 3 u x) (hq : ContDiffAt ℝ 2 q x)
    (hw : DifferentiableAt ℝ w x)
    (hLu : pressureConvectionDiffusionOperator ν w u =ᶠ[𝓝 x] gradient p)
    (hLq : pressureConvectionDiffusionOperator ν w q x = (Δ p) x) :
    pressureConvectionDiffusionOperator ν w (EuclideanSpace.div u - q) x =
      -pressureConvectionDiffusionCommutator ν w u x := by
  have hdiv : ContDiffAt ℝ 2 (EuclideanSpace.div u) x := by
    unfold EuclideanSpace.div
    apply ContDiffAt.sum
    intro i _
    let eval := ContinuousLinearMap.apply ℝ (FlowSpace d) (EuclideanSpace.single i (1 : ℝ))
    exact (EuclideanSpace.proj i).contDiff.contDiffAt.comp x
      (eval.contDiff.contDiffAt.comp x (hu.fderiv_right (m := 2) (by decide)))
  have hsub :
      pressureConvectionDiffusionOperator ν w (EuclideanSpace.div u - q) x =
        pressureConvectionDiffusionOperator ν w (EuclideanSpace.div u) x -
          pressureConvectionDiffusionOperator ν w q x := by
    simp only [pressureConvectionDiffusionOperator, hdiv.laplacian_sub hq,
      VectorField.transportDeriv, fderiv_sub (hdiv.differentiableAt (by decide))
        (hq.differentiableAt (by decide)), sub_apply, smul_eq_mul]
    ring
  rw [hsub, hLq, stabilizedPressureConvectionDiffusion_motivation ν hu hw hLu,
    pressureCommutator_eq_sum ν hu hw]
  ring

/-- For constant wind the divergence of the velocity solution solves the
pressure convection–diffusion equation with source $\Delta p$ at every
interior point where the strong velocity equation holds locally. -/
theorem stabilizedPressureConvectionDiffusion_constantWind (ν : ℝ) (w₀ : FlowSpace d)
    (hu : ContDiffAt ℝ 3 u x)
    (hLu : pressureConvectionDiffusionOperator ν (fun _ => w₀) u =ᶠ[𝓝 x] gradient p) :
    pressureConvectionDiffusionOperator ν (fun _ => w₀) (EuclideanSpace.div u) x = (Δ p) x := by
  simpa using stabilizedPressureConvectionDiffusion_motivation ν hu
    (differentiableAt_const w₀) hLu

end ClassicalComposition

section DiscreteComposition

variable {K n m : Type*} [Field K] [Fintype n] [Fintype m]
  [DecidableEq n] [DecidableEq m]

/-- The mass-scaled velocity-side product in (9.19), with separate velocity
mass $Q_v$ and pressure mass $Q$. The last map may be a general gradient
matrix $G$, and becomes $Q_v^{-1}B^T$ for the system in (9.10). -/
theorem velocityResolvent_massScaled (Q : Matrix m m K) (Qv F : Matrix n n K)
    (B : Matrix m n K) (G : Matrix n m K) (hQv : IsUnit Qv) :
    (Q⁻¹ * B) * (Qv⁻¹ * F)⁻¹ * (Qv⁻¹ * G) = Q⁻¹ * (B * F⁻¹ * G) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det Qv).mp hQv
  simp only [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv Qv hdet, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left Qv _ hdet]

/-- The mass-scaled pressure-side product in (9.20) reduces to
$F_p^{-1}(BQ_v^{-1}G)$ for a gradient matrix $G$. -/
theorem pressureResolvent_massScaled (Q Fp : Matrix m m K) (Qv : Matrix n n K)
    (B : Matrix m n K) (G : Matrix n m K) (hQ : IsUnit Q) :
    (Q⁻¹ * Fp)⁻¹ * (Q⁻¹ * B) * (Qv⁻¹ * G) = Fp⁻¹ * (B * Qv⁻¹ * G) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  simp only [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv Q hdet, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left Q _ hdet]

/-- The scaled stabilized Schur operator is the mass-scaled composition with
the adjoint-divergence block plus the explicit stabilization $Q^{-1}C$. -/
theorem stabilizedSchur_massScaled (Q : Matrix m m K) (Qv F : Matrix n n K)
    (B : Matrix m n K) (C : Matrix m m K) (hQv : IsUnit Qv) :
    Q⁻¹ * navierStokesSchurComplement F B C =
      (Q⁻¹ * B) * (Qv⁻¹ * F)⁻¹ * (Qv⁻¹ * Bᵀ) + Q⁻¹ * C := by
  rw [velocityResolvent_massScaled Q Qv F B Bᵀ hQv, navierStokesSchurComplement,
    Matrix.mul_add]

/-- For (9.20) of [elman2014finite], the defect of the actual scaled Schur
operator relative to the pressure block of the stabilized PCD preconditioner
is the sum of the stabilization and Laplacian replacement terms, minus
the resolvent contribution of the discrete commutator. -/
theorem stabilizedPressureConvectionDiffusion_discreteDefect (Q Fp Ap : Matrix m m K)
    (Qv F : Matrix n n K) (B : Matrix m n K) (C : Matrix m m K)
    (hQ : IsUnit Q) (hFp : IsUnit Fp) (hF : IsUnit F) :
    let M := stabilizedPressureConvectionDiffusionApproximation F B Q Fp Ap
    Q⁻¹ * navierStokesSchurComplement F B C - Q⁻¹ * (-M.toBlocks₂₂) =
      Q⁻¹ * C - Fp⁻¹ * Q * discretePressureCommutator Q Fp Qv F B * F⁻¹ * Bᵀ +
        Fp⁻¹ * (B * Qv⁻¹ * Bᵀ - Ap) := by
  have h := congrArg (Q⁻¹ * ·) (schur_commutator_defect Q Fp Qv F B hQ hFp hF)
  have hcancel : Q⁻¹ * Q = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ)
  simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hcancel, Matrix.one_mul] at h
  have hblock : (stabilizedPressureConvectionDiffusionApproximation F B Q Fp Ap).toBlocks₂₂ =
      -(Q * Fp⁻¹ * Ap) := rfl
  dsimp only
  rw [hblock, neg_neg]
  simp only [navierStokesSchurComplement,
    Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, hcancel, Matrix.one_mul]
  rw [h]
  abel

end DiscreteComposition

section ConformingGalerkin

open Chapter03

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {boundary : BoundaryData Ω}
  {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- In the conforming Galerkin realization, the zero pressure trace on the
velocity natural boundary and the zero velocity normal trace on the essential
boundary identify the gradient matrix with $B^T$. The discrete defect then
uses the consistent pressure mass and the conforming mixed-boundary pressure
Laplacian and Oseen matrices. Invertibility of the two Oseen matrices is
assumed on the coefficient spaces used here. -/
theorem stabilizedPressureConvectionDiffusion_conformingDefect
    (T : boundary.TraceFamily) {ΓN : Set (FlowSpace d)} (hΓN : MeasurableSet ΓN)
    (φ : n → StokesVelocity Ω)
    (hD : ∀ i, pressureGradientNormalTrace T ΓNᶜ (φ i) = 0)
    {S : Submodule ℝ (SobolevEuclidean d 1 2 Ω)} (ψ : Module.Basis m ℝ S)
    (hS : S ≤ pcdPressureTestSpace T ΓN) (ν : ℝ)
    (w : Lp (FlowSpace d) ⊤ (volume.restrict (Ω : Set (FlowSpace d))))
    (Qv F : Matrix n n ℝ) (C : Matrix m m ℝ) (hF : IsUnit F) :
    let shapes (i : m) : pcdPressureTestSpace T ΓN := ⟨ψ i, hS (ψ i).property⟩
    let Q := pcdPressureMass Ω ψ
    let Fp := pcdMixedOseenMatrix T ΓN ν w shapes
    let Ap := pcdMixedLaplacianMatrix T ΓN shapes
    let B := pressureGradientDivergenceMatrix φ (fun i => (ψ i : SobolevEuclidean d 1 2 Ω))
    let G := pressureGradientMatrix φ (fun i => (ψ i : SobolevEuclidean d 1 2 Ω))
    let M := stabilizedPressureConvectionDiffusionApproximation F B Q Fp Ap
    IsUnit Fp →
      Q⁻¹ * navierStokesSchurComplement F B C - Q⁻¹ * (-M.toBlocks₂₂) =
        Q⁻¹ * C - Fp⁻¹ * Q * discretePressureCommutator Q Fp Qv F B * F⁻¹ * G +
          Fp⁻¹ * (B * Qv⁻¹ * G - Ap) := by
  dsimp only
  intro hFp
  rw [pressureGradientMatrix_eq_transpose_of_pressureTrace T hΓN _ _ hD
    (fun i => hS (ψ i).property)]
  exact stabilizedPressureConvectionDiffusion_discreteDefect _ _ _ _ _ _ _
    (pcdPressureMass_posDef ψ).isUnit hFp hF

end ConformingGalerkin

end ElmanSilvesterWathen.Chapter09
