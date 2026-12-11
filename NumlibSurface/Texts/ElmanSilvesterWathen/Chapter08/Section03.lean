/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section03
import Numlib.LinearAlgebra.Matrix.SaddlePoint.BlockSolve
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Elman, Silvester and Wathen, Section 8.3: Mixed finite element approximation

The velocity iterate is a fixed lift plus a free Galerkin velocity. Pressure and velocity
corrections use the given discrete subspaces. In the coefficient equations the divergence block
represents negative divergence, so the pressure entry of the correction residual has positive
divergence.

The derivative block $W$ of (8.43) is generally nonsymmetric, although each scalar block in (8.49)
is symmetric in its two basis indices. The stiffness in the component splitting retains the
viscosity factor from (8.41).

Stabilization uses a supplied pressure matrix with the sign and viscosity scaling of (8.50).
Mesh-specific construction, stability estimates and pressure kernel identification require separate
hypotheses. This material accompanies Chapter 8 of [elman2014finite].

## Not formalized

* **Proposition 8.1, general physical stabilization.** Mesh-uniform pressure control with general
  wind and outlet data needs additional inf–sup and velocity stability estimates.
-/

noncomputable section

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 Matrix Module TopologicalSpace
open scoped Matrix

variable {d : ℕ} (Ω : Opens (FlowSpace d)) (E : NavierStokesL4Embedding Ω)
variable {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}
variable {ι κ : Type*}

/-- Equations (8.36)–(8.37) of [elman2014finite]. The fixed lift carries the
essential data and the discrete pressure space supplies the continuity tests. -/
def IsDiscreteNavierStokes (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (ν : ℝ)
    (lift : StokesVelocity Ω) (u : X) (p : Q) : Prop :=
  let U := lift + (u : StokesVelocity Ω)
  (∀ v : X, ν * stokesVelocityForm Ω U v + navierStokesConvection Ω E U U v -
    stokesPressureForm Ω p v = ℓ v) ∧
  ∀ q : Q, stokesPressureForm Ω q U = 0

/-- Restricting a continuous weak solution to the conforming trial pair gives
the discrete equations whenever the discrete tests have homogeneous trace. -/
theorem IsDiscreteNavierStokes.of_weak {σD : MeasureTheory.Measure (FlowSpace d)}
    {traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD} {w : StokesBoundaryValues σD}
    (hX : X ≤ traceD.ker) {ℓ : StokesVelocity Ω →L[ℝ] ℝ} {ν : ℝ}
    {lift : StokesVelocity Ω} {u : X} {p : Q}
    (h : IsWeakNavierStokesForLoad Ω E traceD w ν ℓ (lift + u) p) :
    IsDiscreteNavierStokes Ω E ℓ ν lift u p :=
  ⟨fun v => h.2.1 ⟨v, hX v.property⟩, fun q => h.2.2 q⟩

/-- The momentum load minus the current weak momentum expression. -/
def discreteNavierStokesMomentumResidual (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (ν : ℝ)
    (u : StokesVelocity Ω) (p : StokesPressure Ω) : StokesVelocity Ω →L[ℝ] ℝ :=
  ℓ - ν • stokesVelocityForm Ω u - navierStokesConvection Ω E u u + stokesPressureForm Ω p

/-- Equations (8.44)–(8.45) of [elman2014finite]. The continuity residual is
positive because the assembled divergence block is negative. -/
def discreteNavierStokesResidual (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (ν : ℝ) (u : StokesVelocity Ω) (p : StokesPressure Ω) :
    ι ⊕ κ → ℝ :=
  Sum.elim (fun i => discreteNavierStokesMomentumResidual Ω E ℓ ν u p (φ i))
    (fun j => stokesPressureForm Ω (ψ j) u)

/-- The freely varying coefficients represent the nonlinear Galerkin problem
exactly when the assembled residual at the lifted iterate vanishes. -/
theorem isDiscreteNavierStokes_iff_residual_eq_zero (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (ν : ℝ) (lift : StokesVelocity Ω) (u : X) (p : Q) :
    IsDiscreteNavierStokes Ω E ℓ ν lift u p ↔
      discreteNavierStokesResidual Ω E φ ψ ℓ ν (lift + u) p = 0 := by
  let U := lift + (u : StokesVelocity Ω)
  let r := discreteNavierStokesMomentumResidual Ω E ℓ ν U p
  let g := (stokesPressureForm Ω).flip U
  have hr (v : X) : r v = 0 ↔
      ν * stokesVelocityForm Ω U v + navierStokesConvection Ω E U U v -
        stokesPressureForm Ω p v = ℓ v := by
    simp only [r, discreteNavierStokesMomentumResidual, add_apply,
      sub_apply, smul_apply, smul_eq_mul]
    constructor <;> intro h <;> linarith
  change (∀ v : X, ν * stokesVelocityForm Ω U v + navierStokesConvection Ω E U U v -
    stokesPressureForm Ω p v = ℓ v) ∧ (∀ q : Q, g q = 0) ↔
      Sum.elim (fun i => r (φ i)) (fun j => g (ψ j)) = 0
  simp_rw [← hr]
  constructor
  · rintro ⟨hv, hq⟩
    funext i
    exact Sum.rec (fun i => hv (φ i)) (fun j => hq (ψ j)) i
  · intro h
    have hv : (r.comp X.subtypeL).toLinearMap = 0 := φ.ext fun i => congrFun h (Sum.inl i)
    have hq : (g.comp Q.subtypeL).toLinearMap = 0 := ψ.ext fun j => congrFun h (Sum.inr j)
    exact ⟨fun v => DFunLike.congr_fun hv v, fun q => DFunLike.congr_fun hq q⟩

/-- Equation (8.42) of [elman2014finite]. The wind is the full lifted velocity
iterate. -/
def vectorConvectionMatrix (φ : Basis ι ℝ X) (u : StokesVelocity Ω) : Matrix ι ι ℝ :=
  fun i j => navierStokesConvection Ω E u (φ j) (φ i)

/-- Equation (8.43) of [elman2014finite]. The correction acts in the wind slot. -/
def newtonDerivativeMatrix (φ : Basis ι ℝ X) (u : StokesVelocity Ω) : Matrix ι ι ℝ :=
  fun i j => navierStokesConvection Ω E (φ j) u (φ i)

/-- The velocity linearization, with a frozen wind and a separate velocity in
the differentiated slot of the Newton term. Picard uses zero in that slot. -/
def navierStokesLinearizedVelocityForm (ν : ℝ) (z w : StokesVelocity Ω) :
    StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ :=
  ν • stokesVelocityForm Ω + navierStokesConvection Ω E z +
    (navierStokesConvection Ω E).flip w

/-- The linearized velocity form evaluates as the sum of the viscous and convection contributions.
-/
theorem navierStokesLinearizedVelocityForm_apply (ν : ℝ) (z w δ v : StokesVelocity Ω) :
    navierStokesLinearizedVelocityForm Ω E ν z w δ v =
      ν * stokesVelocityForm Ω δ v + navierStokesConvection Ω E z δ v +
        navierStokesConvection Ω E δ w v := rfl

/-- The weak discrete correction with a prescribed linearized velocity form. -/
def IsDiscreteNavierStokesCorrection (F : StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ)
    (r : StokesVelocity Ω →L[ℝ] ℝ) (u : StokesVelocity Ω) (δ : X) (ε : Q) : Prop :=
  (∀ v : X, F δ v - stokesPressureForm Ω ε v = r v) ∧
  ∀ q : Q, stokesPressureForm Ω q δ = -stokesPressureForm Ω q u

/-- Equation (8.38) of [elman2014finite]. The Newton correction retains both
convective derivatives at the current, possibly inhomogeneous, iterate. -/
def IsDiscreteNavierStokesNewtonCorrection (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (ν : ℝ)
    (u : StokesVelocity Ω) (p : StokesPressure Ω) (δ : X) (ε : Q) : Prop :=
  IsDiscreteNavierStokesCorrection Ω (navierStokesLinearizedVelocityForm Ω E ν u u)
    (discreteNavierStokesMomentumResidual Ω E ℓ ν u p) u δ ε

/-- The discrete Picard correction uses the same residual and freezes the wind. -/
def IsDiscreteNavierStokesPicardCorrection (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (ν : ℝ)
    (u : StokesVelocity Ω) (p : StokesPressure Ω) (δ : X) (ε : Q) : Prop :=
  IsDiscreteNavierStokesCorrection Ω (navierStokesLinearizedVelocityForm Ω E ν u 0)
    (discreteNavierStokesMomentumResidual Ω E ℓ ν u p) u δ ε

section Assembly

variable [Fintype ι] [Fintype κ]

private theorem basis_row {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Submodule ℝ V} (φ : Basis ι ℝ S) (l : V →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    (∑ i, l (φ i) * x i) = l (φ.equivFun.symm x) := by
  change _ = (l.comp S.subtype) (φ.equivFun.symm x)
  rw [φ.equivFun_symm_apply, map_sum]
  simp only [map_smul, LinearMap.comp_apply, Submodule.subtype_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

set_option maxHeartbeats 800000 in
-- Elaboration of the nested Sobolev continuous-linear-map applications needs extra heartbeats.
/-- The unstabilized coefficient block applies the weak linearization and
negative divergence to the corresponding finite element functions. -/
theorem navierStokesLinearization_mulVec (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)
    (F : StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ) (x : ι → ℝ) (p : κ → ℝ) :
    let B := mixedStokesDivergence Ω φ ψ
    let δ := (φ.equivFun.symm x : StokesVelocity Ω)
    let ε := (ψ.equivFun.symm p : StokesPressure Ω)
    fromBlocks (Matrix.of fun i j => F (φ j) (φ i)) Bᵀ B 0 *ᵥ Sum.elim x p =
      Sum.elim (fun i => F δ (φ i) - stokesPressureForm Ω ε (φ i))
        (fun j => -stokesPressureForm Ω (ψ j) δ) := by
  intro B δ ε
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
    Sum.elim_eq_iff]
  constructor
  · funext i
    rw [Pi.add_apply, sub_eq_add_neg]
    exact congrArg₂ (· + ·) (basis_row φ (F.flip (φ i)).toLinearMap x)
      (basis_row ψ (-(stokesPressureForm Ω).flip (φ i)).toLinearMap p)
  · funext j
    exact basis_row φ (-(stokesPressureForm Ω (ψ j))).toLinearMap x

set_option maxHeartbeats 800000 in
-- Elaboration of the nested Sobolev continuous-linear-map applications needs extra heartbeats.
private theorem correction_iff_blocks (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)
    (F : StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ)
    (r : StokesVelocity Ω →L[ℝ] ℝ) (u : StokesVelocity Ω) (x : ι → ℝ) (p : κ → ℝ) :
    let B := mixedStokesDivergence Ω φ ψ
    IsDiscreteNavierStokesCorrection Ω F r u (φ.equivFun.symm x) (ψ.equivFun.symm p) ↔
      fromBlocks (Matrix.of fun i j => F (φ j) (φ i)) Bᵀ B 0 *ᵥ Sum.elim x p =
        Sum.elim (fun i => r (φ i)) (fun j => stokesPressureForm Ω (ψ j) u) := by
  intro B
  let δ := (φ.equivFun.symm x : StokesVelocity Ω)
  let ε := (ψ.equivFun.symm p : StokesPressure Ω)
  rw [navierStokesLinearization_mulVec Ω φ ψ F x p, Sum.elim_eq_iff, funext_iff, funext_iff]
  change (∀ v : X, F δ v - stokesPressureForm Ω ε v = r v) ∧
    (∀ q : Q, stokesPressureForm Ω q δ = -stokesPressureForm Ω q u) ↔ _
  simp only [neg_eq_iff_eq_neg]
  constructor
  · exact fun ⟨hv, hq⟩ => ⟨fun i => hv (φ i), fun j => hq (ψ j)⟩
  · rintro ⟨hv, hq⟩
    let L := ((F δ - stokesPressureForm Ω ε).comp X.subtypeL).toLinearMap
    let R := (r.comp X.subtypeL).toLinearMap
    let G := (((stokesPressureForm Ω).flip δ).comp Q.subtypeL).toLinearMap
    let H := ((-(stokesPressureForm Ω).flip u).comp Q.subtypeL).toLinearMap
    have hv' : L = R := φ.ext hv
    have hq' : G = H := ψ.ext hq
    exact ⟨fun v => DFunLike.congr_fun hv' v, fun q => DFunLike.congr_fun hq' q⟩

omit [Fintype ι] in
private theorem linearizedVelocityMatrix_eq (φ : Basis ι ℝ X)
    (ν : ℝ) (z w : StokesVelocity Ω) :
    (Matrix.of fun i j => navierStokesLinearizedVelocityForm Ω E ν z w (φ j) (φ i)) =
      ν • mixedStokesStiffness Ω φ + vectorConvectionMatrix Ω E φ z +
        newtonDerivativeMatrix Ω E φ w := rfl

/-- Equation (8.41) of [elman2014finite]. The variational Newton correction
and the assembled Newton saddle system are equivalent. -/
theorem equation_8_41 (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (ν : ℝ) (u : StokesVelocity Ω) (p : StokesPressure Ω)
    (x : ι → ℝ) (q : κ → ℝ) :
    let B := mixedStokesDivergence Ω φ ψ
    IsDiscreteNavierStokesNewtonCorrection Ω E ℓ ν u p (φ.equivFun.symm x) (ψ.equivFun.symm q) ↔
      fromBlocks (ν • mixedStokesStiffness Ω φ + vectorConvectionMatrix Ω E φ u +
        newtonDerivativeMatrix Ω E φ u) Bᵀ B 0 *ᵥ Sum.elim x q =
        discreteNavierStokesResidual Ω E φ ψ ℓ ν u p := by
  simpa only [IsDiscreteNavierStokesNewtonCorrection, discreteNavierStokesResidual,
    linearizedVelocityMatrix_eq] using correction_iff_blocks Ω φ ψ
    (navierStokesLinearizedVelocityForm Ω E ν u u)
    (discreteNavierStokesMomentumResidual Ω E ℓ ν u p) u x q

/-- Equation (8.46) of [elman2014finite]. Picard omits the Newton derivative
block and uses the same current residual. -/
theorem equation_8_46 (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (ν : ℝ) (u : StokesVelocity Ω) (p : StokesPressure Ω)
    (x : ι → ℝ) (q : κ → ℝ) :
    let B := mixedStokesDivergence Ω φ ψ
    IsDiscreteNavierStokesPicardCorrection Ω E ℓ ν u p (φ.equivFun.symm x) (ψ.equivFun.symm q) ↔
      fromBlocks (ν • mixedStokesStiffness Ω φ + vectorConvectionMatrix Ω E φ u) Bᵀ B 0
        *ᵥ Sum.elim x q = discreteNavierStokesResidual Ω E φ ψ ℓ ν u p := by
  have hz : newtonDerivativeMatrix Ω E φ 0 = 0 := by
    ext i j
    simp [newtonDerivativeMatrix]
  simpa only [IsDiscreteNavierStokesPicardCorrection, discreteNavierStokesResidual,
    linearizedVelocityMatrix_eq, hz, add_zero] using correction_iff_blocks Ω φ ψ
    (navierStokesLinearizedVelocityForm Ω E ν u 0)
    (discreteNavierStokesMomentumResidual Ω E ℓ ν u p) u x q

private def liftVelocityCoefficients (φ : Basis ι ℝ X) :
    (ι ⊕ κ → ℝ) →L[ℝ] StokesVelocity Ω :=
  ((X.subtype.comp φ.equivFun.symm.toLinearMap).comp
    (LinearMap.funLeft ℝ ℝ Sum.inl)).toContinuousLinearMap

private def pressureCoefficients (ψ : Basis κ ℝ Q) :
    (ι ⊕ κ → ℝ) →L[ℝ] StokesPressure Ω :=
  ((Q.subtype.comp ψ.equivFun.symm.toLinearMap).comp
    (LinearMap.funLeft ℝ ℝ Sum.inr)).toContinuousLinearMap

set_option maxHeartbeats 1200000 in
-- Both the derivative and its coordinates use nested Sobolev linear maps.
/-- The Newton matrix is the Fréchet derivative of the assembled weak equations
written as left-hand side minus load. The correction residual in (8.44)–(8.45)
is the negative of this function. The essential lift is kept fixed. -/
theorem discreteNavierStokes_hasFDerivAt (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (ν : ℝ) (lift : StokesVelocity Ω) (x : ι ⊕ κ → ℝ) :
    let u := lift + (φ.equivFun.symm (x ∘ Sum.inl) : StokesVelocity Ω)
    let B := mixedStokesDivergence Ω φ ψ
    let J := fromBlocks (ν • mixedStokesStiffness Ω φ + vectorConvectionMatrix Ω E φ u +
      newtonDerivativeMatrix Ω E φ u) Bᵀ B 0
    HasFDerivAt (fun y : ι ⊕ κ → ℝ => -discreteNavierStokesResidual Ω E φ ψ ℓ ν
      (lift + (φ.equivFun.symm (y ∘ Sum.inl) : StokesVelocity Ω))
      (ψ.equivFun.symm (y ∘ Sum.inr))) J.mulVecLin.toContinuousLinearMap x := by
  intro u B J
  let U := liftVelocityCoefficients (κ := κ) Ω φ
  let P := pressureCoefficients (ι := ι) Ω ψ
  let F := navierStokesLinearizedVelocityForm Ω E ν u u
  have hu : HasFDerivAt (fun y => lift + U y) U x := U.hasFDerivAt.const_add lift
  have hc := (navierStokesConvection Ω E).hasFDerivAt_of_bilinear hu hu
  have action (h : ι ⊕ κ → ℝ) :
      J *ᵥ h = Sum.elim (fun i => F (U h) (φ i) - stokesPressureForm Ω (P h) (φ i))
        (fun j => -stokesPressureForm Ω (ψ j) (U h)) := by
    have ha := navierStokesLinearization_mulVec Ω φ ψ F (h ∘ Sum.inl) (h ∘ Sum.inr)
    rw [Sum.elim_comp_inl_inr] at ha
    have hU : U h = (φ.equivFun.symm (h ∘ Sum.inl) : StokesVelocity Ω) := rfl
    have hP : P h = (ψ.equivFun.symm (h ∘ Sum.inr) : StokesPressure Ω) := rfl
    simpa only [J, B, F, hU, hP, linearizedVelocityMatrix_eq] using ha
  apply hasFDerivAt_pi''
  intro k
  cases k with
  | inl i =>
    let ev := ContinuousLinearMap.apply ℝ ℝ (φ i : StokesVelocity Ω)
    have ha := (ev.comp (stokesVelocityForm Ω)).hasFDerivAt.comp x hu
    have hb := ev.hasFDerivAt.comp x hc
    have hp := (ev.comp (stokesPressureForm Ω)).hasFDerivAt.comp x P.hasFDerivAt
    have h := (((ha.const_smul ν).add hb).sub hp).sub_const (ℓ (φ i))
    convert h using 1
    · funext y
      change -discreteNavierStokesMomentumResidual Ω E ℓ ν (lift + U y) (P y) (φ i) =
        ν * stokesVelocityForm Ω (lift + U y) (φ i) +
          navierStokesConvection Ω E (lift + U y) (lift + U y) (φ i) -
            stokesPressureForm Ω (P y) (φ i) - ℓ (φ i)
      simp only [discreteNavierStokesMomentumResidual, add_apply, sub_apply,
        smul_apply, smul_eq_mul]
      ring
    · apply ContinuousLinearMap.ext
      intro y
      change (J *ᵥ y) (Sum.inl i) =
        ν * stokesVelocityForm Ω (U y) (φ i) +
          (navierStokesConvection Ω E u (U y) (φ i) +
            navierStokesConvection Ω E (U y) u (φ i)) - stokesPressureForm Ω (P y) (φ i)
      rw [action]
      change F (U y) (φ i) - stokesPressureForm Ω (P y) (φ i) = _
      rw [navierStokesLinearizedVelocityForm_apply]
      ring
  | inr j =>
    have h := (((stokesPressureForm Ω (ψ j))).hasFDerivAt.comp x hu).neg
    convert h using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro y
      exact congrFun (action y) (Sum.inr j)

end Assembly

section Components

open MeasureTheory

/-- A scalar convection block from (8.48). -/
def scalarConvectionMatrix (φ : ι → SobolevEuclidean d 1 2 Ω) (u : StokesVelocity Ω) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑ b : Fin d, ∫ x in (Ω : Set (FlowSpace d)),
    SobolevMultiIndex.fn (u b) x *
      SobolevMultiIndex.weakDeriv (φ j) (MultiIndexLE.single b) x *
      SobolevMultiIndex.fn (φ i) x

/-- The coefficient block of the Newton derivative for output component $a$
and increment component $b$, as in (8.49). -/
def newtonComponentMatrix (φ : ι → SobolevEuclidean d 1 2 Ω) (u : StokesVelocity Ω)
    (a b : Fin d) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ x in (Ω : Set (FlowSpace d)),
    SobolevMultiIndex.fn (φ j) x *
      SobolevMultiIndex.weakDeriv (u a) (MultiIndexLE.single b) x *
      SobolevMultiIndex.fn (φ i) x

/-- Each scalar coefficient block of the Newton derivative is symmetric in
its two scalar basis indices. -/
theorem newtonComponentMatrix_isSymm (φ : ι → SobolevEuclidean d 1 2 Ω) (u : StokesVelocity Ω)
    (a b : Fin d) : (newtonComponentMatrix Ω φ u a b).IsSymm := by
  ext i j
  change (∫ x in (Ω : Set (FlowSpace d)), _ * _ * _) = ∫ x in (Ω : Set (FlowSpace d)), _ * _ * _
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by ring

private theorem fn_zero_ae :
    SobolevMultiIndex.fn (0 : SobolevEuclidean d 1 2 Ω)
      =ᵐ[volume.restrict (Ω : Set (FlowSpace d))] 0 :=
  SobolevMultiIndex.fn_zero

private theorem partial_zero_ae (k : Fin d) :
    (SobolevMultiIndex.weakDeriv (0 : SobolevEuclidean d 1 2 Ω) (MultiIndexLE.single k) :
      FlowSpace d → ℝ) =ᵐ[volume.restrict (Ω : Set (FlowSpace d))] 0 := by
  rw [← SobolevMultiIndex.weakDerivL_apply, map_zero]
  exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (FlowSpace d)))

/-- The frozen-wind convection form has the same scalar block in each
coordinate direction, with zero coupling between distinct components. -/
theorem navierStokesConvection_single_single (φ : ι → SobolevEuclidean d 1 2 Ω)
    (u : StokesVelocity Ω) (a b : Fin d) (i j : ι) :
    navierStokesConvection Ω E u (PiLp.single 2 b (φ j)) (PiLp.single 2 a (φ i)) =
      if a = b then scalarConvectionMatrix Ω φ u i j else 0 := by
  rw [navierStokesConvection_apply, Finset.sum_eq_single a]
  · by_cases h : a = b
    · subst b
      simp [scalarConvectionMatrix, PiLp.single_eq_same]
    · simp only [ite_eq_right h, PiLp.single_eq_same, PiLp.single_eq_of_ne 2 h]
      apply Finset.sum_eq_zero
      intro k _
      trans ∫ _ in (Ω : Set (FlowSpace d)), (0 : ℝ)
      · apply integral_congr_ae
        filter_upwards [partial_zero_ae Ω k] with x hx
        simp [hx]
      · simp
  · intro k _ hk
    rw [PiLp.single_eq_of_ne 2 hk]
    apply Finset.sum_eq_zero
    intro b' _
    trans ∫ _ in (Ω : Set (FlowSpace d)), (0 : ℝ)
    · apply integral_congr_ae
      filter_upwards [fn_zero_ae Ω] with x hx
      simp [hx]
    · simp
  · simp

private theorem convection_derivative_single (φ : ι → SobolevEuclidean d 1 2 Ω)
    (u : StokesVelocity Ω) (a b : Fin d) (i j : ι) :
    navierStokesConvection Ω E (PiLp.single 2 b (φ j)) u (PiLp.single 2 a (φ i)) =
      newtonComponentMatrix Ω φ u a b i j := by
  rw [navierStokesConvection_apply, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp [newtonComponentMatrix, PiLp.single_eq_same]
  · intro k _ hk
    rw [PiLp.single_eq_of_ne 2 hk]
    trans ∫ _ in (Ω : Set (FlowSpace d)), (0 : ℝ)
    · apply integral_congr_ae
      filter_upwards [fn_zero_ae Ω] with x hx
      simp [hx]
    · simp
  · simp
  · intro k _ hk
    rw [PiLp.single_eq_of_ne 2 hk]
    apply Finset.sum_eq_zero
    intro b' _
    trans ∫ _ in (Ω : Set (FlowSpace d)), (0 : ℝ)
    · apply integral_congr_ae
      filter_upwards [fn_zero_ae Ω] with x hx
      simp [hx]
    · simp
  · simp

/-- Equations (8.47)–(8.49) of [elman2014finite], entrywise for a basis formed
by placing a common scalar family in each velocity component. The first
identity gives the velocity blocks and the second gives the columns of $B$. -/
theorem equation_8_47 (φ : ι → SobolevEuclidean d 1 2 Ω) (ν : ℝ)
    (u : StokesVelocity Ω) (q : StokesPressure Ω) (a b : Fin d) (i j : ι) :
    navierStokesLinearizedVelocityForm Ω E ν u u
      (PiLp.single 2 b (φ j)) (PiLp.single 2 a (φ i)) =
      (if a = b then ν * Elliptic.dirichletForm Ω (φ j) (φ i) +
        scalarConvectionMatrix Ω φ u i j else 0) + newtonComponentMatrix Ω φ u a b i j ∧
    -stokesPressureForm Ω q (PiLp.single 2 b (φ j)) =
      -(∫ x in (Ω : Set (FlowSpace d)), q x *
        SobolevMultiIndex.weakDeriv (φ j) (MultiIndexLE.single b) x) := by
  constructor
  · rw [navierStokesLinearizedVelocityForm_apply, navierStokesConvection_single_single,
      convection_derivative_single, stokesVelocityForm_single]
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  · change -inner ℝ q (stokesDivergence Ω (PiLp.single 2 b (φ j))) = _
    rw [stokesDivergence_single, L2.inner_eq_integral_mul]

end Components

section Stabilization

variable [Fintype ι] [Fintype κ]

/-- Equation (8.50) of [elman2014finite], using the supplied pressure stabilizer.
The definition is used at positive viscosity. -/
def stabilizedOseenMatrix (ν : ℝ) (A N : Matrix ι ι ℝ) (B : Matrix κ ι ℝ)
    (C : Matrix κ κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks (ν • A + N) Bᵀ B (-(ν⁻¹ • C))

/-- The stabilized Newton matrix adds the convection derivative $W$ to the
velocity block of (8.50). -/
def stabilizedNewtonMatrix (ν : ℝ) (A N W : Matrix ι ι ℝ) (B : Matrix κ ι ℝ)
    (C : Matrix κ κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  stabilizedOseenMatrix ν A (N + W) B C

/-- With the pressure stabilization in (8.50), the additive continuity
correction includes the old pressure contribution. -/
theorem stabilizedOseen_continuityResidual (ν : ℝ) (A N : Matrix ι ι ℝ)
    (B : Matrix κ ι ℝ) (C : Matrix κ κ ℝ) (u : ι → ℝ) (p g : κ → ℝ) :
    g - ((stabilizedOseenMatrix ν A N B C *ᵥ Sum.elim u p) ∘ Sum.inr) =
      g - B *ᵥ u + ν⁻¹ • (C *ᵥ p) := by
  simp only [stabilizedOseenMatrix, fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, neg_mulVec, smul_mulVec]
  abel

/-- After rescaling the pressure and momentum load, zero wind gives the
unit-viscosity stabilized Stokes equations. In particular, zero momentum load
and a fixed continuity load are independent of the viscosity after rescaling. -/
theorem stabilizedOseen_zeroWind_stokes {ν : ℝ} (hν : ν ≠ 0)
    (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (C : Matrix κ κ ℝ)
    (u f : ι → ℝ) (q g : κ → ℝ) :
    stabilizedOseenMatrix ν A 0 B C *ᵥ Sum.elim u (ν • q) = Sum.elim (ν • f) g ↔
      fromBlocks A Bᵀ B (-C) *ᵥ Sum.elim u q = Sum.elim f g := by
  simp only [stabilizedOseenMatrix, add_zero, fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Sum.elim_eq_iff, smul_mulVec, mulVec_smul, neg_mulVec]
  rw [← smul_add, smul_right_inj hν, smul_neg, smul_smul, mul_inv_cancel₀ hν, one_smul]

/-- Proposition 8.1 of [elman2014finite]. Strict positivity of the velocity
quadratic form suffices, allowing nonsymmetric velocity blocks. The pressure
kernel is the kernel of the positive-sign Schur operator. -/
theorem proposition_8_1 [DecidableEq ι] (F : Matrix ι ι ℝ) (B : Matrix κ ι ℝ)
    {C : Matrix κ κ ℝ} (hC : C.PosSemidef)
    (hF : ∀ u : ι → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (F *ᵥ u)) (u : ι → ℝ) (p : κ → ℝ) :
    fromBlocks F Bᵀ B (-C) *ᵥ Sum.elim u p = 0 ↔
      u = 0 ∧ (B * F⁻¹ * Bᵀ + C) *ᵥ p = 0 := by
  have hunit : IsUnit F := by
    apply mulVec_injective_iff_isUnit.mp
    change Function.Injective F.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    change F *ᵥ x = 0 at hx
    by_contra hn
    simpa [hx] using hF x hn
  have rows (x : ι → ℝ) (q : κ → ℝ) :
      fromBlocks F Bᵀ B (-C) *ᵥ Sum.elim x q = 0 ↔
        F *ᵥ x + Bᵀ *ᵥ q = 0 ∧ B *ᵥ x + -(C *ᵥ q) = 0 := by
    have h0 : Sum.elim (0 : ι → ℝ) (0 : κ → ℝ) = 0 := by
      funext i
      cases i <;> rfl
    rw [← h0]
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Sum.elim_eq_iff, neg_mulVec]
  have hS : (fromBlocks F Bᵀ B (-C)).schurComplement = -(B * F⁻¹ * Bᵀ + C) := by
    rw [schurComplement_fromBlocks]
    abel
  have schur (x : ι → ℝ) (q : κ → ℝ) :
      fromBlocks F Bᵀ B (-C) *ᵥ Sum.elim x q = 0 ↔
        (B * F⁻¹ * Bᵀ + C) *ᵥ q = 0 ∧ F *ᵥ x = -(Bᵀ *ᵥ q) := by
    have h := fromBlocks_mulVec_eq_iff_schur Bᵀ B (-C) hunit x q 0 0
    rw [hS, neg_mulVec, mulVec_zero, sub_zero, neg_eq_zero] at h
    have h0 : Sum.elim (0 : ι → ℝ) (0 : κ → ℝ) = 0 := by
      funext i
      cases i <;> rfl
    simpa only [h0, zero_sub] using h
  have zeroVelocity (x : ι → ℝ) (q : κ → ℝ)
      (h : fromBlocks F Bᵀ B (-C) *ᵥ Sum.elim x q = 0) : x = 0 := by
    obtain ⟨hl, hr⟩ := (rows x q).mp h
    have hx := congrArg (x ⬝ᵥ ·) hl
    have hy := congrArg (q ⬝ᵥ ·) hr
    simp only [dotProduct_add, dotProduct_neg, dotProduct_zero,
      dotProduct_transpose_mulVec] at hx hy
    have hc : 0 ≤ q ⬝ᵥ (C *ᵥ q) := by simpa using hC.dotProduct_mulVec_nonneg q
    by_contra hn
    linarith [hF x hn]
  constructor
  · exact fun h => ⟨zeroVelocity u p h, ((schur u p).mp h).1⟩
  · rintro ⟨rfl, hp⟩
    let x := -(F⁻¹ *ᵥ (Bᵀ *ᵥ p))
    have hx : F *ᵥ x = -(Bᵀ *ᵥ p) := by
      dsimp [x]
      rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit),
        one_mulVec]
    have hz := zeroVelocity x p ((schur x p).mpr ⟨hp, hx⟩)
    exact (schur 0 p).mpr ⟨hp, hz ▸ hx⟩

end Stabilization

end ElmanSilvesterWathen.Chapter08
