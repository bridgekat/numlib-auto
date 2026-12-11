/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section05
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter09.Section02
import Numlib.LinearAlgebra.Matrix.SaddlePoint
import Mathlib.Topology.Instances.Matrix

/-!
# Elman, Silvester and Wathen, Section 10.3: Fast iterative solvers for the linearized systems

The trapezoidal step solves for the velocity increment divided by the step size, with a known
essential lift and the new pressure. The velocity block contains twice the velocity mass and one
step-scaled convection–diffusion block. The three constituent matrices are block diagonal in a
component basis. The divergence block uses the negative-divergence convention of Chapter 3.
Consequently the displayed load in (10.41) changes sign in the symmetric off-diagonal assembly
(10.39), and the lift contributes to both loads.

The pressure Schur operator and right preconditioners use Chapter 9's signs and block factors.
Inflow/outflow geometry, mesh-uniform stability and iteration histories require additional results.
In particular the PCD pressure operator is supplied as data, with its Robin and outflow boundary
conditions to be justified separately. This material accompanies Chapter 10 of [elman2014finite].

## Not formalized

* **Section 10.3, mesh-uniform unsteady preconditioners.** The comparison on fitted outlet domains
  requires pressure transport and mixed regularity estimates uniform in the time step.
-/

noncomputable section

namespace ElmanSilvesterWathen.Chapter10

open Chapter03 Chapter08 Chapter09 Matrix Module TopologicalSpace
open scoped InnerProductSpace Matrix Topology

variable {v p : Type*}

/-- Equation (10.40) of [elman2014finite]. Here $M$ is velocity mass, $A$ is
velocity stiffness and $N$ is convection with the frozen wind. -/
def equation_10_40 (M A N : Matrix v v ℝ) (ν k : ℝ) : Matrix v v ℝ :=
  (2 : ℝ) • M + (ν * k) • A + k • N

/-- Equation (10.39) of [elman2014finite], with signed divergence $B$. -/
abbrev unsteadyOseenMatrix (M A N : Matrix v v ℝ) (B : Matrix p v ℝ) (ν k : ℝ) :
    Matrix (v ⊕ p) (v ⊕ p) ℝ :=
  navierStokesSystemMatrix (equation_10_40 M A N ν k) B 0

/-- Grouping the viscous and convective terms makes their common step scaling explicit. -/
theorem unsteadyOseenVelocityBlock_stepScaling (M A N : Matrix v v ℝ) (ν k : ℝ) :
    equation_10_40 M A N ν k = (2 : ℝ) • M + k • (ν • A + N) := by
  rw [equation_10_40, smul_add, smul_smul, mul_comm k ν, add_assoc]

/-- The rate block is $k$ times the full-velocity block in (10.32). -/
theorem unsteadyOseenVelocityBlock_fullVelocity (M A N : Matrix v v ℝ) (ν : ℝ) {k : ℝ}
    (hk : k ≠ 0) :
    equation_10_40 M A N ν k = k • ((2 / k) • M + ν • A + N) := by
  rw [equation_10_40, smul_add, smul_add, smul_smul, smul_smul, mul_comm k ν,
    show k * (2 / k) = 2 by field_simp]

/-- Midpoint evaluation of the exponential ramp differs from endpoint averaging
by half the square of the difference of the half-exponentials. -/
theorem boundaryRamp_midpoint_gap (β t s : ℝ) :
    boundaryRamp β ((t + s) / 2) - (boundaryRamp β t + boundaryRamp β s) / 2 =
      (Real.exp (-β * t / 2) - Real.exp (-β * s / 2)) ^ 2 / 2 := by
  have hmid : Real.exp (-β * ((t + s) / 2)) =
      Real.exp (-β * t / 2) * Real.exp (-β * s / 2) := by
    rw [show -β * ((t + s) / 2) = -β * t / 2 + -β * s / 2 by ring, Real.exp_add]
  have hends (x : ℝ) : Real.exp (-β * x) = Real.exp (-β * x / 2) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    ring_nf
  simp only [boundaryRamp, hmid, hends t, hends s]
  ring

/-- With positive ramp speed and distinct times, the prescribed midpoint
temperature or velocity ramp is strictly above the mean of the endpoint ramps. -/
theorem boundaryRamp_midpoint_strict {β t s : ℝ} (hβ : 0 < β) (hts : t < s) :
    (boundaryRamp β t + boundaryRamp β s) / 2 < boundaryRamp β ((t + s) / 2) := by
  have harg : -β * s / 2 < -β * t / 2 := by
    nlinarith [mul_pos hβ (sub_pos.mpr hts)]
  have hne := (Real.exp_lt_exp.mpr harg).ne'
  have hpos : 0 < (Real.exp (-β * t / 2) - Real.exp (-β * s / 2)) ^ 2 / 2 :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by norm_num)
  rw [← boundaryRamp_midpoint_gap] at hpos
  linarith

section Galerkin

variable {d : ℕ} (Ω : Opens (FlowSpace d)) (E : NavierStokesL4Embedding Ω)
variable {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}

/-- The vector $L^2$ mass pairing, formed by summing the scalar $L^2$ pairings. -/
def unsteadyVelocityMassForm : StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ :=
  ∑ i : Fin d, (innerSL ℝ).bilinearComp (velocityL2Component Ω i) (velocityL2Component Ω i)

/-- The velocity part of (10.34), before testing in a basis. -/
def unsteadyOseenVelocityForm (ν k : ℝ) (w : StokesVelocity Ω) :
    StokesVelocity Ω →L[ℝ] StokesVelocity Ω →L[ℝ] ℝ :=
  (2 : ℝ) • unsteadyVelocityMassForm Ω + (ν * k) • stokesVelocityForm Ω +
    k • navierStokesConvection Ω E w

/-- The right-hand side of (10.34) at the old velocity and acceleration. -/
def unsteadyOseenMomentumLoad (ν : ℝ) (w old : StokesVelocity Ω)
    (acc : Fin d → StokesPressure Ω) : StokesVelocity Ω →L[ℝ] ℝ :=
  navierStokesLoad Ω acc - ν • stokesVelocityForm Ω old - navierStokesConvection Ω E w old

/-- The assembled velocity mass matrix. -/
def unsteadyVelocityMass (φ : Basis v ℝ X) : Matrix v v ℝ :=
  Matrix.of fun i j => unsteadyVelocityMassForm Ω (φ j) (φ i)

/-- Equation (10.41) of [elman2014finite], before changing to the signed
divergence block used in (10.39) and moving the increment lift to the load. -/
def equation_10_41 (ψ : Basis p ℝ Y) (k : ℝ) (old : StokesVelocity Ω) : p → ℝ :=
  fun j => -(k⁻¹ * stokesPressureForm Ω (ψ j) old)

/-- The velocity and pressure loads in the signed block system (10.39).
The lift is a prescribed part of the increment rate, so both equations
subtract its corresponding left-hand-side contribution. -/
def unsteadyOseenBlockLoad (φ : Basis v ℝ X) (ψ : Basis p ℝ Y) (ν k : ℝ)
    (w old lift : StokesVelocity Ω) (acc : Fin d → StokesPressure Ω) : v ⊕ p → ℝ :=
  Sum.elim (fun i => unsteadyOseenMomentumLoad Ω E ν w old acc (φ i) -
    unsteadyOseenVelocityForm Ω E ν k w lift (φ i))
    (fun j => -equation_10_41 Ω ψ k old j + stokesPressureForm Ω (ψ j) lift)

/-- The Galerkin step of (10.34)–(10.35). The free rate is in $X$ and the
physical rate is its sum with the increment lift. -/
def IsUnsteadyOseenGalerkin (ν k : ℝ) (w old lift : StokesVelocity Ω)
    (acc : Fin d → StokesPressure Ω) (δ : X) (q : Y) : Prop :=
  let D := lift + (δ : StokesVelocity Ω)
  (∀ z : X, unsteadyOseenVelocityForm Ω E ν k w D z - stokesPressureForm Ω q z =
    unsteadyOseenMomentumLoad Ω E ν w old acc z) ∧
  ∀ s : Y, k * stokesPressureForm Ω s D = -stokesPressureForm Ω s old

/-- An increment lift with the prescribed trace difference produces the new
essential trace after updating by $u^{n+1}=u^n+k d^n$. -/
theorem unsteadyOseen_step_trace {σ : MeasureTheory.Measure (FlowSpace d)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ) (hX : X ≤ traceD.ker)
    (k : ℝ) (old lift : StokesVelocity Ω) (δ : X) (g : StokesBoundaryValues σ)
    (hlift : k • traceD lift = g - traceD old) :
    traceD (old + k • (lift + (δ : StokesVelocity Ω))) = g := by
  rw [map_add, map_smul, map_add, show traceD δ = 0 from hX δ.property, add_zero, hlift]
  abel

/-- Keeping the old divergence residual in (10.35) is equivalent to imposing
zero discrete divergence on the updated velocity. -/
theorem tr_recovers_discrete_mass (k : ℝ) (old rate : StokesVelocity Ω)
    (Y : Submodule ℝ (StokesPressure Ω)) :
    (∀ s : Y, k * stokesPressureForm Ω s rate = -stokesPressureForm Ω s old) ↔
      ∀ s : Y, stokesPressureForm Ω s (old + k • rate) = 0 := by
  apply forall_congr'
  intro s
  rw [map_add, map_smul, smul_eq_mul, add_eq_zero_iff_eq_neg']

/-- An average of two fully discretely solenoidal velocities stays
discretely solenoidal by linearity. -/
theorem tr_midpoint_discrete_mass (u w : StokesVelocity Ω) (Y : Submodule ℝ (StokesPressure Ω))
    (hu : ∀ s : Y, stokesPressureForm Ω s u = 0)
    (hw : ∀ s : Y, stokesPressureForm Ω s w = 0) :
    ∀ s : Y, stokesPressureForm Ω s ((1 / 2 : ℝ) • (u + w)) = 0 := by
  intro s
  simp [map_add, hu s, hw s]

variable [Fintype v] [Fintype p]

/-- The reconstructed velocity increment and pressure from the two bases.
The velocity reconstruction includes the fixed boundary increment lift. -/
def unsteadyOseenGalerkinCoordinates (φ : Basis v ℝ X) (ψ : Basis p ℝ Y)
    (lift : StokesVelocity Ω) (x : v → ℝ) (q : p → ℝ) :
    StokesVelocity Ω × StokesPressure Ω :=
  (lift + (φ.equivFun.symm x : StokesVelocity Ω), ψ.equivFun.symm q)

omit [Fintype v] [Fintype p] in
private theorem unsteadyOseenVelocityForm_matrix (φ : Basis v ℝ X)
    (ν k : ℝ) (w : StokesVelocity Ω) :
    (Matrix.of fun i j => unsteadyOseenVelocityForm Ω E ν k w (φ j) (φ i)) =
      equation_10_40 (unsteadyVelocityMass Ω φ) (mixedStokesStiffness Ω φ)
        (vectorConvectionMatrix Ω E φ w) ν k := rfl

private theorem basis_row {W : Type*} [AddCommGroup W] [Module ℝ W] {S : Submodule ℝ W}
    (φ : Basis v ℝ S) (l : W →ₗ[ℝ] ℝ) (x : v → ℝ) :
    (∑ i, l (φ i) * x i) = l (φ.equivFun.symm x) := by
  change _ = (l.comp S.subtype) (φ.equivFun.symm x)
  rw [φ.equivFun_symm_apply, map_sum]
  simp only [map_smul, LinearMap.comp_apply, Submodule.subtype_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The velocity mass is the sum of the component $L^2$ inner products. -/
theorem unsteadyVelocityMassForm_apply (u z : StokesVelocity Ω) :
    unsteadyVelocityMassForm Ω u z =
      ∑ i : Fin d, ⟪velocityL2Component Ω i u, velocityL2Component Ω i z⟫_ℝ := by
  simp [unsteadyVelocityMassForm]

/-- The Galerkin velocity mass quadratic form is the sum of the squared
component $L^2$ norms of the reconstructed velocity. -/
theorem unsteadyVelocityMass_quadratic (φ : Basis v ℝ X) (x : v → ℝ) :
    x ⬝ᵥ (unsteadyVelocityMass Ω φ *ᵥ x) =
      ∑ i : Fin d, ‖velocityL2Component Ω i (φ.equivFun.symm x)‖ ^ 2 := by
  let u := (φ.equivFun.symm x : StokesVelocity Ω)
  have hrow (i : v) :
      (unsteadyVelocityMass Ω φ *ᵥ x) i = unsteadyVelocityMassForm Ω u (φ i) :=
    basis_row φ ((unsteadyVelocityMassForm Ω).flip (φ i)).toLinearMap x
  change (∑ i, x i * (unsteadyVelocityMass Ω φ *ᵥ x) i) = _
  simp_rw [hrow, mul_comm (x _)]
  calc
    _ = unsteadyVelocityMassForm Ω u u :=
      basis_row φ (unsteadyVelocityMassForm Ω u).toLinearMap x
    _ = _ := by simp only [unsteadyVelocityMassForm_apply, real_inner_self_eq_norm_sq, u]

set_option maxHeartbeats 600000 in
-- The coercion from scalar Sobolev space to its $L^2$ function is inferred componentwise.
omit [Fintype v] in
/-- The velocity mass is positive definite for any finite basis of Sobolev
velocities. The $L^2$ functions determine the Sobolev components. -/
theorem unsteadyVelocityMass_posDef [Finite v] (φ : Basis v ℝ X) :
    (unsteadyVelocityMass Ω φ).PosDef := by
  let _ := Fintype.ofFinite v
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply isHermitian_iff_isSymm.mpr
    apply Matrix.IsSymm.ext_iff.mpr
    intro i j
    change unsteadyVelocityMassForm Ω (φ i) (φ j) = unsteadyVelocityMassForm Ω (φ j) (φ i)
    rw [unsteadyVelocityMassForm_apply, unsteadyVelocityMassForm_apply]
    exact Finset.sum_congr rfl fun k _ => real_inner_comm _ _
  · intro x hx
    let u := (φ.equivFun.symm x : StokesVelocity Ω)
    have hu : u ≠ 0 := by
      intro h
      apply hx
      apply φ.equivFun.symm.injective
      rw [map_zero]
      exact Subtype.ext h
    have hcomp : ∃ i : Fin d, velocityL2Component Ω i u ≠ 0 := by
      by_contra! h
      apply hu
      apply PiLp.ext
      intro i
      change u i = 0
      apply SobolevMultiIndex.fnL_injective
      exact (h i).trans (map_zero _).symm
    rw [star_trivial, unsteadyVelocityMass_quadratic]
    obtain ⟨i, hi⟩ := hcomp
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
      pow_pos (norm_pos_iff.mpr hi) 2⟩

set_option maxHeartbeats 800000 in
-- The coordinate change elaborates nested Sobolev continuous linear maps.
private theorem unsteadyOseenMatrix_action (φ : Basis v ℝ X) (ψ : Basis p ℝ Y)
    (ν k : ℝ) (w : StokesVelocity Ω) (x : v → ℝ) (q : p → ℝ) :
    let D := (φ.equivFun.symm x : StokesVelocity Ω)
    let P := (ψ.equivFun.symm q : StokesPressure Ω)
    unsteadyOseenMatrix (unsteadyVelocityMass Ω φ) (mixedStokesStiffness Ω φ)
        (vectorConvectionMatrix Ω E φ w) (mixedStokesDivergence Ω φ ψ) ν k
        *ᵥ Sum.elim x q =
      Sum.elim (fun i => unsteadyOseenVelocityForm Ω E ν k w D (φ i) -
        stokesPressureForm Ω P (φ i)) (fun j => -stokesPressureForm Ω (ψ j) D) := by
  intro D P
  simp only [unsteadyOseenMatrix, navierStokesSystemMatrix, neg_zero]
  rw [← unsteadyOseenVelocityForm_matrix Ω E φ ν k w, fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, zero_mulVec, add_zero, Sum.elim_eq_iff]
  constructor
  · funext i
    rw [Pi.add_apply, sub_eq_add_neg]
    exact congrArg₂ (· + ·)
      (basis_row φ ((unsteadyOseenVelocityForm Ω E ν k w).flip (φ i)).toLinearMap x)
      (basis_row ψ (-(stokesPressureForm Ω).flip (φ i)).toLinearMap q)
  · funext j
    exact basis_row φ (-(stokesPressureForm Ω (ψ j))).toLinearMap x

set_option maxHeartbeats 1800000 in
-- Both coordinate spaces use the Sobolev coercions in the basis extension step.
/-- Equation (10.39) of [elman2014finite]. The assembled symmetric coupling
is equivalent to the lifted Galerkin increment equations, with the corrected
pressure load for the negative-divergence convention. -/
theorem equation_10_39 (φ : Basis v ℝ X) (ψ : Basis p ℝ Y) (ν : ℝ) {k : ℝ} (hk : k ≠ 0)
    (w old lift : StokesVelocity Ω) (acc : Fin d → StokesPressure Ω)
    (x : v → ℝ) (q : p → ℝ) :
    IsUnsteadyOseenGalerkin Ω E ν k w old lift acc (φ.equivFun.symm x) (ψ.equivFun.symm q) ↔
      unsteadyOseenMatrix (unsteadyVelocityMass Ω φ) (mixedStokesStiffness Ω φ)
        (vectorConvectionMatrix Ω E φ w) (mixedStokesDivergence Ω φ ψ) ν k *ᵥ Sum.elim x q =
      unsteadyOseenBlockLoad Ω E φ ψ ν k w old lift acc := by
  let F := unsteadyOseenVelocityForm Ω E ν k w
  let L := unsteadyOseenMomentumLoad Ω E ν w old acc
  let D := (φ.equivFun.symm x : StokesVelocity Ω)
  let P := (ψ.equivFun.symm q : StokesPressure Ω)
  have hV (z : X) : F (lift + D) z - stokesPressureForm Ω P z = L z ↔
      F D z - stokesPressureForm Ω P z = L z - F lift z := by
    rw [map_add, add_apply]
    constructor <;> intro h <;> linarith
  have hP (s : Y) : k * stokesPressureForm Ω s (lift + D) = -stokesPressureForm Ω s old ↔
      -stokesPressureForm Ω s D =
        k⁻¹ * stokesPressureForm Ω s old + stokesPressureForm Ω s lift := by
    rw [map_add]
    have he := inv_mul_cancel₀ hk
    constructor
    · intro h
      have hm := congrArg (k⁻¹ * ·) h
      rw [← mul_assoc, he, one_mul, mul_neg] at hm
      linarith
    · intro h
      have hm := congrArg (k * ·) h
      rw [mul_neg, mul_add, ← mul_assoc, mul_inv_cancel₀ hk, one_mul] at hm
      linarith
  rw [unsteadyOseenMatrix_action Ω E φ ψ]
  change (∀ z : X, F (lift + D) z - stokesPressureForm Ω P z = L z) ∧
    (∀ s : Y, k * stokesPressureForm Ω s (lift + D) = -stokesPressureForm Ω s old) ↔
      Sum.elim (fun i => F D (φ i) - stokesPressureForm Ω P (φ i))
        (fun j => -stokesPressureForm Ω (ψ j) D) =
      Sum.elim (fun i => L (φ i) - F lift (φ i))
        (fun j => -(-(k⁻¹ * stokesPressureForm Ω (ψ j) old)) + stokesPressureForm Ω (ψ j) lift)
  simp only [neg_neg]
  rw [Sum.elim_eq_iff, funext_iff, funext_iff]
  constructor
  · rintro ⟨hv, hq⟩
    exact ⟨fun i => (hV (φ i)).mp (hv (φ i)), fun j => (hP (ψ j)).mp (hq (ψ j))⟩
  · rintro ⟨hv, hq⟩
    let V := ((F D - stokesPressureForm Ω P).comp X.subtypeL).toLinearMap
    let V' := ((L - F lift).comp X.subtypeL).toLinearMap
    let Q := ((-(stokesPressureForm Ω).flip D).comp Y.subtypeL).toLinearMap
    let Q' := ((k⁻¹ • (stokesPressureForm Ω).flip old +
      (stokesPressureForm Ω).flip lift).comp Y.subtypeL).toLinearMap
    have hv' : V = V' := φ.ext hv
    have hq' : Q = Q' := ψ.ext hq
    exact ⟨fun z => (hV z).mpr (DFunLike.congr_fun hv' z),
      fun s => (hP s).mpr (DFunLike.congr_fun hq' s)⟩


/-- The assembled mass form is the spatial pairing in the temporal equations. -/
theorem unsteadyVelocityMassForm_eq_pairing (u v : StokesVelocity Ω) :
    unsteadyVelocityMassForm Ω u v = velocityMassPairing Ω u v := by
  rw [unsteadyVelocityMassForm_apply, velocityMassPairing, PiLp.inner_apply]
  rfl

/-- Restrict the endpoint trapezoidal equations to the conforming finite
element tests to obtain the increment Galerkin problem. -/
theorem IsUnsteadyOseenGalerkin.of_endpointTR
    {σD : MeasureTheory.Measure (FlowSpace d)}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD) (hX : X ≤ traceD.ker)
    (g : StokesBoundaryValues σD) {k : ℝ} (hk : 0 < k) (ν : ℝ)
    (w old lift : StokesVelocity Ω) (δ : X) (q : Y) (aOld : VelocityL2 Ω)
    (hm : equation_10_32 Ω E traceD g k ν w old (old + k • (lift + δ)) q aOld)
    (hd : equation_10_33 Ω Y (old + k • (lift + δ))) :
    IsUnsteadyOseenGalerkin Ω E ν k w old lift (fun i => aOld i) δ q := by
  have hAcc (u : StokesVelocity Ω) :
      navierStokesLoad Ω (fun i => aOld i) u = ⟪aOld, velocityToL2 Ω u⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply,
      Elliptic.load_apply_inner]
    rfl
  have hv := ((equation_10_34 Ω E traceD g hk ν w old (lift + δ) q aOld).mp hm).2
  refine ⟨?_, (equation_10_35 Ω Y k old (lift + δ)).mp hd⟩
  intro z
  simpa only [unsteadyOseenVelocityForm, unsteadyOseenMomentumLoad, add_apply, sub_apply,
    smul_apply, smul_eq_mul, unsteadyVelocityMassForm_eq_pairing, hAcc] using hv ⟨z, hX z.property⟩

/-- Adding a trace-reset lift preserves the discrete divergence constraint
exactly when the lift itself is discretely solenoidal. -/
theorem tr_trace_reset_divergence_iff (Y : Submodule ℝ (StokesPressure Ω))
    (u lift : StokesVelocity Ω) (hu : equation_10_33 Ω Y u) :
    equation_10_33 Ω Y (u + lift) ↔ equation_10_33 Ω Y lift := by
  unfold equation_10_33 at hu ⊢
  exact forall_congr' fun q => by rw [map_add, hu q, zero_add]

end Galerkin

section ComponentBlocks

open MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ} (Ω : Opens (FlowSpace d))

local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "S" => SobolevMultiIndex.fnL ℝ
  (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin d) ℝ)) 1 2 Ω volume

/-- Velocity functions with every component in the same scalar finite element
space, as in the expansions preceding (10.39). -/
def unsteadyComponentVelocitySpace (X : Submodule ℝ H) : Submodule ℝ (StokesVelocity Ω) where
  carrier := {u | ∀ a, u a ∈ X}
  zero_mem' := fun _ => X.zero_mem
  add_mem' := fun hu hv a => X.add_mem (hu a) (hv a)
  smul_mem' := fun c _ hu a => X.smul_mem c (hu a)

private noncomputable def componentVelocityCoordinates {ι : Type*} [Finite ι] {X : Submodule ℝ H}
    (φ : Basis ι ℝ X) : unsteadyComponentVelocitySpace Ω X ≃ₗ[ℝ] (ι × Fin d → ℝ) where
  toFun u ia := φ.equivFun ⟨(u : StokesVelocity Ω) ia.2, u.property ia.2⟩ ia.1
  invFun y := ⟨WithLp.toLp 2 (fun a => (φ.equivFun.symm (fun i => y (i, a)) : H)),
    fun a => (φ.equivFun.symm (fun i => y (i, a))).property⟩
  left_inv u := by
    apply Subtype.ext
    apply PiLp.ext
    intro a
    change (φ.equivFun.symm (φ.equivFun ⟨(u : StokesVelocity Ω) a, u.property a⟩) : H) =
      (u : StokesVelocity Ω) a
    rw [LinearEquiv.symm_apply_apply]
  right_inv y := by
    ext ⟨i, a⟩
    change φ.equivFun (φ.equivFun.symm (fun j => y (j, a))) i = y (i, a)
    rw [LinearEquiv.apply_symm_apply]
  map_add' u v := by
    ext ⟨i, a⟩
    change φ.equivFun (⟨(u : StokesVelocity Ω) a, u.property a⟩ +
      ⟨(v : StokesVelocity Ω) a, v.property a⟩) i =
      φ.equivFun ⟨(u : StokesVelocity Ω) a, u.property a⟩ i +
      φ.equivFun ⟨(v : StokesVelocity Ω) a, v.property a⟩ i
    rw [map_add, Pi.add_apply]
  map_smul' c u := by
    ext ⟨i, a⟩
    change φ.equivFun (c • ⟨(u : StokesVelocity Ω) a, u.property a⟩) i =
      c • φ.equivFun ⟨(u : StokesVelocity Ω) a, u.property a⟩ i
    rw [map_smul, Pi.smul_apply]

/-- The component basis for (10.39), made from one scalar basis in each
coordinate direction. -/
noncomputable def unsteadyComponentVelocityBasis {ι : Type*} [Finite ι] {X : Submodule ℝ H}
    (φ : Basis ι ℝ X) : Basis (ι × Fin d) ℝ (unsteadyComponentVelocitySpace Ω X) :=
  Basis.ofEquivFun (componentVelocityCoordinates Ω φ)

/-- Each component basis function is the scalar shape in its chosen
coordinate direction. -/
theorem unsteadyComponentVelocityBasis_apply {ι : Type*} [Finite ι] {X : Submodule ℝ H}
    (φ : Basis ι ℝ X) (i : ι) (a : Fin d) :
    (unsteadyComponentVelocityBasis Ω φ (i, a) : StokesVelocity Ω) =
      PiLp.single 2 a (φ i : H) := by
  classical
  rw [unsteadyComponentVelocityBasis, Basis.coe_ofEquivFun]
  apply PiLp.ext
  intro b
  change (φ.equivFun.symm (fun j => (Pi.single (i, a) 1 : ι × Fin d → ℝ) (j, b)) : H) =
    (PiLp.single 2 a (φ i : H) : StokesVelocity Ω) b
  by_cases h : b = a
  · subst b
    have hs : (fun j => (Pi.single (i, a) 1 : ι × Fin d → ℝ) (j, a)) = Pi.single i 1 := by
      funext j
      simp [Pi.single_apply, Prod.mk.injEq]
    rw [PiLp.single_eq_same, hs, Basis.equivFun_symm_single]
  · rw [PiLp.single_eq_of_ne 2 h,
      show (fun j => (Pi.single (i, a) 1 : ι × Fin d → ℝ) (j, b)) = 0 by
        funext j
        simp [Prod.mk.injEq, h], map_zero, Submodule.coe_zero]

/-- Taking trial and test fields in individual coordinate directions makes
the velocity mass vanish across distinct components. -/
theorem unsteadyVelocityMassForm_single (a b : Fin d) (u z : H) :
    unsteadyVelocityMassForm Ω (PiLp.single 2 a u) (PiLp.single 2 b z) =
      if a = b then ⟪S u, S z⟫ else 0 := by
  rw [unsteadyVelocityMassForm_apply]
  simp only [velocityL2Component, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
  rw [Finset.sum_eq_single a]
  · rw [PiLp.single_eq_same]
    split_ifs with hab
    · subst b
      rw [PiLp.single_eq_same]
    · rw [PiLp.single_eq_of_ne 2 hab, map_zero, inner_zero_right]
  · intro j _ hj
    rw [PiLp.single_eq_of_ne 2 hj, map_zero, inner_zero_left]
  · intro h
    exact (h (Finset.mem_univ a)).elim

set_option maxHeartbeats 700000 in
-- Compare the three bundled Sobolev forms before combining their scalar blocks.
/-- **Equation (10.40)** of [elman2014finite]. The mass, viscosity and
frozen-wind matrices assembled in a common scalar basis in each component
are repeated block diagonals. Their sum uses the same block ordering. -/
theorem unsteadyOseenComponentBlocks {ι : Type*} {X : Submodule ℝ (StokesVelocity Ω)}
    (φV : Basis (ι × Fin d) ℝ X) (φ : ι → H)
    (hφ : ∀ i a, (φV (i, a) : StokesVelocity Ω) = PiLp.single 2 a (φ i))
    (E : NavierStokesL4Embedding Ω) (w : StokesVelocity Ω) (ν k : ℝ) :
    let M := stokesPressureMass (Ω := Ω) (fun i => S (φ i))
    let A : Matrix ι ι ℝ := Matrix.of fun i j => Elliptic.dirichletForm Ω (φ j) (φ i)
    let N := scalarConvectionMatrix Ω φ w
    let Mv := unsteadyVelocityMass Ω φV
    let Av := mixedStokesStiffness Ω φV
    let Nv := vectorConvectionMatrix Ω E φV w
    Mv = blockDiagonal (fun _ : Fin d => M) ∧
      Av = blockDiagonal (fun _ : Fin d => A) ∧
      Nv = blockDiagonal (fun _ : Fin d => N) ∧
      equation_10_40 Mv Av Nv ν k =
        blockDiagonal (fun _ : Fin d => equation_10_40 M A N ν k) := by
  dsimp only
  have hM : unsteadyVelocityMass Ω φV =
      blockDiagonal (fun _ : Fin d => stokesPressureMass (Ω := Ω) (fun i => S (φ i))) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [unsteadyVelocityMass, Matrix.of_apply, hφ, unsteadyVelocityMassForm_single,
      blockDiagonal_apply, stokesPressureMass]
    by_cases hab : a = b <;> simp [hab, eq_comm, real_inner_comm]
  have hA : mixedStokesStiffness Ω φV =
      blockDiagonal (fun _ : Fin d => Matrix.of fun (i j : ι) =>
        Elliptic.dirichletForm Ω (φ j) (φ i)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [mixedStokesStiffness, hφ, stokesVelocityForm_single, blockDiagonal_apply]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  have hN : vectorConvectionMatrix Ω E φV w =
      blockDiagonal (fun _ : Fin d => scalarConvectionMatrix Ω φ w) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [vectorConvectionMatrix, hφ,
      navierStokesConvection_single_single Ω E φ w, blockDiagonal_apply]
  refine ⟨hM, hA, hN, ?_⟩
  rw [hM, hA, hN]
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hab : a = b <;> simp [equation_10_40, blockDiagonal_apply, hab]

/-- The velocity matrix in (10.40) is assembled directly from a basis
of the scalar velocity space. -/
theorem unsteadyOseenVelocityBlock_of_scalarBasis {ι : Type*} [Finite ι]
    {X : Submodule ℝ H} (φ : Basis ι ℝ X) (E : NavierStokesL4Embedding Ω)
    (w : StokesVelocity Ω) (ν k : ℝ) :
    let ψ i := (φ i : H)
    let φV := unsteadyComponentVelocityBasis Ω φ
    let scalarMass := stokesPressureMass (Ω := Ω) (fun i =>
      SobolevMultiIndex.fnL ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis 1 2 Ω volume (ψ i))
    let scalarDiffusion : Matrix ι ι ℝ := Matrix.of fun i j => Elliptic.dirichletForm Ω (ψ j) (ψ i)
    let scalarConvection := scalarConvectionMatrix Ω ψ w
    equation_10_40 (unsteadyVelocityMass Ω φV) (mixedStokesStiffness Ω φV)
      (vectorConvectionMatrix Ω E φV w) ν k =
        blockDiagonal (fun _ : Fin d =>
          equation_10_40 scalarMass scalarDiffusion scalarConvection ν k) :=
  (unsteadyOseenComponentBlocks Ω (unsteadyComponentVelocityBasis Ω φ) (fun i => φ i)
    (unsteadyComponentVelocityBasis_apply Ω φ) E w ν k).2.2.2

/-- In the same basis, the pressure coupling has the negative divergence
columns of (10.39). -/
theorem unsteadyOseenDivergence_of_scalarBasis {ι p : Type*} [Finite ι]
    {X : Submodule ℝ H} {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis ι ℝ X) (ψ : Basis p ℝ Y) (r : p) (j : ι) (a : Fin d) :
    mixedStokesDivergence Ω (unsteadyComponentVelocityBasis Ω φ) ψ r (j, a) =
      stokesComponentDivergence a (fun i => (ψ i : StokesPressure Ω)) (fun i => (φ i : H)) r j := by
  change -stokesPressureForm Ω (ψ r) (unsteadyComponentVelocityBasis Ω φ (j, a)) = _
  rw [unsteadyComponentVelocityBasis_apply]
  rfl

end ComponentBlocks

section BlockAlgebra

variable [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]

/-- The positive-sign pressure Schur operator for the unsteady step. -/
abbrev unsteadyOseenSchur (M A N : Matrix v v ℝ) (B : Matrix p v ℝ) (ν k : ℝ) :
    Matrix p p ℝ :=
  navierStokesSchurComplement (equation_10_40 M A N ν k) B 0

omit [Fintype p] [DecidableEq p] in
/-- The unsteady Oseen Schur complement is $B(M + νA + kN)^{-1}Bᵀ$, with the operator matrix
identified by `equation_10_40`. -/
theorem unsteadyOseenSchur_eq (M A N : Matrix v v ℝ) (B : Matrix p v ℝ) (ν k : ℝ) :
    unsteadyOseenSchur M A N B ν k = B * (equation_10_40 M A N ν k)⁻¹ * Bᵀ := by
  simp [navierStokesSchurComplement]

/-- The step matrix is nonsingular when the velocity quadratic form is strictly
positive on the constraint kernel and the signed divergence has full row rank. -/
theorem unsteady_oseen_nonsingular (M A N : Matrix v v ℝ) (B : Matrix p v ℝ) (ν k : ℝ)
    (hB : Function.Injective Bᵀ.mulVec)
    (hF : ∀ x : v → ℝ, B *ᵥ x = 0 → x ≠ 0 → 0 < x ⬝ᵥ (equation_10_40 M A N ν k *ᵥ x)) :
    IsUnit (unsteadyOseenMatrix M A N B ν k) := by
  rw [isUnit_iff_mulVec_sumElim]
  intro x q h
  simp only [unsteadyOseenMatrix, navierStokesSystemMatrix, neg_zero] at h
  obtain ⟨hx, hb⟩ := (fromBlocks_mulVec_sumElim_eq_zero_iff _ _ _ _ x q).mp h
  rw [zero_mulVec, add_zero] at hb
  have hzero : x = 0 := by
    by_contra hn
    have hh := congrArg (x ⬝ᵥ ·) hx
    rw [dotProduct_add, dotProduct_transpose_mulVec, hb, dotProduct_zero, add_zero] at hh
    exact (hF x hb hn).ne' (hh.trans (dotProduct_zero _))
  refine ⟨hzero, hB ?_⟩
  simpa [hzero] using hx

omit [DecidableEq v] [DecidableEq p] in
/-- Positive mass and nonnegative step-scaled diffusion and convection give
strict positivity of the velocity block, even if convection is nonsymmetric. -/
theorem unsteadyOseenVelocityBlock_quadratic_pos {M A N : Matrix v v ℝ}
    (hM : M.PosDef) (hA : A.PosSemidef) (hN : ∀ x : v → ℝ, 0 ≤ x ⬝ᵥ (N *ᵥ x))
    {ν k : ℝ} (hν : 0 ≤ ν) (hk : 0 ≤ k) {x : v → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (equation_10_40 M A N ν k *ᵥ x) := by
  have hm : 0 < x ⬝ᵥ (M *ᵥ x) := by simpa using hM.dotProduct_mulVec_pos hx
  have ha : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_nonneg x
  simp only [equation_10_40, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hm) (mul_nonneg (mul_nonneg hν hk) ha))
    (mul_nonneg hk (hN x))

/-- The exact Chapter 9 block factorization for (10.39). Only the velocity
block needs to be invertible for the factorization. -/
theorem unsteadyOseen_blockLU (M A N : Matrix v v ℝ) (B : Matrix p v ℝ) (ν k : ℝ)
    (hF : IsUnit (equation_10_40 M A N ν k)) :
    unsteadyOseenMatrix M A N B ν k =
      fromBlocks 1 0 (B * (equation_10_40 M A N ν k)⁻¹) 1 *
        navierStokesBlockTriangular (equation_10_40 M A N ν k) B (unsteadyOseenSchur M A N B ν k) :=
  navierStokes_blockLU hF

/-- The exact upper-factor right preconditioner gives a unit lower triangular matrix. -/
theorem unsteadyOseen_ideal_rightPreconditioned (M A N : Matrix v v ℝ)
    (B : Matrix p v ℝ) (ν k : ℝ) (hF : IsUnit (equation_10_40 M A N ν k))
    (hS : IsUnit (unsteadyOseenSchur M A N B ν k)) :
    unsteadyOseenMatrix M A N B ν k *
        (navierStokesBlockTriangular (equation_10_40 M A N ν k) B
          (unsteadyOseenSchur M A N B ν k))⁻¹ =
      fromBlocks 1 0 (B * (equation_10_40 M A N ν k)⁻¹) 1 :=
  navierStokes_ideal_rightPreconditioned hF hS

private theorem matrix_smul_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} (hF : IsUnit F) {a : ℝ} (ha : a ≠ 0) :
    (a • F) * (a⁻¹ • F⁻¹) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hF),
    smul_smul, mul_inv_cancel₀ ha, one_smul]

private theorem matrix_inv_smul_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} (hF : IsUnit F) {a : ℝ} (ha : a ≠ 0) :
    (a • F)⁻¹ = a⁻¹ • F⁻¹ :=
  inv_eq_right_inv (matrix_smul_mul_inv hF ha)

private theorem matrix_smul_isUnit_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} (hF : IsUnit F) {a : ℝ} (ha : a ≠ 0) : IsUnit (a • F) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse (matrix_smul_mul_inv hF ha))

omit [Fintype p] [DecidableEq p] in
/-- Passing from the full-velocity to the increment-rate velocity block divides
the pressure Schur operator by the time step. -/
theorem unsteadyOseenSchur_stepScaling (M A N : Matrix v v ℝ) (B : Matrix p v ℝ) (ν : ℝ)
    {k : ℝ} (hk : k ≠ 0) (hF : IsUnit ((2 / k) • M + ν • A + N)) :
    unsteadyOseenSchur M A N B ν k =
      k⁻¹ • pressureDivergenceLaplacian ((2 / k) • M + ν • A + N) B := by
  rw [unsteadyOseenSchur_eq, unsteadyOseenVelocityBlock_fullVelocity M A N ν hk,
    matrix_inv_smul_of_ne hF hk, pressureDivergenceLaplacian, Matrix.mul_smul, Matrix.smul_mul]

/-- The unsteady PCD and LSC pressure blocks use the diagonal of the velocity
mass. The pressure mass is $M_p$ and the supplied unsteady pressure convection–
diffusion–reaction block is $F_p$. -/
def unsteadyOseenPressurePreconditioner (M A N : Matrix v v ℝ) (B : Matrix p v ℝ)
    (Mp Fp : Matrix p p ℝ) (ν k : ℝ) : Matrix p p ℝ × Matrix p p ℝ :=
  let T := diagonal M.diag
  (pressureConvectionDiffusionPreconditioner Mp Fp (pressureDivergenceLaplacian T B),
    leastSquaresCommutatorPreconditioner T (equation_10_40 M A N ν k) B)

/-- The right-preconditioned step has pressure block $S M_S^{-1}$ with
either invertible pressure approximation. -/
theorem unsteadyOseen_rightPreconditioned (M A N : Matrix v v ℝ) (B : Matrix p v ℝ)
    (MS : Matrix p p ℝ) (ν k : ℝ) (hF : IsUnit (equation_10_40 M A N ν k)) (hMS : IsUnit MS) :
    unsteadyOseenMatrix M A N B ν k *
        (navierStokesBlockTriangular (equation_10_40 M A N ν k) B MS)⁻¹ =
      fromBlocks 1 0 (B * (equation_10_40 M A N ν k)⁻¹) (unsteadyOseenSchur M A N B ν k * MS⁻¹) :=
  navierStokes_rightPreconditioned_blockTriangular hF hMS

omit [Fintype v] [Fintype p] [DecidableEq p] in
/-- The velocity mass diagonal is a positive definite metric when the
velocity mass is positive definite. -/
theorem unsteadyMassDiagonal_posDef [Finite v] {M : Matrix v v ℝ} (hM : M.PosDef) :
    (diagonal M.diag).PosDef := by
  let _ := Fintype.ofFinite v
  apply posDef_diagonal_iff.mpr
  intro i
  have hi : (Pi.single i 1 : v → ℝ) ≠ 0 := by simp
  simpa only [star_trivial, mulVec_single_one, single_one_dotProduct, Matrix.col_apply,
    Matrix.diag_apply] using hM.dotProduct_mulVec_pos hi

omit [DecidableEq p] in
/-- A positive velocity metric and full pressure row rank give a positive
definite divergence-based pressure Laplacian. -/
theorem unsteady_ap_posDef {T : Matrix v v ℝ} (hT : T.PosDef) (B : Matrix p v ℝ)
    (hB : Function.Injective Bᵀ.mulVec) : (pressureDivergenceLaplacian T B).PosDef := by
  simpa [pressureDivergenceLaplacian] using hT.inv.conjTranspose_mul_mul_same (B := Bᵀ) hB

omit [DecidableEq p] in
/-- Without full row rank the divergence-based pressure Laplacian has
exactly the transpose-divergence kernel. -/
theorem unsteady_ap_mulVec_eq_zero_iff {T : Matrix v v ℝ} (hT : T.PosDef)
    (B : Matrix p v ℝ) (q : p → ℝ) :
    pressureDivergenceLaplacian T B *ᵥ q = 0 ↔ Bᵀ *ᵥ q = 0 := by
  simp only [pressureDivergenceLaplacian, ← mulVec_mulVec]
  constructor
  · intro h
    have he := congrArg (q ⬝ᵥ ·) h
    rw [← dotProduct_transpose_mulVec B (T⁻¹ *ᵥ (Bᵀ *ᵥ q)) q, dotProduct_zero] at he
    by_contra hn
    have hpos : 0 < (Bᵀ *ᵥ q) ⬝ᵥ (T⁻¹ *ᵥ (Bᵀ *ᵥ q)) := by
      simpa only [star_trivial] using hT.inv.dotProduct_mulVec_pos hn
    exact hpos.ne' ((dotProduct_comm _ _).trans he)
  · intro h
    simp [h]

omit [Fintype p] [DecidableEq p] in
private theorem pressureDivergenceLaplacian_smul {T : Matrix v v ℝ} (hT : IsUnit T)
    {c : ℝ} (hc : c ≠ 0) (B : Matrix p v ℝ) :
    pressureDivergenceLaplacian (c • T) B = c⁻¹ • pressureDivergenceLaplacian T B := by
  simp only [pressureDivergenceLaplacian, matrix_inv_smul_of_ne hT hc,
    Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq p] in
private theorem pressureGram_antitone {U V : Matrix v v ℝ} (hU : U.PosDef) (hV : V.PosDef)
    (hUV : ∀ x : v → ℝ, x ⬝ᵥ (U *ᵥ x) ≤ x ⬝ᵥ (V *ᵥ x))
    (B : Matrix p v ℝ) (q : p → ℝ) :
    q ⬝ᵥ (pressureDivergenceLaplacian V B *ᵥ q) ≤
      q ⬝ᵥ (pressureDivergenceLaplacian U B *ᵥ q) := by
  change q ⬝ᵥ (stokesPressureSchur V B *ᵥ q) ≤ q ⬝ᵥ (stokesPressureSchur U B *ᵥ q)
  let f (D : Matrix v v ℝ) (x : v → ℝ) :=
    |q ⬝ᵥ (B *ᵥ x)| / Real.sqrt (x ⬝ᵥ (D *ᵥ x))
  obtain ⟨x, hx⟩ := (stokesPressureSchur_isGreatest hV B q).1
  change f V x = _ at hx
  have hmax := (stokesPressureSchur_isGreatest hU B q).2 ⟨x, rfl⟩
  have hratio : f V x ≤ f U x := by
    by_cases hz : x = 0
    · simp [f, hz]
    · have hquad : 0 < x ⬝ᵥ (U *ᵥ x) := by simpa using hU.dotProduct_mulVec_pos hz
      exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.2 hquad)
        (Real.sqrt_le_sqrt (hUV x))
  have h := (hx ▸ hratio).trans hmax
  have hVq : 0 ≤ q ⬝ᵥ (stokesPressureSchur V B *ᵥ q) := by
    simpa using (stokesPressureSchur_posSemidef hV B).dotProduct_mulVec_nonneg q
  have hUq : 0 ≤ q ⬝ᵥ (stokesPressureSchur U B *ᵥ q) := by
    simpa using (stokesPressureSchur_posSemidef hU B).dotProduct_mulVec_nonneg q
  simpa only [Real.sq_sqrt hVq, Real.sq_sqrt hUq] using
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

omit [DecidableEq p] in
/-- Conditional spectral comparison of the exact and diagonal-mass pressure
Gram matrices in the small-step limit. Any mesh dependence is confined to
the supplied comparison constants for the velocity mass. -/
theorem unsteadyPressureGram_massComparison {M T : Matrix v v ℝ}
    (hM : M.PosDef) (hT : T.PosDef) (B : Matrix p v ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmass : ∀ x : v → ℝ, a * (x ⬝ᵥ (T *ᵥ x)) ≤ x ⬝ᵥ (M *ᵥ x) ∧
      x ⬝ᵥ (M *ᵥ x) ≤ b * (x ⬝ᵥ (T *ᵥ x))) (q : p → ℝ) :
    b⁻¹ * (q ⬝ᵥ (pressureDivergenceLaplacian T B *ᵥ q)) ≤
      q ⬝ᵥ (pressureDivergenceLaplacian M B *ᵥ q) ∧
    q ⬝ᵥ (pressureDivergenceLaplacian M B *ᵥ q) ≤
      a⁻¹ * (q ⬝ᵥ (pressureDivergenceLaplacian T B *ᵥ q)) := by
  have hlow := pressureGram_antitone hM (hT.smul hb) (fun x => by
    simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul] using (hmass x).2) B q
  have hupp := pressureGram_antitone (hT.smul ha) hM (fun x => by
    simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul] using (hmass x).1) B q
  simpa only [pressureDivergenceLaplacian_smul hT.isUnit ha.ne',
    pressureDivergenceLaplacian_smul hT.isUnit hb.ne', smul_mulVec, dotProduct_smul, smul_eq_mul]
    using And.intro hlow hupp

end BlockAlgebra

section SmallStep

open Filter

variable [Fintype v] [DecidableEq v]

private theorem tendsto_matrix_inverse_of_isUnit {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter α} {A : α → Matrix ι ι ℝ} {M : Matrix ι ι ℝ}
    (h : Tendsto A l (𝓝 M)) (hM : IsUnit M) :
    Tendsto (fun a => (A a)⁻¹) l (𝓝 M⁻¹) := by
  have hd : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hM)
  have hc : ContinuousAt Ring.inverse M.det := by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hd
  exact (continuousAt_matrix_inv M hc).tendsto.comp h

omit [Fintype v] [DecidableEq v] in
/-- The velocity block tends to twice the mass even with a varying wind,
provided its step-scaled convection matrix tends to zero. -/
theorem unsteadyOseenVelocityBlock_tendsto {α : Type*} {l : Filter α} {k : α → ℝ}
    (M A : Matrix v v ℝ) (N : α → Matrix v v ℝ) (ν : ℝ) (hk : Tendsto k l (𝓝 0))
    (hN : Tendsto (fun a => k a • N a) l (𝓝 0)) :
    Tendsto (fun a => equation_10_40 M A (N a) ν (k a)) l (𝓝 ((2 : ℝ) • M)) := by
  have hc : Continuous (fun t : ℝ => (ν * t) • A) :=
    (continuous_const.mul continuous_id).smul continuous_const
  have hA : Tendsto (fun a => (ν * k a) • A) l (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, zero_smul] using hc.continuousAt.tendsto.comp hk
  simpa only [equation_10_40, add_zero] using (tendsto_const_nhds.add hA).add hN

omit [Fintype v] [DecidableEq v] in
private theorem unsteadyOseenVelocityBlock_tendsto_fixed (M A N : Matrix v v ℝ) (ν : ℝ) :
    Tendsto (equation_10_40 M A N ν) (𝓝 0) (𝓝 ((2 : ℝ) • M)) := by
  have hc : Continuous (fun t : ℝ => t • N) := continuous_id.smul continuous_const
  refine unsteadyOseenVelocityBlock_tendsto M A (fun _ => N) ν tendsto_id ?_
  simpa only [zero_smul] using (hc.continuousAt (x := (0 : ℝ))).tendsto

/-- The exact pressure Schur operator converges to half the velocity-mass Gram
operator when the step-scaled diffusion and convection terms vanish. -/
theorem small_step_oseen_schur_of_tendsto {α : Type*} {l : Filter α} {k : α → ℝ}
    (M A : Matrix v v ℝ) (N : α → Matrix v v ℝ) (B : Matrix p v ℝ) (ν : ℝ) (hM : IsUnit M)
    (hk : Tendsto k l (𝓝 0)) (hN : Tendsto (fun a => k a • N a) l (𝓝 0)) :
    Tendsto (fun a => unsteadyOseenSchur M A (N a) B ν (k a)) l
      (𝓝 ((2 : ℝ)⁻¹ • pressureDivergenceLaplacian M B)) := by
  have hi := tendsto_matrix_inverse_of_isUnit
    (unsteadyOseenVelocityBlock_tendsto M A N ν hk hN)
    (matrix_smul_isUnit_of_ne hM (by norm_num : (2 : ℝ) ≠ 0))
  have hc : Continuous (fun D : Matrix v v ℝ => B * D * Bᵀ) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  simpa only [Function.comp_def, unsteadyOseenSchur_eq, pressureDivergenceLaplacian,
    matrix_inv_smul_of_ne hM (by norm_num : (2 : ℝ) ≠ 0), Matrix.mul_smul, Matrix.smul_mul]
    using hc.continuousAt.tendsto.comp hi

/-- The fixed-matrix small-time-step limit in the first pressure Schur bullet of §10.3. -/
theorem small_step_oseen_schur (M A N : Matrix v v ℝ) (B : Matrix p v ℝ) (ν : ℝ)
    (hM : IsUnit M) :
    Tendsto (unsteadyOseenSchur M A N B ν) (𝓝 0)
      (𝓝 ((2 : ℝ)⁻¹ • pressureDivergenceLaplacian M B)) := by
  have hc : Continuous (fun t : ℝ => t • N) := continuous_id.smul continuous_const
  refine small_step_oseen_schur_of_tendsto M A (fun _ => N) B ν hM tendsto_id ?_
  simpa only [zero_smul] using (hc.continuousAt (x := (0 : ℝ))).tendsto

variable [Fintype p] [DecidableEq p]

/-- The PCD pressure approximation tends to half of the supplied pressure
Laplacian when the pressure convection–diffusion–reaction operator tends
to twice its mass. -/
theorem small_step_pcd_schur {α : Type*} {l : Filter α} (Mp Ap : Matrix p p ℝ)
    (Fp : α → Matrix p p ℝ) (hMp : IsUnit Mp)
    (hFp : Tendsto Fp l (𝓝 ((2 : ℝ) • Mp))) :
    Tendsto (fun a => pressureConvectionDiffusionPreconditioner Mp (Fp a) Ap) l
      (𝓝 ((2 : ℝ)⁻¹ • Ap)) := by
  have hi := tendsto_matrix_inverse_of_isUnit hFp
    (matrix_smul_isUnit_of_ne hMp (by norm_num : (2 : ℝ) ≠ 0))
  have hc : Continuous (fun D : Matrix p p ℝ => Mp * D * Ap) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  simpa only [Function.comp_def, pressureConvectionDiffusionPreconditioner,
    matrix_inv_smul_of_ne hMp (by norm_num : (2 : ℝ) ≠ 0), Matrix.mul_smul, Matrix.smul_mul,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hMp), Matrix.one_mul] using
    hc.continuousAt.tendsto.comp hi

/-- With the exact velocity mass as its metric, LSC has the same small-step
limit as the exact Schur operator on a pressure space with an invertible
divergence Gram matrix. -/
theorem small_step_lsc_schur (M A N : Matrix v v ℝ) (B : Matrix p v ℝ) (ν : ℝ)
    (hM : IsUnit M) (hG : IsUnit (pressureDivergenceLaplacian M B)) :
    Tendsto (fun k => leastSquaresCommutatorPreconditioner M (equation_10_40 M A N ν k) B)
      (𝓝 0) (𝓝 ((2 : ℝ)⁻¹ • pressureDivergenceLaplacian M B)) := by
  let G := pressureDivergenceLaplacian M B
  have hC : Continuous (fun F : Matrix v v ℝ => pressureCommutatorCompressed M F B) := by
    unfold pressureCommutatorCompressed
    exact (((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const).matrix_mul continuous_const)
  have hH : pressureCommutatorCompressed M ((2 : ℝ) • M) B = (2 : ℝ) • G := by
    simp only [pressureCommutatorCompressed, pressureDivergenceLaplacian, G, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hM)]
  have hlim := hC.continuousAt.tendsto.comp (unsteadyOseenVelocityBlock_tendsto_fixed M A N ν)
  rw [hH] at hlim
  have hi := tendsto_matrix_inverse_of_isUnit hlim
    (matrix_smul_isUnit_of_ne hG (by norm_num : (2 : ℝ) ≠ 0))
  have hc : Continuous (fun D : Matrix p p ℝ => G * D * G) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  simpa only [Function.comp_def, leastSquaresCommutatorPreconditioner, G,
    matrix_inv_smul_of_ne hG (by norm_num : (2 : ℝ) ≠ 0),
    Matrix.mul_smul, Matrix.smul_mul,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hG), Matrix.one_mul] using
    hc.continuousAt.tendsto.comp hi

end SmallStep

end ElmanSilvesterWathen.Chapter10
