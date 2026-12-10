/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Numlib.LinearAlgebra.Matrix.SaddlePoint.DirectFactorization
import Numlib.LinearAlgebra.Matrix.Block.SchurComplement
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section05
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter05.Section01

/-!
# Elman, Silvester and Wathen, Section 5.2: Discretizing Poisson control

A common homogeneous Galerkin family represents the state corrections and the adjoint.
The control can use a separate family in $L^2$. The coefficient system follows from the
tracking objective and the weak Dirichlet state equation [elman2014finite].
The weak optimality equations follow from feasible variations and yield the same
coefficient system under Galerkin testing. In the equal-mass case the squared
discrete inf–sup constant is the minimum Schur Rayleigh quotient.
Problems 5.1 and 5.2 use a full conforming Neumann space and treat the state
constant as a variable in the tracking objective.

## Deviations from the source

* **Equation (5.11)** (correction). The Schur block acts on the multiplier and
  is obtained by eliminating the state and control variables.

## Not formalized

* The $h^{-2}$ conditioning bound uses a coefficient mass upper bound and a
  stiffness witness. Their verification for concrete planar nodal families
  remain pending.
-/

namespace ElmanSilvesterWathen.Chapter05

open Matrix TopologicalSpace
open scoped InnerProductSpace

noncomputable section

variable {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Galerkin data preceding (5.4) of [elman2014finite]. The state family has
homogeneous Dirichlet data. The lift and the target are prescribed independently. -/
structure ControlGalerkinData (Ω : Opens (EuclideanSpace ℝ (Fin N))) (ι κ : Type*) where
  stateBasis : ι → SobolevEuclidean N 1 2 Ω
  stateBasis_zero : ∀ i, stateBasis i ∈ SobolevEuclideanZero N 1 2 Ω
  controlBasis : κ → ControlL2 Ω
  lift : SobolevEuclidean N 1 2 Ω
  target : ControlL2 Ω

namespace ControlGalerkinData

variable (D : ControlGalerkinData Ω ι κ)

/-- The discrete state with its essential lift. -/
def state (y : ι → ℝ) : SobolevEuclidean N 1 2 Ω :=
  D.lift + ∑ i, y i • D.stateBasis i

/-- The discrete distributed control. -/
def control (u : κ → ℝ) : ControlL2 Ω :=
  ∑ j, u j • D.controlBasis j

/-- The discrete adjoint uses the homogeneous state family. -/
def adjoint (p : ι → ℝ) : SobolevEuclidean N 1 2 Ω :=
  ∑ i, p i • D.stateBasis i

/-- State mass matrix. -/
def stateMass : Matrix ι ι ℝ := fun i j =>
  ⟪stateL2 Ω (D.stateBasis j), stateL2 Ω (D.stateBasis i)⟫_ℝ

/-- Control mass matrix. -/
def controlMass : Matrix κ κ ℝ := fun i j => ⟪D.controlBasis j, D.controlBasis i⟫_ℝ

/-- Rectangular mass matrix that transfers the source to the state tests. -/
def couplingMass : Matrix ι κ ℝ := fun i j =>
  ⟪D.controlBasis j, stateL2 Ω (D.stateBasis i)⟫_ℝ

/-- Dirichlet stiffness matrix of the state family. -/
def stiffness : Matrix ι ι ℝ := fun i j =>
  Elliptic.dirichletForm Ω (D.stateBasis j) (D.stateBasis i)

/-- The linear objective coefficient from the target and the state lift. -/
def trackingLoad : ι → ℝ := fun i =>
  ⟪stateL2 Ω D.lift - D.target, stateL2 Ω (D.stateBasis i)⟫_ℝ

/-- The constant term in the coefficient objective. -/
def trackingConstant : ℝ := ‖stateL2 Ω D.lift - D.target‖ ^ 2 / 2

/-- The state load induced by the essential lift. -/
def stateLoad : ι → ℝ := fun i => -Elliptic.dirichletForm Ω D.lift (D.stateBasis i)

omit [Fintype κ] in
/-- The Galerkin state has the essential data of the lift. -/
theorem state_preserves_trace (y : ι → ℝ) : equation_5_3 D.lift (D.state y) := by
  rw [equation_5_3_iff, state, add_sub_cancel_left]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (D.stateBasis_zero i)

omit [Fintype κ] in
/-- The Galerkin adjoint has homogeneous essential data. -/
theorem adjoint_zero_trace (p : ι → ℝ) :
    D.adjoint p ∈ SobolevEuclideanZero N 1 2 Ω :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (D.stateBasis_zero i)

omit [Fintype ι] [Fintype κ] in
/-- The Galerkin state mass matrix is symmetric. -/
theorem stateMass_transpose : D.stateMassᵀ = D.stateMass := by
  ext i j
  exact real_inner_comm (stateL2 Ω (D.stateBasis j)) (stateL2 Ω (D.stateBasis i))

omit [Fintype ι] [Fintype κ] in
/-- The Galerkin control mass matrix is symmetric. -/
theorem controlMass_transpose : D.controlMassᵀ = D.controlMass := by
  ext i j
  exact real_inner_comm (D.controlBasis j) (D.controlBasis i)

omit [Fintype ι] [Fintype κ] in
/-- The Galerkin stiffness matrix is symmetric. -/
theorem stiffness_transpose : D.stiffnessᵀ = D.stiffness := by
  ext i j
  exact Elliptic.dirichletForm_isHermitian Ω (D.stateBasis i) (D.stateBasis j)

end ControlGalerkinData

private theorem inner_sum_coefficients {J H : Type*} [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (φ : J → H) (c : J → ℝ) (w : H) :
    ⟪∑ j, c j • φ j, w⟫_ℝ = c ⬝ᵥ (fun j => ⟪φ j, w⟫_ℝ) := by
  simp only [sum_inner, real_inner_smul_left, dotProduct]

private theorem norm_sq_sum_coefficients {J H : Type*} [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (φ : J → H) (c : J → ℝ) :
    ‖∑ j, c j • φ j‖ ^ 2 = c ⬝ᵥ ((fun i j => ⟪φ j, φ i⟫_ℝ : Matrix J J ℝ) *ᵥ c) := by
  rw [← real_inner_self_eq_norm_sq, inner_sum_coefficients]
  congr 1
  funext i
  change ⟪φ i, ∑ j, c j • φ j⟫_ℝ = (fun j => ⟪φ j, φ i⟫_ℝ) ⬝ᵥ c
  rw [real_inner_comm, inner_sum_coefficients, dotProduct_comm]

omit [Fintype κ] in
/-- The assembled state mass form measures the squared $L^2$ norm of
the homogeneous Galerkin field. -/
theorem ControlGalerkinData.stateMass_quadratic (D : ControlGalerkinData Ω ι κ) (p : ι → ℝ) :
    p ⬝ᵥ (D.stateMass *ᵥ p) = ‖stateL2 Ω (D.adjoint p)‖ ^ 2 := by
  rw [ControlGalerkinData.adjoint, map_sum]
  simp only [map_smul]
  exact (norm_sq_sum_coefficients (fun i => stateL2 Ω (D.stateBasis i)) p).symm

omit [Fintype κ] in
/-- The assembled stiffness form measures the Dirichlet energy of the
homogeneous Galerkin field. -/
theorem ControlGalerkinData.stiffness_quadratic (D : ControlGalerkinData Ω ι κ) (p : ι → ℝ) :
    p ⬝ᵥ (D.stiffness *ᵥ p) = Elliptic.dirichletForm Ω (D.adjoint p) (D.adjoint p) := by
  have h (i : ι) : (D.stiffness *ᵥ p) i =
      Elliptic.dirichletForm Ω (D.adjoint p) (D.stateBasis i) := by
    rw [ControlGalerkinData.adjoint]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
    rw [Matrix.mulVec, dotProduct_comm]
    rfl
  simp only [dotProduct, h]
  conv_rhs => arg 1; rw [ControlGalerkinData.adjoint]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (p i * ·) (Elliptic.dirichletForm_isHermitian Ω (D.adjoint p) (D.stateBasis i))

omit [Fintype ι] [Fintype κ] in
/-- On a fixed bounded domain the Galerkin stiffness dominates the state
mass with a positive constant independent of the homogeneous family. -/
theorem poissonControl_stiffness_mass_uniform {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∃ c : ℝ, 0 < c ∧ ∀ {J : Type*} {L : Type*} [Fintype J]
      (D : ControlGalerkinData Ω J L) (p : J → ℝ),
      c * (p ⬝ᵥ (D.stateMass *ᵥ p)) ≤ p ⬝ᵥ (D.stiffness *ᵥ p) := by
  obtain ⟨c, hc, hcoer⟩ := Elliptic.dirichletForm_restrict_isCoercive Ω hΩ
  refine ⟨c, hc, fun D p => ?_⟩
  rw [D.stateMass_quadratic, D.stiffness_quadratic]
  have h := hcoer ⟨D.adjoint p, D.adjoint_zero_trace p⟩
  rw [RCLike.re_to_real, SesqForm.restrict_apply, ← Submodule.norm_coe] at h
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _)
      (SobolevMultiIndex.norm_fnL_apply_le (D.adjoint p)) 2) hc.le).trans h

/-- The tracking objective evaluated on the Galerkin fields has the quadratic,
linear and constant terms preceding (5.4) of [elman2014finite]. -/
theorem galerkin_tracking_objective (D : ControlGalerkinData Ω ι κ) (β : ℝ)
    (y : ι → ℝ) (u : κ → ℝ) :
    equation_5_1 β D.target (D.state y) (D.control u) =
      (y ⬝ᵥ (D.stateMass *ᵥ y)) / 2 + D.trackingLoad ⬝ᵥ y +
        D.trackingConstant + (β / 2) * (u ⬝ᵥ (D.controlMass *ᵥ u)) := by
  let φ := fun i => stateL2 Ω (D.stateBasis i)
  have hnorm : ‖∑ i, y i • φ i‖ ^ 2 = y ⬝ᵥ (D.stateMass *ᵥ y) :=
    norm_sq_sum_coefficients φ y
  have hpair : ⟪∑ i, y i • φ i, stateL2 Ω D.lift - D.target⟫_ℝ = D.trackingLoad ⬝ᵥ y := by
    rw [inner_sum_coefficients, dotProduct_comm]
    congr 1
    funext i
    exact real_inner_comm _ _
  have hstate : stateL2 Ω (D.state y) - D.target =
      (∑ i, y i • φ i) + (stateL2 Ω D.lift - D.target) := by
    rw [ControlGalerkinData.state, map_add, add_comm, add_sub_assoc, map_sum]
    simp only [map_smul, φ]
  have hcontrol : ‖D.control u‖ ^ 2 = u ⬝ᵥ (D.controlMass *ᵥ u) :=
    norm_sq_sum_coefficients D.controlBasis u
  rw [equation_5_1, hstate, norm_add_sq_real, hnorm, hpair, hcontrol]
  have halg (a b c d : ℝ) : (a + 2 * b + c) / 2 + d = a / 2 + b + c / 2 + d := by ring
  exact halg _ _ _ _

/-- **Equation (5.4)** of [elman2014finite]. Testing the weak Poisson equation
with the homogeneous state family gives the Galerkin coefficient constraint. -/
theorem equation_5_4 (D : ControlGalerkinData Ω ι κ) (y : ι → ℝ) (u : κ → ℝ) :
    (∀ i, Elliptic.dirichletForm Ω (D.state y) (D.stateBasis i) =
      Elliptic.load Ω (D.control u) (D.stateBasis i)) ↔
    D.stiffness *ᵥ y = D.couplingMass *ᵥ u + D.stateLoad := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  have hA : Elliptic.dirichletForm Ω (D.state y) (D.stateBasis i) =
      Elliptic.dirichletForm Ω D.lift (D.stateBasis i) + (D.stiffness *ᵥ y) i := by
    simp only [ControlGalerkinData.state, map_add, add_apply, map_sum,
      sum_apply, map_smul, smul_apply, smul_eq_mul]
    rw [Matrix.mulVec, dotProduct_comm]
    rfl
  have hb : Elliptic.load Ω (D.control u) (D.stateBasis i) = (D.couplingMass *ᵥ u) i := by
    rw [Elliptic.load_apply_inner, ControlGalerkinData.control, inner_sum_coefficients,
      Matrix.mulVec, dotProduct_comm]
    rfl
  rw [hA, hb]
  change (_ + _ = _) ↔ _ = _ + -Elliptic.dirichletForm Ω D.lift (D.stateBasis i)
  constructor <;> intro h <;> linarith

/-- **Equation (5.9)** of [elman2014finite]. The continuous adjoint solves a
homogeneous Dirichlet Poisson problem driven by target minus state. -/
def equation_5_9 (target : ControlL2 Ω) (y p : SobolevEuclidean N 1 2 Ω) : Prop :=
  p ∈ SobolevEuclideanZero N 1 2 Ω ∧ equation_5_2 p (target - stateL2 Ω y)


/-- The coefficient objective after dropping the constant tracking error of the
lift. -/
def poissonControlObjective (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (b : ι → ℝ) (β : ℝ) (y : ι → ℝ) (u : κ → ℝ) : ℝ :=
  (y ⬝ᵥ (Q *ᵥ y)) / 2 + b ⬝ᵥ y + (β / 2) * (u ⬝ᵥ (R *ᵥ u))

/-- Dropping the constant term does not change Galerkin minimizers on any
prescribed set of coefficient pairs. -/
theorem galerkin_tracking_minimizer_iff (D : ControlGalerkinData Ω ι κ) (β : ℝ)
    (S : Set ((ι → ℝ) × (κ → ℝ))) (z : (ι → ℝ) × (κ → ℝ)) :
    IsMinOn (fun w => equation_5_1 β D.target (D.state w.1) (D.control w.2)) S z ↔
      IsMinOn (fun w => poissonControlObjective D.stateMass D.controlMass D.trackingLoad
        β w.1 w.2) S z := by
  have heq (w : (ι → ℝ) × (κ → ℝ)) :
      equation_5_1 β D.target (D.state w.1) (D.control w.2) =
        poissonControlObjective D.stateMass D.controlMass D.trackingLoad β w.1 w.2 +
          D.trackingConstant := by
    rw [galerkin_tracking_objective, poissonControlObjective]
    abel
  constructor <;> intro h w hw
  · have hw' := h hw
    simpa only [heq, add_le_add_iff_right] using hw'
  · simpa only [heq, add_le_add_iff_right] using h hw

/-- The coefficient Lagrangian preceding (5.5) of [elman2014finite].
Here $Q,R$ are the state and control mass matrices, $C$ is the coupling mass,
$A$ is the state stiffness, and $g$ is the load from the lift. -/
def poissonControlLagrangian (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (b g : ι → ℝ) (β : ℝ)
    (y : ι → ℝ) (u : κ → ℝ) (p : ι → ℝ) : ℝ :=
  poissonControlObjective Q R b β y u + p ⬝ᵥ (A *ᵥ y - C *ᵥ u - g)

private theorem dotProduct_mulVec_comm_of_transpose_eq {J : Type*} [Fintype J]
    (Q : Matrix J J ℝ) (hQ : Qᵀ = Q) (x y : J → ℝ) :
    x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ (Q *ᵥ x) := by
  simpa only [hQ] using dotProduct_transpose_mulVec Q x y

private theorem quadratic_along_line {J : Type*} [Fintype J]
    (Q : Matrix J J ℝ) (hQ : Qᵀ = Q) (x d : J → ℝ) (t : ℝ) :
    (x + t • d) ⬝ᵥ (Q *ᵥ (x + t • d)) =
      x ⬝ᵥ (Q *ᵥ x) + 2 * t * (d ⬝ᵥ (Q *ᵥ x)) + t ^ 2 * (d ⬝ᵥ (Q *ᵥ d)) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_mulVec_comm_of_transpose_eq Q hQ x d]
  ring

private theorem hasDerivAt_quadratic_at_zero (a b c : ℝ) :
    HasDerivAt (fun t : ℝ => a + b * t + c * t ^ 2) b 0 := by
  have h := (((hasDerivAt_id' (x := (0 : ℝ))).const_mul b).const_add a).add
    (((hasDerivAt_id' (x := (0 : ℝ))).pow 2).const_mul c)
  change HasDerivAt ((fun t : ℝ => a + b * t) + fun t => c * t ^ 2) b 0
  simpa using h

private theorem norm_add_smul_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x d : H) (t : ℝ) :
    ‖x + t • d‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, d⟫_ℝ + t ^ 2 * ‖d‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The objective increment along a displacement is quadratic in its step size. -/
private theorem tracking_objective_along_line (β : ℝ) (target : ControlL2 Ω)
    (y dy : SobolevEuclidean N 1 2 Ω) (u du : ControlL2 Ω) (t : ℝ) :
    equation_5_1 β target (y + t • dy) (u + t • du) =
      equation_5_1 β target y u +
        (⟪stateL2 Ω dy, stateL2 Ω y - target⟫_ℝ + β * ⟪u, du⟫_ℝ) * t +
        (‖stateL2 Ω dy‖ ^ 2 / 2 + (β / 2) * ‖du‖ ^ 2) * t ^ 2 := by
  have hs : stateL2 Ω (y + t • dy) - target =
      (stateL2 Ω y - target) + t • stateL2 Ω dy := by
    rw [map_add, map_smul]
    abel
  unfold equation_5_1
  rw [hs, norm_add_smul_sq, norm_add_smul_sq,
    real_inner_comm (stateL2 Ω y - target) (stateL2 Ω dy)]
  ring

private theorem poissonControl_adjoint_pairing
    {target : ControlL2 Ω} {y p dy : SobolevEuclidean N 1 2 Ω} {du : ControlL2 Ω}
    (hp : equation_5_9 target y p) (hdy : dy ∈ SobolevEuclideanZero N 1 2 Ω)
    (hstate : equation_5_2 dy du) :
    ⟪stateL2 Ω dy, stateL2 Ω y - target⟫_ℝ = -⟪stateL2 Ω p, du⟫_ℝ := by
  have h₁ := equation_5_2_iff.mp hp.2 dy hdy
  have h₂ := equation_5_2_iff.mp hstate p hp.1
  rw [Elliptic.load_apply_inner] at h₁ h₂
  change Elliptic.dirichletForm Ω p dy = ⟪target - stateL2 Ω y, stateL2 Ω dy⟫_ℝ at h₁
  change Elliptic.dirichletForm Ω dy p = ⟪du, stateL2 Ω p⟫_ℝ at h₂
  have ha : Elliptic.dirichletForm Ω p dy = Elliptic.dirichletForm Ω dy p :=
    Elliptic.dirichletForm_isHermitian Ω p dy
  rw [real_inner_comm (stateL2 Ω y - target) (stateL2 Ω dy),
    ← neg_sub, inner_neg_left, ← h₁, ha, h₂, real_inner_comm (stateL2 Ω p) du]

private theorem poissonControl_feasible_line
    {G y dy : SobolevEuclidean N 1 2 Ω} {u du : ControlL2 Ω}
    (hy : equation_5_2 y u) (hg : equation_5_3 G y)
    (hdy : equation_5_2 dy du) (hdg : dy ∈ SobolevEuclideanZero N 1 2 Ω) (t : ℝ) :
    (y + t • dy, u + t • du) ∈ poissonControlFeasible G := by
  refine ⟨equation_5_2_iff.mpr fun v hv => ?_, equation_5_3_iff.mpr ?_⟩
  · rw [map_add, add_apply, map_smul, smul_apply, equation_5_2_iff.mp hy v hv,
      equation_5_2_iff.mp hdy v hv, Elliptic.load_apply_inner, Elliptic.load_apply_inner,
      Elliptic.load_apply_inner, inner_add_left, real_inner_smul_left, smul_eq_mul]
  · rw [add_sub_right_comm]
    exact Submodule.add_mem _ (equation_5_3_iff.mp hg) (Submodule.smul_mem _ _ hdg)

set_option maxHeartbeats 1200000 in
-- Both directions evaluate the Dirichlet form and the tracking objective on Sobolev classes.
/-- **Section 5.2** and **Problem 5.4** of [elman2014finite], in weak form.
On a bounded domain in positive dimension, a feasible pair minimizes the
quadratic tracking objective exactly when its homogeneous Poisson adjoint
satisfies $\beta u=\lambda$ in $L^2$. The homogeneous solution map supplies
both the adjoint and the feasible variations used in the necessity proof. -/
theorem poissonControl_optimality_iff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {β : ℝ} (hβ : 0 ≤ β) {target : ControlL2 Ω}
    {G y : SobolevEuclidean (d + 1) 1 2 Ω} {u : ControlL2 Ω} :
    distributedPoissonControl β target G y u ↔
      equation_5_2 y u ∧ equation_5_3 G y ∧
        ∃ p, equation_5_9 target y p ∧ β • u = stateL2 Ω p := by
  let a := Elliptic.dirichletForm Ω
  let K := SobolevEuclideanZero (d + 1) 1 2 Ω
  have ha : (a.restrict K).IsCoercive := Elliptic.dirichletForm_restrict_isCoercive Ω hΩ
  have hsolve (f : ControlL2 Ω) :
      ∃ w : SobolevEuclidean (d + 1) 1 2 Ω, w ∈ K ∧ equation_5_2 w f := by
    obtain ⟨hw, heq⟩ := Elliptic.isGalerkinSolution_solutionMap Ω a ha f
    exact ⟨_, hw, equation_5_2_iff.mpr heq⟩
  rw [distributedPoissonControl_iff]
  constructor
  · rintro ⟨_, hy, hg, hmin⟩
    obtain ⟨p, hpk, hpa⟩ := hsolve (target - stateL2 Ω y)
    have hp : equation_5_9 target y p := ⟨hpk, hpa⟩
    let w := β • u - stateL2 Ω p
    obtain ⟨dy, hdyk, hdy⟩ := hsolve w
    have hp' := poissonControl_adjoint_pairing hp hdyk hdy
    have hlin : ⟪stateL2 Ω dy, stateL2 Ω y - target⟫_ℝ + β * ⟪u, w⟫_ℝ = ‖w‖ ^ 2 := by
      rw [hp', ← real_inner_smul_left, add_comm, ← sub_eq_add_neg, ← inner_sub_left,
        real_inner_self_eq_norm_sq]
    let J := equation_5_1 β target y u
    let c := ‖stateL2 Ω dy‖ ^ 2 / 2 + (β / 2) * ‖w‖ ^ 2
    have hm : IsLocalMin (fun t : ℝ => J + ‖w‖ ^ 2 * t + c * t ^ 2) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      have ht := poissonControl_feasible_line hy hg hdy hdyk t
      have he := hmin _ _ ht.1 ht.2
      rw [tracking_objective_along_line, hlin] at he
      simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using he
    have hw := hm.hasDerivAt_eq_zero (hasDerivAt_quadratic_at_zero J (‖w‖ ^ 2) c)
    exact ⟨hy, hg, p, hp, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw))⟩
  · rintro ⟨hy, hg, p, hp, hgrad⟩
    refine ⟨hβ, hy, hg, fun z v hz hv => ?_⟩
    let dy := z - y
    let du := v - u
    have hdyk : dy ∈ K := by
      change z - y ∈ K
      rw [show z - y = (z - G) - (y - G) by abel]
      exact K.sub_mem (equation_5_3_iff.mp hv) (equation_5_3_iff.mp hg)
    have hdy : equation_5_2 dy du := by
      apply equation_5_2_iff.mpr
      intro q hq
      change Elliptic.dirichletForm Ω (z - y) q = Elliptic.load Ω (v - u) q
      rw [map_sub, sub_apply, equation_5_2_iff.mp hz q hq, equation_5_2_iff.mp hy q hq,
        Elliptic.load_apply_inner, Elliptic.load_apply_inner, Elliptic.load_apply_inner,
        inner_sub_left]
    have hp' := poissonControl_adjoint_pairing hp hdyk hdy
    have hlin : ⟪stateL2 Ω dy, stateL2 Ω y - target⟫_ℝ + β * ⟪u, du⟫_ℝ = 0 := by
      rw [hp', ← real_inner_smul_left, hgrad, neg_add_cancel]
    have he := tracking_objective_along_line β target y dy u du 1
    rw [hlin, zero_mul, add_zero, one_pow, mul_one, one_smul, one_smul] at he
    have hy' : y + dy = z := add_sub_cancel y z
    have hu' : u + du = v := add_sub_cancel u v
    have hstate₀ : 0 ≤ ‖stateL2 Ω dy‖ ^ 2 / 2 :=
      div_nonneg (sq_nonneg ‖stateL2 Ω dy‖) (by norm_num)
    have hctrl₀ : 0 ≤ (β / 2) * ‖du‖ ^ 2 :=
      mul_nonneg (div_nonneg hβ (by norm_num)) (sq_nonneg ‖du‖)
    calc
      equation_5_1 β target y u ≤
          equation_5_1 β target y u + (‖stateL2 Ω dy‖ ^ 2 / 2 + (β / 2) * ‖du‖ ^ 2) :=
        le_add_of_nonneg_right (add_nonneg hstate₀ hctrl₀)
      _ = equation_5_1 β target z v :=
        he.symm.trans (congrArg₂ (equation_5_1 β target) hy' hu')

private theorem hasDerivAt_state_lagrangian (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (b g : ι → ℝ) (β : ℝ)
    (y : ι → ℝ) (u : κ → ℝ) (p d : ι → ℝ) (hQ : Qᵀ = Q) :
    HasDerivAt (fun t : ℝ => poissonControlLagrangian Q R A C b g β (y + t • d) u p)
      ((Q *ᵥ y + Aᵀ *ᵥ p + b) ⬝ᵥ d) 0 := by
  have heq (t : ℝ) : poissonControlLagrangian Q R A C b g β (y + t • d) u p =
      poissonControlLagrangian Q R A C b g β y u p +
        ((Q *ᵥ y + Aᵀ *ᵥ p + b) ⬝ᵥ d) * t + ((d ⬝ᵥ (Q *ᵥ d)) / 2) * t ^ 2 := by
    rw [poissonControlLagrangian, poissonControlObjective, quadratic_along_line Q hQ,
      poissonControlLagrangian, poissonControlObjective]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_sub,
      dotProduct_smul, add_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (Q *ᵥ y) d, dotProduct_comm (Aᵀ *ᵥ p) d,
      dotProduct_transpose_mulVec]
    ring
  simpa only [← heq] using hasDerivAt_quadratic_at_zero
    (poissonControlLagrangian Q R A C b g β y u p)
    ((Q *ᵥ y + Aᵀ *ᵥ p + b) ⬝ᵥ d) ((d ⬝ᵥ (Q *ᵥ d)) / 2)

private theorem hasDerivAt_control_lagrangian (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (b g : ι → ℝ) (β : ℝ)
    (y : ι → ℝ) (u d : κ → ℝ) (p : ι → ℝ) (hR : Rᵀ = R) :
    HasDerivAt (fun t : ℝ => poissonControlLagrangian Q R A C b g β y (u + t • d) p)
      ((β • (R *ᵥ u) - Cᵀ *ᵥ p) ⬝ᵥ d) 0 := by
  have heq (t : ℝ) : poissonControlLagrangian Q R A C b g β y (u + t • d) p =
      poissonControlLagrangian Q R A C b g β y u p +
        ((β • (R *ᵥ u) - Cᵀ *ᵥ p) ⬝ᵥ d) * t + ((β / 2) * (d ⬝ᵥ (R *ᵥ d))) * t ^ 2 := by
    rw [poissonControlLagrangian, poissonControlObjective, quadratic_along_line R hR,
      poissonControlLagrangian, poissonControlObjective]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_sub,
      dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (R *ᵥ u) d, dotProduct_comm (Cᵀ *ᵥ p) d,
      dotProduct_transpose_mulVec]
    ring
  simpa only [← heq] using hasDerivAt_quadratic_at_zero
    (poissonControlLagrangian Q R A C b g β y u p)
    ((β • (R *ᵥ u) - Cᵀ *ᵥ p) ⬝ᵥ d) ((β / 2) * (d ⬝ᵥ (R *ᵥ d)))

private theorem hasDerivAt_adjoint_lagrangian (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (b g : ι → ℝ) (β : ℝ)
    (y : ι → ℝ) (u : κ → ℝ) (p d : ι → ℝ) :
    HasDerivAt (fun t : ℝ => poissonControlLagrangian Q R A C b g β y u (p + t • d))
      ((A *ᵥ y - C *ᵥ u - g) ⬝ᵥ d) 0 := by
  let r := A *ᵥ y - C *ᵥ u - g
  have heq (t : ℝ) : poissonControlLagrangian Q R A C b g β y u (p + t • d) =
      poissonControlLagrangian Q R A C b g β y u p + (r ⬝ᵥ d) * t + 0 * t ^ 2 := by
    simp only [poissonControlLagrangian, add_dotProduct, smul_dotProduct, smul_eq_mul, r]
    rw [dotProduct_comm (A *ᵥ y - C *ᵥ u - g) d]
    ring
  simpa only [← heq] using hasDerivAt_quadratic_at_zero
    (poissonControlLagrangian Q R A C b g β y u p) (r ⬝ᵥ d) 0

private theorem directional_stationary_iff {J : Type*} [Fintype J]
    (F : (J → ℝ) → ℝ → ℝ) (r : J → ℝ)
    (h : ∀ d, HasDerivAt (F d) (r ⬝ᵥ d) 0) :
    (∀ d, HasDerivAt (F d) 0 0) ↔ r = 0 := by
  refine ⟨fun hs => dotProduct_eq_zero_iff.mp fun d => (h d).unique (hs d), ?_⟩
  intro hr d
  simpa only [hr, zero_dotProduct] using h d

/-- **Equation (5.5)** of [elman2014finite]. Stationarity in the state direction
is the discrete adjoint equation. -/
theorem equation_5_5 (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (b g : ι → ℝ) (β : ℝ)
    (y : ι → ℝ) (u : κ → ℝ) (p : ι → ℝ) (hQ : Qᵀ = Q) :
    (∀ d, HasDerivAt (fun t : ℝ => poissonControlLagrangian Q R A C b g β (y + t • d) u p)
      0 0) ↔ Q *ᵥ y + Aᵀ *ᵥ p = -b := by
  rw [directional_stationary_iff _ _
    (fun d => hasDerivAt_state_lagrangian Q R A C b g β y u p d hQ)]
  exact add_eq_zero_iff_eq_neg

/-- **Equation (5.6)** of [elman2014finite]. Stationarity in the control direction
is the discrete control-gradient equation. -/
theorem equation_5_6 (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (b g : ι → ℝ) (β : ℝ)
    (y : ι → ℝ) (u : κ → ℝ) (p : ι → ℝ) (hR : Rᵀ = R) :
    (∀ d, HasDerivAt (fun t : ℝ => poissonControlLagrangian Q R A C b g β y (u + t • d) p)
      0 0) ↔ β • (R *ᵥ u) - Cᵀ *ᵥ p = 0 :=
  directional_stationary_iff _ _ (fun d => hasDerivAt_control_lagrangian Q R A C b g β y u d p hR)

/-- **Equation (5.7)** of [elman2014finite]. Stationarity in the multiplier
direction is the discrete state equation. -/
theorem equation_5_7 (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (b g : ι → ℝ) (β : ℝ)
    (y : ι → ℝ) (u : κ → ℝ) (p : ι → ℝ) :
    (∀ d, HasDerivAt (fun t : ℝ => poissonControlLagrangian Q R A C b g β y u (p + t • d))
      0 0) ↔ A *ᵥ y - C *ᵥ u = g := by
  rw [directional_stationary_iff _ _ (hasDerivAt_adjoint_lagrangian Q R A C b g β y u p),
    sub_eq_zero]


/-- The symmetric KKT coefficient matrix in (5.8), using the index order
state, control, multiplier. -/
def poissonControlKKT (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (β : ℝ) :
    Matrix ((ι ⊕ κ) ⊕ ι) ((ι ⊕ κ) ⊕ ι) ℝ :=
  let G := fromCols A (-C)
  fromBlocks (fromBlocks Q 0 0 (β • R)) Gᵀ G 0

/-- **Equation (5.8)** of [elman2014finite]. The block coefficient system is
equivalent to the adjoint, gradient, and state equations. -/
theorem equation_5_8 (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (b g : ι → ℝ) (β : ℝ)
    (y : ι → ℝ) (u : κ → ℝ) (p : ι → ℝ) :
    poissonControlKKT Q R A C β *ᵥ Sum.elim (Sum.elim y u) p =
      Sum.elim (Sum.elim (-b) (0 : κ → ℝ)) g ↔
      Q *ᵥ y + Aᵀ *ᵥ p = -b ∧ β • (R *ᵥ u) - Cᵀ *ᵥ p = 0 ∧
        A *ᵥ y - C *ᵥ u = g := by
  simp only [poissonControlKKT, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    transpose_fromCols, transpose_neg, fromRows_mulVec, fromCols_mulVec_sumElim,
    zero_mulVec, add_zero, zero_add, smul_mulVec, neg_mulVec]
  rw [Sum.elim_eq_iff]
  have hsum (x x' : ι → ℝ) (z z' : κ → ℝ) :
      Sum.elim x z + Sum.elim x' z' = Sum.elim (x + x') (z + z') := by
    funext i
    cases i <;> rfl
  rw [hsum, Sum.elim_eq_iff, and_assoc]
  simp only [sub_eq_add_neg]

/-- **Equation (5.10)** of [elman2014finite]. With a common invertible mass matrix
and nonzero regularization parameter, the control equals the multiplier divided
by the parameter and the state and multiplier satisfy the reduced saddle system. -/
theorem equation_5_10 [DecidableEq ι] (Q A : Matrix ι ι ℝ) (hQ : IsUnit Q)
    (hsym : Qᵀ = Q) {β : ℝ} (hβ : β ≠ 0) (b g y u p : ι → ℝ) :
    poissonControlKKT Q Q A Q β *ᵥ Sum.elim (Sum.elim y u) p =
      Sum.elim (Sum.elim (-b) (0 : ι → ℝ)) g ↔
        u = β⁻¹ • p ∧
          fromBlocks Q Aᵀ A (-(β⁻¹ • Q)) *ᵥ Sum.elim y p = Sum.elim (-b) g := by
  rw [equation_5_8, hsym]
  have hcontrol : β • (Q *ᵥ u) - Q *ᵥ p = 0 ↔ u = β⁻¹ • p := by
    rw [sub_eq_zero, ← mulVec_smul]
    have hinj : Function.Injective Q.mulVec := mulVec_injective_iff_isUnit.mpr hQ
    rw [hinj.eq_iff]
    constructor
    · intro h
      rw [← h, smul_smul, inv_mul_cancel₀ hβ, one_smul]
    · intro h
      rw [h, smul_smul, mul_inv_cancel₀ hβ, one_smul]
  rw [hcontrol]
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_eq_iff,
    neg_mulVec, smul_mulVec]
  constructor
  · rintro ⟨h₁, rfl, h₂⟩
    exact ⟨rfl, h₁, by simpa only [mulVec_smul, sub_eq_add_neg] using h₂⟩
  · rintro ⟨rfl, h₁, h₂⟩
    exact ⟨h₁, rfl, by simpa only [mulVec_smul, sub_eq_add_neg] using h₂⟩

/-- **Equation (5.11)** of [elman2014finite]. Eliminating the primal state and
control blocks gives the positive adjoint Schur matrix. -/
theorem equation_5_11 [DecidableEq ι] [DecidableEq κ]
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ)
    (hQ : IsUnit Q) (hR : IsUnit R) {β : ℝ} (hβ : β ≠ 0) :
    -(poissonControlKKT Q R A C β).schurComplement =
      A * Q⁻¹ * Aᵀ + β⁻¹ • (C * R⁻¹ * Cᵀ) := by
  have hinv : (fromBlocks Q 0 0 (β • R))⁻¹ =
      fromBlocks Q⁻¹ 0 0 (β⁻¹ • R⁻¹) := by
    apply inv_eq_right_inv
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_smul, Matrix.smul_mul,
      smul_zero, zero_add, smul_smul, inv_mul_cancel₀ hβ, one_smul]
    rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det Q).mp hQ),
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det R).mp hR), fromBlocks_one]
  rw [poissonControlKKT, schurComplement_fromBlocks, zero_sub, neg_neg, hinv,
    transpose_fromCols, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [transpose_neg, Matrix.mul_smul, Matrix.smul_mul]


omit [Fintype κ] in
/-- Galerkin testing of the continuous adjoint equation (5.9) gives the
coefficient adjoint equation (5.5), including the contribution of the lift. -/
theorem galerkin_adjoint_iff (D : ControlGalerkinData Ω ι κ) (y p : ι → ℝ) :
    (∀ i, Elliptic.dirichletForm Ω (D.adjoint p) (D.stateBasis i) =
      Elliptic.load Ω (D.target - stateL2 Ω (D.state y)) (D.stateBasis i)) ↔
    D.stateMass *ᵥ y + D.stiffnessᵀ *ᵥ p = -D.trackingLoad := by
  rw [D.stiffness_transpose, funext_iff]
  apply forall_congr'
  intro i
  have hstiff : Elliptic.dirichletForm Ω (D.adjoint p) (D.stateBasis i) =
      (D.stiffness *ᵥ p) i := by
    simp only [ControlGalerkinData.adjoint, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
    rw [Matrix.mulVec, dotProduct_comm]
    rfl
  have hstate : D.target - stateL2 Ω (D.state y) =
      -((stateL2 Ω D.lift - D.target) + ∑ j, y j • stateL2 Ω (D.stateBasis j)) := by
    simp only [ControlGalerkinData.state, map_add, map_sum, map_smul, neg_add_rev, neg_sub]
    abel
  have hload : Elliptic.load Ω (D.target - stateL2 Ω (D.state y)) (D.stateBasis i) =
      -D.trackingLoad i - (D.stateMass *ᵥ y) i := by
    rw [hstate, Elliptic.load_apply_inner]
    change ⟪-((stateL2 Ω D.lift - D.target) + ∑ j, y j • stateL2 Ω (D.stateBasis j)),
      stateL2 Ω (D.stateBasis i)⟫_ℝ = _
    rw [inner_neg_left, inner_add_left, inner_sum_coefficients, Matrix.mulVec, dotProduct_comm]
    change -(D.trackingLoad i + (D.stateMass *ᵥ y) i) =
      -D.trackingLoad i - (D.stateMass *ᵥ y) i
    rw [neg_add, sub_eq_add_neg]
  rw [hstiff, hload, Pi.add_apply, Pi.neg_apply]
  constructor <;> intro h <;> linarith

/-- Galerkin testing of $\beta u=\lambda$ gives (5.6). For a separate
control space this equality specifies the $L^2$ projection of the multiplier. -/
theorem galerkin_gradient_iff (D : ControlGalerkinData Ω ι κ) (β : ℝ)
    (u : κ → ℝ) (p : ι → ℝ) :
    (∀ j, ⟪β • D.control u - stateL2 Ω (D.adjoint p), D.controlBasis j⟫_ℝ = 0) ↔
      β • (D.controlMass *ᵥ u) - D.couplingMassᵀ *ᵥ p = 0 := by
  rw [funext_iff]
  apply forall_congr'
  intro j
  have hcontrol : ⟪D.control u, D.controlBasis j⟫_ℝ = (D.controlMass *ᵥ u) j := by
    rw [ControlGalerkinData.control, inner_sum_coefficients, Matrix.mulVec, dotProduct_comm]
    rfl
  have hadjoint : ⟪stateL2 Ω (D.adjoint p), D.controlBasis j⟫_ℝ =
      (D.couplingMassᵀ *ᵥ p) j := by
    rw [ControlGalerkinData.adjoint, map_sum]
    simp only [map_smul]
    rw [inner_sum_coefficients, Matrix.mulVec, dotProduct_comm]
    simp only [ControlGalerkinData.couplingMass, transpose_apply]
    congr 1
    funext i
    exact real_inner_comm _ _
  rw [inner_sub_left, real_inner_smul_left, hcontrol, hadjoint]
  rfl

/-- The Galerkin-tested adjoint, gradient and state equations are equivalent
to the KKT coefficient system. The reconstructed state and adjoint have the
boundary data of the lift and homogeneous boundary data, respectively. -/
theorem optimize_then_discretize (D : ControlGalerkinData Ω ι κ) (β : ℝ)
    (y : ι → ℝ) (u : κ → ℝ) (p : ι → ℝ) :
    ((∀ i, Elliptic.dirichletForm Ω (D.adjoint p) (D.stateBasis i) =
        Elliptic.load Ω (D.target - stateL2 Ω (D.state y)) (D.stateBasis i)) ∧
      (∀ j, ⟪β • D.control u - stateL2 Ω (D.adjoint p), D.controlBasis j⟫_ℝ = 0) ∧
      (∀ i, Elliptic.dirichletForm Ω (D.state y) (D.stateBasis i) =
        Elliptic.load Ω (D.control u) (D.stateBasis i)) ∧
      equation_5_3 D.lift (D.state y) ∧ D.adjoint p ∈ SobolevEuclideanZero N 1 2 Ω) ↔
      poissonControlKKT D.stateMass D.controlMass D.stiffness D.couplingMass β *ᵥ
        Sum.elim (Sum.elim y u) p =
          Sum.elim (Sum.elim (-D.trackingLoad) (0 : κ → ℝ)) D.stateLoad := by
  rw [equation_5_8, galerkin_adjoint_iff, galerkin_gradient_iff, equation_5_4]
  simp only [D.state_preserves_trace y, D.adjoint_zero_trace p, and_self, and_true,
    sub_eq_iff_eq_add]
  rw [add_comm D.stateLoad]

/-- The equal-space case of (5.11). The reduced and unreduced coefficient
systems have the same positive adjoint Schur matrix. -/
theorem equation_5_11_equalMass [DecidableEq ι] (Q A : Matrix ι ι ℝ)
    (hQ : IsUnit Q) (hsym : Qᵀ = Q) {β : ℝ} (hβ : β ≠ 0) :
    -(poissonControlKKT Q Q A Q β).schurComplement =
      -(fromBlocks Q Aᵀ A (-(β⁻¹ • Q))).schurComplement ∧
    -(fromBlocks Q Aᵀ A (-(β⁻¹ • Q))).schurComplement =
      A * Q⁻¹ * Aᵀ + β⁻¹ • Q := by
  have hred : -(fromBlocks Q Aᵀ A (-(β⁻¹ • Q))).schurComplement =
      A * Q⁻¹ * Aᵀ + β⁻¹ • Q := by
    rw [schurComplement_fromBlocks, sub_eq_add_neg, neg_add, neg_neg, neg_neg, add_comm]
  refine ⟨?_, hred⟩
  rw [equation_5_11 Q Q A Q hQ hQ hβ, hred, hsym,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det Q).mp hQ), Matrix.one_mul]


section WeightedInfSup

open ElmanSilvesterWathen.Chapter03

variable [DecidableEq ι]

/-- The positive multiplier Schur matrix for a common state and control space. -/
def poissonControlSchur (A Q : Matrix ι ι ℝ) (β : ℝ) : Matrix ι ι ℝ :=
  A * Q⁻¹ * Aᵀ + β⁻¹ • Q

/-- Generalized Rayleigh quotient on coefficient vectors. -/
def poissonControlRayleigh (M H : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  (x ⬝ᵥ (M *ᵥ x)) / (x ⬝ᵥ (H *ᵥ x))

/-- The range of the generalized Rayleigh quotient on nonzero vectors. -/
def poissonControlRayleighRange (M H : Matrix ι ι ℝ) : Set ℝ :=
  Set.range fun x : {x : ι → ℝ // x ≠ 0} => poissonControlRayleigh M H x

/-- The supremum for a fixed multiplier, with primal norm weighted by
$\operatorname{diag}(Q,\beta Q)$ and multiplier norm weighted by $A$.
The weighted pairing is the constraint $Ay-Qu$ of (5.7). -/
def poissonControlWeightedInfSup (A Q : Matrix ι ι ℝ) (β : ℝ) (p : ι → ℝ) : ℝ :=
  stokesWeightedInfSup (fromBlocks Q 0 0 (β • Q)) (fromCols A (-Q)) A p

private theorem poissonControlSchur_eq_weighted (A : Matrix ι ι ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {β : ℝ} (hβ : 0 < β) :
    stokesPressureSchur (fromBlocks Q 0 0 (β • Q)) (fromCols A (-Q)) =
      poissonControlSchur A Q β := by
  have hQsym : Qᵀ = Q := by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.1.eq
  unfold poissonControlSchur
  rw [← (equation_5_11_equalMass Q A hQ.isUnit hQsym hβ.ne').2,
    ← (equation_5_11_equalMass Q A hQ.isUnit hQsym hβ.ne').1]
  simp only [poissonControlKKT, stokesPressureSchur, schurComplement_fromBlocks, zero_sub, neg_neg]

/-- Squaring the normalized discrete supremum gives precisely the multiplier
Rayleigh quotient in (5.12). -/
theorem poissonControlWeightedInfSup_sq {A Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) (hA : A.PosDef) {β : ℝ} (hβ : 0 < β) (p : ι → ℝ) :
    poissonControlWeightedInfSup A Q β p ^ 2 =
      poissonControlRayleigh (poissonControlSchur A Q β) A p := by
  have hW := hQ.fromBlocks_diagonal_real (hQ.smul hβ)
  have hs := stokesPressureSchur_posSemidef hW (fromCols A (-Q))
  rw [poissonControlWeightedInfSup, stokesWeightedInfSup_eq hW, div_pow,
    Real.sq_sqrt (by simpa only [star_trivial] using hs.dotProduct_mulVec_nonneg p),
    Real.sq_sqrt (by simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg p),
    poissonControlSchur_eq_weighted A hQ hβ, poissonControlRayleigh]

omit [DecidableEq ι] in
private theorem poissonControlRayleigh_nonneg {M H : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (hH : H.PosSemidef) (x : ι → ℝ) :
    0 ≤ poissonControlRayleigh M H x := by
  apply div_nonneg <;> simpa only [star_trivial] using
    Matrix.PosSemidef.dotProduct_mulVec_nonneg ‹_› x

private theorem poissonControlSchur_posSemidef {A Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) {β : ℝ} (hβ : 0 < β) :
    (poissonControlSchur A Q β).PosSemidef := by
  rw [← poissonControlSchur_eq_weighted A hQ hβ]
  exact stokesPressureSchur_posSemidef (hQ.fromBlocks_diagonal_real (hQ.smul hβ)) _

omit [DecidableEq ι] in
private theorem poissonControlRayleigh_smul (M H : Matrix ι ι ℝ)
    (x : ι → ℝ) {t : ℝ} (ht : t ≠ 0) :
    poissonControlRayleigh M H (t • x) = poissonControlRayleigh M H x := by
  simp only [poissonControlRayleigh, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero ht ht)]

omit [DecidableEq ι] in
private theorem poissonControlRayleighRange_compact (M : Matrix ι ι ℝ) {H : Matrix ι ι ℝ}
    (hH : H.PosDef) : IsCompact (poissonControlRayleighRange M H) := by
  classical
  let F := poissonControlRayleigh M H
  have heq : poissonControlRayleighRange M H = F '' Metric.sphere (0 : ι → ℝ) 1 := by
    ext a
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      refine ⟨‖x‖⁻¹ • x, ?_, poissonControlRayleigh_smul M H x (inv_ne_zero hn.ne')⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, ?_⟩, rfl⟩
      intro he
      simp [he] at hx
  rw [heq]
  apply (isCompact_sphere _ _).image_of_continuousOn
  have hcontinuous (K : Matrix ι ι ℝ) : Continuous fun x : ι → ℝ => x ⬝ᵥ (K *ᵥ x) := by
    unfold dotProduct Matrix.mulVec
    fun_prop
  apply (hcontinuous M).continuousOn.div (hcontinuous H).continuousOn
  intro x hx
  have hx₀ : x ≠ 0 := by
    intro h
    simp [h] at hx
  have hpos : 0 < x ⬝ᵥ (H *ᵥ x) := by simpa only [star_trivial] using hH.dotProduct_mulVec_pos hx₀
  exact hpos.ne'

omit [DecidableEq ι] in
private theorem poissonControlRayleighRange_nonempty [Nonempty ι] (M H : Matrix ι ι ℝ) :
    (poissonControlRayleighRange M H).Nonempty := by
  let x : ι → ℝ := fun _ => 1
  have hx : x ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.choice ‹Nonempty ι›))
  exact ⟨poissonControlRayleigh M H x, ⟨⟨x, hx⟩, rfl⟩⟩

/-- **Equation (5.12)** of [elman2014finite]. The squared inf–sup value
attains its minimum, and this minimum is the smallest generalized Rayleigh
quotient of the multiplier Schur matrix relative to the stiffness. -/
theorem equation_5_12 [Nonempty ι] {A Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) (hA : A.PosDef) {β : ℝ} (hβ : 0 < β) :
    IsLeast (Set.range fun p : {p : ι → ℝ // p ≠ 0} =>
      poissonControlWeightedInfSup A Q β p ^ 2)
      (sInf (poissonControlRayleighRange (poissonControlSchur A Q β) A)) := by
  simp only [poissonControlWeightedInfSup_sq hQ hA hβ]
  have hc := poissonControlRayleighRange_compact (poissonControlSchur A Q β) hA
  exact hc.isClosed.isLeast_csInf (poissonControlRayleighRange_nonempty _ _) hc.bddBelow

private theorem poissonControlRayleigh_schur_split {A Q : Matrix ι ι ℝ}
    (β : ℝ) (p : ι → ℝ) :
    poissonControlRayleigh (poissonControlSchur A Q β) A p =
      poissonControlRayleigh (stokesPressureSchur Q A) A p +
        β⁻¹ * poissonControlRayleigh Q A p := by
  simp only [poissonControlRayleigh, poissonControlSchur, stokesPressureSchur, add_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_div, mul_div_assoc]

private theorem poissonControlRayleigh_stiffness_le {A Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) (hA : A.PosDef) {p : ι → ℝ} (hp : p ≠ 0) :
    poissonControlRayleigh A Q p ≤ poissonControlRayleigh (stokesPressureSchur Q A) A p := by
  have ha : 0 < p ⬝ᵥ (A *ᵥ p) := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hp
  have hq : 0 < p ⬝ᵥ (Q *ᵥ p) := by simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hp
  have hs : 0 ≤ p ⬝ᵥ (stokesPressureSchur Q A *ᵥ p) := by
    simpa only [star_trivial] using (stokesPressureSchur_posSemidef hQ A).dotProduct_mulVec_nonneg p
  have hb := (stokesPressureSchur_isGreatest hQ A p).2
    ⟨p, rfl⟩
  change |p ⬝ᵥ (A *ᵥ p)| / _ ≤ _ at hb
  rw [abs_of_pos ha, div_le_iff₀ (Real.sqrt_pos.2 hq)] at hb
  have hsq := pow_le_pow_left₀ ha.le hb 2
  rw [mul_pow, Real.sq_sqrt hs, Real.sq_sqrt hq.le] at hsq
  apply (div_le_div_iff₀ hq ha).2
  simpa only [pow_two] using hsq

/-- The multiplier Rayleigh quotient dominates the stiffness-to-mass quotient
pointwise. Thus any conforming stiffness mass bound supplies a lower inf–sup
bound with the same squared constant. -/
theorem poissonControlRayleigh_lower {A Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (hA : A.PosDef) {β : ℝ} (hβ : 0 < β) {p : ι → ℝ} (hp : p ≠ 0) :
    poissonControlRayleigh A Q p ≤ poissonControlRayleigh (poissonControlSchur A Q β) A p := by
  rw [poissonControlRayleigh_schur_split]
  exact (poissonControlRayleigh_stiffness_le hQ hA hp).trans
    (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hβ.le)
      (poissonControlRayleigh_nonneg hQ.posSemidef hA.posSemidef p)))

/-- A stiffness-to-mass lower bound, such as the discrete Poincaré bound,
is a lower bound for the squared inf–sup constant in (5.12). -/
theorem poissonControlInfSup_of_poincare [Nonempty ι] {A Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) (hA : A.PosDef) {β c : ℝ} (hβ : 0 < β)
    (hc : ∀ p, c * (p ⬝ᵥ (Q *ᵥ p)) ≤ p ⬝ᵥ (A *ᵥ p)) :
    c ≤ sInf (poissonControlRayleighRange (poissonControlSchur A Q β) A) := by
  apply le_csInf (poissonControlRayleighRange_nonempty _ _)
  rintro _ ⟨⟨p, hp⟩, rfl⟩
  have hpos : 0 < p ⬝ᵥ (Q *ᵥ p) := by simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hp
  exact ((le_div_iff₀ hpos).2 (hc p)).trans (poissonControlRayleigh_lower hQ hA hβ hp)

/-- **Equation (5.13)** of [elman2014finite]. The maximum multiplier Rayleigh
quotient dominates both the inverse-regularization term and the maximum
stiffness-to-mass quotient. -/
theorem equation_5_13 [Nonempty ι] {A Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) (hA : A.PosDef) {β : ℝ} (hβ : 0 < β) :
    let upper := sSup (poissonControlRayleighRange (poissonControlSchur A Q β) A)
    β⁻¹ * sSup (poissonControlRayleighRange Q A) ≤ upper ∧
      sSup (poissonControlRayleighRange A Q) ≤ upper := by
  have hUc := poissonControlRayleighRange_compact (poissonControlSchur A Q β) hA
  have hUpper :=
    hUc.isClosed.isGreatest_csSup (poissonControlRayleighRange_nonempty _ _) hUc.bddAbove
  have hMc := poissonControlRayleighRange_compact Q hA
  have hMass :=
    hMc.isClosed.isGreatest_csSup (poissonControlRayleighRange_nonempty _ _) hMc.bddAbove
  dsimp only
  constructor
  · obtain ⟨⟨p, hp⟩, h⟩ := hMass.1
    rw [← h]
    refine le_trans ?_ (hUpper.2 ⟨⟨p, hp⟩, rfl⟩)
    change β⁻¹ * poissonControlRayleigh Q A p ≤
      poissonControlRayleigh (poissonControlSchur A Q β) A p
    rw [poissonControlRayleigh_schur_split]
    exact le_add_of_nonneg_left (poissonControlRayleigh_nonneg
      (stokesPressureSchur_posSemidef hQ A) hA.posSemidef p)
  · apply csSup_le (poissonControlRayleighRange_nonempty _ _)
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    exact (poissonControlRayleigh_lower hQ hA hβ hp).trans (hUpper.2 ⟨⟨p, hp⟩, rfl⟩)

/-- An admissible nonnegative inf–sup constant is characterized by the
Rayleigh minimum in (5.12). -/
theorem poissonControlInfSup_iff [Nonempty ι] {A Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) (hA : A.PosDef) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) :
    (∀ p : ι → ℝ, p ≠ 0 → γ ≤ poissonControlWeightedInfSup A Q β p) ↔
      γ ^ 2 ≤ sInf (poissonControlRayleighRange (poissonControlSchur A Q β) A) := by
  have hW := hQ.fromBlocks_diagonal_real (hQ.smul hβ)
  have hnonneg (p : ι → ℝ) : 0 ≤ poissonControlWeightedInfSup A Q β p := by
    rw [poissonControlWeightedInfSup, stokesWeightedInfSup_eq hW]
    positivity
  obtain ⟨⟨p, hp⟩, hmin⟩ := (equation_5_12 hQ hA hβ).1
  constructor
  · intro h
    rw [← hmin]
    exact pow_le_pow_left₀ hγ (h p hp) 2
  · intro h x hx
    exact (sq_le_sq₀ hγ (hnonneg x)).mp (h.trans ((equation_5_12 hQ hA hβ).2 ⟨⟨x, hx⟩, rfl⟩))

/-- The source's stiffness-to-mass minimum is a lower bound for the
Schur-to-stiffness minimum in (5.12). -/
theorem poissonControlRayleigh_infimum_lower [Nonempty ι] {A Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) (hA : A.PosDef) {β : ℝ} (hβ : 0 < β) :
    sInf (poissonControlRayleighRange A Q) ≤
      sInf (poissonControlRayleighRange (poissonControlSchur A Q β) A) := by
  apply le_csInf (poissonControlRayleighRange_nonempty _ _)
  rintro _ ⟨⟨p, hp⟩, rfl⟩
  have h := csInf_le (poissonControlRayleighRange_compact A hQ).bddBelow
    (show poissonControlRayleigh A Q p ∈ poissonControlRayleighRange A Q from ⟨⟨p, hp⟩, rfl⟩)
  exact h.trans (poissonControlRayleigh_lower hQ hA hβ hp)

/-- If the mass form is bounded above by $C_Q h^2$ times the Euclidean
form, and a nonzero coefficient vector has stiffness Rayleigh quotient
at least $c_A$, the maximum in (5.13) is bounded below by
$c_A/(C_Q h^2)$. The stiffness witness can come from an interior basis function. -/
theorem poissonControlRayleigh_mesh_lower [Nonempty ι] {A Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) (hA : A.PosDef) {β h C_Q c_A : ℝ}
    (hβ : 0 < β) (hh : 0 < h) (hC : 0 < C_Q) (hc : 0 ≤ c_A)
    (hMass : ∀ p, p ⬝ᵥ (Q *ᵥ p) ≤ C_Q * h ^ 2 * (p ⬝ᵥ p))
    (hStiff : ∃ p : ι → ℝ, p ≠ 0 ∧ c_A * (p ⬝ᵥ p) ≤ p ⬝ᵥ (A *ᵥ p)) :
    c_A / (C_Q * h ^ 2) ≤ sSup (poissonControlRayleighRange (poissonControlSchur A Q β) A) := by
  obtain ⟨p, hp, htest⟩ := hStiff
  have hpos : 0 < p ⬝ᵥ (Q *ᵥ p) := by simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hp
  have hlow : c_A / (C_Q * h ^ 2) ≤ poissonControlRayleigh A Q p := by
    apply (le_div_iff₀ hpos).2
    calc
      _ ≤ (c_A / (C_Q * h ^ 2)) * (C_Q * h ^ 2 * (p ⬝ᵥ p)) :=
        mul_le_mul_of_nonneg_left (hMass p) (by positivity)
      _ = c_A * (p ⬝ᵥ p) := by
        rw [← mul_assoc, div_mul_cancel₀ _ (by positivity : C_Q * h ^ 2 ≠ 0)]
      _ ≤ _ := htest
  exact hlow.trans ((le_csSup (poissonControlRayleighRange_compact A hQ).bddAbove
    (show poissonControlRayleigh A Q p ∈ poissonControlRayleighRange A Q from ⟨⟨p, hp⟩, rfl⟩)).trans
      (equation_5_13 hQ hA hβ).2)

/-- A bounded domain supplies one positive inf–sup constant for all conforming
Galerkin families with positive definite state mass and stiffness and every
positive regularization parameter. The primal weight here uses equal masses. -/
theorem poissonControlInfSup_uniform {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {J : Type*} {L : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
      (D : ControlGalerkinData Ω J L), D.stateMass.PosDef → D.stiffness.PosDef →
      ∀ β > 0, ∀ p : J → ℝ, p ≠ 0 → γ ≤
      poissonControlWeightedInfSup D.stiffness D.stateMass β p := by
  obtain ⟨c, hc, hbound⟩ := poissonControl_stiffness_mass_uniform hΩ
  refine ⟨Real.sqrt c, Real.sqrt_pos.2 hc, fun D hQ hA β hβ => ?_⟩
  apply (poissonControlInfSup_iff hQ hA hβ (Real.sqrt_nonneg c)).2
  rw [Real.sq_sqrt hc.le]
  exact poissonControlInfSup_of_poincare hQ hA hβ (hbound D)

/-- For fixed positive definite matrices on a nonzero coefficient space,
the maximum in (5.13) diverges as regularization decreases to zero. -/
theorem poissonControlRayleigh_tendsto_atTop [Nonempty ι] {A Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) (hA : A.PosDef) :
    Filter.Tendsto (fun β => sSup (poissonControlRayleighRange (poissonControlSchur A Q β) A))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Filter.atTop := by
  let C := sSup (poissonControlRayleighRange Q A)
  obtain ⟨r, ⟨⟨p, hp⟩, rfl⟩⟩ := poissonControlRayleighRange_nonempty Q A
  have hq : 0 < p ⬝ᵥ (Q *ᵥ p) := by simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hp
  have ha : 0 < p ⬝ᵥ (A *ᵥ p) := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hp
  have hc : 0 < C := (div_pos hq ha).trans_le
    (le_csSup (poissonControlRayleighRange_compact Q hA).bddAbove ⟨⟨p, hp⟩, rfl⟩)
  refine Filter.tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.atTop_mul_const hc)
  exact eventually_mem_nhdsWithin.mono fun β hβ => (equation_5_13 hQ hA hβ).1

omit [DecidableEq ι] in
/-- A shared state and control basis identifies the three Galerkin mass blocks
and gives the equal-mass weighted pressure quotient. -/
theorem ControlGalerkinData.weightedInfSup_of_common_basis (D : ControlGalerkinData Ω ι ι)
    (hcommon : D.controlBasis = fun i => stateL2 Ω (D.stateBasis i)) (β : ℝ) (p : ι → ℝ) :
    stokesWeightedInfSup (fromBlocks D.stateMass 0 0 (β • D.controlMass))
      (fromCols D.stiffness (-D.couplingMass)) D.stiffness p =
      poissonControlWeightedInfSup D.stiffness D.stateMass β p := by
  have hcontrol : D.controlMass = D.stateMass := by
    ext i j
    simp only [ControlGalerkinData.controlMass, ControlGalerkinData.stateMass, hcommon]
  have hcoupling : D.couplingMass = D.stateMass := by
    ext i j
    simp only [ControlGalerkinData.couplingMass, ControlGalerkinData.stateMass, hcommon]
  rw [hcontrol, hcoupling, poissonControlWeightedInfSup]

end WeightedInfSup

/-- With positive definite mass matrices, positive regularization, and
invertible state stiffness, the KKT matrix (5.8) is nonsingular. -/
theorem poissonControlKKT_isUnit [DecidableEq ι] [DecidableEq κ]
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}
    {A : Matrix ι ι ℝ} (C : Matrix ι κ ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hA : IsUnit A) {β : ℝ} (hβ : 0 < β) :
    IsUnit (poissonControlKKT Q R A C β) := by
  let G := fromCols A (-C)
  have hspd : (β • R).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ (fun v hv => ?_)
    · ext i j
      simp only [conjTranspose_apply, star_trivial, Matrix.smul_apply]
      exact congrArg (β • ·) (congrFun (congrFun hR.1.eq i) j)
    · simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul] using
        mul_pos hβ (hR.dotProduct_mulVec_pos hv)
  have hGt : Function.Injective Gᵀ.mulVec := by
    intro v w hvw
    change (fromCols A (-C))ᵀ *ᵥ v = (fromCols A (-C))ᵀ *ᵥ w at hvw
    rw [transpose_fromCols, fromRows_mulVec, fromRows_mulVec, Sum.elim_eq_iff] at hvw
    exact mulVec_injective_iff_isUnit.mpr ((isUnit_transpose A).mpr hA) hvw.1
  simpa only [poissonControlKKT, Matrix.saddleMatrix, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose, neg_zero, G] using
    (isUnit_saddleMatrix_zero (A := fromBlocks Q 0 0 (β • R)) (B := Gᵀ)
      (hQ.fromBlocks_diagonal_real hspd) hGt)

/-- The coefficient system (5.8) has exactly one solution for each pair of
right-hand sides under the positive mass and invertible stiffness assumptions. -/
theorem poissonControlKKT_existsUnique [DecidableEq ι]
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}
    {A : Matrix ι ι ℝ} (C : Matrix ι κ ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hA : IsUnit A) {β : ℝ} (hβ : 0 < β)
    (b g : ι → ℝ) :
    ∃! x, poissonControlKKT Q R A C β *ᵥ x = Sum.elim (Sum.elim (-b) (0 : κ → ℝ)) g := by
  let _ : DecidableEq κ := Classical.decEq κ
  let K := poissonControlKKT Q R A C β
  let rhs := Sum.elim (Sum.elim (-b) (0 : κ → ℝ)) g
  have hK : IsUnit K := poissonControlKKT_isUnit C hQ hR hA hβ
  have hx : K *ᵥ (K⁻¹ *ᵥ rhs) = rhs := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det K).mp hK), one_mulVec]
  exact ⟨K⁻¹ *ᵥ rhs, hx, fun x h => mulVec_injective_iff_isUnit.mpr hK (h.trans hx.symm)⟩

/-- A solution of (5.8) uniquely minimizes the coefficient objective among
pairs satisfying the Galerkin state constraint. -/
theorem poissonControlKKT_unique_minimizer
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {A : Matrix ι ι ℝ} {C : Matrix ι κ ℝ}
    {b g : ι → ℝ} {β : ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hβ : 0 < β)
    {y : ι → ℝ} {u : κ → ℝ} {p : ι → ℝ}
    (hK : poissonControlKKT Q R A C β *ᵥ Sum.elim (Sum.elim y u) p =
      Sum.elim (Sum.elim (-b) (0 : κ → ℝ)) g)
    {yste : ι → ℝ} {uctl : κ → ℝ} (hfeas : A *ᵥ yste - C *ᵥ uctl = g)
    (hne : (yste, uctl) ≠ (y, u)) :
    poissonControlObjective Q R b β y u < poissonControlObjective Q R b β yste uctl := by
  obtain ⟨hstate, hcontrol, hcon⟩ := (equation_5_8 Q R A C b g β y u p).mp hK
  let dy := yste - y
  let du := uctl - u
  have hy : yste = y + dy := by dsimp only [dy]; abel
  have hu : uctl = u + du := by dsimp only [du]; abel
  have hc : A *ᵥ dy - C *ᵥ du = 0 := by
    dsimp only [dy, du]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
    calc
      _ = (A *ᵥ yste - C *ᵥ uctl) - (A *ᵥ y - C *ᵥ u) := by abel
      _ = 0 := by rw [hfeas, hcon, sub_self]
  have hQsym : Qᵀ = Q := by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.1.eq
  have hRsym : Rᵀ = R := by simpa only [conjTranspose_eq_transpose_of_trivial] using hR.1.eq
  have hdy := congrArg (fun v => dy ⬝ᵥ v) hstate
  have hdu := congrArg (fun v => du ⬝ᵥ v) hcontrol
  have hdiff := congrArg (fun v => p ⬝ᵥ v) hc
  simp only [dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul,
    dotProduct_zero, smul_eq_mul, dotProduct_transpose_mulVec] at hdy hdu hdiff
  have hdifference : poissonControlObjective Q R b β yste uctl -
      poissonControlObjective Q R b β y u =
        (dy ⬝ᵥ (Q *ᵥ dy)) / 2 + (β / 2) * (du ⬝ᵥ (R *ᵥ du)) := by
    rw [hy, hu, poissonControlObjective, poissonControlObjective]
    have hx (x d : ι → ℝ) :
        (x + d) ⬝ᵥ (Q *ᵥ (x + d)) =
          x ⬝ᵥ (Q *ᵥ x) + 2 * (d ⬝ᵥ (Q *ᵥ x)) + d ⬝ᵥ (Q *ᵥ d) := by
      simpa using quadratic_along_line Q hQsym x d (1 : ℝ)
    have hz (x d : κ → ℝ) :
        (x + d) ⬝ᵥ (R *ᵥ (x + d)) =
          x ⬝ᵥ (R *ᵥ x) + 2 * (d ⬝ᵥ (R *ᵥ x)) + d ⬝ᵥ (R *ᵥ d) := by
      simpa using quadratic_along_line R hRsym x d (1 : ℝ)
    rw [hx, hz, dotProduct_add, dotProduct_comm b dy]
    linarith only [hdy, hdu, hdiff]
  apply sub_pos.mp
  rw [hdifference]
  have hdy₀ : 0 ≤ dy ⬝ᵥ (Q *ᵥ dy) := by
    simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg dy
  have hdu₀ : 0 ≤ du ⬝ᵥ (R *ᵥ du) := by
    simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg du
  by_cases hzero : dy = 0
  · have hduz : du ≠ 0 := fun h => hne (Prod.ext
      (by simpa only [hzero, add_zero] using hy) (by simpa only [h, add_zero] using hu))
    have hpos : 0 < du ⬝ᵥ (R *ᵥ du) := by
      simpa only [star_trivial] using hR.dotProduct_mulVec_pos hduz
    positivity
  · have hpos : 0 < dy ⬝ᵥ (Q *ᵥ dy) := by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hzero
    positivity


omit [Fintype ι] [Fintype κ] in
/-- The KKT matrix is symmetric when both mass matrices are symmetric. -/
theorem poissonControlKKT_transpose {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}
    (hQ : Qᵀ = Q) (hR : Rᵀ = R) (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (β : ℝ) :
    (poissonControlKKT Q R A C β)ᵀ = poissonControlKKT Q R A C β := by
  simp [poissonControlKKT, fromBlocks_transpose, hQ, hR]

/-- For a nonempty multiplier space and invertible stiffness, the quadratic
form of (5.8) takes both signs. -/
theorem poissonControlKKT_indefinite [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι ℝ} (R : Matrix κ κ ℝ) {A : Matrix ι ι ℝ} (C : Matrix ι κ ℝ)
    (hQ : Q.PosDef) (hA : IsUnit A) (β : ℝ) :
    (∃ x, 0 < x ⬝ᵥ (poissonControlKKT Q R A C β *ᵥ x)) ∧
      ∃ x, x ⬝ᵥ (poissonControlKKT Q R A C β *ᵥ x) < 0 := by
  let p : ι → ℝ := fun _ => 1
  have hp : p ≠ 0 := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact one_ne_zero (congrFun h i)
  let y := Aᵀ *ᵥ p
  have hy : y ≠ 0 := by
    intro h
    apply hp
    exact mulVec_injective_iff_isUnit.mpr ((isUnit_transpose A).mpr hA)
      (h.trans (mulVec_zero Aᵀ).symm)
  let x (t : ℝ) : ((ι ⊕ κ) ⊕ ι) → ℝ := Sum.elim (Sum.elim y 0) (t • p)
  let d := y ⬝ᵥ (Q *ᵥ y)
  let e := y ⬝ᵥ y
  have hd : 0 < d := by simpa only [d, star_trivial] using hQ.dotProduct_mulVec_pos hy
  have he : 0 < e := by
    simpa only [e, star_trivial, one_mulVec] using
      (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef).dotProduct_mulVec_pos hy
  have henergy (t : ℝ) :
      x t ⬝ᵥ (poissonControlKKT Q R A C β *ᵥ x t) = d + 2 * t * e := by
    simp only [x, poissonControlKKT, fromBlocks_mulVec, fromCols_mulVec_sumElim,
      Sum.elim_comp_inl, Sum.elim_comp_inr, transpose_fromCols, transpose_neg, fromRows_mulVec,
      mulVec_zero, zero_mulVec, add_zero, dotProduct_block, dotProduct_zero,
      zero_dotProduct, dotProduct_add, mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, mul_zero]
    change d + t * e + t * (p ⬝ᵥ (A *ᵥ y)) = d + 2 * t * e
    rw [← dotProduct_transpose_mulVec A y p]
    change d + t * e + t * e = d + 2 * t * e
    ring
  refine ⟨⟨x 0, ?_⟩, ⟨x (-(d + 1) / (2 * e)), ?_⟩⟩
  · simpa [henergy] using hd
  · rw [henergy]
    have hden : 2 * e ≠ 0 := by positivity
    have hterm : 2 * (-(d + 1) / (2 * e)) * e = -(d + 1) := by
      calc
        _ = (-(d + 1) / (2 * e)) * (2 * e) := by ring
        _ = -(d + 1) := div_mul_cancel₀ _ hden
    rw [hterm]
    linarith

/-- A feasible equality-constrained quadratic problem with positive definite mass
blocks and positive regularization admits a solution of (5.8). Redundant constraint
rows are allowed. -/
theorem poissonControlKKT_exists_of_feasible
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {A : Matrix ι ι ℝ} {C : Matrix ι κ ℝ}
    {b g : ι → ℝ} {β : ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hβ : 0 < β)
    (hfeas : ∃ (y : ι → ℝ) (c : κ → ℝ), A *ᵥ y - C *ᵥ c = g) :
    ∃ (y : ι → ℝ) (c : κ → ℝ) (p : ι → ℝ),
      poissonControlKKT Q R A C β *ᵥ Sum.elim (Sum.elim y c) p =
        Sum.elim (Sum.elim (-b) (0 : κ → ℝ)) g := by
  classical
  let K := poissonControlKKT Q R A C β
  let L := K.toEuclideanLin
  let rhs := Sum.elim (Sum.elim (-b) (0 : κ → ℝ)) g
  have hsymM : Kᵀ = K := poissonControlKKT_transpose
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq)
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq) A C β
  have hsym : L.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (by
    change Kᴴ = K
    rwa [conjTranspose_eq_transpose_of_trivial])
  have hrange : L.kerᗮ = L.range := by rw [LinearMap.orthogonal_ker, hsym.adjoint_eq]
  have hmem : WithLp.toLp 2 rhs ∈ L.range := by
    rw [← hrange, Submodule.mem_orthogonal]
    intro x hx
    let y : ι → ℝ := fun i => x (.inl (.inl i))
    let c : κ → ℝ := fun j => x (.inl (.inr j))
    let p : ι → ℝ := fun i => x (.inr i)
    have hsplit : WithLp.ofLp x = Sum.elim (Sum.elim y c) p := by
      funext i
      rcases i with (i | j) | i <;> rfl
    rw [LinearMap.mem_ker, Matrix.toEuclideanLin_apply, WithLp.toLp_eq_zero, hsplit] at hx
    have hz : Sum.elim (Sum.elim (-(0 : ι → ℝ)) (0 : κ → ℝ)) (0 : ι → ℝ) = 0 := by
      funext i
      rcases i with (i | j) | i <;> simp
    obtain ⟨hy, hc, hp⟩ := (equation_5_8 Q R A C 0 0 β y c p).mp (hx.trans hz.symm)
    have hAy := congrArg (fun v => y ⬝ᵥ v) hy
    have hCc := congrArg (fun v => c ⬝ᵥ v) hc
    have hcon := congrArg (fun v => p ⬝ᵥ v) hp
    simp only [neg_zero, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_zero, dotProduct_transpose_mulVec] at hAy hCc hcon
    have he : y ⬝ᵥ (Q *ᵥ y) + β * (c ⬝ᵥ (R *ᵥ c)) = 0 := by
      linarith only [hAy, hCc, hcon]
    have hq₀ : 0 ≤ y ⬝ᵥ (Q *ᵥ y) := by
      simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg y
    have hr₀ : 0 ≤ c ⬝ᵥ (R *ᵥ c) := by
      simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg c
    have hy₀ : y = 0 := by
      by_contra hy'
      have hpos : 0 < y ⬝ᵥ (Q *ᵥ y) := by
        simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hy'
      linarith only [he, hpos, mul_nonneg hβ.le hr₀]
    have hc₀ : c = 0 := by
      by_contra hc'
      have hpos : 0 < c ⬝ᵥ (R *ᵥ c) := by
        simpa only [star_trivial] using hR.dotProduct_mulVec_pos hc'
      linarith only [he, hq₀, mul_pos hβ hpos]
    have hAt : Aᵀ *ᵥ p = 0 := by simpa only [hy₀, mulVec_zero, zero_add, neg_zero] using hy
    have hCt : Cᵀ *ᵥ p = 0 := by
      simpa only [hc₀, mulVec_zero, smul_zero, zero_sub, neg_eq_zero] using hc
    obtain ⟨yf, cf, hf⟩ := hfeas
    have hpg : p ⬝ᵥ g = 0 := by
      rw [← hf, dotProduct_sub, ← dotProduct_transpose_mulVec A yf p,
        ← dotProduct_transpose_mulVec C cf p, hAt, hCt]
      simp only [dotProduct_zero, sub_self]
    rw [EuclideanSpace.real_inner_eq_sum]
    change ∑ i, WithLp.ofLp x i * rhs i = 0
    rw [hsplit, Fintype.sum_sum_type]
    simp only [rhs, hy₀, hc₀, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    exact hpg
  obtain ⟨x, hx⟩ := hmem
  let y : ι → ℝ := fun i => x (.inl (.inl i))
  let c : κ → ℝ := fun j => x (.inl (.inr j))
  let p : ι → ℝ := fun i => x (.inr i)
  have hsplit : WithLp.ofLp x = Sum.elim (Sum.elim y c) p := by
    funext i
    rcases i with (i | j) | i <;> rfl
  refine ⟨y, c, p, ?_⟩
  change WithLp.toLp 2 (K *ᵥ WithLp.ofLp x) = WithLp.toLp 2 rhs at hx
  rw [hsplit] at hx
  exact WithLp.toLp_injective 2 hx

/-- The primal minimizer of the coefficient problem is characterized by (5.8).
Feasibility of the pair and positive definite masses suffice for the characterization. -/
theorem poissonControlKKT_primal_minimizer_iff
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {A : Matrix ι ι ℝ} {C : Matrix ι κ ℝ}
    {b g : ι → ℝ} {β : ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hβ : 0 < β)
    (y : ι → ℝ) (c : κ → ℝ) :
    let S : Set ((ι → ℝ) × (κ → ℝ)) := {z | A *ᵥ z.1 - C *ᵥ z.2 = g}
    ((y, c) ∈ S ∧ IsMinOn (fun z => poissonControlObjective Q R b β z.1 z.2) S (y, c)) ↔
      ∃ p, poissonControlKKT Q R A C β *ᵥ Sum.elim (Sum.elim y c) p =
        Sum.elim (Sum.elim (-b) (0 : κ → ℝ)) g := by
  dsimp only
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨y₀, c₀, p, hK⟩ := poissonControlKKT_exists_of_feasible (b := b) hQ hR hβ
      ⟨y, c, hfeas⟩
    have he : (y, c) = (y₀, c₀) := by
      by_contra hne
      have hlt := poissonControlKKT_unique_minimizer hQ hR hβ hK hfeas hne
      have h₀ := ((equation_5_8 Q R A C b g β y₀ c₀ p).mp hK).2.2
      have hle := isMinOn_iff.mp hmin (y₀, c₀) h₀
      exact (not_lt_of_ge hle) hlt
    injection he with hy hc
    exact ⟨p, by rw [hy, hc]; exact hK⟩
  · rintro ⟨p, hK⟩
    refine ⟨((equation_5_8 Q R A C b g β y c p).mp hK).2.2, ?_⟩
    apply isMinOn_iff.mpr
    intro z hz
    by_cases he : z = (y, c)
    · rw [he]
    · exact (poissonControlKKT_unique_minimizer hQ hR hβ hK hz he).le

section NeumannControl

open MeasureTheory SobolevMultiIndex
open scoped ENNReal

local notation "H" => SobolevEuclidean N 1 2 Ω

/-- The common state equation in Problems 5.1 and 5.2 tests against all of $H^1(\Omega)$.
The source and outward flux pair with the test function and its full boundary trace. -/
theorem neumannControl_weak_state {B : BoundaryData Ω} (T : B.TraceFamily)
    (f : ControlL2 Ω) (g : Lp ℝ 2 B.σ) (y : H) :
    Chapter01.isWeakNeumannPoissonSolution Ω (T.traceL 2 ENNReal.ofNat_ne_top) g f y ↔
      ∀ v : H, Elliptic.dirichletForm Ω y v =
        ⟪f, stateL2 Ω v⟫_ℝ + ⟪g, T.traceL 2 ENNReal.ofNat_ne_top v⟫_ℝ := by
  simp only [Chapter01.isWeakNeumannPoissonSolution, Chapter01.poissonWeakLoad_apply,
    Elliptic.load_apply_inner, stateL2, SobolevMultiIndex.fnL_eq_weakDeriv_zero]

/-- Testing the full weak Neumann state equation by one balances the integrated
source and outward flux. -/
theorem neumannControl_weak_compatibility {B : BoundaryData Ω} (T : B.TraceFamily)
    (f : ControlL2 Ω) (g : Lp ℝ 2 B.σ) (y : H)
    (hy : Chapter01.isWeakNeumannPoissonSolution Ω (T.traceL 2 ENNReal.ofNat_ne_top) g f y) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f x) + ∫ x, g x ∂B.σ = 0 := by
  let v : H := SobolevEuclidean.ofPolynomial B.isBounded (MvPolynomial.C 1)
  have hv : SobolevMultiIndex.fn v =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun _ => (1 : ℝ) := by
    simpa only [v, MvPolynomial.eval_C] using
      (SobolevEuclidean.fn_ofPolynomial (k := 1) (p := 2) B.isBounded (MvPolynomial.C 1))
  have htrace := T.traceL_ae_eq 2 ENNReal.ofNat_ne_top v (fun _ => 1) hv continuousOn_const
  have ha : Elliptic.dirichletForm Ω y v = 0 := by
    rw [Elliptic.dirichletForm_apply_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω contDiffOn_const hv i
    have hz : SobolevMultiIndex.weakDeriv v (MultiIndexLE.single i) = 0 := by
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      filter_upwards [hi] with x hx
      simpa using hx
    rw [hz, inner_zero_right]
  have hh := hy v
  rw [ha, Chapter01.poissonWeakLoad_apply, Elliptic.load_apply, L2.inner_eq_integral_mul] at hh
  have hf : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f x * SobolevMultiIndex.fn v x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f x := by
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    simp [hx]
  have hg : (∫ x, g x * T.traceL 2 ENNReal.ofNat_ne_top v x ∂B.σ) =
      ∫ x, g x ∂B.σ := by
    apply integral_congr_ae
    filter_upwards [htrace] with x hx
    simp [hx]
  rw [hf, hg] at hh
  exact hh.symm

/-- A conforming Neumann discretization uses the full Galerkin space for state and
adjoint. The control space and test map are volume $L^2$ and the volume inclusion
in Problem 5.1, and boundary $L^2$ and the full trace in Problem 5.2. -/
structure NeumannControlData (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (V : Submodule ℝ (SobolevEuclidean N 1 2 Ω)) (ι κ U : Type*)
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] where
  basis : Module.Basis ι ℝ V
  controlBasis : κ → U
  testMap : SobolevEuclidean N 1 2 Ω →L[ℝ] U
  fixedLoad : SobolevEuclidean N 1 2 Ω →L[ℝ] ℝ
  target : ControlL2 Ω

namespace NeumannControlData

variable {V : Submodule ℝ (SobolevEuclidean N 1 2 Ω)} {U : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable (D : NeumannControlData Ω V ι κ U)
include D

/-- The state or adjoint field represented by its coefficients. -/
def state (y : ι → ℝ) : H := ∑ i, y i • (D.basis i : H)

/-- The represented volume or boundary control. -/
def control (c : κ → ℝ) : U := ∑ j, c j • D.controlBasis j

/-- State mass matrix $Q$ on the full Neumann space. -/
def stateMass : Matrix ι ι ℝ := fun i j =>
  ⟪stateL2 Ω (D.basis j : H), stateL2 Ω (D.basis i : H)⟫_ℝ

/-- Control mass matrix $\widehat Q$ in its physical $L^2$ inner product. -/
def controlMass : Matrix κ κ ℝ := fun i j => ⟪D.controlBasis j, D.controlBasis i⟫_ℝ

/-- Coupling matrix $\widetilde Q$ with the state test in the row index. -/
def coupling : Matrix ι κ ℝ := fun i j => ⟪D.controlBasis j, D.testMap (D.basis i : H)⟫_ℝ

/-- The linear term of the tracking objective. -/
def trackingLoad : ι → ℝ := fun i => ⟪-D.target, stateL2 Ω (D.basis i : H)⟫_ℝ

/-- The fixed state load on every Neumann shape. -/
def stateLoad : ι → ℝ := fun i => D.fixedLoad (D.basis i : H)

/-- The fixed load plus the load contributed by the represented control. -/
def load (c : κ → ℝ) : H →L[ℝ] ℝ :=
  D.fixedLoad + (innerSL ℝ (D.control c)).comp D.testMap

/-- The state equation against all of $V \subset H^1(\Omega)$. -/
def IsState (y : ι → ℝ) (c : κ → ℝ) : Prop :=
  Chapter01.isPoissonGalerkinSolution V 0 (D.load c) (D.state y)

omit [Fintype ι] in
/-- The fixed and controlled load functional on a basis vector is the corresponding assembled load
entry. -/
theorem load_apply_basis (c : κ → ℝ) (i : ι) :
    D.load c (D.basis i : H) = (D.coupling *ᵥ c) i + D.stateLoad i := by
  rw [load, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    control, inner_sum_coefficients, Matrix.mulVec, dotProduct_comm, add_comm]
  rfl

/-- The state row of (5.8) represents the full Neumann Galerkin constraint. -/
theorem isState_iff (y : ι → ℝ) (c : κ → ℝ) :
    D.IsState y c ↔
      Chapter01.poissonStiffness D.basis *ᵥ y - D.coupling *ᵥ c = D.stateLoad := by
  rw [sub_eq_iff_eq_add, add_comm D.stateLoad]
  have h := Chapter01.poissonGalerkinIffMatrix D.basis (0 : H) (D.load c) y
  simpa only [IsState, state, zero_add, map_zero, zero_apply, sub_zero, load_apply_basis,
    ← Pi.add_def] using h

/-- The tracking objective with volume or boundary regularization as appropriate. -/
def objective (β : ℝ) (y : ι → ℝ) (c : κ → ℝ) : ℝ :=
  ‖stateL2 Ω (D.state y) - D.target‖ ^ 2 / 2 + (β / 2) * ‖D.control c‖ ^ 2

/-- The continuous tracking objective equals its assembled quadratic expression in the coefficient
vectors. -/
theorem objective_eq (β : ℝ) (y : ι → ℝ) (c : κ → ℝ) :
    D.objective β y c =
      poissonControlObjective D.stateMass D.controlMass D.trackingLoad β y c +
        ‖D.target‖ ^ 2 / 2 := by
  have hs : stateL2 Ω (D.state y) = ∑ i, y i • stateL2 Ω (D.basis i : H) := by
    simp only [state, map_sum, map_smul]
  have hstate : ‖stateL2 Ω (D.state y)‖ ^ 2 = y ⬝ᵥ (D.stateMass *ᵥ y) := by
    rw [hs]
    exact norm_sq_sum_coefficients (fun i => stateL2 Ω (D.basis i : H)) y
  have hpair : ⟪stateL2 Ω (D.state y), -D.target⟫_ℝ = D.trackingLoad ⬝ᵥ y := by
    rw [hs, inner_sum_coefficients, dotProduct_comm]
    exact congrArg (fun v => v ⬝ᵥ y) (funext fun _ => real_inner_comm _ _)
  have hcontrol : ‖D.control c‖ ^ 2 = c ⬝ᵥ (D.controlMass *ᵥ c) :=
    norm_sq_sum_coefficients D.controlBasis c
  rw [objective, sub_eq_add_neg, norm_add_sq_real, hstate, hpair, norm_neg, hcontrol,
    poissonControlObjective]
  ring

/-- Equation (5.8) for the assembled Neumann matrices. -/
def IsKKT (β : ℝ) (y : ι → ℝ) (c : κ → ℝ) (p : ι → ℝ) : Prop :=
  poissonControlKKT D.stateMass D.controlMass (Chapter01.poissonStiffness D.basis)
      D.coupling β *ᵥ Sum.elim (Sum.elim y c) p =
    Sum.elim (Sum.elim (-D.trackingLoad) (0 : κ → ℝ)) D.stateLoad

/-- The adjoint and control gradient rows of (5.8), together with the weak
Neumann Galerkin state equation. -/
theorem isKKT_iff (β : ℝ) (y : ι → ℝ) (c : κ → ℝ) (p : ι → ℝ) :
    D.IsKKT β y c p ↔
      D.stateMass *ᵥ y + (Chapter01.poissonStiffness D.basis)ᵀ *ᵥ p = -D.trackingLoad ∧
      β • (D.controlMass *ᵥ c) - D.couplingᵀ *ᵥ p = 0 ∧ D.IsState y c := by
  rw [IsKKT, equation_5_8, isState_iff]

/-- A feasible coefficient pair that minimizes the physical tracking objective. -/
def IsPrimalMinimizer (β : ℝ) (y : ι → ℝ) (c : κ → ℝ) : Prop :=
  D.IsState y c ∧
    IsMinOn (fun z : (ι → ℝ) × (κ → ℝ) => D.objective β z.1 z.2)
      {z | D.IsState z.1 z.2} (y, c)

/-- For positive definite mass matrices and $\beta>0$, primal minimizers are
exactly the primal parts of solutions of (5.8). -/
theorem primalMinimizer_iff {β : ℝ} (hβ : 0 < β)
    (hQ : D.stateMass.PosDef) (hR : D.controlMass.PosDef) (y : ι → ℝ) (c : κ → ℝ) :
    D.IsPrimalMinimizer β y c ↔ ∃ p, D.IsKKT β y c p := by
  simp only [IsPrimalMinimizer, IsKKT]
  have hcoeff := poissonControlKKT_primal_minimizer_iff
    (A := Chapter01.poissonStiffness D.basis) (C := D.coupling)
    (b := D.trackingLoad) (g := D.stateLoad) hQ hR hβ y c
  dsimp only at hcoeff
  rw [← hcoeff]
  have he (z : (ι → ℝ) × (κ → ℝ)) := D.isState_iff z.1 z.2
  rw [D.isState_iff y c]
  refine and_congr_right fun _ => ?_
  simp only [isMinOn_iff]
  constructor <;> intro h z hz
  · have hm := h z ((he z).mpr hz)
    simpa only [D.objective_eq, add_le_add_iff_right] using hm
  · have hm := h z ((he z).mp hz)
    simpa only [D.objective_eq, add_le_add_iff_right] using hm

/-- A feasible state and control yield a unique primal minimizer. A multiplier
exists, with uniqueness of the multiplier governed by the constraint rank. -/
theorem existsUnique_primal_of_feasible {β : ℝ} (hβ : 0 < β)
    (hQ : D.stateMass.PosDef) (hR : D.controlMass.PosDef)
    (hfeas : ∃ y c, D.IsState y c) :
    ∃! z : (ι → ℝ) × (κ → ℝ), D.IsPrimalMinimizer β z.1 z.2 := by
  obtain ⟨yf, cf, hf⟩ := hfeas
  obtain ⟨y, c, p, hK⟩ := poissonControlKKT_exists_of_feasible
    (b := D.trackingLoad) hQ hR hβ ⟨yf, cf, (D.isState_iff yf cf).mp hf⟩
  have hm := (D.primalMinimizer_iff hβ hQ hR y c).mpr ⟨p, hK⟩
  refine ⟨(y, c), hm, ?_⟩
  intro z hz
  by_contra hne
  have hlt := poissonControlKKT_unique_minimizer hQ hR hβ hK
    ((D.isState_iff z.1 z.2).mp hz.1) hne
  have hle := isMinOn_iff.mp hz.2 (y, c) hm.1
  apply (not_lt_of_ge hle)
  change D.objective β y c < D.objective β z.1 z.2
  simpa only [D.objective_eq, add_lt_add_iff_right] using hlt

end NeumannControlData

variable {V : Submodule ℝ (SobolevEuclidean N 1 2 Ω)} {B : BoundaryData Ω}

/-- Discrete data for Problem 5.1. The Neumann datum is fixed and the control
is a volume source. -/
def distributedNeumannControl (φ : Module.Basis ι ℝ V) (T : B.TraceFamily)
    (ψ : κ → ControlL2 Ω) (g : Lp ℝ 2 B.σ) (target : ControlL2 Ω) :
    NeumannControlData Ω V ι κ (ControlL2 Ω) :=
  ⟨φ, ψ, stateL2 Ω, (innerSL ℝ g).comp (T.traceL 2 ENNReal.ofNat_ne_top), target⟩

/-- Discrete data for Problem 5.2. The volume source is fixed and the boundary
control couples to the trace of the state test. -/
def boundaryNeumannControl (φ : Module.Basis ι ℝ V) (T : B.TraceFamily)
    (ψ : κ → Lp ℝ 2 B.σ) (f target : ControlL2 Ω) :
    NeumannControlData Ω V ι κ (Lp ℝ 2 B.σ) :=
  ⟨φ, ψ, T.traceL 2 ENNReal.ofNat_ne_top, Elliptic.load Ω f, target⟩

/-- **Problem 5.1** of [elman2014finite]. The optimized volume source uses the
volume mass and coupling blocks. The prescribed outward flux is the fixed load. -/
theorem problem_5_1 (φ : Module.Basis ι ℝ V) (T : B.TraceFamily)
    (ψ : κ → ControlL2 Ω) (g : Lp ℝ 2 B.σ) (target : ControlL2 Ω)
    {β : ℝ} (hβ : 0 < β) (y : ι → ℝ) (c : κ → ℝ) :
    let D := distributedNeumannControl φ T ψ g target
    D.stateMass.PosDef → D.controlMass.PosDef →
    (D.IsPrimalMinimizer β y c ↔ ∃ p, D.IsKKT β y c p) :=
  fun hQ hR => (distributedNeumannControl φ T ψ g target).primalMinimizer_iff hβ hQ hR y c

/-- **Problem 5.2** of [elman2014finite]. The optimized outward flux uses the
boundary mass and trace coupling. The prescribed source is the fixed load. -/
theorem problem_5_2 (φ : Module.Basis ι ℝ V) (T : B.TraceFamily)
    (ψ : κ → Lp ℝ 2 B.σ) (f target : ControlL2 Ω) {β : ℝ} (hβ : 0 < β)
    (y : ι → ℝ) (c : κ → ℝ) :
    let D := boundaryNeumannControl φ T ψ f target
    D.stateMass.PosDef → D.controlMass.PosDef →
    (D.IsPrimalMinimizer β y c ↔ ∃ p, D.IsKKT β y c p) :=
  fun hQ hR => (boundaryNeumannControl φ T ψ f target).primalMinimizer_iff hβ hQ hR y c

private theorem neumannControl_compatibility_of_load
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D : NeumannControlData Ω V ι κ U)
    (hΩ : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hφ : Chapter01.IsPoissonPartitionOfUnity D.basis) (T : B.TraceFamily)
    (f : ControlL2 Ω) (g : Lp ℝ 2 B.σ) (c : κ → ℝ)
    (hload : D.load c = Chapter01.poissonLoad (T.traceL 2 ENNReal.ofNat_ne_top) f g) :
    (∃ y, D.IsState y c) ↔
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f x) + ∫ x, g x ∂B.σ = 0 := by
  have he (y : ι → ℝ) : D.IsState y c ↔
      Chapter01.poissonStiffness D.basis *ᵥ y = fun i =>
        Chapter01.poissonLoad (T.traceL 2 ENNReal.ofNat_ne_top) f g (D.basis i : H) := by
    simpa only [NeumannControlData.IsState, NeumannControlData.state,
      zero_add, map_zero, zero_apply, sub_zero, hload] using
      (Chapter01.poissonGalerkinIffMatrix D.basis (0 : H) (D.load c) y)
  simp_rw [he]
  exact Chapter01.pureNeumannDiscreteCompatibility D.basis hΩ hφ T f g

/-- At a fixed volume control, solving the Neumann state equation on a connected
domain is equivalent to balancing total source and prescribed outward flux. -/
theorem problem_5_1_compatibility (φ : Module.Basis ι ℝ V)
    (hΩ : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hφ : Chapter01.IsPoissonPartitionOfUnity φ) (T : B.TraceFamily)
    (ψ : κ → ControlL2 Ω) (g : Lp ℝ 2 B.σ) (target : ControlL2 Ω)
    (c : κ → ℝ) :
    let D := distributedNeumannControl φ T ψ g target
    (∃ y, D.IsState y c) ↔
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), D.control c x) + ∫ x, g x ∂B.σ = 0 := by
  intro D
  apply neumannControl_compatibility_of_load D hΩ hφ T (D.control c) g c
  ext v
  simp only [D, NeumannControlData.load, distributedNeumannControl, Chapter01.poissonLoad,
    add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, Elliptic.load_apply_inner,
    stateL2, SobolevMultiIndex.fnL_eq_weakDeriv_zero]
  exact add_comm _ _

/-- At fixed boundary control, testing by the constant yields balance of the
prescribed volume source and the optimized outward flux. On a connected domain
the balance suffices for existence of a discrete state. -/
theorem problem_5_2_compatibility (φ : Module.Basis ι ℝ V)
    (hΩ : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hφ : Chapter01.IsPoissonPartitionOfUnity φ) (T : B.TraceFamily)
    (ψ : κ → Lp ℝ 2 B.σ) (f target : ControlL2 Ω) (c : κ → ℝ) :
    let D := boundaryNeumannControl φ T ψ f target
    (∃ y, D.IsState y c) ↔
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f x) + ∫ x, D.control c x ∂B.σ = 0 := by
  intro D
  exact neumannControl_compatibility_of_load D hΩ hφ T f (D.control c) c rfl

end NeumannControl

end
end ElmanSilvesterWathen.Chapter05
