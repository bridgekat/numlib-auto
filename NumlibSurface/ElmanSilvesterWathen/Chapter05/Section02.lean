/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Numlib.LinearAlgebra.Matrix.SaddlePoint.DirectFactorization
import Numlib.LinearAlgebra.Matrix.SchurComplement
import NumlibSurface.ElmanSilvesterWathen.Chapter05.Section01

/-!
# Elman, Silvester and Wathen, Section 5.2: Discretizing Poisson control

A common homogeneous Galerkin family represents the state corrections and the adjoint.
The control can use a separate family in $L^2$. The coefficient system follows from the
tracking objective and the weak Dirichlet state equation [elman2014finite].

## Deviations from the source

* **Equation (5.11)** (correction). The Schur block acts on the multiplier and
  is obtained by eliminating the state and control variables.

## Not formalized

* The optimality system before Galerkin testing, the mesh-uniform inf–sup and
  conditioning estimates, and the two Neumann control variants remain pending.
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
theorem stateMass_transpose : D.stateMassᵀ = D.stateMass := by
  ext i j
  exact real_inner_comm (stateL2 Ω (D.stateBasis j)) (stateL2 Ω (D.stateBasis i))

omit [Fintype ι] [Fintype κ] in
theorem controlMass_transpose : D.controlMassᵀ = D.controlMass := by
  ext i j
  exact real_inner_comm (D.controlBasis j) (D.controlBasis i)

omit [Fintype ι] [Fintype κ] in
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

end
end ElmanSilvesterWathen.Chapter05
