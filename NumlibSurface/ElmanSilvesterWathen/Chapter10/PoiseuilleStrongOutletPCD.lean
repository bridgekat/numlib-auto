/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.SchurComplement
import NumlibSurface.ElmanSilvesterWathen.Chapter10.PoiseuilleFullPCD

/-!
# Strong outlet completion for the unsteady Poiseuille pressure preconditioner

The spatial auxiliary solve has zero outlet trace. The complementary outlet
coordinates carry a reaction in the physical mass of the mass-orthogonal
outlet lifts. The nondimensional viscosity multiplier there follows the
viscosity scaling of the Chapter 9 completion. This specifies the complement
for the fitted Poiseuille square model of §10.3.
-/

namespace ElmanSilvesterWathen.Chapter10

open Chapter01 Chapter03 Chapter04 Chapter08 Chapter09 Filter Matrix MeasureTheory Module
  SobolevMultiIndex
open scoped Matrix Topology ENNReal

noncomputable section

section BlockMass

variable {f o : Type*} [Fintype f] [Fintype o] [DecidableEq f] [DecidableEq o]

/-- The triangular coordinate map separates a volume mass into the
free mass and the mass of the orthogonal outlet lift. -/
def strongOutletMassCoordinates (Q : Matrix (f ⊕ o) (f ⊕ o) ℝ) : Matrix (f ⊕ o) (f ⊕ o) ℝ :=
  fromBlocks 1 (Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂) 0 1

/-- The mass-orthogonal coordinate change is invertible. -/
theorem strongOutletMassCoordinates_isUnit (Q : Matrix (f ⊕ o) (f ⊕ o) ℝ) :
    IsUnit (strongOutletMassCoordinates Q) :=
  isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩

/-- Congruence recovers the full physical mass from the free and orthogonal
outlet lift masses. -/
theorem strongOutletMassCoordinates_factor {Q : Matrix (f ⊕ o) (f ⊕ o) ℝ}
    (hQ : Q.PosDef) :
    (strongOutletMassCoordinates Q)ᵀ * fromBlocks Q.toBlocks₁₁ 0 0 Q.schurComplement *
      strongOutletMassCoordinates Q = Q := by
  let A := Q.toBlocks₁₁
  let X := A⁻¹ * Q.toBlocks₁₂
  have hA : A.PosDef := hQ.submatrix Sum.inl_injective
  have hAX : A * X = Q.toBlocks₁₂ :=
    mul_nonsing_inv_cancel_left A _ ((isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hAt : Aᵀ = A := hA.isSymm.eq
  have hQ₂₁ : (Q.toBlocks₁₂)ᵀ = Q.toBlocks₂₁ := by
    ext i j
    exact congrFun (congrFun hQ.isSymm.eq (Sum.inr i)) (Sum.inl j)
  have hXA : Xᵀ * A = Q.toBlocks₂₁ := by
    calc
      Xᵀ * A = (A * X)ᵀ := by rw [transpose_mul A X, hAt]
      _ = Q.toBlocks₂₁ := by rw [hAX, hQ₂₁]
  have hSchur : Q.toBlocks₂₁ * X + Q.schurComplement = Q.toBlocks₂₂ := by
    dsimp only [X, A]
    rw [schurComplement_eq, Matrix.mul_assoc Q.toBlocks₂₁, add_sub_cancel]
  change (fromBlocks 1 X 0 1)ᵀ * fromBlocks A 0 0 Q.schurComplement *
    fromBlocks 1 X 0 1 = Q
  simp only [fromBlocks_transpose, transpose_one, transpose_zero, fromBlocks_multiply,
    Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    hAX, hXA]
  change fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₁
    (Q.toBlocks₂₁ * X + Q.schurComplement) = Q
  rw [hSchur, fromBlocks_toBlocks]

end BlockMass

local notation "D" => squareStokesDomain
local notation "W" => Lp (FlowSpace 2) ⊤ (volume.restrict (squareStokesDomain : Set (FlowSpace 2)))

variable {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh D I)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype

/-- The closed right edge carries the pressure coefficients prescribed by the
auxiliary essential outlet condition. -/
abbrev poiseuillePCDOutletVertex := {i : M.Vertex // ¬ i.val 0 ≠ 1}

local notation "J" => poiseuillePCDFreeVertex M
local notation "O" => poiseuillePCDOutletVertex M

local instance poiseuilleStrongOutletSplitDecEq : DecidableEq (J ⊕ O) :=
  fun a b => instDecidableEqSum a b

/-- Split the full pressure nodal ordering into the free and prescribed
outlet indices. -/
def poiseuilleStrongOutletPressureIndex : J ⊕ O ≃ M.Vertex :=
  Equiv.sumCompl fun i : M.Vertex => i.val 0 ≠ 1

private def splitMass : Matrix (J ⊕ O) (J ⊕ O) ℝ :=
  let e := poiseuilleStrongOutletPressureIndex M
  (poiseuilleFullPCDMass M).reindex e.symm e.symm

private theorem splitMass_posDef : (splitMass M).PosDef :=
  (poissonMassMatrix_posDef (poissonQ1MassBasis M)).submatrix
    (poiseuilleStrongOutletPressureIndex M).injective

private theorem splitMass_free : (splitMass M).toBlocks₁₁ = poiseuillePCDPressureMass M := by
  rw [poiseuillePCDPressureMass_eq_submatrix, ← poiseuilleFullPCDMass_eq_stokesPressureMass]
  rfl

/-- The coordinate map keeps the original outlet nodal values. A pure
outlet coordinate represents its volume-mass-orthogonal lift off the
free zero-trace pressure space. -/
def poiseuilleStrongOutletPressureCoordinates : Matrix (J ⊕ O) (J ⊕ O) ℝ :=
  strongOutletMassCoordinates (splitMass M)

/-- The physical volume Gram of the outlet trace lifts orthogonal to the
free pressure space, expressed on the constrained nodal coordinates. -/
def poiseuilleStrongOutletLiftMass : Matrix O O ℝ :=
  (splitMass M).schurComplement

/-- The pressure coordinate change preserves all outlet nodal values. -/
theorem poiseuilleStrongOutletPressureCoordinates_outlet
    (x : J ⊕ O → ℝ) (i : O) :
    (poiseuilleStrongOutletPressureCoordinates M *ᵥ x) (Sum.inr i) = x (Sum.inr i) := by
  rw [poiseuilleStrongOutletPressureCoordinates, strongOutletMassCoordinates, fromBlocks_mulVec,
    Sum.elim_inr, zero_mulVec, zero_add, one_mulVec]
  rfl

/-- In the natural pressure coordinates the physical mass is the direct
sum of the free volume mass and the volume mass of the outlet lifts. -/
theorem poiseuilleStrongOutletPressureCoordinates_mass :
    let e := poiseuilleStrongOutletPressureIndex M
    let U := poiseuilleStrongOutletPressureCoordinates M
    Uᵀ * fromBlocks (poiseuillePCDPressureMass M) 0 0 (poiseuilleStrongOutletLiftMass M) * U =
      (poiseuilleFullPCDMass M).reindex e.symm e.symm := by
  intro e U
  rw [← splitMass_free]
  exact strongOutletMassCoordinates_factor (splitMass_posDef M)

/-- The mass of the outlet lifts is strictly positive definite. -/
theorem poiseuilleStrongOutletLiftMass_posDef : (poiseuilleStrongOutletLiftMass M).PosDef :=
  (splitMass_posDef M).schurComplement

/-- The completed spatial form is the conservative pressure Oseen form on
the free trace space and viscosity times the outlet lift mass on its complement. -/
def poiseuilleStrongOutletPCDSpatial (ν : ℝ) (w : W) : Matrix M.Vertex M.Vertex ℝ :=
  let e := poiseuilleStrongOutletPressureIndex M
  let U := poiseuilleStrongOutletPressureCoordinates M
  (Uᵀ * fromBlocks (poiseuillePCDOseen M ν w) 0 0 (ν • poiseuilleStrongOutletLiftMass M) *
    U).reindex e e

/-- The full step factor uses the physical full pressure reaction mass.
In the natural trace coordinates the free block is the essential auxiliary
Galerkin reaction, and the complementary block is an outlet mass reaction. -/
def poiseuilleStrongOutletPCDReaction (ν k : ℝ) (w : W) : Matrix M.Vertex M.Vertex ℝ :=
  (2 : ℝ) • poiseuilleFullPCDMass M + k • poiseuilleStrongOutletPCDSpatial M ν w

/-- Scaling the full-velocity reaction coefficient $2/k$ by the time step
gives the completed increment-rate pressure factor, on all original nodes. -/
theorem poiseuilleStrongOutletPCDReaction_stepScaling {k : ℝ} (hk : k ≠ 0) (ν : ℝ) (w : W) :
    poiseuilleStrongOutletPCDReaction M ν k w =
      k • ((2 / k : ℝ) • poiseuilleFullPCDMass M + poiseuilleStrongOutletPCDSpatial M ν w) := by
  have h : k * (2 / k) = 2 := by field_simp
  simp only [poiseuilleStrongOutletPCDReaction, smul_add, smul_smul, h]

private theorem spatialReaction_split (ν : ℝ) (w : W) :
    let e := poiseuilleStrongOutletPressureIndex M
    (poiseuilleStrongOutletPCDSpatial M ν w).reindex e.symm e.symm =
      let U := poiseuilleStrongOutletPressureCoordinates M
      Uᵀ * fromBlocks (poiseuillePCDOseen M ν w) 0 0
        (ν • poiseuilleStrongOutletLiftMass M) * U := by
  intro e
  dsimp only [poiseuilleStrongOutletPCDSpatial, e]
  ext i j
  simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- Congruence by the trace coordinate map recovers the full nodal factor from
the strongly constrained free solve and the independent outlet reaction.
The outlet metric is the Schur complement of the physical free mass. -/
theorem poiseuilleStrongOutletPCDReaction_blocks (ν k : ℝ) (w : W) :
    let e := poiseuilleStrongOutletPressureIndex M
    let U := poiseuilleStrongOutletPressureCoordinates M
    (poiseuilleStrongOutletPCDReaction M ν k w).reindex e.symm e.symm =
      Uᵀ * fromBlocks (poiseuillePCDReactionMatrix M ν k w) 0 0
        ((2 + k * ν) • poiseuilleStrongOutletLiftMass M) * U := by
  intro e U
  let S := poiseuilleStrongOutletLiftMass M
  have hQ : Uᵀ * fromBlocks (poiseuillePCDPressureMass M) 0 0 S * U = splitMass M :=
    poiseuilleStrongOutletPressureCoordinates_mass M
  have hB : fromBlocks (poiseuillePCDReactionMatrix M ν k w) 0 0 ((2 + k * ν) • S) =
      (2 : ℝ) • fromBlocks (poiseuillePCDPressureMass M) 0 0 S +
        k • fromBlocks (poiseuillePCDOseen M ν w) 0 0 (ν • S) := by
    simp only [poiseuillePCDReactionMatrix_eq, add_smul, fromBlocks_smul, smul_zero,
      fromBlocks_add, add_zero, smul_smul]
  change (2 : ℝ) • splitMass M +
    k • (poiseuilleStrongOutletPCDSpatial M ν w).reindex e.symm e.symm =
    Uᵀ * fromBlocks (poiseuillePCDReactionMatrix M ν k w) 0 0 ((2 + k * ν) • S) * U
  dsimp only [e]
  rw [spatialReaction_split, hB]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, hQ]
  rfl

/-- Restricting both nodal arguments to the physical zero-outlet subspace
gives exactly the already assembled essential reaction matrix. -/
theorem poiseuilleStrongOutletPCDReaction_submatrix (ν k : ℝ) (w : W) :
    (poiseuilleStrongOutletPCDReaction M ν k w).submatrix
      (fun i : J => i.val) (fun j : J => j.val) = poiseuillePCDReactionMatrix M ν k w := by
  let e := poiseuilleStrongOutletPressureIndex M
  have he :
      ((poiseuilleStrongOutletPCDReaction M ν k w).reindex e.symm e.symm).toBlocks₁₁ =
        (poiseuilleStrongOutletPCDReaction M ν k w).submatrix
          (fun i : J => i.val) (fun j : J => j.val) := rfl
  rw [← he]
  dsimp only [e]
  rw [poiseuilleStrongOutletPCDReaction_blocks]
  simp only [poiseuilleStrongOutletPressureCoordinates, strongOutletMassCoordinates,
    fromBlocks_transpose,
    transpose_one, transpose_zero, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, toBlocks_fromBlocks₁₁]

/-- A nonsingular free reaction solve and a positive complementary reaction
give an invertible factor on all original physical pressure coefficients. -/
theorem poiseuilleStrongOutletPCDReaction_isUnit (ν k : ℝ) (w : W)
    (hf : IsUnit (poiseuillePCDReactionMatrix M ν k w)) (ho : 0 < 2 + k * ν) :
    IsUnit (poiseuilleStrongOutletPCDReaction M ν k w) := by
  let e := poiseuilleStrongOutletPressureIndex M
  let U := poiseuilleStrongOutletPressureCoordinates M
  have hU : IsUnit U := strongOutletMassCoordinates_isUnit _
  have hUt : IsUnit Uᵀ := by simpa only [isUnit_transpose] using hU
  have hO := ((poiseuilleStrongOutletLiftMass_posDef M).smul ho).isUnit
  have hD : IsUnit (fromBlocks (poiseuillePCDReactionMatrix M ν k w) 0 0
      ((2 + k * ν) • poiseuilleStrongOutletLiftMass M)) := isUnit_fromBlocks_zero₂₁.mpr ⟨hf, hO⟩
  have hb := ((hUt.mul hD).mul hU)
  have hr : IsUnit ((poiseuilleStrongOutletPCDReaction M ν k w).reindex e.symm e.symm) := by
    dsimp only [e]
    rw [poiseuilleStrongOutletPCDReaction_blocks]
    exact hb
  exact (isUnit_map_iff (Matrix.reindexRingEquiv ℝ e.symm) _).mp hr

/-- At zero step the completed factor tends to twice the physical pressure
mass, including its original free/outlet couplings. -/
theorem poiseuilleStrongOutletPCDReaction_tendsto (ν : ℝ) (w : W) :
    Tendsto (fun k => poiseuilleStrongOutletPCDReaction M ν k w) (𝓝 0)
      (𝓝 ((2 : ℝ) • poiseuilleFullPCDMass M)) := by
  have hc : Continuous (fun k => poiseuilleStrongOutletPCDReaction M ν k w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa only [poiseuilleStrongOutletPCDReaction, zero_smul, add_zero] using
    (hc.continuousAt (x := (0 : ℝ))).tendsto

local notation "H" => SobolevEuclidean 2 1 2 D

private theorem freeReaction_quadratic (ν k : ℝ) (w : W) (x : J → ℝ) :
    let u : H := ∑ i, x i • (poiseuillePCDPressureBasis M i : H)
    x ⬝ᵥ (poiseuillePCDReactionMatrix M ν k w *ᵥ x) =
      2 * ‖poissonVolumeValue u‖ ^ 2 +
        k * (ν * gradNorm u ^ 2 - Chapter06.convectionForm D w u u) := by
  intro u
  rw [poiseuillePCDReactionMatrix, SesqForm.dotProduct_gramMatrix_mulVec_real]
  change poiseuillePCDReactionForm ν k w u u = _
  simp only [poiseuillePCDReactionForm, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    pcdPressureConservativeForm_apply, Elliptic.dirichletForm_self_eq_gradNorm_sq]

/-- The actual free pressure reaction is invertible for the viscosity-relative
bounded-wind time-step condition. The estimate uses the pressure volume mass
and controls conservative transport with the gradient of the test pressure. -/
theorem poiseuillePCDReactionMatrix_isUnit_of_boundedWind {ν k : ℝ} (w : W)
    (hν : 0 < ν) (hk : 0 ≤ k) (hw : k * ‖w‖ ^ 2 < 8 * ν) :
    IsUnit (poiseuillePCDReactionMatrix M ν k w) := by
  let F := poiseuillePCDReactionMatrix M ν k w
  have hpos (x : J → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (F *ᵥ x) := by
    let u : H := ∑ i, x i • (poiseuillePCDPressureBasis M i : H)
    let m := ‖poissonVolumeValue u‖
    let g := gradNorm u
    let c := Chapter06.convectionForm D w u u
    have hm : 0 < m ^ 2 := by
      have Hpos := (poiseuillePCDPressureMass_posDef M).dotProduct_mulVec_pos hx
      simpa only [star_trivial, poiseuillePCDPressureMass, poissonMassMatrix_quadratic] using Hpos
    have hc : c ≤ ‖w‖ * m * g := by
      calc
        c ≤ |c| := le_abs_self _
        _ ≤ ‖w‖ * g * m := Chapter06.abs_convectionForm_le D w u u
        _ = ‖w‖ * m * g := by ring
    have he : (4 * ν) * (x ⬝ᵥ (F *ᵥ x)) - (8 * ν - k * ‖w‖ ^ 2) * m ^ 2 =
        k * (2 * ν * g - ‖w‖ * m) ^ 2 + (4 * ν * k) * (‖w‖ * m * g - c) := by
      change (4 * ν) * (x ⬝ᵥ (poiseuillePCDReactionMatrix M ν k w *ᵥ x)) - _ = _
      rw [freeReaction_quadratic M ν k w x]
      change (4 * ν) * (2 * m ^ 2 + k * (ν * g ^ 2 - c)) - _ = _
      ring
    have hl : (8 * ν - k * ‖w‖ ^ 2) * m ^ 2 ≤ (4 * ν) * (x ⬝ᵥ (F *ᵥ x)) := by
      apply sub_nonneg.mp
      rw [he]
      exact add_nonneg (mul_nonneg hk (sq_nonneg _))
        (mul_nonneg (by positivity) (sub_nonneg.mpr hc))
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < 4 * ν)).mp
      ((mul_pos (sub_pos.mpr hw) hm).trans_le hl)
  apply mulVec_injective_iff_isUnit.mp
  intro x y hxy
  apply sub_eq_zero.mp
  by_contra h
  have hz : F *ᵥ (x - y) = 0 := by
    dsimp only [F]
    rw [mulVec_sub, hxy, sub_self]
  have hp := hpos (x - y) h
  rw [hz, dotProduct_zero] at hp
  exact (lt_irrefl _ hp)


open Classical in
/-- Full pressure action (9.18) with the physical pressure mass, the completed
outlet reaction and the full divergence Gram specified in §10.3. -/
def poiseuilleStrongOutletPCD (ν k : ℝ) (w : W) : Matrix M.Vertex M.Vertex ℝ :=
  let φ := poiseuilleQ2VelocityBasis M
  let ψ := stokesFittedTaylorHoodFullPressureBasis M
  let B := mixedStokesDivergence D φ ψ
  let Mv := unsteadyVelocityMass D φ
  pressureConvectionDiffusionPreconditioner (poiseuilleFullPCDMass M)
    (poiseuilleStrongOutletPCDReaction M ν k w) (pressureDivergenceLaplacian (diagonal Mv.diag) B)

open Classical in
/-- In the natural increment-rate coordinates the completed PCD pressure
action scales by $k^{-1}$ from the full-velocity version, as does the exact
Oseen Schur operator. -/
theorem poiseuilleStrongOutletPCD_stepScaling {k : ℝ} (hk : k ≠ 0) (ν : ℝ) (w : W)
    (hF : IsUnit (poiseuilleStrongOutletPCDReaction M ν k w)) :
    let φ := poiseuilleQ2VelocityBasis M
    let ψ := stokesFittedTaylorHoodFullPressureBasis M
    let B := mixedStokesDivergence D φ ψ
    let Mv := unsteadyVelocityMass D φ
    let L := pressureDivergenceLaplacian (diagonal Mv.diag) B
    let F := (2 / k : ℝ) • poiseuilleFullPCDMass M + poiseuilleStrongOutletPCDSpatial M ν w
    poiseuilleStrongOutletPCD M ν k w =
      k⁻¹ • pressureConvectionDiffusionPreconditioner (poiseuilleFullPCDMass M) F L := by
  intro φ ψ B Mv L F
  have hstep : poiseuilleStrongOutletPCDReaction M ν k w = k • F :=
    poiseuilleStrongOutletPCDReaction_stepScaling M hk ν w
  rw [hstep, Algebra.smul_def] at hF
  have hFu : IsUnit F := isUnit_of_mul_isUnit_right hF
  have hinv : (k • F)⁻¹ = k⁻¹ • F⁻¹ :=
    Matrix.inv_smul' F (Units.mk0 k hk) ((isUnit_iff_isUnit_det _).mp hFu)
  change pressureConvectionDiffusionPreconditioner (poiseuilleFullPCDMass M)
    (poiseuilleStrongOutletPCDReaction M ν k w) L = _
  rw [hstep, pressureConvectionDiffusionPreconditioner, pressureConvectionDiffusionPreconditioner,
    hinv, Matrix.mul_smul, Matrix.smul_mul]

set_option maxHeartbeats 850000 in
-- Use the independently assembled velocity and pressure factors in the same full pressure basis.
open Classical in
/-- **Section 10.3** of [elman2014finite]. For the fitted square Poiseuille
realization of the strong auxiliary outlet condition, the full PCD pressure
action is invertible at sufficiently small step for fixed winds. Its limit
and the exact Oseen Schur limit have the mesh-uniform physical quadratic
comparison. The velocity wind is supplied in the velocity Sobolev space and
the auxiliary wind as a bounded physical field. -/
theorem unsteadyOseenPreconditionerGeometry [Nontrivial I] {ρ : ℝ} (hρ : 1 ≤ ρ)
    (R : PoissonRectangleSideRefinement M) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (E : NavierStokesL4Embedding D) (w : StokesVelocity D) (wp : W) (ν : ℝ) :
    let φ := poiseuilleQ2VelocityBasis M
    let ψ := stokesFittedTaylorHoodFullPressureBasis M
    let B := mixedStokesDivergence D φ ψ
    let Q := unsteadyVelocityMass D φ
    let L := pressureDivergenceLaplacian (diagonal Q.diag) B
    let P := (2 : ℝ)⁻¹ • L
    let C := (2 : ℝ)⁻¹ • pressureDivergenceLaplacian Q B
    P.PosDef ∧ (∀ᶠ k in 𝓝 (0 : ℝ), IsUnit (poiseuilleStrongOutletPCD M ν k wp)) ∧
      Tendsto (fun k => poiseuilleStrongOutletPCD M ν k wp) (𝓝 0) (𝓝 P) ∧
      Tendsto (unsteadyOseenSchur Q (mixedStokesStiffness D φ)
        (vectorConvectionMatrix D E φ w) B ν) (𝓝 0) (𝓝 C) ∧
      ∀ q : M.Vertex → ℝ, (16 / 25) * (q ⬝ᵥ (P *ᵥ q)) ≤ q ⬝ᵥ (C *ᵥ q) ∧
        q ⬝ᵥ (C *ᵥ q) ≤ 4 * (q ⬝ᵥ (P *ᵥ q)) := by
  intro φ ψ B Q L P C
  have hbase := poiseuilleFullPCD_smallStep_schur M hρ R ha E w 0 ν 0
  obtain ⟨hP, _, hlim, hbounds⟩ := hbase
  have hL : IsUnit L := by
    have hu : IsUnit ((2 : ℝ)⁻¹ • L) := hP.isUnit
    rw [Algebra.smul_def] at hu
    exact isUnit_of_mul_isUnit_right hu
  have hMp : (poiseuilleFullPCDMass M).PosDef := poissonMassMatrix_posDef (poissonQ1MassBasis M)
  have hpos : ∀ᶠ k in 𝓝 (0 : ℝ), 0 < 2 + k * ν := by
    apply (isOpen_lt continuous_const (continuous_const.add
      (continuous_id.mul continuous_const))).mem_nhds
    norm_num
  refine ⟨hP, ?_, small_step_pcd_schur _ _ _ hMp.isUnit
    (poiseuilleStrongOutletPCDReaction_tendsto M ν wp), hlim, hbounds⟩
  filter_upwards [poiseuillePCDReactionMatrix_eventually_isUnit M ν wp, hpos] with k hf ho
  have hF := poiseuilleStrongOutletPCDReaction_isUnit M ν k wp hf ho
  exact (hMp.isUnit.mul (isUnit_nonsing_inv_iff.mpr hF)).mul hL

open Classical in
/-- On the fitted Poiseuille square the full pressure PCD action is invertible
under the viscosity-relative time-step bound for the auxiliary wind. This
condition is independent of the mesh. -/
theorem poiseuilleStrongOutletPCD_isUnit_of_boundedWind [Nontrivial I]
    {ρ : ℝ} (hρ : 1 ≤ ρ) (R : PoissonRectangleSideRefinement M)
    (ha : ∀ i, (M.cells i).aspect ≤ ρ) (E : NavierStokesL4Embedding D)
    (w : StokesVelocity D) (wp : W) {ν k : ℝ} (hν : 0 < ν) (hk : 0 ≤ k)
    (hw : k * ‖wp‖ ^ 2 < 8 * ν) : IsUnit (poiseuilleStrongOutletPCD M ν k wp) := by
  let φ := poiseuilleQ2VelocityBasis M
  let ψ := stokesFittedTaylorHoodFullPressureBasis M
  have hL := (poiseuilleOutlet_unsteadyOseen_geometry hρ M R ha φ ψ E w ν).2.1
  have hMp : (poiseuilleFullPCDMass M).PosDef := poissonMassMatrix_posDef (poissonQ1MassBasis M)
  have hf := poiseuillePCDReactionMatrix_isUnit_of_boundedWind M wp hν hk hw
  have ho : 0 < 2 + k * ν := by positivity
  have hF := poiseuilleStrongOutletPCDReaction_isUnit M ν k wp hf ho
  exact (hMp.isUnit.mul (isUnit_nonsing_inv_iff.mpr hF)).mul hL.isUnit

end
end ElmanSilvesterWathen.Chapter10
