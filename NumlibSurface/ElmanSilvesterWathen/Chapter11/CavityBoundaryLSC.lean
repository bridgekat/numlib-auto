/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.BoundaryAdjustedLSC
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityNodalLSC

/-!
# Boundary-adjusted LSC in the nodal rectangular cavity

A free physical velocity node is connected to a wall when an incident
rectangle has a whole side on that wall. The tangential component
receives the weight in (9.46). The resulting pressure stage uses the
weighted left factor, the mixed middle factor, and the unweighted
right factor in (9.47).

## Deviations from the source

* **Sections 9.2.4 and 11.3** (reading). The results use the grid-aligned
  physical nodal discretization and the exact velocity, heat and buoyancy
  factors. The general invertibility estimate uses an explicit restriction
  on the change from unit weights.
-/

open Matrix MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter04 Chapter08 Chapter09 Chapter10

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "V" => FlowSpace 2
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)
local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

section Walls

variable {L H : ℝ} {I : Type*} (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I)

/-- A closed cell has a whole side on the given wall when its extremal
coordinate in that direction is the physical wall coordinate. -/
def cavityQ2CellAtWall (L H : ℝ) (K : PoissonRectangle) : CavityWall → Prop
  | .left => K.coordLower 0 = 0
  | .right => K.coordUpper 0 = L
  | .bottom => K.coordLower 1 = 0
  | .top => K.coordUpper 1 = H

/-- The supporting coordinate line of the given physical wall. -/
def cavityQ2WallLine (L H : ℝ) : CavityWall → Set V
  | .left => {x | x 0 = 0}
  | .right => {x | x 0 = L}
  | .bottom => {x | x 1 = 0}
  | .top => {x | x 1 = H}

/-- For a fitted physical cell, touching the wall's supporting coordinate
line is equivalent to having its corresponding whole side on the wall. -/
theorem cavityQ2CellAtWall_iff_meets_wallLine (hL : 0 < L) (hH : 0 < H)
    (e : I) (w : CavityWall) :
    cavityQ2CellAtWall L H (M.cells e) w ↔
      ∃ x ∈ closure ((M.cells e).cell : Set V), x ∈ cavityQ2WallLine L H w := by
  let K := M.cells e
  let a : V := WithLp.toLp 2 K.coordLower
  let b : V := WithLp.toLp 2 K.coordUpper
  have ha : a ∈ closure (K.cell : Set V) :=
    (K.mem_closure_cell_iff_coords a).mpr fun i => ⟨le_rfl, (K.coordLower_lt_upper i).le⟩
  have hb : b ∈ closure (K.cell : Set V) :=
    (K.mem_closure_cell_iff_coords b).mpr fun i => ⟨(K.coordLower_lt_upper i).le, le_rfl⟩
  have haG := closure_mono (M.cell_le e) ha
  have hbG := closure_mono (M.cell_le e) hb
  rw [closure_rectangularCavity hL hH] at haG hbG
  change a 0 ∈ Icc 0 L ∧ a 1 ∈ Icc 0 H at haG
  change b 0 ∈ Icc 0 L ∧ b 1 ∈ Icc 0 H at hbG
  constructor
  · intro hw
    cases w
    · exact ⟨a, ha, hw⟩
    · exact ⟨b, hb, hw⟩
    · exact ⟨a, ha, hw⟩
    · exact ⟨b, hb, hw⟩
  · rintro ⟨x, hx, hl⟩
    have h := (K.mem_closure_cell_iff_coords x).mp hx
    cases w
    · change x 0 = 0 at hl
      exact le_antisymm ((h 0).1.trans_eq hl) haG.1.1
    · change x 0 = L at hl
      exact le_antisymm hbG.1.2 (hl.symm.le.trans (h 0).2)
    · change x 1 = 0 at hl
      exact le_antisymm ((h 1).1.trans_eq hl) haG.2.1
    · change x 1 = H at hl
      exact le_antisymm hbG.2.2 (hl.symm.le.trans (h 1).2)

/-- The free node is connected to the wall through a cell in its physical
tensor incidence. This test applies to interior nodes of a wall cell too. -/
def cavityQ2NodeConnectedToWall (i : CavityQ2FreeNode M) (w : CavityWall) : Prop :=
  ∃ e j, (M.cells e).tensorNode G₂ j = i.val.val ∧ cavityQ2CellAtWall L H (M.cells e) w

/-- The grid-aligned rule in (9.46) tags a component if its direction is
tangential to any wall connected to the physical node. -/
def cavityQ2BoundaryTangential (i : CavityQ2FreeNode M × Fin 2) : Bool := by
  classical
  exact decide (if i.2 = 0 then
    cavityQ2NodeConnectedToWall M i.1 .bottom ∨ cavityQ2NodeConnectedToWall M i.1 .top
    else cavityQ2NodeConnectedToWall M i.1 .left ∨ cavityQ2NodeConnectedToWall M i.1 .right)

/-- The horizontal component receives the small weight near horizontal walls. -/
theorem cavityQ2BoundaryTangential_horizontal_iff (i : CavityQ2FreeNode M) :
    cavityQ2BoundaryTangential M (i, 0) = true ↔
      cavityQ2NodeConnectedToWall M i .bottom ∨ cavityQ2NodeConnectedToWall M i .top := by
  classical
  simp [cavityQ2BoundaryTangential]

/-- The vertical component receives the small weight near vertical walls. -/
theorem cavityQ2BoundaryTangential_vertical_iff (i : CavityQ2FreeNode M) :
    cavityQ2BoundaryTangential M (i, 1) = true ↔
      cavityQ2NodeConnectedToWall M i .left ∨ cavityQ2NodeConnectedToWall M i .right := by
  classical
  simp [cavityQ2BoundaryTangential]

end Walls

private theorem cavityBoundaryLSC_bounded (L H : ℝ) :
    Bornology.IsBounded (rectangularCavity L H : Set V) :=
  (rectangularCavityBoundaryData
    (lt_max_of_lt_right zero_lt_one : 0 < max L 1)
    (lt_max_of_lt_right zero_lt_one : 0 < max H 1)).isBounded.subset
    (fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans_le (le_max_left _ _)⟩,
      ⟨hx.2.1, hx.2.2.trans_le (le_max_left _ _)⟩⟩)

local instance cavityBoundaryLSCMeasureFinite {L H : ℝ} :
    IsFiniteMeasure (volume.restrict (rectangularCavity L H : Set V)) :=
  isFiniteMeasure_restrict.mpr (cavityBoundaryLSC_bounded L H).measure_lt_top.ne

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype cavityQ2FreeNodeFintype
  cavityQ2FreeNodeDecidableEq

local instance cavityBoundaryLSCVertexDecidableEq {L H : ℝ} {I : Type*}
    (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I) : DecidableEq M.Vertex :=
  Classical.decEq _

section Assembled

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
local notation "G" => rectangularCavity L H
local notation "BD" => rectangularCavityBoundaryData hL hH

variable {I : Type} [Finite I] (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I)
  (R : PoissonRectangleSideRefinement M) (heating : CavityHeating) (anchor : M.Vertex)

local notation "Xh" => stokesRectangleQ2VelocitySpace M
local notation "Sh" => cavityFittedTemperatureSpace M hL hH heating
local notation "φ" => cavityQ2NodalVelocityBasis hL hH M R
local notation "ψ" => stokesFittedTaylorHoodPressureBasis M anchor
local notation "χ" => cavityFittedTemperatureBasis M hL hH heating
local notation "E" => cavityL4Embedding hL hH
local notation "υ" => CavityQ2FreeNode M × Fin 2
local notation "p" => {v : M.Vertex // v ≠ anchor}
local notation "τ" => Fin (finrank ℝ Sh)
local notation "B" => mixedStokesDivergence G φ ψ
local notation "T" => cavityQ2NodalLSCWeight hL hH M R

/-- The practical residual metric in (9.46) uses exactly the physical nodal
mass diagonal and the classified tangential components. -/
def cavityQ2BoundaryLSCWeight (ε : ℝ) : Matrix υ υ ℝ :=
  leastSquaresCommutatorBoundaryWeight T (cavityQ2BoundaryTangential M) ε

/-- The pressure operator in (9.47) on the actual cavity mean-zero gauge. -/
def cavityQ2BoundaryLSCPressureBlock (D : BoussinesqStepData (rectangularCavity L H))
    (ε : ℝ) : Matrix p p ℝ :=
  boundaryAdjustedLeastSquaresCommutator T (boussinesqVelocityMatrix E D Xh φ)
    (cavityQ2BoundaryLSCWeight hL hH M R ε) B

/-- The assembled triangular cavity factor with the boundary-adjusted
pressure operator and exact momentum, heat and buoyancy blocks. -/
def cavityQ2BoundaryLSCPreconditioner (D : BoussinesqStepData (rectangularCavity L H))
    (ε : ℝ) : Matrix ((υ ⊕ p) ⊕ τ) ((υ ⊕ p) ⊕ τ) ℝ :=
  boussinesqTriangularApproximation (boussinesqVelocityMatrix E D Xh φ) B
    ((D.step / 2) • equation_11_29 Xh Sh φ χ D) (boussinesqTemperatureMatrix E D Sh χ)
    (cavityQ2BoundaryLSCPressureBlock hL hH M R anchor D ε)

/-- For the classified cavity weights the weighted pressure Laplacian
lies between the nodal pressure Laplacian and its $\varepsilon$ scaling. -/
theorem cavityQ2BoundaryLSC_laplacian_comparison {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (q : p → ℝ) :
    let G₀ := pressureDivergenceLaplacian T B
    let Gε := B * cavityQ2BoundaryLSCWeight hL hH M R ε * Bᵀ
    ε * energy G₀ q ≤ energy Gε q ∧ energy Gε q ≤ energy G₀ q :=
  boundaryAdjustedLSC_laplacian_comparison (unsteadyVelocityMass G φ).diag
    (fun i => (unsteadyVelocityMass_posDef G φ).diag_pos (i := i))
    (cavityQ2BoundaryTangential M) hε hε₁ B q

variable [Nontrivial I]

/-- Every positive boundary weight gives a positive definite weighted
pressure Laplacian on the physical fitted gauge. -/
theorem cavityQ2BoundaryLSC_laplacian_posDef {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hshape : ∀ i, (M.cells i).aspect ≤ ρ) {ε : ℝ} (hε : 0 < ε) :
    (B * cavityQ2BoundaryLSCWeight hL hH M R ε * Bᵀ).PosDef :=
  boundaryAdjustedLSC_laplacian_posDef (unsteadyVelocityMass G φ).diag
    (fun i => (unsteadyVelocityMass_posDef G φ).diag_pos (i := i))
    (cavityQ2BoundaryTangential M) hε B
    (cavityQ2NodalDivergence_transpose_injective hL hH M R anchor hρ hshape)

omit [Nontrivial I] in
private theorem cavityBoundaryLSC_momentum_pos
    (D : BoussinesqStepData (rectangularCavity L H)) (W : EnclosedPCDWind BD)
    (hw : ∀ i, fn (D.wind i) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x i)
    (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) (x : υ → ℝ) (hx : x ≠ 0) :
    0 < energy (boussinesqVelocityMatrix E D Xh φ) x :=
  boussinesqVelocityMatrix_quadratic_pos_of_convection_self_eq_zero φ E D hk hν
    (fun u => boussinesqVelocityConvection_enclosed_self E D.wind W
      (rectangularCavity_traceFamily hL hH) (rectangularCavity_hasSmoothDensity hL hH) hw u) hx

set_option synthInstance.maxHeartbeats 300000 in
-- The physical cavity factors carry three distinct coefficient types.
set_option maxHeartbeats 3500000 in
-- Apply the practical residual metric before proving invertibility of the full blocks.
/-- The boundary-adjusted cavity factors are invertible when the
weight change times the nodal momentum continuity bound is below
its mass accretivity. The stiffness bound is in the actual diagonal
velocity mass metric. -/
theorem cavityQ2BoundaryLSC_factors_of_small_weight_change
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (D : BoussinesqStepData (rectangularCavity L H)) (W : EnclosedPCDWind BD)
    (hw : ∀ i, fn (D.wind i) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x i)
    (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) (hεt : 0 ≤ D.diffusivity)
    {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hstiff : ∀ x, energy (mixedStokesStiffness G φ) x ≤ a * energy T x)
    (hsmall : (1 - ε) * (25 / 8 +
      D.step * (D.viscosity * a + ‖W.toLp‖ * (√a * √(25 / 16)))) < 1 / 2) :
    let F := boussinesqVelocityMatrix E D Xh φ
    let Wε := cavityQ2BoundaryLSCWeight hL hH M R ε
    (B * Wε * Bᵀ).PosDef ∧ (B * T⁻¹ * F * Wε * Bᵀ).hermitianPart.PosDef ∧
      IsUnit (cavityQ2BoundaryLSCPressureBlock hL hH M R anchor D ε) ∧
      IsUnit (cavityQ2BoundaryLSCPreconditioner hL hH M R heating anchor D ε) := by
  intro F Wε
  let t := (unsteadyVelocityMass G φ).diag
  let tr := rectangularCavity_traceFamily hL hH
  have hd := rectangularCavity_hasSmoothDensity hL hH
  have ht (i : υ) : 0 < t i := (unsteadyVelocityMass_posDef G φ).diag_pos (i := i)
  have hT : (diagonal t).PosDef := posDef_diagonal_iff.mpr ht
  have hA : (mixedStokesStiffness G φ).PosDef :=
    stokesMatrixForms_velocity_posDef_of_zeroTrace G (cavityBoundaryLSC_bounded L H) φ ψ 0
      (fun u i => (u.property i).2)
  have hm := cavityQ2NodalVelocityMass_diagonalBounds hL hH M R
  obtain ⟨hcoer, hcont⟩ := boussinesqVelocityMatrix_enclosed_mass_energy φ E D tr hd W hw hT hA
    (m := 1 / 4) (M := 25 / 16) (by norm_num) ha hk hν hm hstiff
  let Λ := 2 * (25 / 16 : ℝ) + D.step * (D.viscosity * a + ‖W.toLp‖ * (√a * √(25 / 16)))
  have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hmargin : (1 - ε) * Λ < 2 * (1 / 4 : ℝ) := by
    simpa only [Λ, show (2 : ℝ) * (25 / 16) = 25 / 8 by norm_num,
      show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] using hsmall
  have hB := cavityQ2NodalDivergence_transpose_injective hL hH M R anchor hρ hshape
  obtain ⟨hG, hC, hP⟩ := boundaryAdjustedLSC_factors_of_small_weight_change t ht
    (cavityQ2BoundaryTangential M) hε hε₁ F B hB hΛ hmargin hcoer hcont
  have hF : IsUnit F := by
    apply isUnit_of_posDef_hermitianPart
    apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos _).mpr
    simpa only [star_trivial, RCLike.re_to_real] using
      cavityBoundaryLSC_momentum_pos hL hH M R D W hw hk hν
  have hHt : IsUnit (boussinesqTemperatureMatrix E D Sh χ) :=
    boussinesqTemperatureMatrix_isUnit Sh χ E D hεt hk (fun x => by
      change 0 ≤ x ⬝ᵥ (Matrix.of (fun i j =>
        boussinesqTemperatureConvection G E D.wind (χ j) (χ i)) *ᵥ x)
      rw [boussinesq_basis_form_pair χ (boussinesqTemperatureConvection G E D.wind) x x,
        boussinesqTemperatureConvection_enclosed_self E D.wind W tr hd hw])
  exact ⟨hG, hC, hP, boussinesqTriangularApproximation_isUnit F B _ _ _ hF hP hHt⟩

omit [Nontrivial I] in
/-- If every fitted component is tagged, all weighted factors use a
common scalar on the inverse velocity mass. -/
theorem cavityQ2BoundaryLSCWeight_eq_smul_of_all_tagged
    (htag : ∀ i : υ, cavityQ2BoundaryTangential M i = true) {ε : ℝ} (hε : 0 ≤ ε) :
    cavityQ2BoundaryLSCWeight hL hH M R ε = ε • T⁻¹ := by
  let t := (unsteadyVelocityMass G φ).diag
  change leastSquaresCommutatorBoundaryWeight (diagonal t)
    (cavityQ2BoundaryTangential M) ε = ε • T⁻¹
  have he : (fun i : υ => if cavityQ2BoundaryTangential M i then ε else 1) = fun _ => ε :=
    funext fun i => by simp only [htag i, ↓reduceIte]
  rw [leastSquaresCommutatorBoundaryWeight_eq_diagonal t _ hε, he, ← smul_one_eq_diagonal,
    Matrix.smul_mul, one_mul]
  rfl

set_option maxHeartbeats 2400000 in
-- The physical nodal compression is formed on the same gauge as the cavity matrix.
/-- When every physical velocity component is tagged and the common
weight is positive, (9.47) reduces exactly to (9.45). -/
theorem cavityQ2BoundaryLSCPreconditioner_eq_unweighted_of_all_tagged
    (htag : ∀ i : υ, cavityQ2BoundaryTangential M i = true)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (D : BoussinesqStepData (rectangularCavity L H)) (W : EnclosedPCDWind BD)
    (hw : ∀ i, fn (D.wind i) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x i)
    (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) {ε : ℝ} (hε : 0 < ε) :
    cavityQ2BoundaryLSCPreconditioner hL hH M R heating anchor D ε =
      cavityQ2NodalLSCPreconditioner hL hH M R heating anchor D := by
  let F := boussinesqVelocityMatrix E D Xh φ
  have hT : (T).PosDef := posDef_diagonal_iff.mpr fun i =>
    (unsteadyVelocityMass_posDef G φ).diag_pos (i := i)
  have hB := cavityQ2NodalDivergence_transpose_injective hL hH M R anchor hρ hshape
  have hC := (leastSquaresCommutator_factors_of_injective hT B hB
    (cavityBoundaryLSC_momentum_pos hL hH M R D W hw hk hν)).2.1
  have he : cavityQ2BoundaryLSCPressureBlock hL hH M R anchor D ε =
      leastSquaresCommutatorPreconditioner T F B := by
    unfold cavityQ2BoundaryLSCPressureBlock
    rw [cavityQ2BoundaryLSCWeight_eq_smul_of_all_tagged hL hH M R htag hε.le,
      boundaryAdjustedLSC_eq_unweighted_of_scalar T F B hε.ne'
        (isUnit_of_posDef_hermitianPart hC)]
  unfold cavityQ2BoundaryLSCPreconditioner cavityQ2NodalLSCPreconditioner
  rw [he]

end Assembled

section Family

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
local notation "G" => rectangularCavity L H
local notation "BD" => rectangularCavityBoundaryData hL hH

set_option synthInstance.maxHeartbeats 300000 in
-- The fitted pressure and velocity dimensions vary over the family.
set_option maxHeartbeats 3200000 in
-- Choose the physical gradient inverse constant before the step and weight.
/-- The physical inverse estimate supplies the stiffness comparison in the
weight-change criterion uniformly along a shape-regular quasi-uniform
cavity family. -/
theorem cavityQ2BoundaryLSC_isUnit_family
    {J : Type*} {K : J → Type} [∀ j, Fintype (K j)] [∀ j, Nontrivial (K j)]
    (N : ∀ j, PoissonRectangleQ1Mesh (rectangularCavity L H) (K j))
    (S : ∀ j, PoissonRectangleSideRefinement (N j))
    (hshape : definition_1_18 (fun j => (N j).cells)) {δ : ℝ} (hδ : 0 < δ)
    (hquasi : ∀ j i, δ * (N j).meshSize ≤ ((N j).cells i).size) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j (heating : CavityHeating) (anchor : (N j).Vertex)
      (D : BoussinesqStepData (rectangularCavity L H)) (W : EnclosedPCDWind BD),
      (∀ i, fn (D.wind i) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x i) →
      0 ≤ D.step → 0 ≤ D.viscosity → 0 ≤ D.diffusivity →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let a := (25 / 16) * (C / (N j).meshSize) ^ 2
      (1 - ε) * (25 / 8 + D.step * (D.viscosity * a + ‖W.toLp‖ * (√a * √(25 / 16)))) < 1 / 2 →
      IsUnit (cavityQ2BoundaryLSCPreconditioner hL hH (N j) (S j) heating anchor D ε) := by
  obtain ⟨C, hC, hinv⟩ := cavityQ2NodalVelocity_inverse_family hL hH N S hshape hδ hquasi
  obtain ⟨ρ₀, hρ₀⟩ := hshape
  let ρ := max 1 ρ₀
  refine ⟨C, hC, fun j heating anchor D W hw hk hν hεt ε hε hε₁ => ?_⟩
  intro a hsmall
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  exact (cavityQ2BoundaryLSC_factors_of_small_weight_change hL hH (N j) (S j) heating anchor
    (show 1 ≤ ρ from le_max_left _ _) (fun i => (hρ₀ j i).2.trans (le_max_right _ _))
    D W hw hk hν hεt ha hε hε₁ (fun x => (hinv j x).2) hsmall).2.2.2

end Family

section TwoSquares

local notation "G" => rectangularCavity 2 1
local notation "M" => cavityTwoSquareMesh
local notation "R" => cavityTwoSquareRefinement
local notation "a₀" => cavityTwoSquarePressureAnchor
private theorem twoSquareBoundary_width_pos : (0 : ℝ) < 2 := by norm_num
local notation "hL" => twoSquareBoundary_width_pos
local notation "hH" => (zero_lt_one : (0 : ℝ) < 1)
local notation "BD" => rectangularCavityBoundaryData hL hH
local notation "φ" => cavityQ2NodalVelocityBasis hL hH M R
local notation "ψ" => stokesFittedTaylorHoodPressureBasis M a₀
local notation "B" => mixedStokesDivergence G φ ψ

private theorem cavityTwoSquare_cell_bottom (e : Bool) :
    cavityQ2CellAtWall 2 1 ((M).cells e) .bottom := by
  change planeVector (if e then 3 / 2 else 1 / 2) (1 / 2) 1 - (1 : ℝ) / 2 = 0
  norm_num [planeVector_one_coord]

private theorem cavityTwoSquare_cell_left :
    cavityQ2CellAtWall 2 1 ((M).cells false) .left := by
  change planeVector (1 / 2) (1 / 2) 0 - (1 : ℝ) / 2 = 0
  norm_num [planeVector_zero_coord]

private theorem cavityTwoSquare_cell_right :
    cavityQ2CellAtWall 2 1 ((M).cells true) .right := by
  change planeVector (3 / 2) (1 / 2) 0 + (1 : ℝ) / 2 = 2
  norm_num [planeVector_zero_coord]

/-- On the actual two-square cavity mesh, each free component is tagged.
Every incident square has a horizontal and a vertical exterior side. -/
theorem cavityTwoSquareBoundaryLSC_all_tagged (i : CavityQ2FreeNode M × Fin 2) :
    cavityQ2BoundaryTangential M i = true := by
  rcases i with ⟨i, a⟩
  obtain ⟨⟨e, j⟩, hj⟩ := i.val.property
  fin_cases a
  · apply (cavityQ2BoundaryTangential_horizontal_iff M i).mpr
    exact Or.inl ⟨e, j, hj, cavityTwoSquare_cell_bottom e⟩
  · apply (cavityQ2BoundaryTangential_vertical_iff M i).mpr
    cases e
    · exact Or.inl ⟨false, j, hj, cavityTwoSquare_cell_left⟩
    · exact Or.inr ⟨true, j, hj, cavityTwoSquare_cell_right⟩

private theorem cavityTwoSquareBoundary_pressure_nonempty :
    Nonempty {v : (M).Vertex // v ≠ a₀} := by
  let K := (M).cells false
  let v : (M).Vertex := ⟨K.vertex 1, ⟨(false, 1), rfl⟩⟩
  refine ⟨⟨v, ?_⟩⟩
  intro he
  have he' : K.vertex 1 = K.vertex 0 := congrArg Subtype.val he
  have h : Function.Injective K.vertex := by
    intro i j hij
    change
      K.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex i)) + K.center =
        K.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex j)) + K.center
      at hij
    have hv := K.linearPart.injective (add_right_cancel hij)
    apply (show Function.Injective quadrilateralVertexIndex from by decide)
    funext k
    exact q1Axis_injective (congrArg (fun x : V => x k) hv)
  exact (show (1 : Fin 4) ≠ 0 by decide) (h he')

/-- At zero tangential weight the weighted Laplacian and the mixed middle
factor both vanish on the actual two-square pressure gauge. The weighted
pressure solve is singular. -/
theorem cavityTwoSquareBoundaryLSC_zero_weight_degeneracy
    (D : BoussinesqStepData G) :
    let F := boussinesqVelocityMatrix (cavityL4Embedding hL hH) D
      (stokesRectangleQ2VelocitySpace M) φ
    let T := cavityQ2NodalLSCWeight hL hH M R
    let W := cavityQ2BoundaryLSCWeight hL hH M R 0
    W = 0 ∧ B * W * Bᵀ = 0 ∧ B * T⁻¹ * F * W * Bᵀ = 0 ∧
      ¬ IsUnit (B * W * Bᵀ) := by
  intro F T W
  let := cavityTwoSquareBoundary_pressure_nonempty
  have hW : W = 0 := by
    change cavityQ2BoundaryLSCWeight hL hH M R 0 = 0
    rw [cavityQ2BoundaryLSCWeight_eq_smul_of_all_tagged hL hH M R
      cavityTwoSquareBoundaryLSC_all_tagged (le_refl (0 : ℝ)), zero_smul]
  simp [hW]

/-- A zero tangential weight makes the full two-square triangular
preconditioner singular. Its entire gauged pressure diagonal vanishes. -/
theorem cavityTwoSquareBoundaryLSC_zero_not_isUnit (heating : CavityHeating)
    (D : BoussinesqStepData G) :
    ¬ IsUnit (cavityQ2BoundaryLSCPreconditioner hL hH M R heating a₀ D 0) := by
  let := cavityTwoSquareBoundary_pressure_nonempty
  have hW := (cavityTwoSquareBoundaryLSC_zero_weight_degeneracy D).1
  have hP : cavityQ2BoundaryLSCPressureBlock hL hH M R a₀ D 0 = 0 := by
    unfold cavityQ2BoundaryLSCPressureBlock
    rw [hW]
    simp [boundaryAdjustedLeastSquaresCommutator]
  rw [isUnit_iff_isUnit_det, cavityQ2BoundaryLSCPreconditioner, hP]
  simp [boussinesqTriangularApproximation, det_fromBlocks_zero₂₁]

private theorem cavityTwoSquareBoundary_aspect (i : Bool) : ((M).cells i).aspect ≤ (1 : ℝ) := by
  change max ((1 : ℝ) / 1) (1 / 1) ≤ 1
  norm_num

/-- For each positive weight on the actual two-square mesh, including the
book's IFISS value, the common scalar cancels from the adjusted operator.
The equality transfers the full unweighted right-preconditioned spectrum. -/
theorem cavityTwoSquareBoundaryLSC_spectrum_eq_nodal
    (heating : CavityHeating) (D : BoussinesqStepData G) (W : EnclosedPCDWind BD)
    (hw : ∀ i, fn (D.wind i) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x i)
    (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) {ε : ℝ} (hε : 0 < ε) :
    let K := cavityQ2NodalBoussinesqMatrix hL hH M R heating a₀ D
    spectrum ℂ (complexify (K * (cavityQ2BoundaryLSCPreconditioner hL hH M R heating a₀ D ε)⁻¹)) =
      spectrum ℂ (complexify (K * (cavityQ2NodalLSCPreconditioner hL hH M R heating a₀ D)⁻¹)) := by
  intro K
  rw [cavityQ2BoundaryLSCPreconditioner_eq_unweighted_of_all_tagged hL hH M R heating a₀
    cavityTwoSquareBoundaryLSC_all_tagged le_rfl cavityTwoSquareBoundary_aspect D W hw hk hν hε]

set_option maxHeartbeats 3500000 in
-- Transport the proved nodal annulus through the exact scalar cancellation.
/-- On the actual two-square cavity, the nodal quadratic-step annulus
holds for the boundary-adjusted factor at every positive weight. -/
theorem cavityTwoSquareBoundaryLSC_spectrum_quadraticStep
    {νmax Wmax σ : ℝ} (hνmax : 0 ≤ νmax) (hWmax : 0 ≤ Wmax) (hσ : 0 ≤ σ) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ (heating : CavityHeating) (D : BoussinesqStepData G)
      (W : EnclosedPCDWind BD),
      (∀ i, fn (D.wind i) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x i) →
      0 ≤ D.step → D.step ≤ σ * (M).meshSize ^ 2 →
      0 ≤ D.viscosity → D.viscosity ≤ νmax → 0 ≤ D.diffusivity → ‖W.toLp‖ ≤ Wmax →
      ∀ ε : ℝ, 0 < ε →
      IsUnit (cavityQ2BoundaryLSCPreconditioner hL hH M R heating a₀ D ε) ∧
        ∀ z ∈ spectrum ℂ (complexify (cavityQ2NodalBoussinesqMatrix hL hH M R heating a₀ D *
          (cavityQ2BoundaryLSCPreconditioner hL hH M R heating a₀ D ε)⁻¹)),
          κ⁻¹ ^ 2 ≤ ‖z‖ ∧ ‖z‖ ≤ κ := by
  let N (_ : Unit) := cavityTwoSquareMesh
  let S (_ : Unit) := cavityTwoSquareRefinement
  have hshape : definition_1_18 (fun j => (N j).cells) :=
    ⟨1, fun _ i => ⟨((M).cells i).one_le_aspect, cavityTwoSquareBoundary_aspect i⟩⟩
  have hsize (i : Bool) : ((M).cells i).size = 1 := by
    change max (1 : ℝ) 1 = 1
    exact max_self _
  have hmesh : (M).meshSize = 1 := by
    simp only [PoissonRectangleQ1Mesh.meshSize, hsize, Finset.sup'_const]
  have hquasi (j : Unit) (i : Bool) : 1 * (N j).meshSize ≤ ((N j).cells i).size := by
    change 1 * (M).meshSize ≤ ((M).cells i).size
    rw [hmesh, hsize, one_mul]
  obtain ⟨κ, hκ, hspec⟩ := cavityQ2NodalLSC_spectrum_quadraticStep hL hH N S hshape
    zero_lt_one hquasi hνmax hWmax hσ
  refine ⟨κ, hκ, fun heating D W hw hk hkMesh hν hνb hεt hWb ε hε => ?_⟩
  rw [cavityQ2BoundaryLSCPreconditioner_eq_unweighted_of_all_tagged hL hH M R heating a₀
    cavityTwoSquareBoundaryLSC_all_tagged le_rfl cavityTwoSquareBoundary_aspect D W hw hk hν hε]
  exact hspec () heating a₀ D W hw hk hkMesh hν hνb hεt hWb

end TwoSquares

end

end ElmanSilvesterWathen.Chapter11
