/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PoiseuilleOutletSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedTaylorHoodUngauged
import NumlibSurface.ElmanSilvesterWathen.Chapter10.RectangularQ2VelocityMass

/-! # The unsteady Oseen matrix with a fitted open outlet -/

namespace ElmanSilvesterWathen.Chapter10

open Chapter01 Chapter03 Chapter08 Chapter09 Filter Matrix Module
open scoped Topology
open scoped Matrix

noncomputable section

/-- For a fixed frozen wind, the linearized trapezoidal matrix is invertible
for sufficiently small steps whenever the mass is positive definite and the
transpose divergence is injective. -/
theorem unsteadyOseen_eventually_isUnit
    {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
    {M : Matrix v v ℝ} (A N : Matrix v v ℝ) (B : Matrix p v ℝ) (ν : ℝ)
    (hM : M.PosDef) (hB : Function.Injective Bᵀ.mulVec) :
    ∃ ε > 0, ∀ k : ℝ, |k| < ε → IsUnit (unsteadyOseenMatrix M A N B ν k) := by
  have hzero : IsUnit (unsteadyOseenMatrix M A N B ν 0) := by
    refine unsteady_oseen_nonsingular M A N B ν 0 hB (fun x _ hx => ?_)
    have hpos : 0 < x ⬝ᵥ (M *ᵥ x) := by simpa using hM.dotProduct_mulVec_pos hx
    simpa [equation_10_40, smul_mulVec, dotProduct_smul] using
      mul_pos (by norm_num : (0 : ℝ) < 2) hpos
  have hF : Continuous fun k : ℝ => unsteadyOseenMatrix M A N B ν k := by
    apply continuous_matrix
    intro i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [unsteadyOseenMatrix, navierStokesSystemMatrix,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
    · simp only [equation_10_40]
      fun_prop
    all_goals exact continuous_const
  have hd : Continuous fun k : ℝ => (unsteadyOseenMatrix M A N B ν k).det :=
    hF.matrix_det
  have hopen : IsOpen {k : ℝ | (unsteadyOseenMatrix M A N B ν k).det ≠ 0} :=
    isOpen_ne_fun hd continuous_const
  have hmem : 0 ∈ {k : ℝ | (unsteadyOseenMatrix M A N B ν k).det ≠ 0} :=
    isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hzero)
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
  refine ⟨ε, hε, fun k hk => (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (he ?_))⟩
  simpa [Real.dist_eq] using hk

local notation "D" => squareStokesDomain
local notation "T" => squareStokesTraceFamily
local notation "Γ" => poiseuilleOutletᶜ

set_option maxHeartbeats 2500000 in
-- The pressure and velocity bases refer to different physical Sobolev spaces.
/-- **Section 10.3** of [elman2014finite]. For the fitted square Poiseuille
inlet and outlet, the full continuous bilinear pressure has injective
transpose divergence, and the diagonal-mass pressure Laplacian is positive
definite. For a fixed physical wind, the linearized trapezoidal step is
invertible at sufficiently small step size. -/
theorem poiseuilleOutlet_unsteadyOseen_geometry {ρ : ℝ} (hρ : 1 ≤ ρ)
    {I v p : Type*} [Finite I] [Nontrivial I]
    [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
    (M : PoissonRectangleQ1Mesh D I) (R : PoissonRectangleSideRefinement M)
    (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (φ : Basis v ℝ (stokesRectangleQ2MixedTestSpace M T Γ))
    (ψ : Basis p ℝ (stokesRectangleQ1PressureSpace M))
    (E : NavierStokesL4Embedding D) (w : StokesVelocity D) (ν : ℝ) :
    let B := mixedStokesDivergence D φ ψ
    let Q := unsteadyVelocityMass D φ
    Function.Injective Bᵀ.mulVec ∧
      (Chapter09.pressureDivergenceLaplacian (diagonal Q.diag) B).PosDef ∧
      ∃ ε > 0, ∀ k : ℝ, |k| < ε →
        IsUnit (unsteadyOseenMatrix Q (mixedStokesStiffness D φ)
          (vectorConvectionMatrix D E φ w) B ν k) := by
  let : Fintype I := Fintype.ofFinite I
  let B := mixedStokesDivergence D φ ψ
  let A := mixedStokesStiffness D φ
  let Q := unsteadyVelocityMass D φ
  let S := Chapter04.stokesPressureSchur A B 0
  obtain ⟨β, hβ, hf⟩ := poiseuilleOutletQ2Q1_uniform_schur hρ
  have hS : S.PosDef := (hf M R ha φ ψ).2.2.1
  have hB : Function.Injective Bᵀ.mulVec := by
    intro x y hxy
    apply hS.mulVec_injective
    simp only [S, Chapter04.stokesPressureSchur, add_zero, ← mulVec_mulVec]
    exact congrArg (fun q => B *ᵥ (A⁻¹ *ᵥ q)) hxy
  have hQ : Q.PosDef := unsteadyVelocityMass_posDef D φ
  exact ⟨hB, unsteady_ap_posDef (unsteadyMassDiagonal_posDef hQ) B hB,
    unsteadyOseen_eventually_isUnit A (vectorConvectionMatrix D E φ w) B ν hQ hB⟩

attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype
attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

set_option maxHeartbeats 2500000 in
-- The velocity basis uses free physical biquadratic nodes in both components.
open scoped Classical in
/-- **Section 10.3** of [elman2014finite]. In the physical Poiseuille nodal
bases, the diagonal-mass pressure Laplacian is positive definite. The
exact fixed-wind small-step Schur limit lies between $16/25$ and $4$
times half that model in quadratic form, uniformly in the mesh. -/
theorem poiseuilleOutlet_unsteadyOseen_smallStep_schur {ρ : ℝ} (hρ : 1 ≤ ρ)
    {I : Type*} [Fintype I] [Nontrivial I] (M : PoissonRectangleQ1Mesh D I)
    (R : PoissonRectangleSideRefinement M) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (E : NavierStokesL4Embedding D) (w : StokesVelocity D) (ν : ℝ) :
    let φ := poiseuilleQ2VelocityBasis M
    let ψ := Chapter04.stokesFittedTaylorHoodFullPressureBasis M
    let B := mixedStokesDivergence D φ ψ
    let Q := unsteadyVelocityMass D φ
    let A := mixedStokesStiffness D φ
    let N := vectorConvectionMatrix D E φ w
    let L := pressureDivergenceLaplacian (diagonal Q.diag) B
    let C := (2 : ℝ)⁻¹ • pressureDivergenceLaplacian Q B
    L.PosDef ∧
      (∃ ε > 0, ∀ k : ℝ, |k| < ε →
        Function.Injective (unsteadyOseenMatrix Q A N B ν k).mulVec) ∧
      Tendsto (unsteadyOseenSchur Q A N B ν) (𝓝 0) (𝓝 C) ∧
      ∀ q : M.Vertex → ℝ, (16 / 25) * ((q ⬝ᵥ (L *ᵥ q)) / 2) ≤ q ⬝ᵥ (C *ᵥ q) ∧
        q ⬝ᵥ (C *ᵥ q) ≤ 4 * ((q ⬝ᵥ (L *ᵥ q)) / 2) := by
  intro φ ψ B Q A N L C
  obtain ⟨_, hLp, hinv⟩ := poiseuilleOutlet_unsteadyOseen_geometry hρ M R ha φ ψ E w ν
  have hQ : Q.PosDef := unsteadyVelocityMass_posDef D φ
  have hT := unsteadyMassDiagonal_posDef hQ
  obtain ⟨ε, hε, hinv⟩ := hinv
  refine ⟨hLp, ⟨ε, hε, fun k hk => ?_⟩,
    small_step_oseen_schur Q A N B ν hQ.isUnit, fun q => ?_⟩
  · exact @Matrix.mulVec_injective_of_isUnit _ ℝ _ _
      (fun a b => instDecidableEqSum a b) _ (hinv k hk)
  · have hcomp := unsteadyPressureGram_massComparison hQ hT B
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 25 / 16)
      (poiseuilleQ2VelocityMass_diagonalBounds M) q
    simp only [show (25 / 16 : ℝ)⁻¹ = 16 / 25 by norm_num,
      show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hcomp
    change _ ≤ q ⬝ᵥ (C *ᵥ q) ∧ q ⬝ᵥ (C *ᵥ q) ≤ _
    simp only [C, smul_mulVec, dotProduct_smul, smul_eq_mul]
    constructor
    · convert mul_le_mul_of_nonneg_left hcomp.1 (by norm_num : 0 ≤ (2 : ℝ)⁻¹) using 1
      ring
    · convert mul_le_mul_of_nonneg_left hcomp.2 (by norm_num : 0 ≤ (2 : ℝ)⁻¹) using 1
      ring

end
end ElmanSilvesterWathen.Chapter10
