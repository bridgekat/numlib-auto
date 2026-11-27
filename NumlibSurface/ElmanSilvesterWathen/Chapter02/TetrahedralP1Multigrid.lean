/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.TetrahedralP1Refinement
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SpatialGalerkin

/-! # The physical coarse approximation property for tetrahedral P₁ -/

namespace ElmanSilvesterWathen.Chapter02

open Approximation Chapter01 EuclideanSpace Matrix MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped Matrix InnerProductSpace

noncomputable section

universe u

local notation "V" => FlowSpace 3
local notation "H[" Ω "]" => SobolevEuclidean 3 1 2 Ω
local notation "H₀[" Ω "]" => SobolevEuclideanZero 3 1 2 Ω
local notation "N[" M "]" => PoissonTetrahedralMesh.freeNodes M SimplexLagrange.p1Node

variable {Ω : Opens V} {I : ℕ → Type u}

/-- A fitted tetrahedral hierarchy with full homogeneous Dirichlet conditions
on one physical domain. A common inscribed diameter fraction and a common
adjacent level-size ratio control the mass and gradient comparisons. -/
structure TetrahedralP1Hierarchy (Ω : Opens V) (I : ℕ → Type u) where
  /-- The physical tetrahedral partition at each level. -/
  level : ∀ n, PoissonTetrahedralMesh Ω (I n)
  /-- Every fine closed cell lies inside a coarse closed cell. -/
  refines : ∀ n, TetrahedralP1Refines (level (n + 1)) (level n)
  /-- Positive reference mesh sizes for the physical levels. -/
  size : ℕ → ℝ
  /-- One common inscribed-diameter fraction and a diameter cap at each level. -/
  scale : ∃ θ > 0, ∀ n, SpatialMeshScale (level n).partition θ (size n)
  /-- A common ratio bounding the decrease of consecutive level sizes. -/
  coarseRatio : ∃ Λ > 0, ∀ n, size n ≤ Λ * size (n + 1)

variable (R : TetrahedralP1Hierarchy Ω I)
namespace TetrahedralP1Hierarchy

/-- Every physical mesh size in the hierarchy is positive. -/
theorem size_pos (n : ℕ) : 0 < R.size n := by
  obtain ⟨_, _, hscale⟩ := R.scale
  exact (hscale n).positive

variable [∀ n, Finite (I n)] [∀ n, Fintype N[R.level n]] [∀ n, DecidableEq N[R.level n]]

/-- The assembled Dirichlet stiffness at level `n`. -/
abbrev stiffness (n : ℕ) := (R.level n).p1Stiffness

/-- The physical free nodal prolongation between consecutive levels. -/
def prolong (n : ℕ) := tetrahedralP1Prolongation (R.refines n)

theorem coarseMatrix_assembly (n : ℕ) :
    R.stiffness n = poissonCoarseMatrix (R.stiffness (n + 1)) (R.prolong n) :=
  (tetrahedralP1Stiffness_galerkin (R.refines n)).symm

omit [∀ n, DecidableEq N[R.level n]] in
/-- Cubic mass scaling for the physical free coefficient spaces. -/
theorem mass_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n,
      SpatialMassBounds c C (R.size n) (R.level n).p1MassMatrix := by
  obtain ⟨θ, hθ, hsc⟩ := R.scale
  obtain ⟨c, C, hc, hC, hmass⟩ := PoissonTetrahedralMesh.quasiUniformMassBounds_tetrahedralP1.{u} hθ
  refine ⟨c, C, hc, hC, fun n => ?_⟩
  let : Fintype (I n) := Fintype.ofFinite _
  choose z hz using (hsc n).inball
  exact hmass (R.level n) (R.size n) (hsc n).positive z (fun _ => θ * R.size n)
    (fun _ => le_rfl) hz (hsc n).diameter_le

/-- Common Rayleigh bounds of orders three and one for the assembled
physical tetrahedral stiffness. -/
theorem stiffness_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n,
      SpatialStiffnessBounds c C (R.size n) (R.stiffness n) := by
  obtain ⟨r, hr⟩ := (R.level 0).bounded.subset_ball (0 : V)
  let r' := max r 1
  have hr' : 0 ≤ r' := zero_le_one.trans (le_max_right _ _)
  have hΩ : (Ω : Set V) ⊆ Metric.ball 0 r' := hr.trans (Metric.ball_subset_ball (le_max_left _ _))
  obtain ⟨c, C, hc, hC, hm⟩ := R.mass_bounds
  obtain ⟨θ, hθ, hs⟩ := R.scale
  obtain ⟨k, _, hi⟩ := poissonTetrahedralP1Expansion_inverse.{u} hθ
  refine ⟨c / (1 + (2 * r') ^ 2), max (k ^ 2) 1 * C, by positivity,
    mul_pos (zero_lt_one.trans_le (le_max_right _ _)) hC, fun n => ?_⟩
  let M := R.level n
  exact spatialStiffnessBounds_of_inverse M.p1NodalBasis M.p1FreeExpansion
    M.p1NodalBasis_apply hc hC (R.size_pos n) hr' hΩ (hm n) (hi M (hs n))

variable {σD σN : Measure V} {traceD : H[Ω] →L[ℝ] Lp ℝ 2 σD}
  {traceN : H[Ω] →L[ℝ] Lp ℝ 2 σN}

private theorem galerkinGradientEstimate_of_homogeneous {J : Type*} [Finite J]
    {M : PoissonTetrahedralMesh Ω J}
    {K h : ℝ} (htrace : traceD.ker = H₀[Ω]) (hb : PoissonH2GradientBound M.p1NodalSpace (K * h)) :
    poissonGalerkinGradientEstimate traceD traceN (tetrahedralP1EnergySpace M) h K := by
  intro f u uh hex hgal
  have hu : poissonH2InEnergy u ∈ H₀[Ω] :=
    htrace ▸ (mem_poissonEssentialTraceSpaces Ω).1 hex.1
  have hw : Elliptic.IsWeakSolution (Elliptic.dirichletForm Ω) H₀[Ω]
      (poissonH2InEnergy u) f := by
    intro v hv
    have hvt : v ∈ traceD.ker := htrace.symm ▸ hv
    simpa only [poissonWeakLoad_apply, inner_zero_left, add_zero] using hex.2 ⟨v, hvt⟩
  have ha : uh ∈ tetrahedralP1EnergySpace M := by
    simpa only [poissonDiscreteSpaces, mem_ofPred_eq, sub_zero] using hgal.1
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 ha
  let uh₀ : M.p1NodalSpace := ⟨v, hv⟩
  refine hb f u uh₀ hu hw (fun z => ?_)
  have hz : z.val.val ∈ tetrahedralP1EnergySpace M :=
    Submodule.mem_map.2 ⟨z.val, z.property, rfl⟩
  change Elliptic.dirichletForm Ω (H₀[Ω].subtype v) z.val.val = Elliptic.load Ω f z.val.val
  simpa only [poissonLoad, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    inner_zero_left, add_zero] using hgal.2 z.val.val hz

omit [∀ n, Fintype N[R.level n]] [∀ n, DecidableEq N[R.level n]] in
/-- One first-order weak Galerkin gradient constant works for all physical
levels of a fixed regular open Sobolev extension domain. -/
theorem galerkinGradientEstimate
    (hΩ : interior (closure (Ω : Set V)) = Ω) (hExt : IsSobolevExtensionDomainAll 3 Ω)
    (htrace : traceD.ker = H₀[Ω]) :
    ∃ K ≥ 0, ∀ n, poissonGalerkinGradientEstimate traceD traceN
      (tetrahedralP1EnergySpace (R.level n)) (R.size n) K := by
  obtain ⟨θ, hθ, hs⟩ := R.scale
  obtain ⟨K, hK, hT, _⟩ := poissonGalerkinGradientEstimate_threeDimensional_uniform.{u} hΩ hExt hθ
  refine ⟨K, hK, fun n => ?_⟩
  let : Fintype (I n) := Fintype.ofFinite _
  exact galerkinGradientEstimate_of_homogeneous htrace (hT (R.level n) (hs n))

set_option maxHeartbeats 3000000 in
-- Match the independently indexed tetrahedral grids in the physical Galerkin estimate.
/-- **Equation (2.58)** of [elman2014finite] on the actual weak tetrahedral
P₁ hierarchy, with the square root of the fine physical mesh size as the scale. -/
theorem approximation
    (hΩ : interior (closure (Ω : Set V)) = Ω) (hExt : IsSobolevExtensionDomainAll 3 Ω)
    (htrace : traceD.ker = H₀[Ω]) (hreg : definition_1_9 traceD traceN) :
    ∃ C ≥ 0, poissonApproximationProperty (fun n => R.stiffness (n + 1)) R.prolong
      (fun n => Real.sqrt (R.size (n + 1))) C := by
  obtain ⟨K, hK, hg⟩ := R.galerkinGradientEstimate (traceN := traceN) hΩ hExt htrace
  obtain ⟨CΩ, hCΩ, hsol⟩ := hreg
  obtain ⟨Λ, hΛ, hratio⟩ := R.coarseRatio
  obtain ⟨a, _, ha, _, hmass⟩ := R.mass_bounds
  obtain ⟨_, _, _, _, hA⟩ := R.stiffness_bounds
  let h (n : ℕ) := (1 + Λ) * R.size (n + 1)
  have hΛ' : 0 < 1 + Λ := by positivity
  have hh (n : ℕ) : 0 < h n := mul_pos hΛ' (R.size_pos (n + 1))
  have hF (n : ℕ) : R.size (n + 1) ≤ h n := by
    dsimp [h]
    nlinarith [R.size_pos (n + 1)]
  have hC (n : ℕ) : R.size n ≤ 2 * h n := by
    have hr := hratio n
    have hs := R.size_pos (n + 1)
    dsimp [h]
    nlinarith
  let c := a / (1 + Λ) ^ 3
  have hc : 0 < c := div_pos ha (pow_pos hΛ' _)
  have hm (n : ℕ) (x : N[R.level (n + 1)] → ℝ) :
      c * (h n) ^ 3 * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ N[R.level (n + 1)])‖ ^ 2 ≤
        x ⬝ᵥ (poissonMassMatrix (tetrahedralP1EnergyBasis (R.level (n + 1))) *ᵥ x) := by
    have he : c * h n ^ 3 = a * R.size (n + 1) ^ 3 := by
      dsimp [c, h]
      field_simp [hΛ'.ne']
    rw [he]
    simpa only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, WithLp.ofLp_toLp, PoissonTetrahedralMesh.p1MassMatrix,
      poissonHomogeneousMassMatrix, tetrahedralP1EnergyBasis] using (hmass (n + 1) x).1
  have ha' := poissonApproximationProperty_threeDimensional
    (fun n => tetrahedralP1EnergyBasis (R.level (n + 1)))
    (fun n => tetrahedralP1EnergyBasis (R.level n))
    (fun n => tetrahedralP1EnergySpace_le (R.refines n))
    traceD traceN h hh hc hK hCΩ (fun n => (hA (n + 1)).posDef) hsol
    (fun n f u uh hu he => (hg (n + 1) f u uh hu he).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF n) hK) (norm_nonneg _))
    (fun n f u uh hu he => (hg n f u uh hu he).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC n) hK) (norm_nonneg _))
    rfl hm
  let C := 3 * K * CΩ / Real.sqrt c
  have hC₀ : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC₀, fun n y => (ha' n y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hC₀ (Real.sqrt_pos.mpr (R.size_pos (n + 1)))
      (Real.sqrt_le_sqrt (hF n))) (norm_nonneg _)

end TetrahedralP1Hierarchy
end
end ElmanSilvesterWathen.Chapter02
