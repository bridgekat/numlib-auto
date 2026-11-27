/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.RectangularQ1Refinement
import NumlibSurface.ElmanSilvesterWathen.Chapter02.PlanarP1Jacobi
import NumlibSurface.ElmanSilvesterWathen.Chapter02.GalerkinSymmetricSmoothing
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleNodalEnergy

/-! # Geometric point-Jacobi multigrid on nested fitted rectangular Q₁ meshes -/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 EuclideanSpace Matrix MeasureTheory Multigrid Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "L" => Matrix.toEuclideanLin

universe u

variable {Ω : Opens V} {I : ℕ → Type u}
attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- A nested sequence of edge-to-edge fitted rectangular meshes.
Quasi-uniformity is imposed separately on each level, with common constants. -/
structure PoissonQ1NestedHierarchy (Ω : Opens V) (traceSpace : Submodule ℝ H[Ω])
    (I : ℕ → Type u) [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)] where
  /-- The physical mesh and its selected essential boundary sides. -/
  level : ∀ n, PoissonQ1MeshData Ω (I n)
  /-- The closed fine cells are contained in closed coarse cells. -/
  nested : ∀ n (i : I (n + 1)), ∃ j : I n,
    closure (((level (n + 1)).mesh.cells i).cell : Set V) ⊆
      closure (((level n).mesh.cells j).cell : Set V)
  /-- A fixed homogeneous weak essential condition. -/
  trace_ker : ∀ n, (level n).traceD.ker = traceSpace
  /-- One common upper bound on the physical cell aspect ratios. -/
  shapeRegular : definition_1_18 (fun n => (level n).mesh.cells)
  /-- Each cell size is comparable to the largest edge on its own level. -/
  quasiUniform : ∃ ρ > 0, ∀ n i, ρ * (level n).mesh.meshSize ≤ ((level n).mesh.cells i).size
  /-- One common bound on the decrease of mesh sizes between adjacent levels. -/
  coarseRatio : ∃ Λ > 0, ∀ n, (level n).mesh.meshSize ≤ Λ * (level (n + 1)).mesh.meshSize

variable [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
variable {σD σN : Measure V} {traceD : H[Ω] →L[ℝ] Lp ℝ 2 σD}
  {traceN : H[Ω] →L[ℝ] Lp ℝ 2 σN}

namespace PoissonQ1NestedHierarchy

variable {S : Submodule ℝ H[Ω]} (R : PoissonQ1NestedHierarchy Ω S I)

/-- Each adjacent pair is a geometric refinement with the same weak boundary data. -/
theorem refines (n : ℕ) : (R.level (n + 1)).Refines (R.level n) :=
  ⟨R.nested n, (R.trace_ker n).trans (R.trace_ker (n + 1)).symm⟩

/-- The actual free nodal stiffness of the physical level. -/
abbrev stiffness (n : ℕ) := (R.level n).stiffness

/-- The physical coarse nodal functions evaluated at the fine vertices. -/
def prolong (n : ℕ) := poissonQ1Prolongation (R.refines n)

theorem coarseMatrix_assembly (n : ℕ) :
    R.stiffness n = poissonCoarseMatrix (R.stiffness (n + 1)) (R.prolong n) :=
  (poissonQ1CoarseMatrix_assembly (R.refines n)).symm

private theorem freeMass_bounds :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n (x : (R.level n).FreeNode → ℝ),
      a * (R.level n).mesh.meshSize ^ 2 * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (poissonMassMatrix (R.level n).freeNodalBasis *ᵥ x) ∧
      x ⬝ᵥ (poissonMassMatrix (R.level n).freeNodalBasis *ᵥ x) ≤
        b * (R.level n).mesh.meshSize ^ 2 * (x ⬝ᵥ x) := by
  obtain ⟨ρ, hρ, hsize⟩ := R.quasiUniform
  obtain ⟨a, b, ha, hb, hmass⟩ :=
    quasiUniformMassBounds_rectangular (fun n => (R.level n).mesh) R.shapeRegular hρ hsize
  refine ⟨a, b, ha, hb, fun n x => ?_⟩
  rw [(R.level n).mass_eq_submatrix]
  exact planarMassScaling_submatrix _ (R.level n).freeEmbedding (hmass n) x

private theorem free_le_traceKer (R : PoissonQ1NestedHierarchy Ω traceD.ker I) (n : ℕ) :
    (R.level n).free ≤ traceD.ker := by
  exact (show (R.level n).free ≤ (R.level n).traceD.ker from inf_le_right).trans
    (R.trace_ker n).le

set_option maxHeartbeats 3000000 in
-- Match the trace kernel and physical free basis.
/-- Homogeneous H² regularity implies positive definite physical free stiffness. -/
theorem stiffness_posDef (R : PoissonQ1NestedHierarchy Ω traceD.ker I)
    (hreg : definition_1_9 traceD traceN) (n : ℕ) : (R.stiffness n).PosDef := by
  obtain ⟨p, _, hp⟩ := poissonTraceKer_poincare_of_h2Regular hreg
  exact poissonStiffness_posDef_of_poincare (R.level n).freeNodalBasis p
    (fun v => hp v (R.free_le_traceKer n v.property))

set_option maxHeartbeats 3000000 in
-- Instantiate the weak Galerkin estimate on dependent cell indices.
/-- Theorem 1.19 gives one first-order weak Galerkin gradient constant valid
on each fitted level of the fixed domain. -/
theorem galerkinGradientEstimate (R : PoissonQ1NestedHierarchy Ω traceD.ker I)
    (hExt : IsSobolevExtensionDomainAll 2 Ω) :
    ∃ C ≥ 0, ∀ n,
      poissonGalerkinGradientEstimate traceD traceN (R.level n).free
        (R.level n).mesh.meshSize C := by
  obtain ⟨K, hK, hrate⟩ := poissonGalerkinGradientEstimate_q1
  obtain ⟨β, hβ⟩ := R.shapeRegular
  let β' := max β 1
  have hβ' : 0 ≤ β' := zero_le_one.trans (le_max_right _ _)
  refine ⟨K * β', mul_nonneg hK hβ', fun n => ?_⟩
  exact hrate (R.level n) hExt traceD traceN (R.trace_ker n) hβ'
    (poissonRectangleMeshSize_pos (R.level n).mesh).le le_rfl
    (fun j => (hβ n j).2.trans (le_max_left _ _))

set_option maxHeartbeats 2500000 in
-- Fit the dependent rectangular indices and rescale the fine mass comparison.
/-- **Equation (2.54)** of [elman2014finite] for the physical weak Galerkin
solutions on fitted nested rectangular Q₁ meshes. The constant is uniform
over the hierarchy when adjacent grid-size ratios are uniformly bounded. -/
theorem approximation (R : PoissonQ1NestedHierarchy Ω traceD.ker I)
    (hExt : IsSobolevExtensionDomainAll 2 Ω) (hreg : definition_1_9 traceD traceN) :
    ∃ C ≥ 0, poissonApproximationProperty (fun n => R.stiffness (n + 1))
      R.prolong (fun _ => 1) C := by
  obtain ⟨Λ, hΛ, hratio⟩ := R.coarseRatio
  let h (n : ℕ) := (1 + Λ) * (R.level (n + 1)).mesh.meshSize
  have hpos (n : ℕ) : 0 < (R.level n).mesh.meshSize :=
    poissonRectangleMeshSize_pos (R.level n).mesh
  have hΛ' : 0 < 1 + Λ := by positivity
  have hh (n : ℕ) : 0 < h n := mul_pos hΛ' (hpos (n + 1))
  have hfine (n : ℕ) : (R.level (n + 1)).mesh.meshSize ≤ h n := by
    dsimp only [h]
    nlinarith [hpos (n + 1)]
  have hcoarse (n : ℕ) : (R.level n).mesh.meshSize ≤ 2 * h n := by
    have hr := hratio n
    dsimp only [h]
    nlinarith [hpos (n + 1)]
  obtain ⟨a, _, ha, _, hM⟩ := R.freeMass_bounds
  obtain ⟨β, hβ⟩ := R.shapeRegular
  let β' := max β 1
  have hb : 0 ≤ β' := zero_le_one.trans (le_max_right _ _)
  have hshape (n : ℕ) (i : I n) : ((R.level n).mesh.cells i).aspect ≤ β' :=
    ((hβ n i).2).trans (le_max_left _ _)
  obtain ⟨CΩ, hCΩ, hsol⟩ := hreg
  let c := a / (1 + Λ) ^ 2
  have hc : 0 < c := div_pos ha (sq_pos_of_pos hΛ')
  have hmass (n : ℕ) (x : (R.level (n + 1)).FreeNode → ℝ) :
      c * (h n) ^ 2 * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (R.level (n + 1)).FreeNode)‖ ^ 2 ≤
        x ⬝ᵥ (poissonMassMatrix (R.level (n + 1)).freeNodalBasis *ᵥ x) := by
    have he : c * (h n) ^ 2 = a * (R.level (n + 1)).mesh.meshSize ^ 2 := by
      dsimp only [c, h]
      field_simp
    rw [he]
    simpa only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, WithLp.ofLp_toLp] using (hM (n + 1) x).1
  obtain ⟨K, hK, hA⟩ := theorem_2_9_q1 traceD traceN hExt
    (fun n => R.level (n + 1)) R.level
    (fun n => (R.level (n + 1)).freeNodalBasis) (fun n => (R.level n).freeNodalBasis)
    (fun n => poissonQ1_refinement_inclusion (R.refines n))
    (fun n => R.trace_ker (n + 1)) R.trace_ker h hh hfine hcoarse hb hc hCΩ
    (fun n => hshape (n + 1)) hshape hmass hsol
  refine ⟨3 * (K * β') * CΩ / Real.sqrt c, by positivity, ?_⟩
  exact hA

set_option maxHeartbeats 3000000 in
-- Combine the physical mass and inverse estimates in the free nodal coordinates.
/-- Mesh-scaled lower and mesh-independent upper stiffness Rayleigh bounds. -/
theorem stiffness_rayleigh (R : PoissonQ1NestedHierarchy Ω traceD.ker I)
    (hreg : definition_1_9 traceD traceN) :
    ∃ a U : ℝ, 0 < a ∧ 0 < U ∧ ∀ n (x : (R.level n).FreeNode → ℝ),
      a * (R.level n).mesh.meshSize ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (R.stiffness n *ᵥ x) ∧
      x ⬝ᵥ (R.stiffness n *ᵥ x) ≤ U * (x ⬝ᵥ x) := by
  obtain ⟨p, hp, hP⟩ := poissonTraceKer_poincare_of_h2Regular hreg
  obtain ⟨a, b, ha, hb, hM⟩ := R.freeMass_bounds
  obtain ⟨ρ, hρ, hρR⟩ := R.quasiUniform
  obtain ⟨k, hk⟩ :=
    poissonRectangleQ1_inverse_family (fun n => (R.level n).mesh) R.shapeRegular hρ hρR
  refine ⟨a / p ^ 2, max (k ^ 2) 1 * b, by positivity,
    mul_pos (zero_lt_one.trans_le (le_max_right _ _)) hb, fun n x => ?_⟩
  let D := R.level n
  let h := D.mesh.meshSize
  have hh : 0 < h := poissonRectangleMeshSize_pos D.mesh
  have hlow := poissonMass_le_stiffness D.freeNodalBasis
    (fun v => hP v (R.free_le_traceKer n v.property)) x
  let v : D.free := ∑ j, x j • D.freeNodalBasis j
  have hupper := hk n ⟨v.val, v.property.1⟩
  change gradNorm v.val ^ 2 ≤ (k / h) ^ 2 * ‖poissonVolumeValue v.val‖ ^ 2 at hupper
  have hv : v.val = ∑ j, x j • (D.freeNodalBasis j).val := by simp [v]
  rw [hv, ← poissonStiffness_quadratic, ← poissonMassMatrix_quadratic] at hupper
  constructor
  · calc
      _ = (a * h ^ 2 * (x ⬝ᵥ x)) / p ^ 2 := by change (a / _) * h ^ 2 * _ = _; ring
      _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos hp)).mpr (by
        rw [mul_comm _ (p ^ 2)]
        exact (hM n x).1.trans hlow)
  · refine hupper.trans ((mul_le_mul_of_nonneg_left (hM n x).2 (sq_nonneg _)).trans ?_)
    have he : (k / h) ^ 2 * (b * h ^ 2 * (x ⬝ᵥ x)) = k ^ 2 * b * (x ⬝ᵥ x) := by
      field_simp [hh.ne']
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le)
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

/-- The W-cycle on the physical free nodal basis, with damped point Jacobi,
exact coarse solves at level zero, and independent sweep counts. -/
def pointJacobiWCycle (ω : ℝ) (k s n : ℕ) : Module.End ℝ (EuclideanSpace ℝ (R.level n).FreeNode) :=
  let B := fun i => L (poissonPointJacobiResponse ω (R.stiffness i))
  poissonWCycle (fun i => L (R.stiffness i)) B B
    (fun i => poissonEuclideanTransfer (R.prolong i)) k s (L (R.stiffness 0)⁻¹) n

/-- The symmetric V-cycle on the physical free nodal basis, with damped
point Jacobi and the same sweep count before and after coarse correction. -/
def pointJacobiVCycle (ω : ℝ) (k n : ℕ) : Module.End ℝ (EuclideanSpace ℝ (R.level n).FreeNode) :=
  let B := fun i => L (poissonPointJacobiResponse ω (R.stiffness i))
  algorithm_2_7 (fun i => L (R.stiffness i)) B B
    (fun i => poissonEuclideanTransfer (R.prolong i)) k k (L (R.stiffness 0)⁻¹) n

end PoissonQ1NestedHierarchy

set_option maxHeartbeats 3000000 in
-- Identify the physical diagonals in the selected nodal ordering.
/-- Common physical stiffness and diagonal bounds for the actual free nodes. -/
theorem poissonQ1NestedFamily_stiffness_diagonal_comparison
    (R : PoissonQ1NestedHierarchy Ω traceD.ker I) (hreg : definition_1_9 traceD traceN) :
    ∃ a U : ℝ, 0 < a ∧ 0 < U ∧ ∀ n,
      (∀ x : (R.level n).FreeNode → ℝ,
        a * (R.level n).mesh.meshSize ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (R.stiffness n *ᵥ x) ∧
          x ⬝ᵥ (R.stiffness n *ᵥ x) ≤ U * (x ⬝ᵥ x)) ∧
      (∀ i : (R.level n).FreeNode, (2 / 3 : ℝ) ≤ R.stiffness n i i ∧ R.stiffness n i i ≤ U) := by
  obtain ⟨a, U, ha, hU, hA⟩ := R.stiffness_rayleigh hreg
  refine ⟨a, U, ha, hU, fun n => ⟨hA n, fun i => ?_⟩⟩
  constructor
  · change (2 / 3 : ℝ) ≤ (R.level n).stiffness i i
    rw [(R.level n).stiffness_eq_submatrix]
    exact two_thirds_le_poissonQ1Stiffness_diagonal (R.level n).mesh i.val
  · have h := (hA n (Pi.single i (1 : ℝ))).2
    rwa [Matrix.mulVec_single_one, single_dotProduct, single_dotProduct, Pi.single_eq_same,
      one_mul, one_mul, mul_one] at h

set_option maxHeartbeats 3000000 in
-- Resolve the level-dependent physical matrix coordinates.
/-- One damping factor for the inverse of the actual assembled stiffness
diagonal gives the common real enclosure $[0, 1 - kappa h^2]$. -/
theorem poissonQ1NestedFamily_dampedJacobi_spectral
    (R : PoissonQ1NestedHierarchy Ω traceD.ker I) (hreg : definition_1_9 traceD traceN) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ n (t : ℝ),
      Module.End.HasEigenvalue
        (L (1 - ω • ((diagPart (R.stiffness n))⁻¹ * R.stiffness n))) t →
      t ∈ Icc 0 (1 - κ * (R.level n).mesh.meshSize ^ 2) := by
  obtain ⟨a, U, ha, hU, hb⟩ := poissonQ1NestedFamily_stiffness_diagonal_comparison R hreg
  let δ : ℝ := 2 / 3
  have hδ : 0 < δ := by norm_num [δ]
  refine ⟨δ / U, by positivity, (δ / U) * (a / U), by positivity, fun n t ht => ?_⟩
  let h := (R.level n).mesh.meshSize
  have hbound := poissonDampedJacobi_spectral_from_rayleigh (R.stiffness n)
    (show 0 ≤ a * h ^ 2 from mul_nonneg ha.le (sq_nonneg _)) hU hδ (hb n).2 (hb n).1 ht
  exact ⟨hbound.1, hbound.2.trans_eq (show
    1 - δ / U * (a * h ^ 2 / U) = 1 - δ / U * (a / U) * h ^ 2 by ring)⟩

set_option maxHeartbeats 3000000 in
-- Resolve the level-dependent physical smoother coordinates.
/-- One damping and residual comparison apply to each physical point-Jacobi smoother. -/
theorem poissonQ1NestedFamily_pointJacobi_smoothing
    (R : PoissonQ1NestedHierarchy Ω traceD.ker I) (hreg : definition_1_9 traceD traceN) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ D : ℝ, 0 < D ∧ ∀ n,
      SymmetricSmoother (L (R.stiffness n))
        (L (poissonPointJacobiResponse ω (R.stiffness n))) D := by
  obtain ⟨_, U, _, hU, hbound⟩ := poissonQ1NestedFamily_stiffness_diagonal_comparison R hreg
  have hδ : (0 : ℝ) < 2 / 3 := by norm_num
  refine ⟨(2 / 3) / U, div_pos hδ hU, U / ((2 / 3) / U), by positivity, fun n => ?_⟩
  exact poissonPointJacobi_symmetricSmoother (R.stiffness n) (R.stiffness_posDef hreg n)
    hU hδ (hbound n).2 (fun x => ((hbound n).1 x).2)

set_option maxHeartbeats 9000000 in
-- Resolve the physical dependent matrix indices in the two-grid and W-cycle estimates.
/-- **Theorem 2.14** of [elman2014finite] for the physical rectangular nested
hierarchy with damped point Jacobi. The presweep threshold is independent
of both the level and the number of postsweeps. -/
theorem theorem_2_14_rectangularQ1Nested_pointJacobi (R : PoissonQ1NestedHierarchy Ω traceD.ker I)
    (hExt : IsSobolevExtensionDomainAll 2 Ω) (hreg : definition_1_9 traceD traceN) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ s n : ℕ, ∀ x u b : EuclideanSpace ℝ (R.level n).FreeNode,
        L (R.stiffness n) u = b →
          let A := L (R.stiffness n)
          let q := 5 / 3 * (C * Real.sqrt (D / ((k : ℝ) + 1)))
          energyNorm (𝕜 := ℝ) A (u - residualCorrection A (R.pointJacobiWCycle ω k s n) b x) ≤
            q * energyNorm (𝕜 := ℝ) A (u - x) ∧ q ≤ 1 / 3 := by
  have hSmooth := poissonQ1NestedFamily_pointJacobi_smoothing R hreg
  obtain ⟨ω, hω, D, hD, hs⟩ := hSmooth
  have hApprox := R.approximation hExt hreg
  obtain ⟨C, hC, ha⟩ := hApprox
  refine ⟨ω, hω, D, hD, C, hC, ?_⟩
  let Grid : ℕ → Type := fun i => (R.level i).FreeNode
  let Ft (i : ℕ) : Fintype (Grid i) := inferInstanceAs (Fintype (R.level i).FreeNode)
  let De (i : ℕ) : DecidableEq (Grid i) := inferInstanceAs (DecidableEq (R.level i).FreeNode)
  let B (i : ℕ) := poissonPointJacobiResponse ω (R.stiffness i)
  have hA (i : ℕ) : (R.stiffness i).PosDef :=
    R.stiffness_posDef hreg i
  have h := @theorem_2_14_symmetricSmoothing Grid Ft De R.stiffness B R.prolong
    hA R.coarseMatrix_assembly D C hC hs ha
  simpa only [PoissonQ1NestedHierarchy.pointJacobiWCycle, B] using h

set_option maxHeartbeats 9000000 in
-- Resolve the physical dependent matrix indices in the V-cycle loss estimate.
/-- **Theorem 2.15** of [elman2014finite] for the physical rectangular nested
hierarchy with symmetric damped point-Jacobi smoothing. The energy
contraction $K/(K+k)$ holds with one $K$ on every level. -/
theorem theorem_2_15_rectangularQ1Nested_pointJacobi (R : PoissonQ1NestedHierarchy Ω traceD.ker I)
    (hExt : IsSobolevExtensionDomainAll 2 Ω) (hreg : definition_1_9 traceD traceN) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ k n : ℕ, 0 < k →
      ∀ x u b : EuclideanSpace ℝ (R.level n).FreeNode,
        L (R.stiffness n) u = b →
          let A := L (R.stiffness n)
          energyNorm (𝕜 := ℝ) A (u - residualCorrection A (R.pointJacobiVCycle ω k n) b x) ≤
            K / (K + (k : ℝ)) * energyNorm (𝕜 := ℝ) A (u - x) ∧ K / (K + (k : ℝ)) < 1 := by
  have hSmooth := poissonQ1NestedFamily_pointJacobi_smoothing R hreg
  obtain ⟨ω, hω, D, hD, hs⟩ := hSmooth
  have hApprox := R.approximation hExt hreg
  obtain ⟨C, _, ha⟩ := hApprox
  let K := D * C ^ 2
  have hK : 0 ≤ K := mul_nonneg hD.le (sq_nonneg C)
  refine ⟨ω, hω, K, hK, fun k n hk x u b hu => ?_⟩
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨?_, (div_lt_one (add_pos_of_nonneg_of_pos hK hk')).2 (lt_add_of_pos_right _ hk')⟩
  let Grid : ℕ → Type := fun i => (R.level i).FreeNode
  let Ft (i : ℕ) : Fintype (Grid i) := inferInstanceAs (Fintype (R.level i).FreeNode)
  let De (i : ℕ) : DecidableEq (Grid i) := inferInstanceAs (DecidableEq (R.level i).FreeNode)
  let B (i : ℕ) := poissonPointJacobiResponse ω (R.stiffness i)
  have hA (i : ℕ) : (R.stiffness i).PosDef :=
    R.stiffness_posDef hreg i
  have h := @theorem_2_15_symmetricSmoothing Grid Ft De R.stiffness B R.prolong
    hA R.coarseMatrix_assembly D C hs ha k hk n (u - x)
  rw [residualCorrection_error _ _ hu x]
  simpa only [PoissonQ1NestedHierarchy.pointJacobiVCycle, B, K] using h


end
end ElmanSilvesterWathen.Chapter02
