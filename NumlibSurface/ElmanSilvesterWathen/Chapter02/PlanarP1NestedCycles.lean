/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.PlanarP1JacobiCycles
import NumlibSurface.ElmanSilvesterWathen.Chapter02.PlanarP1RedConstruction

/-! # Geometric point-Jacobi multigrid on nested planar P₁ triangulations

A bound on the adjacent mesh diameter ratio suffices for the physical
approximation estimate. The actual free nodal stiffness and transfer give
uniform W- and symmetric V-cycle estimates.
-/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 EuclideanSpace Matrix MeasureTheory Multigrid Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" U "]" => SobolevEuclidean 2 1 2 U
local notation "L" => Matrix.toEuclideanLin

variable {Ω : Opens V}

/-- Nested fitted planar triangulations with common shape and size-comparability
bounds, and a uniform bound on how much the diameter can decrease in one step. -/
structure PoissonP1NestedHierarchy (Ω : Opens V) (traceSpace : Submodule ℝ H[Ω]) where
  /-- Physical finite-element data on each level. -/
  level : ℕ → PoissonP1MeshData Ω
  /-- Every fine closed triangle lies in a coarse closed triangle. -/
  refines : ∀ n, (level (n + 1)).Refines (level n)
  /-- The same homogeneous weak trace condition is imposed on all levels. -/
  trace_ker : ∀ n, (level n).traceD.ker = traceSpace
  /-- Each level has at least one physical cell. -/
  nonempty_cells : ∀ n, Nonempty (level n).mesh.elems
  /-- All triangle angles have a uniform positive lower bound. -/
  shapeRegular : definition_1_15 (fun n => (level n).mesh)
  /-- Each cell diameter is comparable to its own level mesh diameter. -/
  quasiUniform : definition_1_31 (fun n => (level n).mesh)
  /-- The coarse-to-fine mesh diameter ratios are uniformly bounded. -/
  coarseRatio : ∃ Λ > 0, ∀ n, (level n).mesh.meshSize ≤ Λ * (level (n + 1)).mesh.meshSize

variable {σD σN : Measure V} {traceD : H[Ω] →L[ℝ] Lp ℝ 2 σD}
  {traceN : H[Ω] →L[ℝ] Lp ℝ 2 σN}

namespace PoissonP1NestedHierarchy

variable {S : Submodule ℝ H[Ω]} (R : PoissonP1NestedHierarchy Ω S)

/-- The actual level stiffness in the free nodal basis. -/
abbrev stiffness (n : ℕ) := (R.level n).stiffness

/-- The physical prolongation evaluates the coarse functions at the fine free nodes. -/
def prolong (n : ℕ) := poissonP1Prolongation (R.refines n)

/-- The physical coarse stiffness is the Galerkin product for this transfer. -/
theorem coarseMatrix_assembly (n : ℕ) :
    R.stiffness n = poissonCoarseMatrix (R.stiffness (n + 1)) (R.prolong n) :=
  (poissonP1CoarseMatrix_assembly (R.refines n)).symm

/-- The physical free stiffness is positive definite under the homogeneous
elliptic regularity hypothesis. -/
theorem stiffness_posDef (R : PoissonP1NestedHierarchy Ω traceD.ker)
    (hreg : definition_1_9 traceD traceN) (n : ℕ) : (R.stiffness n).PosDef := by
  obtain ⟨p, _, hp⟩ := poissonTraceKer_poincare_of_h2Regular hreg
  let E := R.level n
  have hfree : E.free ≤ E.traceD.ker :=
    poissonP1FreeNodalSpace_le_traceKer E.mesh E.interiorEdges E.essentialEdges
  exact poissonStiffness_posDef_of_poincare E.freeNodalBasis p
    (fun v => hp v (R.trace_ker n ▸ hfree v.property))

private theorem freeMass_lower :
    ∃ a > 0, ∀ n (x : (R.level n).FreeNode → ℝ),
      a * (R.level n).mesh.meshSize ^ 2 * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (poissonMassMatrix (R.level n).freeNodalBasis *ᵥ x) := by
  obtain ⟨a, _, ha, _, hmass⟩ :=
    quasiUniformMassBounds (fun n => (R.level n).mesh) R.shapeRegular R.quasiUniform
  refine ⟨a, ha, fun n x => ?_⟩
  let E := R.level n
  let i := (⟨Subtype.val, Subtype.val_injective⟩ :
    E.FreeNode ↪ TriangleGlobalNode E.mesh (conformingTriangleP1 E.mesh).node)
  have he : poissonMassMatrix E.freeNodalBasis =
      (poissonMassMatrix (globalNodalBasis (conformingTriangleP1 E.mesh))).submatrix i i := by
    ext j k
    simp only [poissonMassMatrix, SesqForm.gramMatrix_apply, Matrix.submatrix_apply, i,
      E.freeNodalBasis_val]
    rfl
  rw [he]
  exact ((planarMassScaling_submatrix _ i (hmass n)) x).1

/-- **Equation (2.54)** of [elman2014finite] for nested physical P₁ triangulations
with a uniform bound on coarse-to-fine diameter ratios. The finite-element
energy norm of the inverse defect is bounded by the Euclidean load norm. -/
theorem approximation (R : PoissonP1NestedHierarchy Ω traceD.ker)
    (hExt : IsSobolevExtensionDomainAll 2 Ω) (hreg : definition_1_9 traceD traceN) :
    ∃ K : ℝ, 0 ≤ K ∧
      poissonApproximationProperty (fun n => R.stiffness (n + 1)) R.prolong (fun _ => 1) K := by
  obtain ⟨Λ, hΛ, hratio⟩ := R.coarseRatio
  let h (n : ℕ) := (1 + Λ) * (R.level (n + 1)).mesh.meshSize
  let _ (n : ℕ) : Nonempty (R.level n).mesh.elems := R.nonempty_cells n
  have hpos (n : ℕ) : 0 < (R.level n).mesh.meshSize := poissonTriangleMeshSize_pos _
  have hscale : 0 < 1 + Λ := by positivity
  have hh (n : ℕ) : 0 < h n := mul_pos hscale (hpos (n + 1))
  have hfine (n : ℕ) : (R.level (n + 1)).mesh.meshSize ≤ h n := by
    dsimp [h]
    nlinarith [hpos (n + 1)]
  have hcoarse (n : ℕ) : (R.level n).mesh.meshSize ≤ 2 * h n := by
    have hr := hratio n
    dsimp [h]
    nlinarith [hpos (n + 1)]
  obtain ⟨a, ha, hM⟩ := R.freeMass_lower
  obtain ⟨θ₀, hθ₀, hangle⟩ := R.shapeRegular
  let θ := min θ₀ (Real.pi / 3)
  have hθ : 0 < θ := lt_min hθ₀ (by positivity)
  have hangles (n : ℕ) (e : (R.level n).mesh.elems) :
      θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex (R.level n).mesh e) :=
    (min_le_left _ _).trans (hangle n e)
  refine theorem_2_9_p1 traceD traceN hExt (fun n => R.level (n + 1)) R.level
    (fun n => (R.level (n + 1)).freeNodalBasis) (fun n => (R.level n).freeNodalBasis)
    (fun n => poissonP1_refinement_inclusion (R.refines n)) (fun n => R.trace_ker (n + 1))
    R.trace_ker h hh hfine hcoarse hθ (min_le_right _ _)
    (c := a / (1 + Λ) ^ 2) (by positivity)
    (fun n => hangles (n + 1)) hangles (fun n => R.stiffness_posDef hreg (n + 1)) ?_ hreg
  intro n x
  have he : a / (1 + Λ) ^ 2 * h n ^ 2 = a * (R.level (n + 1)).mesh.meshSize ^ 2 := by
    dsimp [h]
    field_simp
  rw [he]
  simpa only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, WithLp.ofLp_toLp] using hM (n + 1) x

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

end PoissonP1NestedHierarchy

/-- Common level bounds for the free stiffness quadratic form and its
assembled diagonal. The lower Rayleigh bound scales with the mesh diameter. -/
theorem poissonP1NestedFamily_stiffness_diagonal_comparison {σD σN : Measure V}
    {traceD : H[Ω] →L[ℝ] Lp ℝ 2 σD} {traceN : H[Ω] →L[ℝ] Lp ℝ 2 σN}
    (R : PoissonP1NestedHierarchy Ω traceD.ker) (hreg : definition_1_9 traceD traceN) :
    ∃ a U δ : ℝ, 0 < a ∧ 0 < U ∧ 0 < δ ∧ ∀ n,
      (∀ x : (R.level n).FreeNode → ℝ,
        a * (R.level n).mesh.meshSize ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (R.stiffness n *ᵥ x) ∧
          x ⬝ᵥ (R.stiffness n *ᵥ x) ≤ U * (x ⬝ᵥ x)) ∧
      (∀ i : (R.level n).FreeNode, δ ≤ R.stiffness n i i ∧ R.stiffness n i i ≤ U) := by
  obtain ⟨a, U, ha, hU, hA⟩ :=
    @poissonP1FreeStiffness_rayleigh Ω σD σN traceD traceN ℕ R.level
      R.nonempty_cells R.shapeRegular R.quasiUniform R.trace_ker hreg
  obtain ⟨δ, hδ, hl⟩ := exists_poissonP1Stiffness_diagonal_lower
    (fun n => (R.level n).mesh) R.shapeRegular
  have hd (n : ℕ) (i : (R.level n).FreeNode) :
      δ ≤ R.stiffness n i i ∧ R.stiffness n i i ≤ U := by
    constructor
    · simpa only [PoissonP1MeshData.stiffness, poissonStiffness, SesqForm.gramMatrix_apply,
        PoissonP1MeshData.freeNodalBasis_val] using hl n i.val
    · have h := (hA n (Pi.single i (1 : ℝ))).2
      rwa [Matrix.mulVec_single_one, single_dotProduct, single_dotProduct, Pi.single_eq_same,
        one_mul, one_mul, mul_one] at h
  exact ⟨a, U, δ, ha, hU, hδ, fun n => ⟨hA n, hd n⟩⟩

set_option maxHeartbeats 3800000 in
-- Match the physical nodal basis, level indices and volume-space instances.
/-- One damping factor for the inverse of the actual assembled stiffness
diagonal works on every level. For mesh diameter $h$ the real eigenvalues
lie between zero and $1-\kappa h^2$. -/
theorem poissonP1NestedFamily_dampedJacobi_spectral {σD σN : Measure V}
    {traceD : H[Ω] →L[ℝ] Lp ℝ 2 σD} {traceN : H[Ω] →L[ℝ] Lp ℝ 2 σN}
    (R : PoissonP1NestedHierarchy Ω traceD.ker) (hreg : definition_1_9 traceD traceN) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ n (t : ℝ),
      Module.End.HasEigenvalue
        (L (1 - ω • ((diagPart (R.stiffness n))⁻¹ * R.stiffness n))) t →
      t ∈ Icc 0 (1 - κ * (R.level n).mesh.meshSize ^ 2) := by
  obtain ⟨a, U, δ, ha, hU, hδ, hb⟩ :=
    @poissonP1NestedFamily_stiffness_diagonal_comparison Ω σD σN traceD traceN R hreg
  refine ⟨δ / U, by positivity, (δ / U) * (a / U), by positivity, fun n t ht => ?_⟩
  let d := (R.level n).mesh.meshSize
  have hbound := poissonDampedJacobi_spectral_from_rayleigh (R.stiffness n)
    (show 0 ≤ a * d ^ 2 from mul_nonneg ha.le (sq_nonneg _)) hU hδ (hb n).2 (hb n).1 ht
  exact ⟨hbound.1, hbound.2.trans_eq (show
    1 - δ / U * (a * d ^ 2 / U) = 1 - δ / U * (a / U) * d ^ 2 by ring)⟩


set_option maxHeartbeats 5000000 in
-- Specialize the abstract diagonal comparison to each physical free nodal basis.
/-- One damping factor and one residual comparison constant give the
smoothing hypotheses on every physical nested level. -/
theorem poissonP1NestedFamily_pointJacobi_smoothing (R : PoissonP1NestedHierarchy Ω traceD.ker)
    (hreg : definition_1_9 traceD traceN) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ D : ℝ, 0 < D ∧ ∀ n,
      SymmetricSmoother (L (R.stiffness n))
        (L (poissonPointJacobiResponse ω (R.stiffness n))) D := by
  have hb := @poissonP1NestedFamily_stiffness_diagonal_comparison Ω σD σN traceD traceN R hreg
  obtain ⟨_, U, δ, _, hU, hδ, hbound⟩ := hb
  refine ⟨δ / U, div_pos hδ hU, U / (δ / U), by positivity, fun n => ?_⟩
  have hs := @PoissonP1NestedHierarchy.stiffness_posDef Ω σD σN traceD traceN R hreg n
  exact poissonPointJacobi_symmetricSmoother (R.stiffness n) hs hU hδ (hbound n).2
    (fun x => ((hbound n).1 x).2)

set_option maxHeartbeats 9000000 in
-- Resolve the physical dependent matrix indices in the two-grid and W-cycle estimates.
/-- **Theorem 2.14** of [elman2014finite] for the physical planar nested
hierarchy with damped point Jacobi. The presweep threshold is independent
of both the level and the number of postsweeps. -/
theorem theorem_2_14_planarP1Nested_pointJacobi (R : PoissonP1NestedHierarchy Ω traceD.ker)
    (hExt : IsSobolevExtensionDomainAll 2 Ω) (hreg : definition_1_9 traceD traceN) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ s n : ℕ, ∀ x u b : EuclideanSpace ℝ (R.level n).FreeNode,
        L (R.stiffness n) u = b →
          let A := L (R.stiffness n)
          let q := 5 / 3 * (C * Real.sqrt (D / ((k : ℝ) + 1)))
          energyNorm (𝕜 := ℝ) A (u - residualCorrection A (R.pointJacobiWCycle ω k s n) b x) ≤
            q * energyNorm (𝕜 := ℝ) A (u - x) ∧ q ≤ 1 / 3 := by
  have hSmooth := @poissonP1NestedFamily_pointJacobi_smoothing Ω σD σN traceD traceN R hreg
  obtain ⟨ω, hω, D, hD, hs⟩ := hSmooth
  have hApprox := @PoissonP1NestedHierarchy.approximation Ω σD σN traceD traceN R hExt hreg
  obtain ⟨C, hC, ha⟩ := hApprox
  refine ⟨ω, hω, D, hD, C, hC, ?_⟩
  let Grid : ℕ → Type := fun i => (R.level i).FreeNode
  let Ft (i : ℕ) : Fintype (Grid i) := inferInstanceAs (Fintype (R.level i).FreeNode)
  let De (i : ℕ) : DecidableEq (Grid i) := inferInstanceAs (DecidableEq (R.level i).FreeNode)
  let B (i : ℕ) := poissonPointJacobiResponse ω (R.stiffness i)
  have hA (i : ℕ) : (R.stiffness i).PosDef :=
    @PoissonP1NestedHierarchy.stiffness_posDef Ω σD σN traceD traceN R hreg i
  have h := @theorem_2_14_symmetricSmoothing Grid Ft De R.stiffness B R.prolong
    hA R.coarseMatrix_assembly D C hC hs ha
  simpa only [PoissonP1NestedHierarchy.pointJacobiWCycle, B] using h

set_option maxHeartbeats 9000000 in
-- Resolve the physical dependent matrix indices in the V-cycle loss estimate.
/-- **Theorem 2.15** of [elman2014finite] for the physical planar nested
hierarchy with symmetric damped point-Jacobi smoothing. The energy
contraction $K/(K+k)$ holds with one $K$ on every level. -/
theorem theorem_2_15_planarP1Nested_pointJacobi (R : PoissonP1NestedHierarchy Ω traceD.ker)
    (hExt : IsSobolevExtensionDomainAll 2 Ω) (hreg : definition_1_9 traceD traceN) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ k n : ℕ, 0 < k →
      ∀ x u b : EuclideanSpace ℝ (R.level n).FreeNode,
        L (R.stiffness n) u = b →
          let A := L (R.stiffness n)
          energyNorm (𝕜 := ℝ) A (u - residualCorrection A (R.pointJacobiVCycle ω k n) b x) ≤
            K / (K + (k : ℝ)) * energyNorm (𝕜 := ℝ) A (u - x) ∧ K / (K + (k : ℝ)) < 1 := by
  have hSmooth := @poissonP1NestedFamily_pointJacobi_smoothing Ω σD σN traceD traceN R hreg
  obtain ⟨ω, hω, D, hD, hs⟩ := hSmooth
  have hApprox := @PoissonP1NestedHierarchy.approximation Ω σD σN traceD traceN R hExt hreg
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
    @PoissonP1NestedHierarchy.stiffness_posDef Ω σD σN traceD traceN R hreg i
  have h := @theorem_2_15_symmetricSmoothing Grid Ft De R.stiffness B R.prolong
    hA R.coarseMatrix_assembly D C hs ha k hk n (u - x)
  rw [residualCorrection_error _ _ hu x]
  simpa only [PoissonP1NestedHierarchy.pointJacobiVCycle, B, K] using h


namespace PoissonP1RedHierarchy

variable {S : Submodule ℝ H[Ω]} (R : PoissonP1RedHierarchy Ω S)

/-- Every later red level refines every earlier level on the common domain. -/
theorem refines_le {m n : ℕ} (hmn : m ≤ n) : (R.level n).Refines (R.level m) := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨fun e => ⟨e, subset_rfl⟩, rfl⟩
  | succ n _ ih =>
    refine ⟨fun e => ?_, ih.trace_ker_eq.trans (R.refines n).trace_ker_eq⟩
    obtain ⟨e', he⟩ := (R.refines n).cell_subset e
    obtain ⟨e'', he'⟩ := ih.cell_subset e'
    exact ⟨e'', he.trans he'⟩

/-- Advancing (k) physical red refinements divides the mesh diameter by (2^k). -/
theorem meshSize_add (n k : ℕ) :
    (R.level (n + k)).mesh.meshSize = (R.level n).mesh.meshSize / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, (R.red (n + k)).meshSize_eq_half, ih, pow_succ, div_div]

/-- A sequence of selected red levels with bounded gaps forms a nested hierarchy.
Its diameter ratio bound is (2^K), where (K) bounds the gaps. -/
def selectLevels (j : ℕ → ℕ) (hj : Monotone j) (K : ℕ)
    (hgap : ∀ n, j (n + 1) - j n ≤ K) : PoissonP1NestedHierarchy Ω S where
  level n := R.level (j n)
  refines n := R.refines_le (hj (Nat.le_succ n))
  trace_ker n := R.trace_ker (j n)
  nonempty_cells n := R.nonempty_cells (j n)
  shapeRegular := by
    obtain ⟨θ, hθ, ha⟩ := R.shapeRegular
    exact ⟨θ, hθ, fun n => ha (j n)⟩
  quasiUniform := by
    obtain ⟨ρ, hρ, hs⟩ := R.quasiUniform
    exact ⟨ρ, hρ, fun n => hs (j n)⟩
  coarseRatio := by
    refine ⟨(2 : ℝ) ^ K, by positivity, fun n => ?_⟩
    let d := j (n + 1) - j n
    have hadd : j n + d = j (n + 1) := Nat.add_sub_of_le (hj (Nat.le_succ n))
    have hdiam := R.meshSize_add (j n) d
    rw [hadd, eq_div_iff (by positivity : (2 : ℝ) ^ d ≠ 0)] at hdiam
    let _ : Nonempty (R.level (j (n + 1))).mesh.elems := R.nonempty_cells _
    calc
      (R.level (j n)).mesh.meshSize =
          (2 : ℝ) ^ d * (R.level (j (n + 1))).mesh.meshSize := by rw [mul_comm, hdiam]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (hgap n)) (poissonTriangleMeshSize_pos _).le

end PoissonP1RedHierarchy

/-- Retain every (r+1)-st red refinement starting from one physical triangulation
of a bounded Lipschitz domain with full homogeneous Dirichlet data. -/
def PoissonP1NestedHierarchy.ofFullDirichletStride (T : Triangulation Ω) (hT : Nonempty T.elems)
    (hΩ : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V)) (r : ℕ) :
    PoissonP1NestedHierarchy Ω ((hΩ.traceFamily hb).traceL 2 ENNReal.ofNat_ne_top).ker :=
  (PoissonP1RedHierarchy.ofFullDirichlet T hT hΩ hb).selectLevels (fun n => n * (r + 1))
    (fun _ _ h => Nat.mul_le_mul_right _ h) (r + 1) (fun n => by rw [Nat.succ_mul]; omega)

end
end ElmanSilvesterWathen.Chapter02
