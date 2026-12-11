/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PlanarStiffness
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.PlanarP1Refinement
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.TriangularRedMacroelement

/-!
# Elman, Silvester and Wathen, Chapter 2: Geometric multigrid on conforming red-refined P₁ meshes

The hierarchy supplies physical midpoint subdivisions and a common homogeneous trace space. Initial
shape regularity and size comparability persist on all levels. Nodal mass and gradient stiffness
bounds verify the approximation and scalar Jacobi hypotheses of §2.5. This material accompanies
Chapter 2 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 EuclideanSpace Matrix MeasureTheory Multigrid Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" U "]" => SobolevEuclidean 2 1 2 U
local notation "L" => Matrix.toEuclideanLin

variable {Ω : Opens V}

/-- The free stiffness is assembled from the gradients of the actual
physical nodal hats with the essential degrees of freedom omitted. -/
def PoissonP1MeshData.stiffness (D : PoissonP1MeshData Ω) :
    Matrix D.FreeNode D.FreeNode ℝ :=
  poissonStiffness D.freeNodalBasis

/-- The coarse stiffness is the exact Galerkin product for the physical
nodal prolongation on a geometric refinement. -/
theorem poissonP1CoarseMatrix_assembly {F C : PoissonP1MeshData Ω} (h : F.Refines C) :
    poissonCoarseMatrix F.stiffness (poissonP1Prolongation h) = C.stiffness :=
  poissonCoarseMatrix_assembly F.freeNodalBasis C.freeNodalBasis
    (poissonP1_refinement_inclusion h)

private theorem freeMass_eq_submatrix (D : PoissonP1MeshData Ω) :
    poissonMassMatrix D.freeNodalBasis =
      (poissonMassMatrix (globalNodalBasis (conformingTriangleP1 D.mesh))).submatrix
        (fun i : D.FreeNode => i.val) (fun i : D.FreeNode => i.val) := by
  ext i j
  simp only [poissonMassMatrix, SesqForm.gramMatrix_apply, Matrix.submatrix_apply,
    D.freeNodalBasis_val]

private theorem freeMass_bounds {G : Type*} (D : G → PoissonP1MeshData Ω)
    (hs : definition_1_15 (fun g => (D g).mesh)) (hq : definition_1_31 (fun g => (D g).mesh)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ g (x : (D g).FreeNode → ℝ),
      a * (D g).mesh.meshSize ^ 2 * (x ⬝ᵥ x) ≤
          x ⬝ᵥ (poissonMassMatrix (D g).freeNodalBasis *ᵥ x) ∧
        x ⬝ᵥ (poissonMassMatrix (D g).freeNodalBasis *ᵥ x) ≤
          b * (D g).mesh.meshSize ^ 2 * (x ⬝ᵥ x) := by
  obtain ⟨a, b, ha, hb, hmass⟩ := quasiUniformMassBounds (fun g => (D g).mesh) hs hq
  refine ⟨a, b, ha, hb, fun g x => ?_⟩
  rw [freeMass_eq_submatrix]
  exact planarMassScaling_submatrix _ ⟨fun i : (D g).FreeNode => i.val, Subtype.val_injective⟩
    (hmass g) x

variable {σD σN : Measure V} {traceD : H[Ω] →L[ℝ] Lp ℝ 2 σD}
  {traceN : H[Ω] →L[ℝ] Lp ℝ 2 σN}

private theorem free_le_traceKer (D : PoissonP1MeshData Ω) :
    D.free ≤ D.traceD.ker :=
  poissonP1FreeNodalSpace_le_traceKer D.mesh D.interiorEdges D.essentialEdges

/-- The book's homogeneous H² regularity assumption implies volume
coercivity on the associated homogeneous trace space. -/
theorem poissonTraceKer_poincare_of_h2Regular (hreg : definition_1_9 traceD traceN) :
    ∃ p > 0, ∀ v ∈ traceD.ker, ‖poissonVolumeValue v‖ ≤ p * gradNorm v := by
  obtain ⟨p, hp, hsolve⟩ := hreg
  refine ⟨p, hp, fun v hv => ?_⟩
  let f := poissonVolumeValue v
  by_cases hf : ‖f‖ = 0
  · change ‖f‖ ≤ p * gradNorm v
    rw [hf]
    exact mul_nonneg hp.le (gradNorm_nonneg v)
  obtain ⟨u, hu, hbound⟩ := hsolve f
  have htest := hu.2 ⟨v, hv⟩
  change Elliptic.dirichletForm Ω (poissonH2InEnergy u) v =
    poissonWeakLoad Ω traceN f 0 v at htest
  rw [poissonWeakLoad_apply, inner_zero_left, add_zero] at htest
  change Elliptic.dirichletForm Ω (poissonH2InEnergy u) v = ⟪f, f⟫_ℝ at htest
  rw [real_inner_self_eq_norm_sq] at htest
  have hgrad : gradNorm (poissonH2InEnergy u) ≤ p * ‖f‖ :=
    (gradNorm_le_norm _).trans
      ((norm_toLowerOrder_le (by decide : 1 ≤ 2) u).trans hbound)
  have h := Elliptic.abs_dirichletForm_le Ω (poissonH2InEnergy u) v
  rw [htest, abs_of_nonneg (sq_nonneg _)] at h
  have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr (fun he => hf (by simp [he]))
  change ‖f‖ ≤ p * gradNorm v
  apply le_of_mul_le_mul_right _ hfpos
  calc
    ‖f‖ * ‖f‖ = ‖f‖ ^ 2 := (pow_two ‖f‖).symm
    _ ≤ gradNorm (poissonH2InEnergy u) * gradNorm v := h
    _ ≤ (p * ‖f‖) * gradNorm v :=
      mul_le_mul_of_nonneg_right hgrad (gradNorm_nonneg v)
    _ = (p * gradNorm v) * ‖f‖ := by ring

private theorem freeStiffness_posDef (D : PoissonP1MeshData Ω)
    (htrace : D.traceD.ker = traceD.ker) (hreg : definition_1_9 traceD traceN) :
    D.stiffness.PosDef := by
  obtain ⟨p, _, hp⟩ := poissonTraceKer_poincare_of_h2Regular hreg
  exact poissonStiffness_posDef_of_poincare D.freeNodalBasis p
    (fun v => hp v (htrace ▸ free_le_traceKer D v.property))

/-- Common Rayleigh bounds for the physical free nodal stiffness on
angle-regular, quasi-uniform triangulations. The lower bound is quadratic
in the level mesh diameter and the upper bound is independent of it. -/
theorem poissonP1FreeStiffness_rayleigh {G : Type*} (D : G → PoissonP1MeshData Ω)
    [∀ g, Nonempty (D g).mesh.elems] (hs : definition_1_15 (fun g => (D g).mesh))
    (hq : definition_1_31 (fun g => (D g).mesh)) (htrace : ∀ g, (D g).traceD.ker = traceD.ker)
    (hreg : definition_1_9 traceD traceN) :
    ∃ c U : ℝ, 0 < c ∧ 0 < U ∧ ∀ g (x : (D g).FreeNode → ℝ),
      c * (D g).mesh.meshSize ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((D g).stiffness *ᵥ x) ∧
        x ⬝ᵥ ((D g).stiffness *ᵥ x) ≤ U * (x ⬝ᵥ x) := by
  obtain ⟨p, hp, hP⟩ := poissonTraceKer_poincare_of_h2Regular hreg
  obtain ⟨a, b, ha, hb, hM⟩ := freeMass_bounds D hs hq
  obtain ⟨k, hk⟩ := poissonTriangleP1_inverse_family (fun g => (D g).mesh) hs hq
  refine ⟨a / p ^ 2, max (k ^ 2) 1 * b, by positivity,
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hb, fun g x => ?_⟩
  let E := D g
  let h := E.mesh.meshSize
  have hh : 0 < h := poissonTriangleMeshSize_pos E.mesh
  have hlow := poissonMass_le_stiffness E.freeNodalBasis
    (fun v => hP v (htrace g ▸ free_le_traceKer E v.property)) x
  let v : E.free := ∑ i, x i • E.freeNodalBasis i
  obtain ⟨z, _, hz⟩ := (Submodule.mem_map.mp v.property)
  change z.val = v.val at hz
  have hupper := hk g z
  change gradNorm z.val ^ 2 ≤ (k / h) ^ 2 * ‖poissonVolumeValue z.val‖ ^ 2 at hupper
  have hv : v.val = ∑ i, x i • (E.freeNodalBasis i).val := by simp [v]
  rw [hz, hv, ← poissonStiffness_quadratic, ← poissonMassMatrix_quadratic] at hupper
  change _ ≤ x ⬝ᵥ (poissonStiffness E.freeNodalBasis *ᵥ x) ∧
    x ⬝ᵥ (poissonStiffness E.freeNodalBasis *ᵥ x) ≤ _
  constructor
  · calc
      _ = (a * h ^ 2 * (x ⬝ᵥ x)) / p ^ 2 := by change (a / _ ) * h ^ 2 * _ = _; ring
      _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos hp)).mpr (by
        rw [mul_comm _ (p ^ 2)]
        exact (hM g x).1.trans hlow)
  · refine hupper.trans ((mul_le_mul_of_nonneg_left (hM g x).2 (sq_nonneg _)).trans ?_)
    have he : (k / h) ^ 2 * (b * h ^ 2 * (x ⬝ᵥ x)) = k ^ 2 * b * (x ⬝ᵥ x) := by
      field_simp [hh.ne']
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le)
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

/-- A supplied sequence of physical conforming midpoint subdivisions with a
common homogeneous trace condition. The angle and size-comparability bounds
refer to the initial mesh. -/
structure PoissonP1RedHierarchy (Ω : Opens V) (traceSpace : Submodule ℝ H[Ω]) where
  /-- Physical finite-element data on each level. -/
  level : ℕ → PoissonP1MeshData Ω
  /-- Identification of all fine cells with midpoint children. -/
  red : ∀ n, Chapter03.StokesTriangleRedRefinement (level n).mesh (level (n + 1)).mesh
  /-- The same homogeneous weak boundary condition on every mesh. -/
  trace_ker : ∀ n, (level n).traceD.ker = traceSpace
  /-- At least one physical triangle on the initial mesh. -/
  initialCells : Nonempty (level 0).mesh.elems
  /-- A common positive angle floor for the initial cells. -/
  initialAngles : ∃ θ > 0, ∀ e : (level 0).mesh.elems,
    θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex (level 0).mesh e)
  /-- Every initial triangle is comparable in size to the initial mesh. -/
  initialSizes : ∃ ρ > 0, ∀ e : (level 0).mesh.elems,
    ρ * (level 0).mesh.meshSize ≤ Metric.diam ((level 0).mesh.K e)

namespace PoissonP1RedHierarchy

variable {S : Submodule ℝ H[Ω]} (R : PoissonP1RedHierarchy Ω S)

/-- The cell set is nonempty at every level of red refinement. -/
theorem nonempty_cells (n : ℕ) : Nonempty (R.level n).mesh.elems := by
  induction n with
  | zero => exact R.initialCells
  | succ n ih =>
    obtain ⟨e⟩ := ih
    exact ⟨(R.red n).cells (e, 0)⟩

/-- Red refinements give nested spaces with the common homogeneous trace. -/
theorem refines (n : ℕ) : (R.level (n + 1)).Refines (R.level n) := by
  refine ⟨fun e => ?_, (R.trace_ker n).trans (R.trace_ker (n + 1)).symm⟩
  obtain ⟨⟨K, k⟩, rfl⟩ := (R.red n).cells.surjective e
  exact ⟨K, (R.red n).closedChild_subset K k⟩

/-- The initial angle floor remains valid on all levels. -/
theorem shapeRegular : definition_1_15 (fun n => (R.level n).mesh) := by
  obtain ⟨θ, hθ, ha⟩ := R.initialAngles
  exact Chapter03.stokesTriangleRedFamily_shapeRegular (fun n => (R.level n).mesh) R.red hθ ha

/-- The initial diameter comparability constant remains valid on all levels. -/
theorem quasiUniform : definition_1_31 (fun n => (R.level n).mesh) := by
  obtain ⟨ρ, hρ, hsize⟩ := R.initialSizes
  refine ⟨ρ, hρ, fun n => ?_⟩
  induction n with
  | zero => exact hsize
  | succ n ih =>
    intro e
    obtain ⟨⟨K, k⟩, rfl⟩ := (R.red n).cells.surjective e
    rw [(R.red n).child_diam_eq_half K k, (R.red n).meshSize_eq_half, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (ih K) (by norm_num)

/-- The global mesh diameters of the supplied hierarchy tend to zero. -/
theorem meshSize_tendsto :
    Filter.Tendsto (fun n => (R.level n).mesh.meshSize) Filter.atTop (nhds 0) :=
  Chapter03.stokesTriangleRedFamily_meshSize_tendsto (fun n => (R.level n).mesh) R.red

/-- The actual level stiffness in the homogeneous nodal basis. -/
abbrev stiffness (n : ℕ) := (R.level n).stiffness

/-- The actual prolongation by evaluation of coarse hats at fine nodes. -/
def prolong (n : ℕ) := poissonP1Prolongation (R.refines n)

/-- The same physical energy is assembled on each coarse space. -/
theorem coarseMatrix_assembly (n : ℕ) :
    R.stiffness n = poissonCoarseMatrix (R.stiffness (n + 1)) (R.prolong n) :=
  (poissonP1CoarseMatrix_assembly (R.refines n)).symm

/-- Each physical level stiffness is positive definite on the homogeneous
nodal space. -/
theorem stiffness_posDef (R : PoissonP1RedHierarchy Ω traceD.ker)
    (hreg : definition_1_9 traceD traceN) (n : ℕ) : (R.stiffness n).PosDef :=
  freeStiffness_posDef (R.level n) (R.trace_ker n) hreg

/-- **Equation (2.54)** of [elman2014finite] for physical planar conforming
red hierarchies. The energy norm of the fine-minus-coarse inverse defect
is uniformly bounded in the Euclidean norm on the physical nodal loads.
The two-dimensional smoothing scale is one. -/
theorem approximation (R : PoissonP1RedHierarchy Ω traceD.ker)
    (hExt : IsSobolevExtensionDomainAll 2 Ω) (hreg : definition_1_9 traceD traceN) :
    ∃ K : ℝ, 0 ≤ K ∧
      poissonApproximationProperty (fun n => R.stiffness (n + 1)) R.prolong (fun _ => 1) K := by
  let h (n : ℕ) := (R.level (n + 1)).mesh.meshSize
  let _ (n : ℕ) : Nonempty (R.level n).mesh.elems := R.nonempty_cells n
  have hh (n : ℕ) : 0 < h n := poissonTriangleMeshSize_pos _
  have hcoarse (n : ℕ) : (R.level n).mesh.meshSize ≤ 2 * h n := by
    dsimp only [h]
    rw [(R.red n).meshSize_eq_half]
    linarith
  obtain ⟨a, _, ha, _, hM⟩ := freeMass_bounds R.level R.shapeRegular R.quasiUniform
  obtain ⟨θ₀, hθ₀, hangle⟩ := R.shapeRegular
  let θ := min θ₀ (Real.pi / 3)
  have hθ : 0 < θ := lt_min hθ₀ (by positivity)
  have hangles (n : ℕ) (e : (R.level n).mesh.elems) :
      θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex (R.level n).mesh e) :=
    (min_le_left _ _).trans (hangle n e)
  exact theorem_2_9_p1 traceD traceN hExt (fun n => R.level (n + 1)) R.level
    (fun n => (R.level (n + 1)).freeNodalBasis) (fun n => (R.level n).freeNodalBasis)
    (fun n => poissonP1_refinement_inclusion (R.refines n)) (fun n => R.trace_ker (n + 1))
    R.trace_ker h hh (fun _ => le_rfl) hcoarse hθ (min_le_right _ _) ha
    (fun n => hangles (n + 1)) hangles (fun n => R.stiffness_posDef hreg (n + 1))
    (fun n x => by
      simpa only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, WithLp.ofLp_toLp, h] using (hM (n + 1) x).1) hreg

end PoissonP1RedHierarchy

/-- Real Rayleigh bounds give a spectral interval for the scalar relaxation
matrix with denominator equal to the upper Rayleigh bound. -/
theorem poissonScalarRelaxation_spectral_from_rayleigh
    {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    {c τ : ℝ} (hτ : 0 < τ)
    (h : ∀ x : I → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x) ≤ τ * (x ⬝ᵥ x)) {t : ℝ}
    (ht : Module.End.HasEigenvalue (L (1 - τ⁻¹ • A)) t) :
    t ∈ Icc 0 (1 - c / τ) := by
  obtain ⟨v, hv⟩ := ht.exists_hasEigenvector
  have he := Module.End.mem_eigenspace_iff.mp hv.1
  rw [map_sub, map_smul, Matrix.toEuclideanLin_one, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.smul_apply] at he
  have hAv : L A v = (τ * (1 - t)) • v := calc
    _ = τ • (τ⁻¹ • L A v) := by rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
    _ = τ • (v - t • v) := by rw [← he, sub_sub_cancel]
    _ = _ := by rw [smul_sub, smul_smul, mul_sub, mul_one, sub_smul]
  have hmv : A *ᵥ v.ofLp = (τ * (1 - t)) • v.ofLp := congrArg WithLp.ofLp hAv
  have hnorm : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hvpos : 0 < v.ofLp ⬝ᵥ v.ofLp := by
    rw [hnorm]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv.2)
  have hb := h v.ofLp
  rw [hmv, dotProduct_smul, smul_eq_mul] at hb
  have hlo := le_of_mul_le_mul_right hb.1 hvpos
  have hup := le_of_mul_le_mul_right hb.2 hvpos
  have hval : t = 1 - (τ * (1 - t)) / τ := by
    field_simp [hτ.ne']
    ring
  constructor
  · rw [hval]
    exact sub_nonneg.mpr ((div_le_iff₀ hτ).2 (by rwa [one_mul]))
  · rw [hval]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hlo hτ.le) 1

set_option maxHeartbeats 1200000 in
-- Comparing the dependent nodal index types requires unfolding the level data.
/-- The physical red family has a common positive scalar relaxation denominator.
The spectrum is bounded away from the negative endpoint and has the usual
mesh-dependent gap below one. -/
theorem poissonP1RedFamily_scalarRelaxation_spectral (R : PoissonP1RedHierarchy Ω traceD.ker)
    (hreg : definition_1_9 traceD traceN) :
    ∃ τ > 0, ∃ c > 0, ∀ n (t : ℝ),
      Module.End.HasEigenvalue (L (1 - τ⁻¹ • R.stiffness n)) t →
        t ∈ Icc 0 (1 - c * (R.level n).mesh.meshSize ^ 2 / τ) := by
  let _ (n : ℕ) : Nonempty (R.level n).mesh.elems := R.nonempty_cells n
  obtain ⟨c, τ, hc, hτ, hb⟩ :=
    poissonP1FreeStiffness_rayleigh (traceD := traceD) (traceN := traceN) R.level
      R.shapeRegular R.quasiUniform R.trace_ker hreg
  exact ⟨τ, hτ, c, hc, fun n _ ht =>
    poissonScalarRelaxation_spectral_from_rayleigh (R.stiffness n) hτ (hb n) ht⟩

namespace PoissonP1RedHierarchy

variable {S : Submodule ℝ H[Ω]} (R : PoissonP1RedHierarchy Ω S)

/-- The symmetric physical V-cycle with a scalar relaxation denominator
and equal numbers of pre- and postsweeps. -/
def vCycle (τ : ℝ) (k n : ℕ) : Module.End ℝ (EuclideanSpace ℝ (R.level n).FreeNode) :=
  let B (i : ℕ) : Matrix (R.level i).FreeNode (R.level i).FreeNode ℝ := τ⁻¹ • 1
  algorithm_2_7 (fun i => L (R.stiffness i)) (fun i => L (B i)) (fun i => L (B i))
    (fun i => poissonEuclideanTransfer (R.prolong i)) k k (L (R.stiffness 0)⁻¹) n

/-- The physical W-cycle with independent pre- and postsweep counts. -/
def wCycle (τ : ℝ) (k s n : ℕ) : Module.End ℝ (EuclideanSpace ℝ (R.level n).FreeNode) :=
  let B (i : ℕ) : Matrix (R.level i).FreeNode (R.level i).FreeNode ℝ := τ⁻¹ • 1
  poissonWCycle (fun i => L (R.stiffness i)) (fun i => L (B i)) (fun i => L (B i))
    (fun i => poissonEuclideanTransfer (R.prolong i)) k s (L (R.stiffness 0)⁻¹) n

end PoissonP1RedHierarchy

set_option maxHeartbeats 2500000 in
-- Resolve the trace parameters and the physical level indices.
private theorem redScalar_enclosure (R : PoissonP1RedHierarchy Ω traceD.ker)
    (hreg : definition_1_9 traceD traceN) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ n (t : ℝ),
      Module.End.HasEigenvalue (L (1 - τ⁻¹ • R.stiffness n)) t →
        t ∈ Icc (-(0 : ℝ)) 1 := by
  obtain ⟨τ, hτ, c, hc, hs⟩ :=
    @poissonP1RedFamily_scalarRelaxation_spectral Ω σD σN traceD traceN R hreg
  refine ⟨τ, hτ, fun n t ht => ?_⟩
  have hb := hs n t ht
  exact ⟨by simpa only [neg_zero] using hb.1,
    hb.2.trans (sub_le_self _ (div_nonneg (mul_nonneg hc.le (sq_nonneg _)) hτ.le))⟩

set_option maxHeartbeats 7500000 in
-- Match the physical nodal operators with the abstract cycle operators.
/-- **Theorem 2.14** of [elman2014finite] on the physical red hierarchy
with the scalar relaxation of Theorem 2.10. One presweep threshold works
at every level and for every postsweep count. -/
theorem theorem_2_14_planarP1Red (R : PoissonP1RedHierarchy Ω traceD.ker)
    (hExt : IsSobolevExtensionDomainAll 2 Ω) (hreg : definition_1_9 traceD traceN) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ s n : ℕ, ∀ x u b : EuclideanSpace ℝ (R.level n).FreeNode,
        L (R.stiffness n) u = b →
          let A := L (R.stiffness n)
          let q := 5 / 3 * (C * Real.sqrt (τ * poissonJacobiScalarBound 0 k))
          energyNorm (𝕜 := ℝ) A (u - residualCorrection A (R.wCycle τ k s n) b x) ≤
            q * energyNorm (𝕜 := ℝ) A (u - x) ∧ q ≤ 1 / 3 := by
  obtain ⟨τ, hτ, hs⟩ := @redScalar_enclosure Ω σD σN traceD traceN R hreg
  have hApprox := @PoissonP1RedHierarchy.approximation Ω σD σN traceD traceN R hExt hreg
  obtain ⟨C, hC, ha⟩ := hApprox
  refine ⟨τ, hτ, C, hC, ?_⟩
  let Grid : ℕ → Type := fun i => (R.level i).FreeNode
  let Ft (i : ℕ) : Fintype (Grid i) := inferInstanceAs (Fintype (R.level i).FreeNode)
  let De (i : ℕ) : DecidableEq (Grid i) := inferInstanceAs (DecidableEq (R.level i).FreeNode)
  have hA (i : ℕ) : (R.stiffness i).PosDef :=
    @PoissonP1RedHierarchy.stiffness_posDef Ω σD σN traceD traceN R hreg i
  have h := @theorem_2_14_jacobi Grid Ft De R.stiffness R.prolong (fun _ => τ) (fun _ => 1)
    hA R.coarseMatrix_assembly (fun _ => hτ) (fun _ => zero_lt_one)
    τ 0 C hτ.le le_rfl zero_lt_one hC (fun _ => by simp) hs ha
  simpa only [PoissonP1RedHierarchy.wCycle] using h

set_option maxHeartbeats 7500000 in
-- The physical cycle unfolds to the same recursive operators as the algebraic theorem.
/-- **Theorem 2.15** of [elman2014finite] on the physical red hierarchy
with the scalar relaxation of Theorem 2.10. Equal positive sweep counts
give an energy contraction uniform in the number of levels. -/
theorem theorem_2_15_planarP1Red (R : PoissonP1RedHierarchy Ω traceD.ker)
    (hExt : IsSobolevExtensionDomainAll 2 Ω) (hreg : definition_1_9 traceD traceN) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ (k n : ℕ), 0 < k →
      ∀ e : EuclideanSpace ℝ (R.level n).FreeNode,
      let A := L (R.stiffness n)
      energyNorm (𝕜 := ℝ) A (residualError A (R.vCycle τ k n) e) ≤
        K / (K + (k : ℝ)) * energyNorm (𝕜 := ℝ) A e ∧ K / (K + (k : ℝ)) < 1 := by
  obtain ⟨τ, hτ, hs⟩ := @redScalar_enclosure Ω σD σN traceD traceN R hreg
  have hApprox := @PoissonP1RedHierarchy.approximation Ω σD σN traceD traceN R hExt hreg
  obtain ⟨C, hC, ha⟩ := hApprox
  let K := τ * poissonJacobiLossConstant 0 * C ^ 2
  have hK : 0 ≤ K := by dsimp [K, poissonJacobiLossConstant]; positivity
  refine ⟨τ, hτ, K, hK, fun k n hk e => ?_⟩
  have hn : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨?_, (div_lt_one (add_pos_of_nonneg_of_pos hK hn)).2 (lt_add_of_pos_right _ hn)⟩
  let Grid : ℕ → Type := fun i => (R.level i).FreeNode
  let Ft (i : ℕ) : Fintype (Grid i) := inferInstanceAs (Fintype (R.level i).FreeNode)
  let De (i : ℕ) : DecidableEq (Grid i) := inferInstanceAs (DecidableEq (R.level i).FreeNode)
  have hA (i : ℕ) : (R.stiffness i).PosDef :=
    @PoissonP1RedHierarchy.stiffness_posDef Ω σD σN traceD traceN R hreg i
  have h := @theorem_2_15 Grid Ft De R.stiffness R.prolong (fun _ => τ) (fun _ => 1)
    hA R.coarseMatrix_assembly (fun _ => hτ) (fun _ => zero_lt_one)
    τ 0 C hτ.le le_rfl zero_lt_one (fun _ => by simp) hs ha k hk n e
  simpa only [PoissonP1RedHierarchy.vCycle, K] using h

end
end ElmanSilvesterWathen.Chapter02
