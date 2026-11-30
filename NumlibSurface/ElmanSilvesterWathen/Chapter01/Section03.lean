/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Sobolev.Boundary.Polygon.PolygonTrace
import Numlib.Analysis.Sobolev.Inequality.DenyLions
import Numlib.Analysis.Sobolev.Domain.Triangulation
import Numlib.NumericalAnalysis.FiniteElement.Lagrange.SimplexLagrange
import Numlib.NumericalAnalysis.FiniteElement.Lagrange.TensorLagrange
import Numlib.Analysis.Variational.Galerkin.Basic
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section02

/-!
# Elman, Silvester and Wathen, Section 1.3: The Galerkin finite element method

For the Poisson Galerkin method the trial space is a translate of the test space by the discrete
essential lift. Testing in a basis gives the stiffness matrix and the load corrected by that lift.
On a connected domain, a partition of unity identifies the pure Neumann stiffness kernel with the
constant coefficient vectors. Testing against the constant function gives the compatibility
condition on the source and boundary flux.

Sections 1.3.1 and 1.3.3 of [elman2014finite] use linear and quadratic Lagrange elements on
triangles and tetrahedra. Barycentric coordinates give the linear vertex shapes and the quadratic
vertex and edge shapes. The degrees of freedom on any reference face determine the entire polynomial
restriction to it. The affine-face theorems of
`Numlib.NumericalAnalysis.FiniteElement.Lagrange.SimplexLagrange` compare traces represented in
distinct
element charts.

Sections 1.3.2 and 1.3.4 of [elman2014finite] construct quadrilateral and brick elements from
products of univariate Lagrange polynomials. The bilinear quadrilateral map interpolates the four
physical vertices. Its restrictions to the edges are the affine segments between the corresponding
endpoints. Nodal data on a common reference face determine the entire polynomial trace there.

On a conforming triangular mesh, the full continuous piecewise polynomial subspace of $H^1$ is
linearly equivalent to values at the distinct physical nodes. Linear and quadratic triangles satisfy
the conformity requirement. Each global basis function restricts to the appropriate local shape on
incident triangles and vanishes on the others. Essential nodal constraints give the affine space in
(1.18), with an interpolated trace on a Dirichlet part covered by mesh edges under edge unisolvence.

## Deviations from the source

* **Equation (1.28)** (reading). The delta conditions are established on a single reference
  tetrahedron. Global node identification belongs to the mesh construction.
* The separate-degree spaces are spans of products of univariate polynomials. A general element is a
  sum of such products, as described by the monomial lists in the source.

## Not formalized

* Global assembly on tetrahedral, quadrilateral and brick meshes is pending, as is invertibility of
  the bilinear map for admissible quadrilaterals.
* The essential trace comparison assumes that the prescribed boundary part is measurable and covered
  by whole mesh edges.

* **Section 1.3, spatial mesh realizations.** General fitted brick and tetrahedral trace and
  assembly results require a theory of three-dimensional mesh interfaces.
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation Polynomial

section Galerkin

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace Matrix

variable {n : ℕ} {Ω : Opens (FlowSpace n)}

local notation "H" => SobolevEuclidean n 1 2 Ω

/-- The discrete essential space of (1.18) is the translate of the homogeneous test
space by the discrete Dirichlet lift. -/
def poissonDiscreteSpaces (free : Submodule ℝ H) (lift : H) : Set H :=
  {u | u - lift ∈ free}

/-- If the homogeneous test space has zero Dirichlet trace, every element of the
affine trial space has the trace of the lift. -/
theorem poissonDiscreteSpaces_subset_trace {σD : Measure (FlowSpace n)}
    {traceD : H →L[ℝ] Lp ℝ 2 σD} {free : Submodule ℝ H} (hfree : free ≤ traceD.ker)
    (lift : H) :
    poissonDiscreteSpaces free lift ⊆ poissonEssentialTraceSpaces Ω traceD (traceD lift) := by
  intro u hu
  rw [mem_poissonEssentialTraceSpaces_iff_sub_mem Ω rfl]
  exact hfree hu

/-- The Poisson load in (1.19) consists of the volume source and the Neumann trace
pairing. -/
noncomputable def poissonLoad {σN : Measure (FlowSpace n)}
    (traceN : H →L[ℝ] Lp ℝ 2 σN) (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n))))
    (gN : Lp ℝ 2 σN) : H →L[ℝ] ℝ :=
  Elliptic.load Ω f + (innerSL ℝ gN).comp traceN

/-- **Equation (1.19)** of [elman2014finite]. The Galerkin solution lies in the
affine trial space and satisfies the weak equation against every discrete test. -/
def isPoissonGalerkinSolution (free : Submodule ℝ H) (lift : H) (load : H →L[ℝ] ℝ)
    (u : H) : Prop :=
  u ∈ poissonDiscreteSpaces free lift ∧
    ∀ v ∈ free, Elliptic.dirichletForm Ω u v = load v

/-- Subtracting the lift produces a homogeneous Galerkin problem with the corresponding
correction to the load. -/
theorem isPoissonGalerkinSolution_iff_shift (free : Submodule ℝ H) (lift : H)
    (load : H →L[ℝ] ℝ) (u : H) :
    isPoissonGalerkinSolution free lift load u ↔
      IsGalerkinSolution (Elliptic.dirichletForm Ω) (load - Elliptic.dirichletForm Ω lift)
        free (u - lift) := by
  change (u - lift ∈ free ∧ ∀ v ∈ free, Elliptic.dirichletForm Ω u v = load v) ↔
    (u - lift ∈ free ∧ ∀ v ∈ free,
      Elliptic.dirichletForm Ω (u - lift) v = (load - Elliptic.dirichletForm Ω lift) v)
  simp only [map_sub, sub_apply, sub_left_inj]

/-- The Poisson stiffness matrix is the gradient Gram matrix in the free basis. -/
noncomputable def poissonStiffness {ι : Type*} {free : Submodule ℝ H}
    (φ : Module.Basis ι ℝ free) : Matrix ι ι ℝ :=
  (Elliptic.dirichletForm Ω).gramMatrix (fun i => (φ i : H))

/-- **Equations (1.20)–(1.23)** of [elman2014finite]. The Galerkin equations in the free
basis are the stiffness matrix equations with load entries
$\ell(\phi_i)-a(u_{D,h},\phi_i)$. -/
theorem poissonGalerkinIffMatrix {ι : Type*} [Fintype ι] {free : Submodule ℝ H}
    (φ : Module.Basis ι ℝ free) (lift : H) (load : H →L[ℝ] ℝ) (ξ : ι → ℝ) :
    isPoissonGalerkinSolution free lift load (lift + ∑ j, ξ j • (φ j : H)) ↔
      (poissonStiffness φ).mulVec ξ =
        fun i => load (φ i) - Elliptic.dirichletForm Ω lift (φ i) := by
  rw [isPoissonGalerkinSolution_iff_shift, add_sub_cancel_left,
    IsGalerkinSolution.iff_gramMatrix_mulVec φ]
  rfl

set_option linter.unusedFintypeInType false in
/-- The stiffness matrix is positive definite when the gradient seminorm is positive
on every nonzero function of the test space. -/
theorem poissonStiffness_posDef {ι : Type*} [Fintype ι] {free : Submodule ℝ H}
    (φ : Module.Basis ι ℝ free)
    (hgrad : ∀ v : free, v ≠ 0 → 0 < SobolevMultiIndex.gradNorm (v : H)) :
    (poissonStiffness φ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Elliptic.dirichletForm Ω).gramMatrix_isHermitian (Elliptic.dirichletForm_isHermitian Ω)
      (fun i => (φ i : H))) fun ξ hξ => ?_
  rw [show star ξ = ξ from funext fun j => star_trivial (ξ j), poissonStiffness,
    SesqForm.dotProduct_gramMatrix_mulVec_real, Elliptic.dirichletForm_self_eq_gradNorm_sq]
  let v := φ.equivFun.symm ξ
  have he : (v : H) = ∑ j, ξ j • (φ j : H) := by
    rw [show v = ∑ j, ξ j • φ j from φ.equivFun_symm_apply ξ]
    simp
  rw [← he]
  exact pow_pos (hgrad v (by
    intro hz
    apply hξ
    exact φ.equivFun.symm.injective (hz.trans (map_zero _).symm))) 2

/-! ### The pure Neumann system -/

/-- A discrete basis is a partition of unity when the sum of its functions represents the
constant one almost everywhere on the domain. -/
abbrev IsPoissonPartitionOfUnity {ι : Type*} [Fintype ι] {free : Submodule ℝ H}
    (φ : Module.Basis ι ℝ free) : Prop :=
  SobolevMultiIndex.fn (∑ i, (φ i : H)) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] fun _ => 1

/-- The Poisson stiffness matrix is positive semidefinite, since its quadratic form is the
squared gradient seminorm of the discrete function represented by the coefficients. -/
theorem poissonStiffness_posSemidef {ι : Type*} [Finite ι] {free : Submodule ℝ H}
    (φ : Module.Basis ι ℝ free) : (poissonStiffness φ).PosSemidef := by
  let := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (SesqForm.gramMatrix_isHermitian (Elliptic.dirichletForm_isHermitian Ω) _) fun ξ => ?_
  rw [show star ξ = ξ from funext fun i => star_trivial (ξ i), poissonStiffness,
    SesqForm.dotProduct_gramMatrix_mulVec_real]
  exact Elliptic.dirichletForm_self_nonneg Ω _

private theorem coe_equivFun_symm {ι : Type*} [Fintype ι] {free : Submodule ℝ H}
    (φ : Module.Basis ι ℝ free) (ξ : ι → ℝ) :
    ((φ.equivFun.symm ξ : free) : H) = ∑ i, ξ i • (φ i : H) := by
  rw [φ.equivFun_symm_apply]
  simp

private theorem fn_equivFun_symm_const {ι : Type*} [Fintype ι] {free : Submodule ℝ H}
    (φ : Module.Basis ι ℝ free)
    (hφ : IsPoissonPartitionOfUnity φ) (c : ℝ) :
    SobolevMultiIndex.fn ((φ.equivFun.symm (c • (1 : ι → ℝ)) : free) : H) =ᵐ[
      volume.restrict (Ω : Set (FlowSpace n))] fun _ => c := by
  have he : ((φ.equivFun.symm (c • (1 : ι → ℝ)) : free) : H) =
      c • ∑ i, (φ i : H) := by
    rw [coe_equivFun_symm, Finset.smul_sum]
    simp
  rw [he]
  exact (SobolevMultiIndex.fn_smul c _).trans (hφ.mono fun x hx => by simp [hx])

private theorem exists_fn_ae_eq_const_of_dirichletForm_self_eq_zero
    (hΩ : IsPreconnected (Ω : Set (FlowSpace n))) {u : H}
    (hu : Elliptic.dirichletForm Ω u u = 0) :
    ∃ c : ℝ, SobolevMultiIndex.fn u =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] fun _ => c := by
  rw [Elliptic.dirichletForm_self_eq] at hu
  have hderiv (i : Fin n) : SobolevMultiIndex.weakDeriv u (MultiIndexLE.single i) = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hu
      i (Finset.mem_univ i)
    simpa using hi
  obtain ⟨c, hc⟩ := SobolevMultiIndex.exists_ae_eq_add_const_of_forall_fderiv_apply_ae_eq
    hΩ u (g := fun _ => 0) contDiff_const (fun i => by
      have hi : SobolevMultiIndex.weakDeriv u (MultiIndexLE.singleLE i) = 0 := hderiv i
      rw [hi]
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2)
        (μ := volume.restrict (Ω : Set (FlowSpace n)))] with x hx
      simpa using hx.symm)
  exact ⟨c, by simpa using hc⟩

private theorem dirichletForm_eq_zero_of_fn_ae_eq_const {u : H} {c : ℝ}
    (hu : SobolevMultiIndex.fn u =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] fun _ => c) (v : H) :
    Elliptic.dirichletForm Ω u v = 0 := by
  rw [Elliptic.dirichletForm_apply_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω contDiffOn_const hu i
  have hz : SobolevMultiIndex.weakDeriv u (MultiIndexLE.single i) = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [hi] with x hx
    simpa using hx
  rw [hz, inner_zero_left]

/-- **Equation (1.24)** of [elman2014finite]. On a connected open domain, the nullspace of the
Poisson stiffness matrix for a conforming discrete space with a partition-of-unity basis
is the span of the coefficient vector whose entries are all one. The partition of unity is
an almost-everywhere equality of representatives in the volume measure. -/
theorem poissonStiffness_ker {ι : Type*} [Fintype ι] {free : Submodule ℝ H}
    (φ : Module.Basis ι ℝ free) (hΩ : IsPreconnected (Ω : Set (FlowSpace n)))
    (hφ : IsPoissonPartitionOfUnity φ) :
    LinearMap.ker (poissonStiffness φ).mulVecLin = ℝ ∙ (1 : ι → ℝ) := by
  classical
  ext ξ
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  let u : free := φ.equivFun.symm ξ
  have hu : (u : H) = ∑ i, ξ i • (φ i : H) := coe_equivFun_symm φ ξ
  constructor
  · intro hξ
    have hz : Elliptic.dirichletForm Ω (u : H) u = 0 := by
      rw [hu, ← SesqForm.dotProduct_gramMatrix_mulVec_real]
      change ξ ⬝ᵥ (poissonStiffness φ).mulVec ξ = 0
      simp [hξ]
    obtain ⟨c, hc⟩ := exists_fn_ae_eq_const_of_dirichletForm_self_eq_zero hΩ hz
    refine ⟨c, φ.equivFun.symm.injective (Subtype.ext ?_)⟩
    exact SobolevMultiIndex.ext_of_fn_ae_eq ((fn_equivFun_symm_const φ hφ c).trans hc.symm)
  · rintro ⟨c, rfl⟩
    funext i
    change ((Elliptic.dirichletForm Ω).gramMatrix (fun j => (φ j : H))).mulVec
      (c • (1 : ι → ℝ)) i = 0
    rw [SesqForm.gramMatrix_mulVec_apply, ← coe_equivFun_symm]
    exact dirichletForm_eq_zero_of_fn_ae_eq_const (fn_equivFun_symm_const φ hφ c) _

/-- On a nonempty connected open domain the Neumann stiffness nullspace has dimension one.
A partition of unity on such a domain forces the basis to be nonempty. -/
theorem poissonStiffness_ker_finrank {ι : Type*} [Fintype ι]
    {free : Submodule ℝ H} (φ : Module.Basis ι ℝ free)
    (hΩ : IsConnected (Ω : Set (FlowSpace n))) (hφ : IsPoissonPartitionOfUnity φ) :
    Module.finrank ℝ (LinearMap.ker (poissonStiffness φ).mulVecLin) = 1 := by
  have hι : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.mp h
    have : (ae (volume.restrict (Ω : Set (FlowSpace n)))).NeBot :=
      ae_restrict_neBot.mpr (Ω.isOpen.measure_ne_zero volume hΩ.nonempty)
    have hsum : SobolevMultiIndex.fn (0 : H) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))]
        fun _ => 1 := by
      simpa only [IsPoissonPartitionOfUnity, Finset.sum_of_isEmpty] using hφ
    obtain ⟨x, hx⟩ := (SobolevMultiIndex.fn_zero.symm.trans hsum).exists
    exact zero_ne_one hx
  rw [poissonStiffness_ker φ hΩ.isPreconnected hφ]
  apply finrank_span_singleton
  intro h
  obtain ⟨i⟩ := hι
  exact one_ne_zero (congrFun h i)

/-- The connected pure Neumann stiffness system is solvable exactly for right-hand sides
whose entries sum to zero. -/
theorem poissonStiffness_mulVec_exists_iff {ι : Type*} [Fintype ι]
    {free : Submodule ℝ H} (φ : Module.Basis ι ℝ free)
    (hΩ : IsPreconnected (Ω : Set (FlowSpace n)))
    (hφ : IsPoissonPartitionOfUnity φ) (b : ι → ℝ) :
    (∃ ξ : ι → ℝ, (poissonStiffness φ).mulVec ξ = b) ↔ ∑ i, b i = 0 := by
  classical
  let A := poissonStiffness φ
  let L := A.toEuclideanLin
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 (1 : ι → ℝ)
  have hsym : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (poissonStiffness_posSemidef φ).isHermitian
  have hker : L.ker = ℝ ∙ e := by
    ext x
    change x ∈ A.toEuclideanLin.ker ↔ _
    rw [LinearMap.mem_ker, Matrix.toEuclideanLin_apply, WithLp.toLp_eq_zero]
    change WithLp.ofLp x ∈ A.mulVecLin.ker ↔ _
    rw [show A.mulVecLin.ker = ℝ ∙ (1 : ι → ℝ) from poissonStiffness_ker φ hΩ hφ,
      Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    refine exists_congr fun c => ?_
    change WithLp.ofLp (c • e) = WithLp.ofLp x ↔ c • e = x
    exact (WithLp.ofLp_injective 2).eq_iff
  have hrange : L.kerᗮ = L.range := by
    rw [LinearMap.orthogonal_ker, hsym.adjoint_eq]
  calc
    (∃ ξ : ι → ℝ, A.mulVec ξ = b) ↔ WithLp.toLp 2 b ∈ L.range := by
      constructor
      · rintro ⟨ξ, hξ⟩
        exact ⟨WithLp.toLp 2 ξ, congrArg (WithLp.toLp 2) hξ⟩
      · rintro ⟨x, hx⟩
        exact ⟨WithLp.ofLp x, WithLp.toLp_injective 2 hx⟩
    _ ↔ ∑ i, b i = 0 := by
      rw [← hrange, hker, Submodule.mem_orthogonal_singleton_iff_inner_right,
        EuclideanSpace.real_inner_eq_sum]
      simp [e]

/-- Once a pure Neumann stiffness system has one solution, its solutions are exactly that
solution plus constant coefficient vectors. -/
theorem poissonStiffness_mulVec_eq_iff_add_const {ι : Type*} [Fintype ι]
    {free : Submodule ℝ H} (φ : Module.Basis ι ℝ free)
    (hΩ : IsPreconnected (Ω : Set (FlowSpace n)))
    (hφ : IsPoissonPartitionOfUnity φ) {b η : ι → ℝ} (hη : (poissonStiffness φ).mulVec η = b)
    (ξ : ι → ℝ) :
    (poissonStiffness φ).mulVec ξ = b ↔ ∃ c : ℝ, ξ = η + c • (1 : ι → ℝ) := by
  have he : (poissonStiffness φ).mulVec ξ = b ↔
      ξ - η ∈ (poissonStiffness φ).mulVecLin.ker := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hη, sub_eq_zero]
  rw [he, poissonStiffness_ker φ hΩ hφ, Submodule.mem_span_singleton]
  exact exists_congr fun c => by
    rw [eq_comm, sub_eq_iff_eq_add, add_comm]

/-- For a partition-of-unity basis, the sum of the discrete pure Neumann loads is the
integral of the source over the domain plus the integral of the Neumann datum over the
full boundary. The trace of the volume class of one is one on the boundary. -/
theorem sum_poissonLoad_eq_total {ι : Type*} [Fintype ι] {free : Submodule ℝ H}
    (φ : Module.Basis ι ℝ free)
    (hφ : IsPoissonPartitionOfUnity φ) {B : BoundaryData Ω} (T : B.TraceFamily)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))) (g : Lp ℝ 2 B.σ) :
    (∑ i, poissonLoad (T.traceL 2 ENNReal.ofNat_ne_top) f g (φ i : H)) =
      (∫ x in (Ω : Set (FlowSpace n)), f x) + ∫ x, g x ∂B.σ := by
  rw [← map_sum]
  let u : H := ∑ i, (φ i : H)
  let trace := T.traceL 2 ENNReal.ofNat_ne_top
  change Elliptic.load Ω f u + ⟪g, trace u⟫_ℝ = _
  rw [Elliptic.load_apply, L2.inner_eq_integral_mul]
  have hT := T.traceL_ae_eq 2 ENNReal.ofNat_ne_top u (fun _ => 1) hφ continuousOn_const
  refine congrArg₂ (· + ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
  · filter_upwards [hφ] with x hx
    simp [u, hx]
  · filter_upwards [hT] with x hx
    simp [trace, hx]

/-- **Equations (1.24)–(1.25)** of [elman2014finite]. The discrete pure Neumann
problem on a connected open domain, with a conforming basis forming a partition of unity,
has a solution if and only if the total source and Neumann flux sum to zero.
The surface trace is taken on the entire boundary. -/
theorem pureNeumannDiscreteCompatibility {ι : Type*} [Fintype ι] {free : Submodule ℝ H}
    (φ : Module.Basis ι ℝ free)
    (hΩ : IsPreconnected (Ω : Set (FlowSpace n)))
    (hφ : IsPoissonPartitionOfUnity φ) {B : BoundaryData Ω} (T : B.TraceFamily)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))) (g : Lp ℝ 2 B.σ) :
    (∃ ξ : ι → ℝ, (poissonStiffness φ).mulVec ξ =
      fun i => poissonLoad (T.traceL 2 ENNReal.ofNat_ne_top) f g (φ i : H)) ↔
      (∫ x in (Ω : Set (FlowSpace n)), f x) + ∫ x, g x ∂B.σ = 0 := by
  rw [poissonStiffness_mulVec_exists_iff φ hΩ hφ, sum_poissonLoad_eq_total φ hφ T f g]

/-- The pure Neumann Galerkin problem with zero lift has a solution exactly when the total
volume source and full-boundary flux sum to zero. -/
theorem pureNeumannDiscreteGalerkinCompatibility {ι : Type*} [Fintype ι] {free : Submodule ℝ H}
    (φ : Module.Basis ι ℝ free) (hΩ : IsPreconnected (Ω : Set (FlowSpace n)))
    (hφ : IsPoissonPartitionOfUnity φ) {B : BoundaryData Ω} (T : B.TraceFamily)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))) (g : Lp ℝ 2 B.σ) :
    (∃ u : H, isPoissonGalerkinSolution free 0 (poissonLoad (T.traceL 2 ENNReal.ofNat_ne_top) f g)
      u) ↔ (∫ x in (Ω : Set (FlowSpace n)), f x) + ∫ x, g x ∂B.σ = 0 := by
  let ℓ := poissonLoad (T.traceL 2 ENNReal.ofNat_ne_top) f g
  rw [← pureNeumannDiscreteCompatibility φ hΩ hφ T f g]
  have hcoeff (ξ : ι → ℝ) :
      isPoissonGalerkinSolution free 0 ℓ (∑ i, ξ i • (φ i : H)) ↔
        (poissonStiffness φ).mulVec ξ = fun i => ℓ (φ i : H) := by
    simpa using poissonGalerkinIffMatrix φ 0 ℓ ξ
  constructor
  · rintro ⟨u, hu⟩
    have hmem : u ∈ free := by simpa [poissonDiscreteSpaces] using hu.1
    let ξ := φ.equivFun ⟨u, hmem⟩
    have hrepr : u = ∑ i, ξ i • (φ i : H) := by
      simpa only [ξ, LinearEquiv.symm_apply_apply] using coe_equivFun_symm φ ξ
    exact ⟨ξ, (hcoeff ξ).mp (hrepr ▸ hu)⟩
  · rintro ⟨ξ, hξ⟩
    exact ⟨_, (hcoeff ξ).mpr hξ⟩

end Galerkin

/-! ### Local simplex elements -/

/-- The local $P_p$ space in [elman2014finite], §§1.3.1 and 1.3.3, consists of reference
polynomials of total degree at most $p$ in $d$ Cartesian coordinates. For $d=2,3$
and $p=1,2$ these are the linear and quadratic triangle and tetrahedron spaces. -/
noncomputable abbrev simplicialNodalSpaces (d p : ℕ) := SimplexLagrange.space d p

/-- **Equation (1.28)** of [elman2014finite], on a reference tetrahedron. The linear
vertex shapes, given by the barycentric coordinates, satisfy the delta conditions. -/
theorem equation_1_28 :
    IsNodalBasis (SimplexLagrange.p1Node (d := 3))
      (fun i x => MvPolynomial.eval x (SimplexLagrange.bary i)) :=
  SimplexLagrange.p1_isNodal 3

/-- The $P_1$ and $P_2$ spaces of a triangle have dimensions $3$ and $6$. The
corresponding tetrahedral spaces have dimensions $4$ and $10$. -/
theorem simplicial_element_dimensions :
    Module.finrank ℝ (simplicialNodalSpaces 2 1) = 3 ∧
      Module.finrank ℝ (simplicialNodalSpaces 2 2) = 6 ∧
      Module.finrank ℝ (simplicialNodalSpaces 3 1) = 4 ∧
      Module.finrank ℝ (simplicialNodalSpaces 3 2) = 10 := by
  refine ⟨SimplexLagrange.finrank_space_one 2, ?_, SimplexLagrange.finrank_space_one 3, ?_⟩
  · exact (SimplexLagrange.finrank_space_two 2).trans (by decide)
  · exact (SimplexLagrange.finrank_space_two 3).trans (by decide)

/-! ### Tensor-product elements -/

/-- The two univariate nodes for bilinear and trilinear approximation. -/
def q1Axis : Fin 2 → ℝ := ![-1, 1]

/-- The endpoint and midpoint nodes for biquadratic and triquadratic approximation. -/
def q2Axis : Fin 3 → ℝ := ![-1, 0, 1]

/-- The endpoints are distinct. -/
theorem q1Axis_injective : Function.Injective q1Axis := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [q1Axis] at h

/-- The endpoints and midpoint are distinct. -/
theorem q2Axis_injective : Function.Injective q2Axis := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [q2Axis] at h

/-- On the reference square, $Q_p$ consists of polynomials of degree at most $p$
in each of the two coordinates. -/
noncomputable abbrev quadrilateralNodalSpaces (p : ℕ) :=
  TensorLagrange.space ℝ (Fin 2) (p + 1)

/-- On the reference brick, $Q_p$ consists of polynomials of degree at most $p$
in each of the three coordinates. -/
noncomputable abbrev brickNodalSpaces (p : ℕ) :=
  TensorLagrange.space ℝ (Fin 3) (p + 1)

/-- The $Q_1$ vertices in the cyclic order of Figure 1.10. The bits select
the left or right endpoint in each of the two coordinates. -/
def quadrilateralVertexIndex : Fin 4 → Fin 2 → Fin 2 :=
  ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]

/-- The cyclic $Q_1$ basis of the quadrilateral. -/
noncomputable def quadrilateralShape (i : Fin 4) (x : Fin 2 → ℝ) : ℝ :=
  TensorLagrange.shape q1Axis (quadrilateralVertexIndex i) x

private lemma q1_factor_left (x : ℝ) :
    (Lagrange.basis Finset.univ q1Axis 0).eval x = (1 - x) / 2 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Lagrange.basis_pair_left (by decide)]
  norm_num [Lagrange.basisDivisor, q1Axis]
  ring

private lemma q1_factor_right (x : ℝ) :
    (Lagrange.basis Finset.univ q1Axis 1).eval x = (1 + x) / 2 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Lagrange.basis_pair_right (by decide)]
  norm_num [Lagrange.basisDivisor, q1Axis]
  ring

/-- **Equation (1.26)** of [elman2014finite]. The four tensor shape functions have the
displayed bilinear formulas in cyclic vertex order. -/
theorem equation_1_26 (i : Fin 4) (ξ η : ℝ) :
    quadrilateralShape i ![ξ, η] =
      ![(ξ - 1) * (η - 1) / 4, -(ξ + 1) * (η - 1) / 4,
        (ξ + 1) * (η + 1) / 4, -(ξ - 1) * (η + 1) / 4] i := by
  fin_cases i <;>
    simp [quadrilateralShape, TensorLagrange.shape, Fin.prod_univ_two,
      quadrilateralVertexIndex, q1_factor_left, q1_factor_right] <;> ring

/-- The bilinear map of (1.27) from reference coordinates to the quadrilateral with four
given vertices, in the same order as the shape functions of (1.26). -/
noncomputable def quadrilateralMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (vertex : Fin 4 → E) (x : Fin 2 → ℝ) : E :=
  ∑ i, quadrilateralShape i x • vertex i

/-- **Equation (1.27)** of [elman2014finite] in real coordinates. Each physical coordinate
is the bilinear interpolation of its four vertex values. -/
theorem equation_1_27 (vertex : Fin 4 → Fin 2 → ℝ) (x : Fin 2 → ℝ) (j : Fin 2) :
    quadrilateralMap vertex x j = ∑ i, vertex i j * quadrilateralShape i x := by
  simp [quadrilateralMap, Finset.sum_apply, mul_comm]

/-- The reference square in (1.26)–(1.27), including its edges. -/
def quadrilateralReferenceSquare : Set (Fin 2 → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- A physical shape function is obtained by applying the reference shape in the
inverse coordinates of the element map. The same construction applies to both
bilinear and biquadratic shapes. -/
def quadrilateralMappedShape {E : Type*}
    (referenceCoords : E → Fin 2 → ℝ) (shape : (Fin 2 → ℝ) → ℝ) : E → ℝ :=
  shape ∘ referenceCoords

/-- Pulling a physical shape function back along the element map recovers its reference
shape wherever the coordinate map is a left inverse. -/
theorem quadrilateralMappedShape_comp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (vertex : Fin 4 → E) (referenceCoords : E → Fin 2 → ℝ)
    (h : Set.LeftInvOn referenceCoords (quadrilateralMap vertex) quadrilateralReferenceSquare)
    (shape : (Fin 2 → ℝ) → ℝ) :
    Set.EqOn (quadrilateralMappedShape referenceCoords shape ∘ quadrilateralMap vertex)
      shape quadrilateralReferenceSquare := by
  intro x hx
  exact congrArg shape (h hx)

/-- The restriction of the bilinear map to the bottom edge is the affine parametrization
from the first to the second vertex. -/
theorem quadrilateralMap_bottom {E : Type*} [AddCommGroup E] [Module ℝ E]
    (vertex : Fin 4 → E) (t : ℝ) :
    quadrilateralMap vertex ![t, -1] =
      ((1 - t) / 2) • vertex 0 + ((1 + t) / 2) • vertex 1 := by
  rw [quadrilateralMap, Fin.sum_univ_four]
  simp [equation_1_26]
  module

/-- The right edge maps to the affine segment from the second to the third vertex. -/
theorem quadrilateralMap_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (vertex : Fin 4 → E) (t : ℝ) :
    quadrilateralMap vertex ![1, t] =
      ((1 - t) / 2) • vertex 1 + ((1 + t) / 2) • vertex 2 := by
  rw [quadrilateralMap, Fin.sum_univ_four]
  simp [equation_1_26]
  module

/-- The top edge maps to the affine segment from the fourth to the third vertex. -/
theorem quadrilateralMap_top {E : Type*} [AddCommGroup E] [Module ℝ E]
    (vertex : Fin 4 → E) (t : ℝ) :
    quadrilateralMap vertex ![t, 1] =
      ((1 - t) / 2) • vertex 3 + ((1 + t) / 2) • vertex 2 := by
  rw [quadrilateralMap, Fin.sum_univ_four]
  simp [equation_1_26]
  module

/-- The left edge maps to the affine segment from the first to the fourth vertex. -/
theorem quadrilateralMap_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (vertex : Fin 4 → E) (t : ℝ) :
    quadrilateralMap vertex ![-1, t] =
      ((1 - t) / 2) • vertex 0 + ((1 + t) / 2) • vertex 3 := by
  rw [quadrilateralMap, Fin.sum_univ_four]
  simp [equation_1_26]
  module

/-- The $Q_2$ shape functions on the square are nodal on the three-by-three grid
of corner, edge-midpoint and centroid nodes. -/
theorem quadrilateralQ2_isNodal :
    IsNodalBasis (TensorLagrange.node (ι := Fin 2) q2Axis) (TensorLagrange.shape q2Axis) :=
  TensorLagrange.isNodalBasis q2Axis_injective

/-- The $Q_1$ brick shape functions are nodal on the eight corner nodes. -/
theorem brickQ1_isNodal :
    IsNodalBasis (TensorLagrange.node (ι := Fin 3) q1Axis) (TensorLagrange.shape q1Axis) :=
  TensorLagrange.isNodalBasis q1Axis_injective

/-- The $Q_2$ brick shape functions are nodal on the Cartesian grid of twenty-seven nodes. -/
theorem brickQ2_isNodal :
    IsNodalBasis (TensorLagrange.node (ι := Fin 3) q2Axis) (TensorLagrange.shape q2Axis) :=
  TensorLagrange.isNodalBasis q2Axis_injective

/-- The square has four $Q_1$ nodes and nine $Q_2$ nodes. The brick has eight $Q_1$ nodes
and twenty-seven $Q_2$ nodes. -/
theorem tensor_grid_node_counts :
    Fintype.card (Fin 2 → Fin 2) = 4 ∧ Fintype.card (Fin 2 → Fin 3) = 9 ∧
      Fintype.card (Fin 3 → Fin 2) = 8 ∧ Fintype.card (Fin 3 → Fin 3) = 27 := by
  norm_num [Fintype.card_fun]

private lemma finrank_box_space {m d : ℕ} {axis : Fin m → ℝ}
    (h : Function.Injective axis) :
    Module.finrank ℝ (TensorLagrange.space ℝ (Fin d) m) = m ^ d := by
  calc
    _ = Module.finrank ℝ (TensorLagrange.space ℝ (Fin d) (Fintype.card (Fin m))) :=
      congrArg (fun k => Module.finrank ℝ (TensorLagrange.space ℝ (Fin d) k))
        (Fintype.card_fin m).symm
    _ = _ := by simpa using TensorLagrange.finrank_space (ι := Fin d) h

/-- The dimensions of $Q_1$ and $Q_2$ on the square and on the brick are
respectively $4,9$ and $8,27$. -/
theorem tensor_element_dimensions :
    Module.finrank ℝ (quadrilateralNodalSpaces 1) = 4 ∧
      Module.finrank ℝ (quadrilateralNodalSpaces 2) = 9 ∧
      Module.finrank ℝ (brickNodalSpaces 1) = 8 ∧
      Module.finrank ℝ (brickNodalSpaces 2) = 27 :=
  ⟨finrank_box_space (d := 2) q1Axis_injective, finrank_box_space (d := 2) q2Axis_injective,
    finrank_box_space (d := 3) q1Axis_injective, finrank_box_space (d := 3) q2Axis_injective⟩

section GlobalTriangleNodes

open EuclideanSpace MvPolynomial MeasureTheory Set TopologicalSpace

variable {Ω : Opens (FlowSpace 2)} (𝒯 : Triangulation Ω)

/-- The position of a local node in a physical triangle. -/
noncomputable def trianglePhysicalNode {I : ℕ} (xhat : Fin I → FlowSpace 2)
    (T : 𝒯.elems) (i : Fin I) : FlowSpace 2 :=
  𝒯.linearPart T (xhat i) + T.1 0

/-- Global nodes identify local nodes precisely when their positions coincide. -/
noncomputable def TriangleGlobalNode {I : ℕ} (xhat : Fin I → FlowSpace 2) :=
  Set.range (fun q : 𝒯.elems × Fin I => trianglePhysicalNode 𝒯 xhat q.1 q.2)

noncomputable instance {I : ℕ} (xhat : Fin I → FlowSpace 2) :
    Fintype (TriangleGlobalNode 𝒯 xhat) :=
  (Set.finite_range (fun q : 𝒯.elems × Fin I => trianglePhysicalNode 𝒯 xhat q.1 q.2)).fintype

/-- The local-to-global node map. -/
noncomputable def triangleGlobalNode {I : ℕ} (xhat : Fin I → FlowSpace 2)
    (T : 𝒯.elems) (i : Fin I) : TriangleGlobalNode 𝒯 xhat :=
  ⟨trianglePhysicalNode 𝒯 xhat T i, ⟨(T, i), rfl⟩⟩

/-- Local shape data for a conforming polynomial element on a triangle mesh. -/
structure ConformingTriangleElement (k I : ℕ) where
  node : Fin I → FlowSpace 2
  shape : Fin I → FlowSpace 2 → ℝ
  node_mem : ∀ i, node i ∈ closure (referenceTriangle : Set (FlowSpace 2))
  nodal : IsNodalBasis node shape
  conforming : 𝒯.IsConformingElement node shape
  polynomial : ∀ i, ∃ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ k ∧
    ∀ x : FlowSpace 2, shape i x = eval (fun j => x j) q
  reproduce : ∀ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ k → ∀ x : FlowSpace 2,
    nodalInterp node shape (fun y => eval (fun j => y j) q) x = eval (fun j => x j) q

variable {𝒯} {k I : ℕ} (E : ConformingTriangleElement 𝒯 k I)

private theorem triangleGlobalNode_mem_closure (i : TriangleGlobalNode 𝒯 E.node) :
    i.val ∈ closure (Ω : Set (FlowSpace 2)) := by
  obtain ⟨⟨T, j⟩, hj⟩ := i.property
  rw [← hj]
  exact 𝒯.closedK_subset_closure T (𝒯.node_mem_closedK E.node E.node_mem T j)

/-- Extend global coefficient data by zero away from mesh nodes. -/
noncomputable def triangleNodalData (a : TriangleGlobalNode 𝒯 E.node → ℝ) :
    FlowSpace 2 → ℝ := by
  classical
  exact fun x => if hx : x ∈ Set.range (fun q : 𝒯.elems × Fin I =>
    trianglePhysicalNode 𝒯 E.node q.1 q.2) then a ⟨x, hx⟩ else 0

/-- The global triangular nodal extension takes the prescribed coefficient at each physical
cell node. -/
@[simp] theorem triangleNodalData_apply_node (a : TriangleGlobalNode 𝒯 E.node → ℝ)
    (T : 𝒯.elems) (j : Fin I) :
    triangleNodalData E a (trianglePhysicalNode 𝒯 E.node T j) =
      a (triangleGlobalNode 𝒯 E.node T j) := by
  classical
  unfold triangleNodalData
  exact dite_eq_left (triangleGlobalNode 𝒯 E.node T j).property

/-- Evaluation at each distinct physical node identifies the full conforming
piecewise polynomial subspace of $H^1$ with the global nodal coefficients. -/
noncomputable def globalSimplicialNodalSpaces :
    𝒯.polySpace 2 k ≃ₗ[ℝ] (TriangleGlobalNode 𝒯 E.node → ℝ) := by
  let evalNodes : 𝒯.polySpace 2 k →ₗ[ℝ] (TriangleGlobalNode 𝒯 E.node → ℝ) :=
    { toFun := fun w i => 𝒯.polySpaceRep 2 w i.val
      map_add' := by
        intro w v
        funext i
        obtain ⟨⟨T, j⟩, hj⟩ := i.property
        simp only [Pi.add_apply, ← hj]
        exact congrFun ((𝒯.nodalValues 2 E.node E.node_mem k).map_add w v) (T, j)
      map_smul' := by
        intro c w
        funext i
        obtain ⟨⟨T, j⟩, hj⟩ := i.property
        simp only [RingHom.id_apply, Pi.smul_apply, ← hj]
        exact congrFun ((𝒯.nodalValues 2 E.node E.node_mem k).map_smul c w) (T, j) }
  refine LinearEquiv.ofBijective evalNodes ⟨?_, ?_⟩
  · intro w v h
    apply 𝒯.nodalValues_injective 2 E.conforming E.node_mem E.reproduce
    funext q
    exact congrFun h (triangleGlobalNode 𝒯 E.node q.1 q.2)
  · intro a
    let g := triangleNodalData E a
    have hcont (i : Fin I) : Continuous (E.shape i) := by
      obtain ⟨q, _, hq⟩ := E.polynomial i
      rw [show E.shape i = _ from funext hq]
      exact q.continuous_eval.comp (continuous_pi fun j => (EuclideanSpace.proj j).continuous)
    have hc := 𝒯.continuousOn_globalInterp E.node E.shape E.conforming hcont g
    obtain ⟨w, hw, hrep⟩ := 𝒯.exists_mem_polySpace 2 hc
      (𝒯.globalInterp_isPiecewisePoly E.conforming E.polynomial g)
    refine ⟨⟨w, hw⟩, ?_⟩
    funext i
    change 𝒯.polySpaceRep 2 ⟨w, hw⟩ i.val = a i
    rw [𝒯.polySpaceRep_eqOn 2 ⟨w, hw⟩ hc hrep (triangleGlobalNode_mem_closure E i)]
    obtain ⟨⟨T, j⟩, hj⟩ := i.property
    have hi : triangleGlobalNode 𝒯 E.node T j = i := Subtype.ext hj
    rw [← hi]
    change 𝒯.globalInterp E.node E.shape g (trianglePhysicalNode 𝒯 E.node T j) = _
    rw [trianglePhysicalNode, 𝒯.globalInterp_eq_of_mem_closedK E.node E.shape E.conforming T g
      (𝒯.node_mem_closedK E.node E.node_mem T j),
      𝒯.localInterp_apply_node E.node E.shape E.nodal T g j]
    exact triangleNodalData_apply_node E a T j

/-- Evaluation of a global simplicial nodal space element at a node is its polynomial
coefficient there. -/
@[simp] theorem globalSimplicialNodalSpaces_apply (w : 𝒯.polySpace 2 k)
    (i : TriangleGlobalNode 𝒯 E.node) :
    globalSimplicialNodalSpaces E w i = 𝒯.polySpaceRep 2 w i.val := rfl

/-- On each closed element the assembled function is the pulled-back local interpolant,
with coefficients supplied by the local-to-global map. -/
theorem globalNodalInterp_on_cell (a : TriangleGlobalNode 𝒯 E.node → ℝ)
    (T : 𝒯.elems) {x : FlowSpace 2} (hx : x ∈ 𝒯.closedK T) :
    𝒯.polySpaceRep 2 ((globalSimplicialNodalSpaces E).symm a) x =
      ∑ j, E.shape j ((𝒯.linearPart T).symm (x - T.1 0)) * a (triangleGlobalNode 𝒯 E.node T j) := by
  let w := (globalSimplicialNodalSpaces E).symm a
  rw [← 𝒯.globalInterp_eqOn_closure_of_isPiecewisePoly E.conforming E.node_mem E.reproduce
    (𝒯.isPiecewisePoly_polySpaceRep 2 w) (𝒯.closedK_subset_closure T hx),
    𝒯.globalInterp_eq_of_mem_closedK E.node E.shape E.conforming T (𝒯.polySpaceRep 2 w) hx]
  rw [𝒯.localInterp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact congrFun ((globalSimplicialNodalSpaces E).apply_symm_apply a)
    (triangleGlobalNode 𝒯 E.node T j)

/-- The global basis indexed by distinct mesh nodes. -/
noncomputable def globalNodalBasis :
    Module.Basis (TriangleGlobalNode 𝒯 E.node) ℝ (𝒯.polySpace 2 k) :=
  Module.Basis.ofEquivFun (globalSimplicialNodalSpaces E)

/-- The number of independent degrees of freedom is the number of distinct mesh nodes. -/
theorem finrank_globalSimplicialNodalSpaces :
    Module.finrank ℝ (𝒯.polySpace 2 k) = Fintype.card (TriangleGlobalNode 𝒯 E.node) :=
  Module.finrank_eq_card_basis (globalNodalBasis E)

/-- If a triangle omits a node, the associated basis function vanishes on the entire
closed triangle, including its edges. -/
theorem globalNodalBasis_eq_zero_on_cell (i : TriangleGlobalNode 𝒯 E.node)
    (T : 𝒯.elems) (hi : i ∉ Set.range (triangleGlobalNode 𝒯 E.node T)) :
    Set.EqOn (𝒯.polySpaceRep 2 (globalNodalBasis E i)) 0 (𝒯.closedK T) := by
  classical
  intro x hx
  rw [globalNodalBasis, Module.Basis.coe_ofEquivFun, globalNodalInterp_on_cell E _ T hx]
  apply Finset.sum_eq_zero
  intro j _
  have hj : triangleGlobalNode 𝒯 E.node T j ≠ i := fun h => hi ⟨j, h⟩
  simp [Pi.single_eq_of_ne hj]

/-- The local-to-global node map remains injective within an individual cell. -/
theorem triangleGlobalNode_injective (T : 𝒯.elems) :
    Function.Injective (triangleGlobalNode 𝒯 E.node T) := by
  intro i j h
  have hp := congrArg Subtype.val h
  change 𝒯.linearPart T (E.node i) + T.1 0 = 𝒯.linearPart T (E.node j) + T.1 0 at hp
  have hn := (𝒯.linearPart T).injective (add_right_cancel hp)
  by_contra hij
  have hzero := E.nodal.eval_of_ne i j hij
  rw [← hn, E.nodal.eval_self] at hzero
  exact one_ne_zero hzero

/-- Restricting an incident global basis function to the closed element gives
the affine pullback of the corresponding reference shape. -/
theorem globalNodalBasis_on_incident_cell (T : 𝒯.elems) (j : Fin I) {x : FlowSpace 2}
    (hx : x ∈ 𝒯.closedK T) :
    𝒯.polySpaceRep 2 (globalNodalBasis E (triangleGlobalNode 𝒯 E.node T j)) x =
      E.shape j ((𝒯.linearPart T).symm (x - T.1 0)) := by
  classical
  rw [globalNodalBasis, Module.Basis.coe_ofEquivFun, globalNodalInterp_on_cell E _ T hx,
    Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    simp [Pi.single_eq_of_ne (fun h => hlj (triangleGlobalNode_injective E T h))]
  · simp

/-- Open-cell support in the almost-everywhere form used by element assembly. -/
theorem globalNodalBasis_ae_eq_zero_on_cell (i : TriangleGlobalNode 𝒯 E.node)
    (T : 𝒯.elems) (hi : i ∉ Set.range (triangleGlobalNode 𝒯 E.node T)) :
    SobolevMultiIndex.fn (globalNodalBasis E i : 𝒯.polySpace 2 k).val
      =ᵐ[MeasureTheory.volume.restrict (𝒯.K T)] 0 := by
  refine ((𝒯.fn_ae_eq_polySpaceRep 2 (globalNodalBasis E i)).filter_mono
    (MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono (𝒯.K_subset T) le_rfl))).trans ?_
  exact (MeasureTheory.ae_restrict_iff' (𝒯.Kopens T).isOpen.measurableSet).2
    (Filter.Eventually.of_forall fun _ hx =>
      globalNodalBasis_eq_zero_on_cell E i T hi (𝒯.K_subset_closedK T hx))


/-- Boundary trace support on a measurable boundary portion carried by one closed cell. -/
theorem globalNodalBasis_trace_ae_eq_zero_on_cell {B : BoundaryData Ω} (tr : B.TraceFamily)
    {Γ : Set (FlowSpace 2)} (hΓ : MeasurableSet Γ)
    (i : TriangleGlobalNode 𝒯 E.node) (T : 𝒯.elems) (hΓT : Γ ⊆ 𝒯.closedK T)
    (hi : i ∉ Set.range (triangleGlobalNode 𝒯 E.node T)) :
    (poissonBoundaryTrace tr Γ (globalNodalBasis E i).val : FlowSpace 2 → ℝ)
      =ᵐ[B.σ.restrict Γ] 0 := by
  let w := globalNodalBasis E i
  refine (poissonBoundaryTrace_ae_eq tr Γ w.val).trans
    (((tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top w.val _ (𝒯.fn_ae_eq_polySpaceRep 2 w)
      (𝒯.continuousOn_polySpaceRep 2 w)).filter_mono (ae_mono Measure.restrict_le_self)).trans ?_)
  filter_upwards [ae_restrict_mem hΓ] with x hx
  exact globalNodalBasis_eq_zero_on_cell E i T hi (hΓT hx)

private theorem eval_bary_eq_baryCoord (i : Fin 3) (x : FlowSpace 2) :
    eval (fun j => x j) (SimplexLagrange.bary i) = baryCoord i x := by
  fin_cases i
  · change MvPolynomial.eval (fun j => x j) (1 - ∑ j : Fin 2, X j) = 1 - x 0 - x 1
    simp [Fin.sum_univ_two]
    ring
  · exact eval_X 0
  · exact eval_X 1

private theorem p1Node_eq_referenceTriangleVertex (i : Fin 3) :
    SimplexLagrange.p1Node i = fun j => referenceTriangleVertex i j := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [SimplexLagrange.p1Node, SimplexLagrange.point,
    referenceTriangleVertex]

/-- The reference linear element on a conforming triangular mesh. -/
noncomputable def conformingTriangleP1 (𝒯 : Triangulation Ω) :
    ConformingTriangleElement 𝒯 1 3 where
  node := referenceTriangleVertex
  shape := baryCoord
  node_mem := referenceTriangleVertex_mem_closure
  nodal := isNodalBasis_baryCoord
  conforming := 𝒯.isConformingElement_linear
  polynomial i := ⟨SimplexLagrange.bary i, SimplexLagrange.totalDegree_bary i,
    fun x => (eval_bary_eq_baryCoord i x).symm⟩
  reproduce q hq x := by
    have h := (SimplexLagrange.p1_eval_eq_nodalInterp
      (⟨q, (mem_restrictTotalDegree _ _ _).mpr hq⟩ : SimplexLagrange.space 2 1)
      (fun j => x j)).symm
    simpa only [nodalInterp_apply, p1Node_eq_referenceTriangleVertex, eval_bary_eq_baryCoord] using h

/-- The global basis is delta-nodal at the distinct physical mesh nodes. -/
theorem globalNodalBasis_eval (i j : TriangleGlobalNode 𝒯 E.node) [DecidableEq
    (TriangleGlobalNode 𝒯 E.node)] :
    𝒯.polySpaceRep 2 (globalNodalBasis E i) j.val = if j = i then 1 else 0 := by
  rw [← globalSimplicialNodalSpaces_apply E, globalNodalBasis, Module.Basis.coe_ofEquivFun,
    LinearEquiv.apply_symm_apply, Pi.single_apply]

/-- Relative to the closed domain, the support of a nodal function
is contained in the union of closed elements incident to its node. -/
theorem globalNodalBasis_patch (i : TriangleGlobalNode 𝒯 E.node) :
    Function.support (𝒯.polySpaceRep 2 (globalNodalBasis E i)) ∩
        closure (Ω : Set (FlowSpace 2)) ⊆
      ⋃ T : {T : 𝒯.elems // i ∈ Set.range (triangleGlobalNode 𝒯 E.node T)}, 𝒯.closedK T.val := by
  classical
  intro x hx
  obtain ⟨T, hT⟩ := Set.mem_iUnion.mp (𝒯.closure_eq_iUnion_closedK ▸ hx.2)
  by_cases hi : i ∈ Set.range (triangleGlobalNode 𝒯 E.node T)
  · exact Set.mem_iUnion.mpr ⟨⟨T, hi⟩, hT⟩
  · exact (hx.1 (globalNodalBasis_eq_zero_on_cell E i T hi hT)).elim

/-- The closure of the nonzero set in the domain is still contained in the closed nodal patch. -/
theorem globalNodalBasis_closed_patch (i : TriangleGlobalNode 𝒯 E.node) :
    closure (Function.support (𝒯.polySpaceRep 2 (globalNodalBasis E i)) ∩
      closure (Ω : Set (FlowSpace 2))) ⊆
        ⋃ T : {T : 𝒯.elems // i ∈ Set.range (triangleGlobalNode 𝒯 E.node T)}, 𝒯.closedK T.val :=
  closure_minimal (globalNodalBasis_patch E i) (isClosed_iUnion_of_finite fun T =>
    𝒯.isClosed_closedK T.val)

/-- The assembled nodal functions sum to one on the closed domain.
This follows from reproduction of the constant polynomial. -/
theorem globalNodalBasis_partitionOfUnity {x : FlowSpace 2}
    (hx : x ∈ closure (Ω : Set (FlowSpace 2))) :
    ∑ i, 𝒯.polySpaceRep 2 (globalNodalBasis E i) x = 1 := by
  classical
  obtain ⟨T, hT⟩ := Set.mem_iUnion.mp (𝒯.closure_eq_iUnion_closedK ▸ hx)
  have hconst := E.reproduce 1 (by simp) ((𝒯.linearPart T).symm (x - T.1 0))
  simp only [nodalInterp_apply, map_one, smul_eq_mul, mul_one] at hconst
  calc
    _ = ∑ i, ∑ j, E.shape j ((𝒯.linearPart T).symm (x - T.1 0)) *
        (Pi.single i (1 : ℝ) : TriangleGlobalNode 𝒯 E.node → ℝ) (triangleGlobalNode 𝒯 E.node T j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [globalNodalBasis, Module.Basis.coe_ofEquivFun, globalNodalInterp_on_cell E (Pi.single i 1) T hT]
    _ = ∑ j, E.shape j ((𝒯.linearPart T).symm (x - T.1 0)) := by
      rw [Finset.sum_comm]
      simp [Pi.single_apply, eq_comm]
    _ = 1 := hconst


/-- The assembled basis meets the partition-of-unity hypothesis of the pure Neumann result. -/
theorem globalNodalBasis_isPoissonPartitionOfUnity :
    IsPoissonPartitionOfUnity (globalNodalBasis E) := by
  classical
  let φ := globalNodalBasis E
  have hsum (s : Finset (TriangleGlobalNode 𝒯 E.node)) :
      SobolevMultiIndex.fn (∑ i ∈ s, (φ i).val)
        =ᵐ[volume.restrict (Ω : Set (FlowSpace 2))]
          fun x => ∑ i ∈ s, 𝒯.polySpaceRep 2 (φ i) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (SobolevMultiIndex.fn_zero (F := ℝ)
        (b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)).trans
        (Filter.Eventually.of_forall fun _ => by rfl)
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine (SobolevMultiIndex.fn_add _ _).trans ?_
      filter_upwards [𝒯.fn_ae_eq_polySpaceRep 2 (φ i), ih] with x hx hxs
      simp only [Pi.add_apply, hx, hxs]
  refine (hsum Finset.univ).trans ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact globalNodalBasis_partitionOfUnity E (subset_closure hx)

/-- The reference linear triangle is unisolvent on each edge. -/
theorem poissonP1_isEdgeUnisolvent :
    IsEdgeUnisolvent referenceTriangleVertex baryCoord := by
  intro a b _ v hv x hx
  let P := referenceTriangleVertex a
  let Q := referenceTriangleVertex b
  change x ∈ segment ℝ P Q at hx
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  have ha : v P = 0 := hv a (left_mem_segment ℝ _ _)
  have hb : v Q = 0 := hv b (right_mem_segment ℝ _ _)
  have hshape (i : Fin 3) : baryCoord i (AffineMap.lineMap P Q t) =
      (1 - t) * baryCoord i P + t * baryCoord i Q := by
    rw [AffineMap.lineMap_apply_module]
    fin_cases i <;> simp [baryCoord, PiLp.add_apply, PiLp.smul_apply]
    ring
  change Approximation.nodalInterp referenceTriangleVertex baryCoord v
    (AffineMap.lineMap P Q t) = 0
  calc
    _ = (1 - t) * Approximation.nodalInterp referenceTriangleVertex baryCoord v P +
        t * Approximation.nodalInterp referenceTriangleVertex baryCoord v Q := by
      simp only [Approximation.nodalInterp_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
        hshape, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by
      rw [show _ = v P from isNodalBasis_baryCoord.nodalInterp_apply_node v a,
        show _ = v Q from isNodalBasis_baryCoord.nodalInterp_apply_node v b, ha, hb]
      ring

open SimplexLagrange in
private noncomputable def quadraticTriangleIndex :
    Fin (Fintype.card (P2Index 2)) ≃ P2Index 2 := (Fintype.equivFin _).symm

/-- The six vertex and edge-midpoint nodes of the reference quadratic triangle. -/
noncomputable def quadraticTriangleNode
    (i : Fin (Fintype.card (SimplexLagrange.P2Index 2))) : FlowSpace 2 :=
  WithLp.toLp 2 (SimplexLagrange.p2Node (quadraticTriangleIndex i))

/-- The quadratic Lagrange shape attached to a reference triangle node. -/
noncomputable def quadraticTriangleShape
    (i : Fin (Fintype.card (SimplexLagrange.P2Index 2))) (x : FlowSpace 2) : ℝ :=
  eval (fun j => x j) (SimplexLagrange.p2Shape (quadraticTriangleIndex i))

private theorem quadraticTriangleNodal :
    IsNodalBasis quadraticTriangleNode quadraticTriangleShape where
  eval_self i := (SimplexLagrange.p2_isNodal 2).eval_self (quadraticTriangleIndex i)
  eval_of_ne _i _j h := (SimplexLagrange.p2_isNodal 2).eval_of_ne _ _
    (fun he => h (quadraticTriangleIndex.injective he))

private theorem quadraticTriangleNode_mem i :
    quadraticTriangleNode i ∈ closure (referenceTriangle : Set (FlowSpace 2)) := by
  have h (j : Fin 3) : 0 ≤ baryCoord j (quadraticTriangleNode i) := by
    rw [← eval_bary_eq_baryCoord]
    exact SimplexLagrange.p2Node_mem (quadraticTriangleIndex i) j
  apply mem_closure_referenceTriangle
  exact ⟨h 1, h 2, by have h0 := h 0; change 0 ≤ 1 - _ - _ at h0; linarith⟩

/-- The index of a vertex in the six-node reference quadratic triangle. -/
noncomputable def triangleP2VertexIndex (a : Fin 3) :
    Fin (Fintype.card (SimplexLagrange.P2Index 2)) :=
  quadraticTriangleIndex.symm (.inl a)

/-- The vertex indices recover the actual vertices of the reference triangle. -/
@[simp] theorem quadraticTriangleNode_vertex (a : Fin 3) :
    quadraticTriangleNode (triangleP2VertexIndex a) = referenceTriangleVertex a := by
  apply WithLp.ofLp_injective
  change SimplexLagrange.p2Node (quadraticTriangleIndex (triangleP2VertexIndex a)) = _
  rw [triangleP2VertexIndex, Equiv.apply_symm_apply]
  exact p1Node_eq_referenceTriangleVertex a

private theorem quadraticTriangle_vertex (𝒯 : Triangulation Ω) (T : 𝒯.elems)
    (v : FlowSpace 2 → ℝ) (a : Fin 3) :
    𝒯.localInterp quadraticTriangleNode quadraticTriangleShape T v (T.1 a) = v (T.1 a) := by
  have h := 𝒯.localInterp_apply_node _ _ quadraticTriangleNodal T v (triangleP2VertexIndex a)
  rwa [quadraticTriangleNode_vertex, 𝒯.affine_referenceTriangleVertex] at h

private theorem baryCoord_reference_edge (a b : Fin 3) (hab : a ≠ b) (s : ℝ) (j : Fin 3) :
    baryCoord j (referenceTriangleVertex a + s •
      (referenceTriangleVertex b - referenceTriangleVertex a)) =
      if j = a then 1 - s else if j = b then s else 0 := by
  rw [baryCoord_lineMap, baryCoord_apply_vertex, baryCoord_apply_vertex]
  by_cases hja : j = a
  · subst j
    simp [hab, sub_eq_add_neg]
  · simp [hja]

private noncomputable def referenceEdge (a b : Fin 3) (hab : a ≠ b) :
    SimplexLagrange.Edge 2 :=
  ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hab]⟩⟩

/-- The restriction of the reference quadratic interpolant to a side is the
one-dimensional quadratic interpolant through the endpoints and midpoint. -/
theorem referenceTriangleP2Interp_on_edge (v : FlowSpace 2 → ℝ) (a b : Fin 3)
    (hab : a ≠ b) (s : ℝ) :
    nodalInterp quadraticTriangleNode quadraticTriangleShape v
      (referenceTriangleVertex a + s • (referenceTriangleVertex b - referenceTriangleVertex a)) =
      (1 - s) * (2 * (1 - s) - 1) * v (referenceTriangleVertex a) +
      s * (2 * s - 1) * v (referenceTriangleVertex b) +
      4 * ((1 - s) * s) * v ((1 / 2 : ℝ) • (referenceTriangleVertex a + referenceTriangleVertex b)) := by
  let y := referenceTriangleVertex a + s • (referenceTriangleVertex b - referenceTriangleVertex a)
  let e := referenceEdge a b hab
  let f (j : SimplexLagrange.P2Index 2) :=
    eval (fun l => y l) (SimplexLagrange.p2Shape j) *
      v (WithLp.toLp 2 (SimplexLagrange.p2Node j))
  rw [nodalInterp_apply]
  change ∑ j, f (quadraticTriangleIndex j) = _
  rw [Equiv.sum_comp]
  have hsub : ({.inl a, .inl b, .inr e} : Finset (SimplexLagrange.P2Index 2)) ⊆
      Finset.univ := Finset.subset_univ _
  classical
  rw [← Finset.sum_subset hsub]
  · have hv (j : Fin 3) :
        WithLp.toLp 2 (SimplexLagrange.p1Node j) = referenceTriangleVertex j :=
      WithLp.ofLp_injective 2 (p1Node_eq_referenceTriangleVertex j)
    have he : e.val = {a, b} := rfl
    have hcoord (j : Fin 3) : eval (fun l => y l) (SimplexLagrange.bary j) =
        (if j = a then 1 - s else if j = b then s else 0) :=
      (eval_bary_eq_baryCoord j y).trans (baryCoord_reference_edge a b hab s j)
    have hm : WithLp.toLp 2 (SimplexLagrange.p2Node (.inr e)) =
        (1 / 2 : ℝ) • (referenceTriangleVertex a + referenceTriangleVertex b) := by
      rw [SimplexLagrange.p2Node_edge_eq_midpoint e hab rfl, WithLp.toLp_smul,
        WithLp.toLp_add, hv, hv]
    have hv' (j : Fin 3) : WithLp.toLp 2 (SimplexLagrange.p2Node (.inl j)) =
        referenceTriangleVertex j := hv j
    simp [f, SimplexLagrange.p2Shape, hcoord, hab, Ne.symm hab, hm, he, hv', add_assoc]
  · intro j _ hj
    have hzero : eval (fun l => y l) (SimplexLagrange.p2Shape j) = 0 := by
      rcases j with j | edge
      · have hja : j ≠ a := fun h => hj (by simp [h])
        have hjb : j ≠ b := fun h => hj (by simp [h])
        have hz : eval (fun l => y l) (SimplexLagrange.bary j) = 0 := by
          rw [eval_bary_eq_baryCoord]
          exact (baryCoord_reference_edge a b hab s j).trans (by simp [hja, hjb])
        simp [SimplexLagrange.p2Shape, hz]
      · have hne : edge.val ≠ {a, b} := by
          intro he
          have h : edge = e := Subtype.ext he
          exact hj (by simp [h])
        have hnot : ¬ edge.val ⊆ {a, b} :=
          fun h => hne (Finset.eq_of_subset_of_card_le h (by simp [edge.card, hab]))
        obtain ⟨j, hjin, hjout⟩ := Finset.not_subset.mp hnot
        have hja : j ≠ a := fun h => hjout (by simp [h])
        have hjb : j ≠ b := fun h => hjout (by simp [h])
        have hz : eval (fun l => y l) (SimplexLagrange.bary j) = 0 := by
          rw [eval_bary_eq_baryCoord]
          exact (baryCoord_reference_edge a b hab s j).trans (by simp [hja, hjb])
        simp only [SimplexLagrange.p2Shape, map_mul, MvPolynomial.eval_C, map_prod]
        rw [Finset.prod_eq_zero hjin hz, mul_zero]
    exact mul_eq_zero.mpr (Or.inl hzero)

/-- The index of the midpoint of a side in the six-node reference triangle. -/
noncomputable def triangleP2MidpointIndex (a b : Fin 3) (hab : a ≠ b) :
    Fin (Fintype.card (SimplexLagrange.P2Index 2)) :=
  quadraticTriangleIndex.symm (.inr (referenceEdge a b hab))

/-- A quadratic reference edge node is the midpoint of its two vertices. -/
theorem quadraticTriangleNode_midpoint (a b : Fin 3) (hab : a ≠ b) :
    quadraticTriangleNode (triangleP2MidpointIndex a b hab) =
      (1 / 2 : ℝ) • (referenceTriangleVertex a + referenceTriangleVertex b) := by
  unfold quadraticTriangleNode triangleP2MidpointIndex
  rw [Equiv.apply_symm_apply, SimplexLagrange.p2Node_edge_eq_midpoint _ hab rfl,
    WithLp.toLp_smul, WithLp.toLp_add, p1Node_eq_referenceTriangleVertex,
    p1Node_eq_referenceTriangleVertex]

/-- The reference quadratic triangle is unisolvent on each edge. -/
theorem poissonP2_isEdgeUnisolvent : IsEdgeUnisolvent quadraticTriangleNode quadraticTriangleShape := by
  intro a b hab v hv x hx
  have ha := hv (triangleP2VertexIndex a) (by rw [quadraticTriangleNode_vertex]; exact left_mem_segment ℝ _ _)
  have hb := hv (triangleP2VertexIndex b) (by rw [quadraticTriangleNode_vertex]; exact right_mem_segment ℝ _ _)
  have hc := hv (triangleP2MidpointIndex a b hab) (by
    rw [quadraticTriangleNode_midpoint]
    simpa only [midpoint_eq_smul_add, invOf_eq_inv, one_div] using
      midpoint_mem_segment (𝕜 := ℝ) (referenceTriangleVertex a) (referenceTriangleVertex b))
  rw [quadraticTriangleNode_vertex] at ha hb
  rw [quadraticTriangleNode_midpoint] at hc
  rw [segment_eq_image'] at hx
  obtain ⟨s, _, rfl⟩ := hx
  rw [referenceTriangleP2Interp_on_edge v a b hab s, ha, hb, hc]
  ring

/-- The concrete conforming linear and quadratic triangle bases satisfy
the reference edge hypothesis of the nodal trace interpolation theorem. -/
theorem triangleLagrange_edgeUnisolvent :
    IsEdgeUnisolvent referenceTriangleVertex baryCoord ∧
      IsEdgeUnisolvent quadraticTriangleNode quadraticTriangleShape :=
  ⟨poissonP1_isEdgeUnisolvent, poissonP2_isEdgeUnisolvent⟩

/-- The nodes of the quadratic reference interpolant on a given edge are
exactly its two endpoint nodes and its midpoint node. -/
theorem quadraticTriangleNode_mem_edge_iff (a b : Fin 3) (hab : a ≠ b)
    (i : Fin (Fintype.card (SimplexLagrange.P2Index 2))) :
    quadraticTriangleNode i ∈ segment ℝ (referenceTriangleVertex a) (referenceTriangleVertex b) ↔
      i = triangleP2VertexIndex a ∨ i = triangleP2VertexIndex b ∨
        i = triangleP2MidpointIndex a b hab := by
  classical
  constructor
  · intro hx
    rw [segment_eq_image'] at hx
    obtain ⟨t, _, ht⟩ := hx
    have hf : SimplexLagrange.p2Node (quadraticTriangleIndex i) ∈
        SimplexLagrange.referenceFace {a, b} := by
      refine ⟨SimplexLagrange.p2Node_mem _, fun j hj => ?_⟩
      have hja : j ≠ a := fun h => hj (by simp [h])
      have hjb : j ≠ b := fun h => hj (by simp [h])
      change eval (fun l => quadraticTriangleNode i l) (SimplexLagrange.bary j) = 0
      rw [eval_bary_eq_baryCoord, ← ht, baryCoord_reference_edge a b hab t j]
      simp [hja, hjb]
    have hs := (SimplexLagrange.p2Node_mem_face_iff _ _).mp hf
    cases he : quadraticTriangleIndex i with
    | inl j =>
        rw [he, SimplexLagrange.nodeSupport, Finset.singleton_subset_iff, Finset.mem_insert,
          Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact Or.inl (quadraticTriangleIndex.eq_symm_apply.mpr he)
        · exact Or.inr (Or.inl (quadraticTriangleIndex.eq_symm_apply.mpr he))
    | inr e =>
        rw [he, SimplexLagrange.nodeSupport] at hs
        have heq : e = referenceEdge a b hab := by
          apply Subtype.ext
          change e.val = {a, b}
          exact Finset.eq_of_subset_of_card_le hs (by simp [e.card, hab])
        rw [heq] at he
        exact Or.inr (Or.inr (quadraticTriangleIndex.eq_symm_apply.mpr he))
  · rintro (rfl | rfl | rfl)
    · rw [quadraticTriangleNode_vertex]
      exact left_mem_segment ℝ _ _
    · rw [quadraticTriangleNode_vertex]
      exact right_mem_segment ℝ _ _
    · rw [quadraticTriangleNode_midpoint]
      simpa only [midpoint_eq_smul_add, invOf_eq_inv, one_div] using
        midpoint_mem_segment (𝕜 := ℝ) (referenceTriangleVertex a) (referenceTriangleVertex b)

private theorem quadraticTriangle_edge (𝒯 : Triangulation Ω) (T : 𝒯.elems)
    (v : FlowSpace 2 → ℝ) (a b : Fin 3) (hab : a ≠ b) (s : ℝ) :
    𝒯.localInterp quadraticTriangleNode quadraticTriangleShape T v
      (T.1 a + s • (T.1 b - T.1 a)) =
      (1 - s) * (2 * (1 - s) - 1) * v (T.1 a) +
      s * (2 * s - 1) * v (T.1 b) +
      4 * ((1 - s) * s) * v ((1 / 2 : ℝ) • (T.1 a + T.1 b)) := by
  let y := referenceTriangleVertex a + s • (referenceTriangleVertex b - referenceTriangleVertex a)
  have hy : (𝒯.linearPart T).symm (T.1 a + s • (T.1 b - T.1 a) - T.1 0) = y := by
    rw [← 𝒯.affine_vertex_lineMap, 𝒯.affine_symm]
  rw [𝒯.localInterp_eq_nodalInterp_comp, hy,
    referenceTriangleP2Interp_on_edge _ a b hab s]
  have hm : 𝒯.linearPart T ((1 / 2 : ℝ) • (referenceTriangleVertex a + referenceTriangleVertex b)) +
      T.1 0 = (1 / 2 : ℝ) • (T.1 a + T.1 b) := by
    rw [map_smul, map_add, ← 𝒯.affine_referenceTriangleVertex T a,
      ← 𝒯.affine_referenceTriangleVertex T b]
    module
  rw [𝒯.affine_referenceTriangleVertex, 𝒯.affine_referenceTriangleVertex, hm]

/-- The quadratic nodal element is conforming. On a common edge the local interpolants
are determined by the two shared endpoints and their shared midpoint. -/
noncomputable def conformingTriangleP2 (𝒯 : Triangulation Ω) :
    ConformingTriangleElement 𝒯 2 (Fintype.card (SimplexLagrange.P2Index 2)) where
  node := quadraticTriangleNode
  shape := quadraticTriangleShape
  node_mem := quadraticTriangleNode_mem
  nodal := quadraticTriangleNodal
  conforming := by
    intro v T T' x hx hx'
    change 𝒯.localInterp _ _ T v x = 𝒯.localInterp _ _ T' v x
    by_cases hTT' : T = T'
    · subst T'; rfl
    rcases 𝒯.conforming' hTT' hx hx' with ⟨a, b, rfl, hab⟩ |
      ⟨a, b, a', b', hab, ha, hb, hseg⟩
    · rw [quadraticTriangle_vertex, hab, quadraticTriangle_vertex]
    · have hab' : a' ≠ b' := by
        intro h
        apply hab
        have he : T.1 a = T.1 b := ha.trans (h ▸ hb.symm)
        rw [← 𝒯.affine_referenceTriangleVertex T a, ← 𝒯.affine_referenceTriangleVertex T b] at he
        have hr := (𝒯.linearPart T).injective (add_right_cancel he)
        have hnod := congrArg (baryCoord a) hr
        rw [baryCoord_apply_vertex, baryCoord_apply_vertex, ite_eq_left rfl] at hnod
        by_contra hne
        simp [hne] at hnod
      rw [segment_eq_image'] at hseg
      obtain ⟨s, -, rfl⟩ := hseg
      rw [quadraticTriangle_edge 𝒯 T v a b hab, ha, hb,
        quadraticTriangle_edge 𝒯 T' v a' b' hab']
  polynomial i := ⟨_, SimplexLagrange.totalDegree_p2Shape (quadraticTriangleIndex i), fun _ => rfl⟩
  reproduce q hq x := by
    have h := (SimplexLagrange.p2_eval_eq_nodalInterp
      (⟨q, (mem_restrictTotalDegree _ _ _).mpr hq⟩ : SimplexLagrange.space 2 2)
      (fun j => x j)).symm
    simp only [nodalInterp_apply] at h ⊢
    rw [← h]
    exact Equiv.sum_comp quadraticTriangleIndex (fun i =>
      eval (fun j => x j) (SimplexLagrange.p2Shape i) • eval (SimplexLagrange.p2Node i) q)


/-- The two endpoint indices and the midpoint index identify the actual
physical quadratic interpolation nodes on a mesh side. -/
theorem triangleP2PhysicalNode_mem_edge_iff (𝒯 : Triangulation Ω) (T : 𝒯.elems)
    (a b : Fin 3) (hab : a ≠ b) (i : Fin (Fintype.card (SimplexLagrange.P2Index 2))) :
    trianglePhysicalNode 𝒯 (conformingTriangleP2 𝒯).node T i ∈ segment ℝ (T.val a) (T.val b) ↔
      i = triangleP2VertexIndex a ∨ i = triangleP2VertexIndex b ∨
        i = triangleP2MidpointIndex a b hab := by
  rw [← quadraticTriangleNode_mem_edge_iff a b hab i]
  change 𝒯.linearPart T (quadraticTriangleNode i) + T.val 0 ∈ segment ℝ (T.val a) (T.val b) ↔ _
  rw [segment_eq_image', segment_eq_image']
  constructor
  · rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, (𝒯.linearPart T).injective
      (add_right_cancel ((𝒯.affine_vertex_lineMap T a b s).trans hx))⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, (𝒯.affine_vertex_lineMap T a b s).symm.trans
      (congrArg (fun y => 𝒯.linearPart T y + T.val 0) hx)⟩

/-- The vertex index of the reference $P_2$ element maps to the physical
vertex, as does the corresponding $P_1$ index. -/
theorem triangleP2PhysicalNode_vertex (𝒯 : Triangulation Ω) (T : 𝒯.elems) (a : Fin 3) :
    trianglePhysicalNode 𝒯 (conformingTriangleP2 𝒯).node T (triangleP2VertexIndex a) = T.val a := by
  change 𝒯.linearPart T (quadraticTriangleNode (triangleP2VertexIndex a)) + T.val 0 = _
  rw [quadraticTriangleNode_vertex, 𝒯.affine_referenceTriangleVertex]

/-- The physical $P_2$ side node is the geometric midpoint of that side. -/
theorem triangleP2PhysicalNode_midpoint (𝒯 : Triangulation Ω) (T : 𝒯.elems)
    (a b : Fin 3) (hab : a ≠ b) :
    trianglePhysicalNode 𝒯 (conformingTriangleP2 𝒯).node T (triangleP2MidpointIndex a b hab) =
      midpoint ℝ (T.val a) (T.val b) := by
  change 𝒯.linearPart T (quadraticTriangleNode (triangleP2MidpointIndex a b hab)) + T.val 0 = _
  rw [quadraticTriangleNode_midpoint, midpoint_eq_smul_add, invOf_eq_inv, one_div,
    map_smul, map_add, ← 𝒯.affine_referenceTriangleVertex T a, ← 𝒯.affine_referenceTriangleVertex T b]
  module

/-- On each physical edge, the local $P_2$ interpolant uses exactly the data
at the two endpoint nodes and their geometric midpoint. -/
theorem triangleP2LocalInterp_on_edge (𝒯 : Triangulation Ω) (T : 𝒯.elems)
    (g : FlowSpace 2 → ℝ) (a b : Fin 3) (hab : a ≠ b) (s : ℝ) :
    𝒯.localInterp (conformingTriangleP2 𝒯).node (conformingTriangleP2 𝒯).shape T g
      (T.val a + s • (T.val b - T.val a)) =
      (1 - s) * (2 * (1 - s) - 1) * g (T.val a) +
      s * (2 * s - 1) * g (T.val b) +
      4 * ((1 - s) * s) * g (midpoint ℝ (T.val a) (T.val b)) := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  have h := quadraticTriangle_edge 𝒯 T g a b hab s
  rw [one_div] at h
  exact h

/-- A global node lying in a closed cell occurs among that cell's local nodes.
The assembled basis would otherwise both vanish on the cell and take the value one at the node. -/
theorem triangleGlobalNode_mem_closedK_iff (T : 𝒯.elems)
    (j : TriangleGlobalNode 𝒯 E.node) :
    j.val ∈ 𝒯.closedK T ↔ j ∈ Set.range (triangleGlobalNode 𝒯 E.node T) := by
  classical
  constructor
  · intro hx
    by_contra hn
    have h0 := globalNodalBasis_eq_zero_on_cell E j T hn hx
    have h1 : 𝒯.polySpaceRep 2 (globalNodalBasis E j) j.val = 1 := by
      rw [globalNodalBasis_eval, ite_eq_left rfl]
    exact zero_ne_one (h0.symm.trans h1)
  · rintro ⟨a, rfl⟩
    exact 𝒯.node_mem_closedK E.node E.node_mem T a

/-- The global quadratic nodes on a mesh side are precisely the global
identifications of its two endpoint nodes and its midpoint node. -/
theorem triangleP2GlobalNode_mem_edge_iff (𝒯 : Triangulation Ω) (T : 𝒯.elems)
    (a b : Fin 3) (hab : a ≠ b) (j : TriangleGlobalNode 𝒯 (conformingTriangleP2 𝒯).node) :
    j.val ∈ segment ℝ (T.val a) (T.val b) ↔
      j = triangleGlobalNode 𝒯 (conformingTriangleP2 𝒯).node T (triangleP2VertexIndex a) ∨
      j = triangleGlobalNode 𝒯 (conformingTriangleP2 𝒯).node T (triangleP2VertexIndex b) ∨
      j = triangleGlobalNode 𝒯 (conformingTriangleP2 𝒯).node T (triangleP2MidpointIndex a b hab) := by
  constructor
  · intro hx
    obtain ⟨i, rfl⟩ := (triangleGlobalNode_mem_closedK_iff (conformingTriangleP2 𝒯) T j).mp
      (𝒯.segment_subset_closedK T a b hx)
    rcases (triangleP2PhysicalNode_mem_edge_iff 𝒯 T a b hab i).mp hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact (triangleP2PhysicalNode_mem_edge_iff 𝒯 T a b hab _).mpr (Or.inl rfl)
    · exact (triangleP2PhysicalNode_mem_edge_iff 𝒯 T a b hab _).mpr (Or.inr (Or.inl rfl))
    · exact (triangleP2PhysicalNode_mem_edge_iff 𝒯 T a b hab _).mpr (Or.inr (Or.inr rfl))

/-- Essential nodal constraints on a prescribed part of the boundary. -/
noncomputable def triangleFreeNodalSpace (Γ : Set (FlowSpace 2)) : Submodule ℝ (𝒯.polySpace 2 k) where
  carrier := {w | ∀ i : TriangleGlobalNode 𝒯 E.node, i.val ∈ Γ →
    globalSimplicialNodalSpaces E w i = 0}
  zero_mem' := by
    intro i _
    rw [map_zero, Pi.zero_apply]
  add_mem' := by
    intro u v hu hv i hi
    rw [map_add, Pi.add_apply, hu i hi, hv i hi, add_zero]
  smul_mem' := by
    intro c u hu i hi
    rw [map_smul, Pi.smul_apply, hu i hi, smul_zero]

/-- A discrete lift with prescribed data at the essential nodes and zero at the other nodes. -/
noncomputable def triangleEssentialNodalLift (Γ : Set (FlowSpace 2)) (g : FlowSpace 2 → ℝ) :
    𝒯.polySpace 2 k := by
  classical
  exact (globalSimplicialNodalSpaces E).symm fun i => if i.val ∈ Γ then g i.val else 0

/-- The translate of the homogeneous nodal space by the lift is exactly the family with
the prescribed nodal values, as in (1.18). -/
theorem triangle_mem_essentialNodalSpace_iff (Γ : Set (FlowSpace 2)) (g : FlowSpace 2 → ℝ)
    (w : 𝒯.polySpace 2 k) :
    w - triangleEssentialNodalLift E Γ g ∈ triangleFreeNodalSpace E Γ ↔
      ∀ i : TriangleGlobalNode 𝒯 E.node, i.val ∈ Γ → 𝒯.polySpaceRep 2 w i.val = g i.val := by
  classical
  change (∀ i : TriangleGlobalNode 𝒯 E.node, i.val ∈ Γ →
    globalSimplicialNodalSpaces E (w - triangleEssentialNodalLift E Γ g) i = 0) ↔ _
  simp only [map_sub, Pi.sub_apply, triangleEssentialNodalLift, LinearEquiv.apply_symm_apply]
  constructor <;> intro h i hi <;> specialize h i hi
  · simpa only [ite_eq_left hi, sub_eq_zero, globalSimplicialNodalSpaces_apply] using h
  · simpa only [ite_eq_left hi, sub_eq_zero, globalSimplicialNodalSpaces_apply] using h

/-- Essential values on each designated closed edge determine the interpolated
trace on the measured Dirichlet part. The measured part can omit endpoints,
while the nodal constraints include the endpoint nodes. -/
theorem globalNodalTraceInterpolation {B : BoundaryData Ω} (tr : B.TraceFamily)
    {Γ Γnodes : Set (FlowSpace 2)} (hΓ : MeasurableSet Γ)
    (hedge : ∀ x ∈ Γ, ∃ (T : 𝒯.elems) (a b : Fin 3), a ≠ b ∧
      x ∈ segment ℝ (T.1 a) (T.1 b) ∧ segment ℝ (T.1 a) (T.1 b) ⊆ Γnodes)
    (hunis : IsEdgeUnisolvent E.node E.shape) {g : FlowSpace 2 → ℝ} (w : 𝒯.polySpace 2 k)
    (hw : ∀ i : TriangleGlobalNode 𝒯 E.node, i.val ∈ Γnodes → 𝒯.polySpaceRep 2 w i.val = g i.val) :
    (poissonBoundaryTrace tr Γ w.val : FlowSpace 2 → ℝ) =ᵐ[B.σ.restrict Γ]
      𝒯.globalInterp E.node E.shape g := by
  refine (poissonBoundaryTrace_ae_eq tr Γ w.val).trans
    (((tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top w.val _ (𝒯.fn_ae_eq_polySpaceRep 2 w)
      (𝒯.continuousOn_polySpaceRep 2 w)).filter_mono (ae_mono Measure.restrict_le_self)).trans ?_)
  filter_upwards [ae_restrict_mem hΓ] with x hx
  obtain ⟨T, a, b, hab, hxs, hseg⟩ := hedge x hx
  have hxT := 𝒯.segment_subset_closedK T a b hxs
  rw [← 𝒯.globalInterp_eqOn_closure_of_isPiecewisePoly E.conforming E.node_mem E.reproduce
    (𝒯.isPiecewisePoly_polySpaceRep 2 w) (𝒯.closedK_subset_closure T hxT),
    𝒯.globalInterp_eq_of_mem_closedK E.node E.shape E.conforming T _ hxT,
    𝒯.globalInterp_eq_of_mem_closedK E.node E.shape E.conforming T _ hxT]
  classical
  let d : FlowSpace 2 → ℝ := fun y => if y ∈ Γnodes then 0 else 𝒯.polySpaceRep 2 w y - g y
  have hd : 𝒯.localInterp E.node E.shape T d x = 0 :=
    𝒯.localInterp_eq_zero_of_mem_segment E.node E.shape hunis T hab
      (fun y hy => by simp [d, hseg hy]) hxs
  apply sub_eq_zero.mp
  rw [𝒯.localInterp_apply] at hd
  rw [𝒯.localInterp_apply, 𝒯.localInterp_apply, ← Finset.sum_sub_distrib]
  convert hd using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub]
  congr 1
  by_cases hj : (triangleGlobalNode 𝒯 E.node T j).val ∈ Γnodes
  · change 𝒯.polySpaceRep 2 w (triangleGlobalNode 𝒯 E.node T j).val -
      g (triangleGlobalNode 𝒯 E.node T j).val = d (triangleGlobalNode 𝒯 E.node T j).val
    simp [d, hj, hw _ hj]
  · exact (ite_eq_right hj).symm


/-- The homogeneous nodal constraints on the designated closed edges give
zero trace on the measured Dirichlet boundary part. -/
theorem triangleFreeNodalSpace_le_traceKer {B : BoundaryData Ω} (tr : B.TraceFamily)
    {Γ Γnodes : Set (FlowSpace 2)} (hΓ : MeasurableSet Γ)
    (hedge : ∀ x ∈ Γ, ∃ (T : 𝒯.elems) (a b : Fin 3), a ≠ b ∧
      x ∈ segment ℝ (T.1 a) (T.1 b) ∧ segment ℝ (T.1 a) (T.1 b) ⊆ Γnodes)
    (hunis : IsEdgeUnisolvent E.node E.shape) :
    (triangleFreeNodalSpace E Γnodes).map (𝒯.polySpace 2 k).subtype ≤
      (poissonBoundaryTrace tr Γ).ker := by
  rintro _ ⟨w, hw, rfl⟩
  change poissonBoundaryTrace tr Γ w.val = 0
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  simpa only [Triangulation.globalInterp_zero] using
    globalNodalTraceInterpolation E tr hΓ hedge hunis (g := 0) w hw


/-- The essential nodal set associated with designated whole edges of a triangle mesh.
It includes the endpoints even when the measured boundary part omits them. -/
def triangleEssentialEdgeUnion (𝒯 : Triangulation Ω)
    (edges : Finset (𝒯.elems × Fin 3)) : Set (FlowSpace 2) :=
  ⋃ e ∈ edges, segment ℝ (e.1.val e.2) (e.1.val (e.2 + 1))

/-- A finite union of closed mesh edges is measurable. -/
theorem measurableSet_triangleEssentialEdgeUnion (𝒯 : Triangulation Ω)
    (edges : Finset (𝒯.elems × Fin 3)) : MeasurableSet (triangleEssentialEdgeUnion 𝒯 edges) :=
  MeasurableSet.biUnion edges.countable_toSet fun _ _ => measurableSet_segment _ _

/-- The designated closed edges give the nodal cover for the measured trace. -/
theorem triangleEssentialEdgeUnion_cover (𝒯 : Triangulation Ω)
    (edges : Finset (𝒯.elems × Fin 3)) :
    ∀ x ∈ triangleEssentialEdgeUnion 𝒯 edges, ∃ (T : 𝒯.elems) (a b : Fin 3),
      a ≠ b ∧ x ∈ segment ℝ (T.val a) (T.val b) ∧
        segment ℝ (T.val a) (T.val b) ⊆ triangleEssentialEdgeUnion 𝒯 edges := by
  intro x hx
  obtain ⟨⟨T, a⟩, he, hx⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨T, a, a + 1, by fin_cases a <;> decide, hx, subset_iUnion₂_of_subset _ he subset_rfl⟩

/-- A selection of exterior edges lies on the physical boundary of the domain. -/
theorem triangleEssentialEdgeUnion_subset_frontier (𝒯 : Triangulation Ω)
    (edges : Finset (𝒯.elems × Fin 3))
    (hboundary : ∀ e ∈ edges, 𝒯.IsBoundaryEdge e.1 e.2) :
    triangleEssentialEdgeUnion 𝒯 edges ⊆ frontier (Ω : Set (FlowSpace 2)) := by
  intro x hx
  obtain ⟨e, he, hx⟩ := Set.mem_iUnion₂.mp hx
  exact 𝒯.segment_subset_frontier_of_isBoundaryEdge (hboundary e he) hx

/-- A continuous boundary datum agrees pointwise with the continuous representative
on any selected exterior edge covered almost everywhere by the measured part. -/
theorem triangleEssentialEdgeUnion_eqOn_of_trace_on_part (𝒯 : Triangulation Ω)
    (hI : 𝒯.InteriorEdgesSubset) (edges : Finset (𝒯.elems × Fin 3))
    (hboundary : ∀ e ∈ edges, 𝒯.IsBoundaryEdge e.1 e.2)
    {Γ : Set (FlowSpace 2)}
    (hfull : ∀ e ∈ edges, ∀ᵐ x ∂edgeMeasure (e.1.val e.2) (e.1.val (e.2 + 1)), x ∈ Γ)
    (u : SobolevEuclidean 2 1 2 Ω) {v g : FlowSpace 2 → ℝ}
    (hv : SobolevMultiIndex.fn u =ᵐ[volume.restrict (Ω : Set (FlowSpace 2))] v)
    (hc : ContinuousOn v (closure (Ω : Set (FlowSpace 2))))
    (hcg : ContinuousOn g (triangleEssentialEdgeUnion 𝒯 edges))
    (ht : (poissonBoundaryTrace (𝒯.traceFamily hI) Γ u : FlowSpace 2 → ℝ)
      =ᵐ[𝒯.boundaryMeasure.restrict Γ] g) :
    Set.EqOn v g (triangleEssentialEdgeUnion 𝒯 edges) := by
  let tr := 𝒯.traceFamily hI
  have htrace : (poissonBoundaryTrace tr Γ u : FlowSpace 2 → ℝ)
      =ᵐ[𝒯.boundaryMeasure.restrict Γ] v :=
    (poissonBoundaryTrace_ae_eq tr Γ u).trans
      (ae_restrict_of_ae (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top u v hv hc))
  have hv_eq := htrace.symm.trans ht
  intro x hx
  obtain ⟨⟨T, a⟩, he, hx⟩ := Set.mem_iUnion₂.mp hx
  have hμ : edgeMeasure (T.val a) (T.val (a + 1)) ≤ 𝒯.boundaryMeasure.restrict Γ := by
    calc
      _ = (edgeMeasure (T.val a) (T.val (a + 1))).restrict Γ :=
        (Measure.restrict_eq_self_of_ae_mem (hfull (T, a) he)).symm
      _ ≤ _ := Measure.restrict_mono subset_rfl (𝒯.edgeMeasure_le_boundaryMeasure (hboundary _ he))
  exact eqOn_segment_of_ae_eq (𝒯.vertex_ne_vertex_add_one T a)
    (hc.mono ((𝒯.segment_subset_closedK T a (a + 1)).trans (𝒯.closedK_subset_closure T)))
    (hcg.mono (subset_iUnion₂_of_subset _ he subset_rfl)) (ae_mono hμ hv_eq) hx

/-- On a union of exterior edges, equal measured continuous boundary data give
equal pointwise values, including at all higher-order interpolation nodes. -/
theorem triangleEssentialEdgeUnion_eqOn_of_trace (M : Triangulation Ω)
    (hI : M.InteriorEdgesSubset) (edges : Finset (M.elems × Fin 3))
    (hboundary : ∀ e ∈ edges, M.IsBoundaryEdge e.1 e.2)
    (u : SobolevEuclidean 2 1 2 Ω) {v g : FlowSpace 2 → ℝ}
    (hv : SobolevMultiIndex.fn u =ᵐ[volume.restrict (Ω : Set (FlowSpace 2))] v)
    (hcv : ContinuousOn v (closure (Ω : Set (FlowSpace 2))))
    (hcg : ContinuousOn g (triangleEssentialEdgeUnion M edges))
    (ht : (poissonBoundaryTrace (M.traceFamily hI) (triangleEssentialEdgeUnion M edges) u :
      FlowSpace 2 → ℝ) =ᵐ[M.boundaryMeasure.restrict (triangleEssentialEdgeUnion M edges)] g) :
    Set.EqOn v g (triangleEssentialEdgeUnion M edges) :=
  triangleEssentialEdgeUnion_eqOn_of_trace_on_part M hI edges hboundary
    (fun _ he => (ae_mem_segment _ _).mono (subset_iUnion₂_of_subset _ he subset_rfl))
    u hv hcv hcg ht

private theorem triangleEssentialEdgeUnion_eq_zero_of_trace_on_part (𝒯 : Triangulation Ω)
    (hI : 𝒯.InteriorEdgesSubset) (edges : Finset (𝒯.elems × Fin 3))
    (hboundary : ∀ e ∈ edges, 𝒯.IsBoundaryEdge e.1 e.2)
    {Γ : Set (FlowSpace 2)}
    (hfull : ∀ e ∈ edges, ∀ᵐ x ∂edgeMeasure (e.1.val e.2) (e.1.val (e.2 + 1)), x ∈ Γ)
    (u : SobolevEuclidean 2 1 2 Ω) {v : FlowSpace 2 → ℝ}
    (hv : SobolevMultiIndex.fn u =ᵐ[volume.restrict (Ω : Set (FlowSpace 2))] v)
    (hc : ContinuousOn v (closure (Ω : Set (FlowSpace 2))))
    (hzero : poissonBoundaryTrace (𝒯.traceFamily hI) Γ u = 0) :
    Set.EqOn v 0 (triangleEssentialEdgeUnion 𝒯 edges) :=
  triangleEssentialEdgeUnion_eqOn_of_trace_on_part 𝒯 hI edges hboundary hfull u hv hc
    continuousOn_const (Lp.eq_zero_iff_ae_eq_zero.mp hzero)

/-- A continuous representative with zero Sobolev trace on a union of
exterior mesh edges vanishes on all of the corresponding closed edges. -/
theorem triangleEssentialEdgeUnion_eq_zero_of_trace (𝒯 : Triangulation Ω)
    (hI : 𝒯.InteriorEdgesSubset) (edges : Finset (𝒯.elems × Fin 3))
    (hboundary : ∀ e ∈ edges, 𝒯.IsBoundaryEdge e.1 e.2)
    (u : SobolevEuclidean 2 1 2 Ω) {v : FlowSpace 2 → ℝ}
    (hv : SobolevMultiIndex.fn u =ᵐ[volume.restrict (Ω : Set (FlowSpace 2))] v)
    (hc : ContinuousOn v (closure (Ω : Set (FlowSpace 2))))
    (hzero : poissonBoundaryTrace (𝒯.traceFamily hI) (triangleEssentialEdgeUnion 𝒯 edges) u = 0) :
    Set.EqOn v 0 (triangleEssentialEdgeUnion 𝒯 edges) :=
  triangleEssentialEdgeUnion_eq_zero_of_trace_on_part 𝒯 hI edges hboundary
    (fun _ he => (ae_mem_segment _ _).mono (subset_iUnion₂_of_subset _ he subset_rfl))
    u hv hc hzero

/-- The fitted homogeneous and affine Dirichlet spaces of a conforming
triangle element, with the nodal set determined by the chosen closed edges. -/
structure TriangleDirichletEdgeSpaces (hI : 𝒯.InteriorEdgesSubset)
    (edges : Finset (𝒯.elems × Fin 3)) (Γ : Set (FlowSpace 2)) : Prop where
  /-- The free nodal space is exactly the trace kernel within the assembled space. -/
  free_eq : (triangleFreeNodalSpace E (triangleEssentialEdgeUnion 𝒯 edges)).map
      (𝒯.polySpace 2 k).subtype =
    𝒯.polySpace 2 k ⊓ (poissonBoundaryTrace (𝒯.traceFamily hI) Γ).ker
  /-- The affine translate is the assembled space with the interpolated trace imposed. -/
  trial_eq (g : FlowSpace 2 → ℝ) :
    poissonDiscreteSpaces
        ((triangleFreeNodalSpace E (triangleEssentialEdgeUnion 𝒯 edges)).map (𝒯.polySpace 2 k).subtype)
        (triangleEssentialNodalLift E (triangleEssentialEdgeUnion 𝒯 edges) g).val =
      (𝒯.polySpace 2 k : Set (SobolevEuclidean 2 1 2 Ω)) ∩
        poissonEssentialTraceSpaces Ω (poissonBoundaryTrace (𝒯.traceFamily hI) Γ)
          (poissonBoundaryTrace (𝒯.traceFamily hI) Γ
            (triangleEssentialNodalLift E (triangleEssentialEdgeUnion 𝒯 edges) g).val)
  /-- The affine translate imposes precisely the designated nodal data. -/
  trial_iff_nodal (g : FlowSpace 2 → ℝ) (w : 𝒯.polySpace 2 k) :
    w.val ∈ poissonDiscreteSpaces
        ((triangleFreeNodalSpace E (triangleEssentialEdgeUnion 𝒯 edges)).map (𝒯.polySpace 2 k).subtype)
        (triangleEssentialNodalLift E (triangleEssentialEdgeUnion 𝒯 edges) g).val ↔
      ∀ i : TriangleGlobalNode 𝒯 E.node, i.val ∈ triangleEssentialEdgeUnion 𝒯 edges →
        𝒯.polySpaceRep 2 w i.val = g i.val
  /-- The Sobolev trace of the lift is the trace of the nodal interpolant of the datum. -/
  lift_trace (g : FlowSpace 2 → ℝ) :
    (poissonBoundaryTrace (𝒯.traceFamily hI) Γ
        (triangleEssentialNodalLift E (triangleEssentialEdgeUnion 𝒯 edges) g).val :
        FlowSpace 2 → ℝ) =ᵐ[𝒯.boundaryMeasure.restrict Γ]
      𝒯.globalInterp E.node E.shape g

/-- Exact fitted spaces for an edge-unisolvent element. Each designated edge
is exterior and has full arclength in the measured Dirichlet portion. -/
theorem triangleDirichletEdgeSpaces_of_edge_partition (hI : 𝒯.InteriorEdgesSubset)
    (edges : Finset (𝒯.elems × Fin 3))
    (hboundary : ∀ e ∈ edges, 𝒯.IsBoundaryEdge e.1 e.2)
    {Γ : Set (FlowSpace 2)} (hΓ : MeasurableSet Γ)
    (hsub : Γ ⊆ triangleEssentialEdgeUnion 𝒯 edges)
    (hfull : ∀ e ∈ edges, ∀ᵐ x ∂edgeMeasure (e.1.val e.2) (e.1.val (e.2 + 1)), x ∈ Γ)
    (hunis : IsEdgeUnisolvent E.node E.shape) : TriangleDirichletEdgeSpaces E hI edges Γ := by
  let Γnodes := triangleEssentialEdgeUnion 𝒯 edges
  let tr := poissonBoundaryTrace (𝒯.traceFamily hI) Γ
  let free := (triangleFreeNodalSpace E Γnodes).map (𝒯.polySpace 2 k).subtype
  have hcover x (hx : x ∈ Γ) := triangleEssentialEdgeUnion_cover 𝒯 edges x (hsub hx)
  have htrace : free ≤ tr.ker :=
    triangleFreeNodalSpace_le_traceKer E (𝒯.traceFamily hI) hΓ hcover hunis
  have heq : free = 𝒯.polySpace 2 k ⊓ tr.ker := by
    ext w
    constructor
    · intro hw
      refine ⟨?_, htrace hw⟩
      obtain ⟨v, _, rfl⟩ := hw
      exact v.property
    · rintro ⟨hpoly, htr⟩
      let v : 𝒯.polySpace 2 k := ⟨w, hpoly⟩
      have hz := triangleEssentialEdgeUnion_eq_zero_of_trace_on_part 𝒯 hI edges hboundary
        hfull w (𝒯.fn_ae_eq_polySpaceRep 2 v) (𝒯.continuousOn_polySpaceRep 2 v) htr
      refine ⟨v, ?_, rfl⟩
      intro i hi
      exact (globalSimplicialNodalSpaces_apply E v i).trans (hz hi)
  refine ⟨heq, ?_, ?_, ?_⟩
  · intro g
    let l := triangleEssentialNodalLift E Γnodes g
    ext w
    change (w - l.val ∈ free) ↔ w ∈ (𝒯.polySpace 2 k : Set _) ∩
      poissonEssentialTraceSpaces Ω tr (tr l.val)
    rw [heq, Submodule.mem_inf, Set.mem_inter_iff,
      mem_poissonEssentialTraceSpaces_iff_sub_mem Ω rfl]
    refine and_congr ?_ Iff.rfl
    exact ⟨fun h => sub_add_cancel w l.val ▸ Submodule.add_mem _ h l.property,
      fun h => Submodule.sub_mem _ h l.property⟩
  · intro g w
    let l := triangleEssentialNodalLift E Γnodes g
    change w.val - l.val ∈ free ↔ _
    rw [← triangle_mem_essentialNodalSpace_iff E Γnodes g w]
    constructor
    · rintro ⟨z, hz, he⟩
      exact (Subtype.ext (show z.val = (w - l).val from he)) ▸ hz
    · intro hw
      exact ⟨w - l, hw, rfl⟩
  · intro g
    let l := triangleEssentialNodalLift E Γnodes g
    refine globalNodalTraceInterpolation E (𝒯.traceFamily hI) hΓ hcover hunis l ?_
    exact (triangle_mem_essentialNodalSpace_iff E Γnodes g l).mp (by rw [sub_self]; exact zero_mem _)

/-- The actual $P_1$ and $P_2$ Dirichlet spaces on selected exterior edges,
allowing the measured part to omit a set of arclength zero on each edge. -/
theorem triangleDirichletSpaces_of_edge_partition_measured (𝒯 : Triangulation Ω)
    (hI : 𝒯.InteriorEdgesSubset) (edges : Finset (𝒯.elems × Fin 3))
    (hboundary : ∀ e ∈ edges, 𝒯.IsBoundaryEdge e.1 e.2)
    {Γ : Set (FlowSpace 2)} (hΓ : MeasurableSet Γ)
    (hsub : Γ ⊆ triangleEssentialEdgeUnion 𝒯 edges)
    (hfull : ∀ e ∈ edges, ∀ᵐ x ∂edgeMeasure (e.1.val e.2) (e.1.val (e.2 + 1)), x ∈ Γ) :
    TriangleDirichletEdgeSpaces (conformingTriangleP1 𝒯) hI edges Γ ∧
      TriangleDirichletEdgeSpaces (conformingTriangleP2 𝒯) hI edges Γ :=
  ⟨triangleDirichletEdgeSpaces_of_edge_partition (conformingTriangleP1 𝒯) hI edges hboundary
      hΓ hsub hfull poissonP1_isEdgeUnisolvent,
    triangleDirichletEdgeSpaces_of_edge_partition (conformingTriangleP2 𝒯) hI edges hboundary
      hΓ hsub hfull poissonP2_isEdgeUnisolvent⟩

/-- **Equations (1.18)–(1.19)** of [elman2014finite] for the concrete linear
and quadratic triangle elements on a fitted union of closed exterior edges. -/
theorem triangleDirichletSpaces_of_edge_partition (𝒯 : Triangulation Ω)
    (hI : 𝒯.InteriorEdgesSubset) (edges : Finset (𝒯.elems × Fin 3))
    (hboundary : ∀ e ∈ edges, 𝒯.IsBoundaryEdge e.1 e.2) :
    let Γ := triangleEssentialEdgeUnion 𝒯 edges
    TriangleDirichletEdgeSpaces (conformingTriangleP1 𝒯) hI edges Γ ∧
      TriangleDirichletEdgeSpaces (conformingTriangleP2 𝒯) hI edges Γ :=
  triangleDirichletSpaces_of_edge_partition_measured 𝒯 hI edges hboundary
    (measurableSet_triangleEssentialEdgeUnion 𝒯 edges) subset_rfl
    (fun _ he => (ae_mem_segment _ _).mono (subset_iUnion₂_of_subset _ he subset_rfl))

/-- The measured essential part obtained by taking the relative interior of
each designated edge. Essential nodes are still taken from the closed edges. -/
def triangleEssentialOpenEdgeUnion (𝒯 : Triangulation Ω)
    (edges : Finset (𝒯.elems × Fin 3)) : Set (FlowSpace 2) :=
  ⋃ e ∈ edges, openSegment ℝ (e.1.val e.2) (e.1.val (e.2 + 1))

/-- Using only the open edges for the measured trace still imposes the
essential values at endpoints and at all edge nodes of the two elements. -/
theorem triangleDirichletSpaces_of_open_edge_partition (𝒯 : Triangulation Ω)
    (hI : 𝒯.InteriorEdgesSubset) (edges : Finset (𝒯.elems × Fin 3))
    (hboundary : ∀ e ∈ edges, 𝒯.IsBoundaryEdge e.1 e.2) :
    let Γ := triangleEssentialOpenEdgeUnion 𝒯 edges
    TriangleDirichletEdgeSpaces (conformingTriangleP1 𝒯) hI edges Γ ∧
      TriangleDirichletEdgeSpaces (conformingTriangleP2 𝒯) hI edges Γ := by
  refine triangleDirichletSpaces_of_edge_partition_measured 𝒯 hI edges hboundary
    (MeasurableSet.biUnion edges.countable_toSet fun _ _ => measurableSet_openSegment _ _) ?_ ?_
  · intro x hx
    obtain ⟨e, he, hseg⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨e, he, openSegment_subset_segment ℝ _ _ hseg⟩
  · intro e he
    exact (ae_mem_openSegment (𝒯.vertex_ne_vertex_add_one e.1 e.2)).mono
      (subset_iUnion₂_of_subset _ he subset_rfl)

/-- The concrete quadratic lift has the prescribed trace when the datum is
quadratic in the physical edge parameter on every designated side. -/
theorem triangleP2EssentialLift_trace_of_quadratic_edges (𝒯 : Triangulation Ω)
    (hI : 𝒯.InteriorEdgesSubset) (edges : Finset (𝒯.elems × Fin 3))
    (hboundary : ∀ e ∈ edges, 𝒯.IsBoundaryEdge e.1 e.2) (g : FlowSpace 2 → ℝ)
    (hg : ∀ e ∈ edges, ∃ A B C : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      g (e.1.val e.2 + s • (e.1.val (e.2 + 1) - e.1.val e.2)) = A + B * s + C * s ^ 2) :
    let Γ := triangleEssentialEdgeUnion 𝒯 edges
    (poissonBoundaryTrace (𝒯.traceFamily hI) Γ
        (triangleEssentialNodalLift (conformingTriangleP2 𝒯) Γ g).val : FlowSpace 2 → ℝ)
        =ᵐ[𝒯.boundaryMeasure.restrict Γ] g := by
  refine ((triangleDirichletSpaces_of_edge_partition 𝒯 hI edges hboundary).2.lift_trace g).trans ?_
  filter_upwards [ae_restrict_mem (measurableSet_triangleEssentialEdgeUnion 𝒯 edges)] with x hx
  obtain ⟨⟨T, a⟩, he, hx⟩ := Set.mem_iUnion₂.mp hx
  have hab : a ≠ a + 1 := by fin_cases a <;> decide
  obtain ⟨A, B, C, hquad⟩ := hg (T, a) he
  let P := T.val a
  let Q := T.val (a + 1)
  change x ∈ segment ℝ P Q at hx
  have hxT := 𝒯.segment_subset_closedK T a (a + 1) hx
  rw [𝒯.globalInterp_eq_of_mem_closedK _ _ (conformingTriangleP2 𝒯).conforming T _ hxT]
  rw [segment_eq_image'] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  have h0 : g P = A := by
    simpa [P, Q] using hquad 0 (by norm_num)
  have h1 : g Q = A + B + C := by
    simpa [P, Q] using hquad 1 (by norm_num)
  have hm : g (midpoint ℝ P Q) = A + B * (1 / 2) + C * (1 / 2) ^ 2 := by
    have hm' : P + (1 / 2 : ℝ) • (Q - P) = midpoint ℝ P Q := by
      rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]
      module
    rw [← hm']
    exact hquad (1 / 2) (by norm_num)
  rw [triangleP2LocalInterp_on_edge 𝒯 T g a (a + 1) hab s]
  change (1 - s) * (2 * (1 - s) - 1) * g P +
      s * (2 * s - 1) * g Q + 4 * ((1 - s) * s) * g (midpoint ℝ P Q) =
      g (P + s • (Q - P))
  rw [h0, h1, hm, show g (P + s • (Q - P)) = A + B * s + C * s ^ 2 from hquad s hs]
  ring

end GlobalTriangleNodes

end ElmanSilvesterWathen.Chapter01
