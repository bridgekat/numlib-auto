/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Sobolev.DenyLions
import Numlib.FiniteElement.SimplexLagrange
import Numlib.FiniteElement.TensorLagrange
import Numlib.Variational.Galerkin
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section02

/-!
# Elman, Silvester and Wathen, Section 1.3: The Galerkin finite element method

For the Poisson Galerkin method the trial space is a translate of the test space by the
discrete essential lift. Testing in a basis gives the stiffness matrix and the load
corrected by that lift. On a connected domain, a partition of unity identifies the pure
Neumann stiffness kernel with the constant coefficient vectors. Testing against the
constant function gives the compatibility condition on the source and boundary flux.

Sections 1.3.1 and 1.3.3 of [elman2014finite] use linear and quadratic Lagrange elements
on triangles and tetrahedra. Barycentric coordinates give the linear vertex shapes and the
quadratic vertex and edge shapes. The degrees of freedom on any reference face determine
the entire polynomial restriction to it. The affine-face theorems of
`Numlib.FiniteElement.SimplexLagrange` compare traces represented in distinct element charts.

Sections 1.3.2 and 1.3.4 of [elman2014finite] construct quadrilateral and brick elements
from products of univariate Lagrange polynomials. The bilinear quadrilateral map
interpolates the four physical vertices. Its restrictions to the edges are the affine
segments between the corresponding endpoints. Nodal data on a common reference face
determine the entire polynomial trace there.

## Deviations from the source

* **Equation (1.28)** (reading). The delta conditions are established on a single
  reference tetrahedron. Global node identification belongs to the mesh construction.
* The separate-degree spaces are spans of products of univariate polynomials. A general
  element is a sum of such products, as described by the monomial lists in the source.

## Not formalized

* Global nodal assembly and invertibility of the bilinear map for admissible quadrilaterals
  are pending.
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

end ElmanSilvesterWathen.Chapter01
