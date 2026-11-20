/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section05
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section04
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section04
import Mathlib.MeasureTheory.Integral.Pi
import Numlib.Analysis.Matrix.OperatorNorm

/-!
# Elman, Silvester and Wathen, Section 1.6: Matrix properties

The mass and stiffness matrices represent the volume inner product and the Dirichlet
energy in the free basis. The mass matrix is positive definite, and stiffness is positive
definite under the homogeneous essential coercivity condition. The concrete triangle
and parallelogram mass blocks are bounded above and below by multiples of their
diagonals, and the same bounds pass through assembly.

## Not formalized

* Verifying local shape and support assumptions for global nodal bases is left
  to their conforming mesh constructions. The shape-regular and quasi-uniform
  estimates and the higher-order and three-dimensional bounds are pending.
* The explicit uniform square-grid assembly, complete sine spectrum and exact
  extrema appear in `ElmanSilvesterWathen.Chapter02.uniformSquareQ1Spectrum` and
  its companion results. The geometric identification with a conforming Sobolev
  nodal basis and the condition-number expansion (1.125) remain open.
-/

namespace ElmanSilvesterWathen.Chapter01

open Matrix MeasureTheory TopologicalSpace
open scoped InnerProductSpace Matrix

section Coefficients

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {I : Type*}
local notation "H" => SobolevEuclidean n 1 2 Ω

/-- View a discrete Sobolev function as a volume $L^2$ function. -/
noncomputable abbrev poissonVolumeValue :
    H →L[ℝ] poissonL2 Ω :=
  SobolevMultiIndex.fnL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 1 2 Ω volume

/-- **Equation (1.114)** of [elman2014finite]. The mass matrix is the volume
$L^2$ Gram matrix of the free finite element basis. -/
noncomputable def poissonMassMatrix {free : Submodule ℝ H} (φ : Module.Basis I ℝ free) :
    Matrix I I ℝ :=
  SesqForm.gramMatrix (innerSL ℝ : SesqForm ℝ (poissonL2 Ω))
    (fun i => poissonVolumeValue (φ i : H))

/-- The mass entry is the integral of the product of the two basis functions. -/
theorem poissonMassMatrix_apply {free : Submodule ℝ H} (φ : Module.Basis I ℝ free) (i j : I) :
    poissonMassMatrix φ i j = ∫ x in (Ω : Set (FlowSpace n)),
      SobolevMultiIndex.fn (φ j : H) x * SobolevMultiIndex.fn (φ i : H) x := by
  change inner ℝ (poissonVolumeValue (φ j : H)) (poissonVolumeValue (φ i : H)) = _
  exact poissonL2_inner (poissonVolumeValue (φ j : H)) (poissonVolumeValue (φ i : H))

variable [Fintype I]

/-- The mass matrix represents the $L^2$ pairing of the two coefficient expansions. -/
theorem poissonMassMatrix_bilinear {free : Submodule ℝ H} (φ : Module.Basis I ℝ free)
    (a b : I → ℝ) :
    b ⬝ᵥ (poissonMassMatrix φ *ᵥ a) =
      ⟪poissonVolumeValue (∑ i, a i • (φ i : H)), poissonVolumeValue (∑ i, b i • (φ i : H))⟫_ℝ := by
  rw [poissonMassMatrix, SesqForm.dotProduct_gramMatrix_mulVec_real]
  change inner ℝ (∑ i, a i • poissonVolumeValue (φ i : H))
    (∑ i, b i • poissonVolumeValue (φ i : H)) = _
  simp only [map_sum, map_smul]

/-- The diagonal quadratic form is the square of the volume norm of the expansion. -/
theorem poissonMassMatrix_quadratic {free : Submodule ℝ H} (φ : Module.Basis I ℝ free)
    (a : I → ℝ) :
    a ⬝ᵥ (poissonMassMatrix φ *ᵥ a) = ‖poissonVolumeValue (∑ i, a i • (φ i : H))‖ ^ 2 := by
  rw [poissonMassMatrix_bilinear, real_inner_self_eq_norm_sq]

/-- **Equation (1.113)** of [elman2014finite]. The stiffness matrix represents the
Dirichlet form applied to the two coefficient expansions. -/
theorem poissonStiffness_bilinear {free : Submodule ℝ H} (φ : Module.Basis I ℝ free)
    (a b : I → ℝ) :
    b ⬝ᵥ (poissonStiffness φ *ᵥ a) =
      Elliptic.dirichletForm Ω (∑ i, a i • (φ i : H)) (∑ i, b i • (φ i : H)) :=
  SesqForm.dotProduct_gramMatrix_mulVec_real _ _ a b

/-- The stiffness quadratic form is the squared gradient norm of the expansion. -/
theorem poissonStiffness_quadratic {free : Submodule ℝ H} (φ : Module.Basis I ℝ free)
    (a : I → ℝ) :
    a ⬝ᵥ (poissonStiffness φ *ᵥ a) =
      SobolevMultiIndex.gradNorm (∑ i, a i • (φ i : H)) ^ 2 := by
  rw [poissonStiffness_bilinear, Elliptic.dirichletForm_self_eq_gradNorm_sq]

/-- The mass matrix is symmetric positive definite in any finite free basis. -/
theorem poissonMassMatrix_posDef {free : Submodule ℝ H} (φ : Module.Basis I ℝ free) :
    (poissonMassMatrix φ).PosDef := by
  have hinj : Function.Injective (poissonVolumeValue : H → poissonL2 Ω) :=
    SobolevMultiIndex.fnL_injective
  have hli : LinearIndependent ℝ (fun i => poissonVolumeValue (φ i : H)) :=
    φ.linearIndependent.map' (poissonVolumeValue.toLinearMap.comp free.subtype)
      (LinearMap.ker_eq_bot.mpr (hinj.comp Subtype.val_injective))
  rw [poissonMassMatrix]
  refine SesqForm.gramMatrix_posDef (c := 1) zero_lt_one ?_ ?_ hli
  · intro u v
    simpa only [innerSL_apply_apply, RCLike.star_def, conj_trivial] using real_inner_comm v u
  · intro u
    simp

/-- **Equation (1.121)** of [elman2014finite]. A bound of the volume norm by a
constant times the gradient norm transfers to the matrix quadratic forms. -/
theorem poissonMass_le_stiffness {free : Submodule ℝ H} (φ : Module.Basis I ℝ free)
    {c : ℝ}
    (hP : ∀ v : free, ‖poissonVolumeValue (v : H)‖ ≤ c * SobolevMultiIndex.gradNorm (v : H))
    (a : I → ℝ) :
    a ⬝ᵥ (poissonMassMatrix φ *ᵥ a) ≤ c ^ 2 * (a ⬝ᵥ (poissonStiffness φ *ᵥ a)) := by
  let v : free := ∑ i, a i • φ i
  have hv : (v : H) = ∑ i, a i • (φ i : H) := by simp [v]
  rw [poissonMassMatrix_quadratic, poissonStiffness_quadratic, ← hv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hP v) 2

/-- The stiffness matrix is positive definite on a free space whose volume norm is
controlled by its gradient norm. -/
theorem poissonStiffness_posDef_of_poincare {free : Submodule ℝ H} (φ : Module.Basis I ℝ free)
    (c : ℝ) (hP : ∀ v : free, ‖poissonVolumeValue (v : H)‖ ≤ c * SobolevMultiIndex.gradNorm (v : H)) :
    (poissonStiffness φ).PosDef := by
  apply poissonStiffness_posDef φ
  intro v hv
  have hinj : Function.Injective (poissonVolumeValue : H → poissonL2 Ω) :=
    SobolevMultiIndex.fnL_injective
  have hn : 0 < ‖poissonVolumeValue (v : H)‖ := norm_pos_iff.mpr fun h =>
    hv (Subtype.ext (hinj (h.trans (map_zero (poissonVolumeValue : H →L[ℝ] poissonL2 Ω)).symm)))
  exact lt_of_le_of_ne (SobolevMultiIndex.gradNorm_nonneg _) fun hz => by
    have hh := hP v
    rw [← hz, mul_zero] at hh
    exact (not_lt_of_ge hh) hn

/-- On a connected domain with compact Sobolev inclusion, free functions with zero trace
on a positive-measure essential boundary give a positive-definite stiffness matrix. -/
theorem poissonStiffness_posDef_of_zero_trace {B : BoundaryData Ω} (T : B.TraceFamily)
    {Γ : Set (FlowSpace n)} (hΓ : B.σ Γ ≠ 0) (hΩ : IsPreconnected (Ω : Set (FlowSpace n)))
    (hcompact : IsCompactEmbedding (poissonVolumeValue : H →L[ℝ] poissonL2 Ω).toLinearMap)
    {free : Submodule ℝ H} (hfree : free ≤ (poissonBoundaryTrace T Γ).ker)
    (φ : Module.Basis I ℝ free) : (poissonStiffness φ).PosDef := by
  obtain ⟨c, _, hc⟩ := lemma_1_2 T hΓ hΩ hcompact
  exact poissonStiffness_posDef_of_poincare φ c fun v => hc v (hfree v.property)

/-- The coefficient vector of the volume $L^2$ projection solves the mass system with
right-hand side consisting only of the volume source moments. -/
noncomputable def poissonProjectionCoefficients [DecidableEq I] {free : Submodule ℝ H}
    (φ : Module.Basis I ℝ free) (f : poissonL2 Ω) : I → ℝ :=
  (poissonMassMatrix φ)⁻¹ *ᵥ (fun i => Elliptic.load Ω f (φ i))

/-- The mass system for the discrete volume projection has the source moments
as its right-hand side. -/
theorem poissonProjectionCoefficients_mulVec [DecidableEq I] {free : Submodule ℝ H}
    (φ : Module.Basis I ℝ free) (f : poissonL2 Ω) :
    poissonMassMatrix φ *ᵥ poissonProjectionCoefficients φ f =
      fun i => Elliptic.load Ω f (φ i) := by
  rw [poissonProjectionCoefficients, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (poissonMassMatrix_posDef φ).isUnit),
    one_mulVec]

/-- The projected volume source has the same load on every free test function. -/
theorem poissonProjection_load_eq [DecidableEq I] {free : Submodule ℝ H}
    (φ : Module.Basis I ℝ free) (f : poissonL2 Ω) {v : H} (hv : v ∈ free) :
    let a := poissonProjectionCoefficients φ f
    let fₕ := poissonVolumeValue (∑ j, a j • (φ j : H))
    Elliptic.load Ω fₕ v = Elliptic.load Ω f v := by
  intro a fₕ
  have hsolve : poissonMassMatrix φ *ᵥ a = fun i => Elliptic.load Ω f (φ i) :=
    poissonProjectionCoefficients_mulVec φ f
  have hmoment (i : I) : Elliptic.load Ω fₕ (φ i : H) = Elliptic.load Ω f (φ i : H) := by
    have hi := congrFun hsolve i
    rw [poissonMassMatrix, SesqForm.gramMatrix_mulVec_apply] at hi
    change inner ℝ (∑ j, a j • poissonVolumeValue (φ j : H))
      (poissonVolumeValue (φ i : H)) = _ at hi
    rw [Elliptic.load_apply_inner]
    change inner ℝ (poissonVolumeValue (∑ j, a j • (φ j : H)))
      (poissonVolumeValue (φ i : H)) = _
    simpa only [map_sum, map_smul] using hi
  let ξ := φ.equivFun ⟨v, hv⟩
  have hb : φ.equivFun.symm ξ = ⟨v, hv⟩ := φ.equivFun.symm_apply_apply _
  rw [φ.equivFun_symm_apply] at hb
  have hv' : v = ∑ j, ξ j • (φ j : H) := by
    simpa using congrArg (fun w : free => (w : H)) hb.symm
  rw [hv']
  simp only [map_sum, map_smul, hmoment]

/-- **Equation (1.118)** of [elman2014finite]. Replacing the volume source by its
discrete $L^2$ projection preserves the Galerkin problem with the same lift and Neumann data. -/
theorem loadProjectionPreservesSolution [DecidableEq I] {free : Submodule ℝ H}
    {σ : Measure (FlowSpace n)} (φ : Module.Basis I ℝ free)
    (T : H →L[ℝ] Lp ℝ 2 σ) (f : poissonL2 Ω) (g : Lp ℝ 2 σ) (lift u : H) :
    let a := poissonProjectionCoefficients φ f
    let fₕ := poissonVolumeValue (∑ j, a j • (φ j : H))
    isPoissonGalerkinSolution free lift (poissonLoad T f g) u ↔
      isPoissonGalerkinSolution free lift (poissonLoad T fₕ g) u := by
  intro a fₕ
  unfold isPoissonGalerkinSolution
  refine and_congr_right fun _ => forall_congr' fun v => forall_congr' fun hv => ?_
  simp only [poissonLoad, add_apply]
  rw [show Elliptic.load Ω fₕ v = Elliptic.load Ω f v from poissonProjection_load_eq φ f hv]


end Coefficients

section Assembly

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {σ : Measure (FlowSpace n)} {I E : Type*}
local notation "H" => SobolevEuclidean n 1 2 Ω

private def massPartition (M : PoissonElementPartition Ω σ E) :
    Chapter03.StokesElementPartition Ω E where
  cell := M.cell
  cell_le := M.cell_le
  cover := M.volume_cover
  disjoint := M.volume_disjoint

/-- The local mass matrix integrates the restrictions of the connected free basis
functions on one cell. -/
noncomputable def poissonElementMass {K : E → Type*} {free : Submodule ℝ H}
    (M : PoissonElementPartition Ω σ E) (φ : Module.Basis I ℝ free)
    (ip : ∀ e, K e → I) (e : E) : Matrix (K e) (K e) ℝ :=
  Chapter03.stokesElementPressureMass (massPartition M) (fun i => poissonVolumeValue (φ i : H)) ip e

/-- The local mass entries are ordinary volume product integrals over the cell. -/
theorem poissonElementMass_apply {K : E → Type*} {free : Submodule ℝ H}
    (M : PoissonElementPartition Ω σ E) (φ : Module.Basis I ℝ free)
    (ip : ∀ e, K e → I) (e : E) (i j : K e) :
    poissonElementMass M φ ip e i j =
      ∫ x in (M.cell e : Set (FlowSpace n)),
        SobolevMultiIndex.fn (φ (ip e i) : H) x * SobolevMultiIndex.fn (φ (ip e j) : H) x :=
  rfl

/-- **Problem 1.35** of [elman2014finite]. Scatter the cell mass matrices to obtain the
global mass matrix. Any free basis function omitted by a cell vanishes almost everywhere
on that cell. -/
theorem assemblePoissonMassMatrix [Fintype E] [DecidableEq I] {K : E → Type*}
    [∀ e, Fintype (K e)] {free : Submodule ℝ H}
    (M : PoissonElementPartition Ω σ E) (φ : Module.Basis I ℝ free)
    (ip : ∀ e, K e → I) (hip : ∀ e, Function.Injective (ip e))
    (hp : ∀ e i, i ∉ Set.range (ip e) → SobolevMultiIndex.fn (φ i : H) =ᵐ[
      volume.restrict (M.cell e : Set (FlowSpace n))] 0) :
    poissonMassMatrix φ =
      ∑ e, connectivity (ip e) * poissonElementMass M φ ip e * (connectivity (ip e))ᵀ := by
  have he : poissonMassMatrix φ =
      Chapter03.stokesPressureMass (fun i => poissonVolumeValue (φ i : H)) := by
    ext i j
    change inner ℝ (poissonVolumeValue (φ j : H)) (poissonVolumeValue (φ i : H)) = _
    exact real_inner_comm _ _
  rw [he]
  exact Chapter03.assembleStokesPressureMass (massPartition M) _ ip hip hp

end Assembly

section TriangleMass

open Approximation.SimplexLagrange MvPolynomial

local notation "V" => FlowSpace 2

/-- The $P_1$ element mass is the Gram matrix of the three physical barycentric shapes. -/
noncomputable def triangleP1Mass (A B C : V)
    (h : LinearIndependent ℝ ![B - A, C - A]) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ∫ y in EuclideanSpace.openTriangle A B C,
    triangleMappedPolynomial A B C h (bary i) y * triangleMappedPolynomial A B C h (bary j) y

/-- The $P_1$ triangle mass entries are $|det J|/12$ on the diagonal and
$|det J|/24$ off the diagonal, twice and once the area divided by twelve. -/
theorem triangleP1Mass_apply (A B C : V) (h : LinearIndependent ℝ ![B - A, C - A])
    (i j : Fin 3) :
    triangleP1Mass A B C h i j =
      |(triangleJacobian A B C).det| / 24 * (if i = j then 2 else 1) := by
  change (∫ y in EuclideanSpace.openTriangle A B C,
    triangleMappedPolynomial A B C h (bary i) y * triangleMappedPolynomial A B C h (bary j) y) = _
  rw [triangleVolumeLoadQuadrature Quadrature.isExactOn_edgeMidpoint A B C h
    (totalDegree_bary j) (totalDegree_bary i)]
  have h0 (x : Fin 2 → ℝ) : eval x (bary (0 : Fin 3)) = 1 - (x 0 + x 1) := by
    change eval x (1 - ∑ a : Fin 2, X a) = _
    simp [Fin.sum_univ_two]
  have h1 (x : Fin 2 → ℝ) : eval x (bary (1 : Fin 3)) = x 0 := eval_X _
  have h2 (x : Fin 2 → ℝ) : eval x (bary (2 : Fin 3)) = x 1 := eval_X _
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_three, h0, h1, h2] <;> ring

end TriangleMass

section QuadrilateralMass

open Set MvPolynomial

local notation "V" => FlowSpace 2

private def axisSign (i : Fin 2) : ℝ := if i = 0 then -1 else 1

private noncomputable def axisShape (i : Fin 2) (x : ℝ) : ℝ := (1 + axisSign i * x) / 2

private theorem q1Shape_eq_prod (i : Fin 4) (x : Fin 2 → ℝ) :
    quadrilateralShape i x = ∏ a : Fin 2, axisShape (quadrilateralVertexIndex i a) (x a) := by
  have hx : x = ![x 0, x 1] := by
    funext k
    fin_cases k <;> rfl
  conv_lhs => rw [hx, equation_1_26]
  fin_cases i <;> simp [Fin.prod_univ_two, quadrilateralVertexIndex, axisShape, axisSign] <;> ring

private theorem axisShape_integral (i j : Fin 2) :
    (∫ t in Icc (-1 : ℝ) 1, axisShape i t * axisShape j t) =
      (if i = j then 2 else 1) / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  let a := axisSign i
  let b := axisSign j
  let F := fun x : ℝ => (1 / 4 : ℝ) * x + ((a + b) / 8) * x ^ 2 + (a * b / 12) * x ^ 3
  have hF (x : ℝ) : HasDerivAt F (axisShape i x * axisShape j x) x := by
    have h := (((hasDerivAt_id x).const_mul (1 / 4 : ℝ)).add
      ((hasDerivAt_pow 2 x).const_mul ((a + b) / 8))).add
      ((hasDerivAt_pow 3 x).const_mul (a * b / 12))
    refine h.congr_deriv ?_
    change _ = (1 + a * x) / 2 * ((1 + b * x) / 2)
    push_cast
    ring
  have hcont : Continuous (fun t => axisShape i t * axisShape j t) := by
    unfold axisShape
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (hcont.intervalIntegrable _ _)]
  fin_cases i <;> fin_cases j <;> norm_num [F, a, b, axisSign]

private theorem referenceQ1Mass_entry (i j : Fin 4) :
    (∫ x in quadrilateralReferenceSquare, quadrilateralShape i x * quadrilateralShape j x) =
      ∏ a : Fin 2, ((if quadrilateralVertexIndex i a = quadrilateralVertexIndex j a then 2 else 1) / 3 : ℝ) := by
  have hs : quadrilateralReferenceSquare = Set.univ.pi (fun _ : Fin 2 => Icc (-1 : ℝ) 1) := by
    ext x
    exact ⟨fun hx => Set.mem_pi.mpr fun a _ => hx a,
      fun hx a => Set.mem_pi.mp hx a (Set.mem_univ a)⟩
  rw [hs]
  change (∫ x, quadrilateralShape i x * quadrilateralShape j x ∂
    ((Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)).restrict
      (Set.univ.pi fun _ => Icc (-1 : ℝ) 1))) = _
  rw [Measure.restrict_pi_pi]
  simp_rw [q1Shape_eq_prod, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod
    (fun (a : Fin 2) t => axisShape (quadrilateralVertexIndex i a) t *
      axisShape (quadrilateralVertexIndex j a) t)]
  simp_rw [axisShape_integral]

/-- The $Q_1$ mass on a nondegenerate parallelogram integrates the four tensor Lagrange
shapes evaluated in the inverse affine coordinates. -/
noncomputable def quadrilateralQ1Mass (v : Fin 4 → V) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ∫ y in quadrilateralCell v,
    quadrilateralAffineMappedPolynomial v (quadrilateralTensorPolynomial q1Axis (quadrilateralVertexIndex i)) y *
    quadrilateralAffineMappedPolynomial v (quadrilateralTensorPolynomial q1Axis (quadrilateralVertexIndex j)) y

private theorem integral_referenceSquare_coordinates (g : V → ℝ) :
    (∫ x in quadrilateralReferenceCell, g x) =
      ∫ y in quadrilateralReferenceSquare, g (WithLp.toLp 2 y) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  exact (PiLp.volume_preserving_ofLp (Fin 2)).setIntegral_preimage_emb e.measurableEmbedding
    (fun y => g (WithLp.toLp 2 y)) quadrilateralReferenceSquare

/-- The affine $Q_1$ mass matrix is the constant absolute Jacobian determinant
times the tensor product of the two axis mass matrices. Vertices are in cyclic order. -/
theorem quadrilateralQ1Mass_apply (v : Fin 4 → V)
    (hv : v 0 + v 2 = v 1 + v 3) (hJ : (quadrilateralJacobian v 0).det ≠ 0) (i j : Fin 4) :
    quadrilateralQ1Mass v i j = |(quadrilateralJacobian v 0).det| *
      ∏ a : Fin 2, ((if quadrilateralVertexIndex i a = quadrilateralVertexIndex j a then 2 else 1) / 3 : ℝ) := by
  change (∫ y in quadrilateralCell v, _) = _
  rw [quadrilateralElement_integral v
    (quadrilateralAffineReferenceCoords_leftInverse v hv hJ).injective.injOn]
  simp only [quadrilateralJacobian_of_parallelogram v hv]
  rw [integral_const_mul, integral_referenceSquare_coordinates, ← referenceQ1Mass_entry]
  congr 1
  apply integral_congr_ae
  have hp (k : Fin 4) (x : Fin 2 → ℝ) :
      quadrilateralAffineMappedPolynomial v
        (quadrilateralTensorPolynomial q1Axis (quadrilateralVertexIndex k))
        (quadrilateralElementMap v (WithLp.toLp 2 x)) = quadrilateralShape k x := by
    simpa only [Function.comp_apply, evalBasis_basisFun, WithLp.ofLp_toLp,
      eval_quadrilateralTensorPolynomial, quadrilateralShape] using
      congrFun (quadrilateralAffineMappedPolynomial_pullback v hv hJ
        (quadrilateralTensorPolynomial q1Axis (quadrilateralVertexIndex k))) (WithLp.toLp 2 x)
  exact Filter.Eventually.of_forall fun x => congrArg₂ (· * ·) (hp i x) (hp j x)

/-- The explicit $Q_1$ parallelogram block in cyclic vertex order. Its entries are
the area divided by thirty-six times $4$ on the diagonal, $2$ across edges and $1$ across diagonals. -/
theorem quadrilateralQ1Mass_eq (v : Fin 4 → V)
    (hv : v 0 + v 2 = v 1 + v 3) (hJ : (quadrilateralJacobian v 0).det ≠ 0) :
    quadrilateralQ1Mass v = (|(quadrilateralJacobian v 0).det| / 9) •
      !![4, 2, 1, 2; 2, 4, 2, 1; 1, 2, 4, 2; 2, 1, 2, 4] := by
  ext i j
  rw [quadrilateralQ1Mass_apply v hv hJ]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.prod_univ_two, quadrilateralVertexIndex] <;> ring

end QuadrilateralMass

section MassDiagonal

/-- Two quadratic form bounds by the consistent mass matrix's diagonal. -/
def MassDiagonalBounds {I : Type*} [Fintype I] [DecidableEq I]
    (c C : ℝ) (Q : Matrix I I ℝ) : Prop :=
  ∀ x : I → ℝ, c * (x ⬝ᵥ (diagonal Q.diag *ᵥ x)) ≤ x ⬝ᵥ (Q *ᵥ x) ∧
    x ⬝ᵥ (Q *ᵥ x) ≤ C * (x ⬝ᵥ (diagonal Q.diag *ᵥ x))

private theorem MassDiagonalBounds.nonneg_smul {I : Type*} [Fintype I] [DecidableEq I]
    {c C d : ℝ} {Q : Matrix I I ℝ} (hQ : MassDiagonalBounds c C Q) (hd : 0 ≤ d) :
    MassDiagonalBounds c C (d • Q) := by
  intro x
  simp only [diag_smul, diagonal_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact ⟨by simpa only [mul_left_comm c d] using mul_le_mul_of_nonneg_left (hQ x).1 hd,
    by simpa only [mul_left_comm C d] using mul_le_mul_of_nonneg_left (hQ x).2 hd⟩

/-- The $P_1$ triangle mass, in vertex order, equals its signed-area scaling in absolute value
times the matrix with diagonal two and off-diagonal one. -/
theorem triangleP1Mass_eq (A B C : FlowSpace 2)
    (h : LinearIndependent ℝ ![B - A, C - A]) :
    triangleP1Mass A B C h = (|(triangleJacobian A B C).det| / 24) •
      !![2, 1, 1; 1, 2, 1; 1, 1, 2] := by
  ext i j
  rw [triangleP1Mass_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- On each nondegenerate $P_1$ triangle, one half and twice the mass diagonal
bound the consistent mass in quadratic form. -/
theorem triangleP1Mass_diagonalBounds (A B C : FlowSpace 2)
    (h : LinearIndependent ℝ ![B - A, C - A]) :
    MassDiagonalBounds (1 / 2) 2 (triangleP1Mass A B C h) := by
  rw [triangleP1Mass_eq]
  apply MassDiagonalBounds.nonneg_smul _ (by positivity)
  intro x
  constructor <;> simp [diag, dotProduct, Matrix.mulVec, Fin.sum_univ_three] <;>
    nlinarith [sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 0 - x 1),
      sq_nonneg (x 1 - x 2), sq_nonneg (x 2 - x 0)]

/-- On each affine $Q_1$ cell, one quarter and nine quarters of the mass diagonal
bound the consistent mass in quadratic form. -/
theorem quadrilateralQ1Mass_diagonalBounds (v : Fin 4 → FlowSpace 2)
    (hv : v 0 + v 2 = v 1 + v 3) (hJ : (quadrilateralJacobian v 0).det ≠ 0) :
    MassDiagonalBounds (1 / 4) (9 / 4) (quadrilateralQ1Mass v) := by
  rw [quadrilateralQ1Mass_eq v hv hJ]
  apply MassDiagonalBounds.nonneg_smul _ (by positivity)
  intro x
  constructor <;> simp [diag, dotProduct, Matrix.mulVec, Fin.sum_univ_four] <;>
    nlinarith [sq_nonneg (x 0 + x 1 + x 2 + x 3), sq_nonneg (x 0 - x 2),
      sq_nonneg (x 1 - x 3), sq_nonneg (x 0 - x 1 + x 2 - x 3)]

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Removing prescribed degrees of freedom from an element preserves the diagonal
mass bounds. The smaller coefficient vector is extended by zero. -/
theorem MassDiagonalBounds.submatrix [DecidableEq J] {c C : ℝ} {Q : Matrix I I ℝ}
    (hQ : MassDiagonalBounds c C Q) {ip : J → I} (hip : Function.Injective ip) :
    MassDiagonalBounds c C (Q.submatrix ip ip) := by
  classical
  intro x
  let P : Matrix I J ℝ := connectivity ip
  have hs (A : Matrix I I ℝ) : Pᵀ * A * P = A.submatrix ip ip := by
    ext i j
    simp [P, Matrix.mul_apply, Matrix.transpose_apply, mul_ite, ite_mul]
  have hquad (A : Matrix I I ℝ) :
      x ⬝ᵥ (A.submatrix ip ip *ᵥ x) = (P *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := by
    rw [← hs A, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec]
    exact dotProduct_comm _ _
  rw [diag_submatrix, ← submatrix_diagonal _ ip hip, hquad, hquad]
  exact hQ (P *ᵥ x)

private theorem scatter_mass_quadratic (ip : J → I) (M : Matrix J J ℝ) (x : I → ℝ) :
    x ⬝ᵥ ((connectivity ip * M * (connectivity ip)ᵀ) *ᵥ x) =
      (x ∘ ip) ⬝ᵥ (M *ᵥ (x ∘ ip)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← dotProduct_transpose_mulVec,
    transpose_connectivity_mulVec]
  exact dotProduct_comm _ _

omit [Fintype I] in
private theorem diagonal_scatter [DecidableEq J] {ip : J → I} (hip : Function.Injective ip)
    (M : Matrix J J ℝ) :
    diagonal (diag (connectivity ip * M * (connectivity ip)ᵀ)) =
      connectivity ip * diagonal M.diag * (connectivity ip)ᵀ := by
  classical
  let P : Matrix I J ℝ := connectivity ip
  let D : Matrix I I ℝ := diagonal (diag (P * M * Pᵀ))
  have hs (p q : J) : (P * M * Pᵀ) (ip p) (ip q) = M p q := by
    simp [P, Matrix.mul_apply, Matrix.transpose_apply, hip.eq_iff, ite_mul, mul_ite]
  have hD : D.submatrix ip ip = diagonal M.diag := by
    ext p q
    by_cases h : p = q
    · subst q
      simpa [D, Matrix.diag] using hs p p
    · have hh : ip p ≠ ip q := fun he => h (hip he)
      simp [D, h, hh]
  have hzero (i : I) (hi : i ∉ Set.range ip) : (P * M * Pᵀ) i i = 0 := by
    have hp (p : J) : i ≠ ip p := fun h => hi ⟨p, h.symm⟩
    simp [P, Matrix.mul_apply, hp]
  have hreconstruct := connectivity_mul_submatrix_mul_transpose hip (M := D)
    (fun i j h => by
      by_cases hij : i = j
      · subst j
        simp [D, Matrix.diag, hzero i (h.elim id id)]
      · simp [D, hij])
  rw [hD] at hreconstruct
  exact hreconstruct.symm

omit [Fintype J] in
/-- Uniform local mass-diagonal bounds pass to the assembled matrix. The same constants
apply with arbitrary overlapping cells and without any quasi-uniformity factor. -/
theorem assembledMass_diagonalBounds {E : Type*} [Fintype E] {K : E → Type*}
    [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)]
    (ip : ∀ e, K e → I) (hip : ∀ e, Function.Injective (ip e))
    (M : ∀ e, Matrix (K e) (K e) ℝ) {c C : ℝ}
    (hM : ∀ e, MassDiagonalBounds c C (M e)) :
    MassDiagonalBounds c C (∑ e, connectivity (ip e) * M e * (connectivity (ip e))ᵀ) := by
  intro x
  let Q (e : E) : Matrix I I ℝ := connectivity (ip e) * M e * (connectivity (ip e))ᵀ
  have hsum : diagonal (diag (∑ e, Q e)) = ∑ e, diagonal (diag (Q e)) := by
    rw [diag_sum]
    exact map_sum (diagonalAddMonoidHom I ℝ) _ _
  change c * (x ⬝ᵥ (diagonal (diag (∑ e, Q e)) *ᵥ x)) ≤ x ⬝ᵥ ((∑ e, Q e) *ᵥ x) ∧
    x ⬝ᵥ ((∑ e, Q e) *ᵥ x) ≤ C * (x ⬝ᵥ (diagonal (diag (∑ e, Q e)) *ᵥ x))
  rw [hsum]
  dsimp only [Q]
  simp only [diagonal_scatter (hip _), Matrix.sum_mulVec, dotProduct_sum, scatter_mass_quadratic,
    Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun e _ => (hM e (x ∘ ip e)).1,
    Finset.sum_le_sum fun e _ => (hM e (x ∘ ip e)).2⟩


omit [Fintype J] in
/-- The assembled Poisson mass inherits a common diagonal bound from its cell blocks. -/
theorem poissonMassMatrix_diagonalBounds {n : ℕ} {Ω : Opens (FlowSpace n)}
    {σ : Measure (FlowSpace n)} {E : Type*} [Fintype E] {K : E → Type*}
    [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)]
    {free : Submodule ℝ (SobolevEuclidean n 1 2 Ω)}
    (M : PoissonElementPartition Ω σ E) (φ : Module.Basis I ℝ free)
    (ip : ∀ e, K e → I) (hip : ∀ e, Function.Injective (ip e))
    (hp : ∀ e i, i ∉ Set.range (ip e) →
      SobolevMultiIndex.fn (φ i : SobolevEuclidean n 1 2 Ω) =ᵐ[
        volume.restrict (M.cell e : Set (FlowSpace n))] 0)
    {c C : ℝ} (hM : ∀ e, MassDiagonalBounds c C (poissonElementMass M φ ip e)) :
    MassDiagonalBounds c C (poissonMassMatrix φ) := by
  rw [assemblePoissonMassMatrix M φ ip hip hp]
  exact assembledMass_diagonalBounds ip hip _ hM

end MassDiagonal


/-- **Definition 1.31** of [elman2014finite]. A family of triangulations is quasi-uniform
when each element diameter is at least a common positive fraction of its mesh diameter. -/
def definition_1_31 {G : Type*} {Ω : Opens (FlowSpace 2)} (T : G → Triangulation Ω) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ g (e : (T g).elems), ρ * (T g).meshSize ≤ Metric.diam ((T g).K e)

open scoped Matrix.Norms.L2Operator in
/-- The Poisson matrix condition number uses the Euclidean induced operator norm. -/
noncomputable def poissonMatrixConditionNumber {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) : ℝ := NormedRing.condNumber A

/-- For a positive-definite matrix with a nonempty index set, the condition number is
the ratio of its largest and smallest eigenvalues. -/
theorem poissonMatrixConditionNumber_eq_eigenvalues {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    poissonMatrixConditionNumber A =
      (⨆ i, hA.1.eigenvalues i) / ⨅ i, hA.1.eigenvalues i :=
  hA.condNumber_l2_eq_div_eigenvalues

/-- Bounds on the diagonal entries transfer diagonal mass equivalence into
bounds by scaled Euclidean norms. -/
theorem MassDiagonalBounds.of_entrywise_diag {I : Type*} [Fintype I] [DecidableEq I]
    {Q : Matrix I I ℝ} {c C lo hi : ℝ}
    (hQ : MassDiagonalBounds c C Q) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hlo : ∀ i, lo ≤ Q i i) (hhi : ∀ i, Q i i ≤ hi) (x : I → ℝ) :
    (c * lo) * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (Q *ᵥ x) ∧
      x ⬝ᵥ (Q *ᵥ x) ≤ (C * hi) * (∑ i, x i ^ 2) := by
  have hd : x ⬝ᵥ (diagonal Q.diag *ᵥ x) = ∑ i, Q i i * x i ^ 2 := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]
    simp only [Matrix.diag]
    ring
  have ha : lo * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (diagonal Q.diag *ᵥ x) := by
    rw [Finset.mul_sum, hd]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg _)
  have hb : x ⬝ᵥ (diagonal Q.diag *ᵥ x) ≤ hi * (∑ i, x i ^ 2) := by
    rw [Finset.mul_sum, hd]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hhi i) (sq_nonneg _)
  exact ⟨by simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left ha hc).trans (hQ x).1,
    by simpa only [mul_assoc] using (hQ x).2.trans (mul_le_mul_of_nonneg_left hb hC)⟩

end ElmanSilvesterWathen.Chapter01
