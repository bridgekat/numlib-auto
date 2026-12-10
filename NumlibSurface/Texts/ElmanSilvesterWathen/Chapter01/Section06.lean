/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section05
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section04
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section04
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Numlib.Analysis.Matrix.OperatorNorm

/-!
# Elman, Silvester and Wathen, Section 1.6: Matrix properties

The mass and stiffness matrices represent the volume inner product and the Dirichlet energy in the
free basis. The mass matrix is positive definite, and stiffness is positive definite under the
homogeneous essential coercivity condition. The concrete triangle and parallelogram mass blocks are
bounded above and below by multiples of their diagonals, and the same bounds pass through assembly.

For conforming P₁ triangles and axis-aligned Q₁ rectangles, the actual assembled mass is equivalent
to the scaled coefficient norm under uniform shape bounds. The vertex cap is derived from the angle
floor on triangles and the four local corners on rectangles. The same inequalities apply to the
principal block on the free nodes. This material accompanies Chapter 1 of [elman2014finite].

## Not formalized

* Higher-order and three-dimensional mass bounds and the corresponding stiffness estimates remain
  open.
* The explicit uniform square-grid assembly, complete sine spectrum and exact extrema appear in
  `ElmanSilvesterWathen.Chapter02.uniformSquareQ1Spectrum` and its companion results. The stencil
  condition-number expansion (1.125) is proved in
  `ElmanSilvesterWathen.Chapter02.uniformSquareQ1_conditionNumber_asymptotic`. The geometric
  identification with a conforming Sobolev nodal basis remains open.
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

omit [Fintype I] in
/-- The mass matrix is symmetric positive definite in any finite free basis. -/
theorem poissonMassMatrix_posDef [Finite I] {free : Submodule ℝ H}
    (φ : Module.Basis I ℝ free) : (poissonMassMatrix φ).PosDef := by
  let _ := Fintype.ofFinite I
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

omit [Fintype I] in
/-- The stiffness matrix is positive definite on a free space whose volume norm is
controlled by its gradient norm. -/
theorem poissonStiffness_posDef_of_poincare [Finite I] {free : Submodule ℝ H}
    (φ : Module.Basis I ℝ free) (c : ℝ) (hP : ∀ v : free, ‖poissonVolumeValue (v : H)‖ ≤
      c * SobolevMultiIndex.gradNorm (v : H)) :
    (poissonStiffness φ).PosDef := by
  let _ := Fintype.ofFinite I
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

omit [Fintype I] in
/-- On a connected domain with compact Sobolev inclusion, free functions with zero trace
on a positive-measure essential boundary give a positive-definite stiffness matrix. -/
theorem poissonStiffness_posDef_of_zero_trace [Finite I] {B : BoundaryData Ω}
    (T : B.TraceFamily)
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
    (hp : ∀ e i, i ∉ Set.range (ip e) →
      SobolevMultiIndex.fn (φ i : H) =ᵐ[volume.restrict (M.cell e : Set (FlowSpace n))] 0) :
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
      ∏ a : Fin 2,
      ((if quadrilateralVertexIndex i a = quadrilateralVertexIndex j a then 2 else 1) / 3 : ℝ) := by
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
    quadrilateralAffineMappedPolynomial v
    (quadrilateralTensorPolynomial q1Axis (quadrilateralVertexIndex i)) y *
    quadrilateralAffineMappedPolynomial v
    (quadrilateralTensorPolynomial q1Axis (quadrilateralVertexIndex j)) y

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
      ∏ a : Fin 2,
      ((if quadrilateralVertexIndex i a = quadrilateralVertexIndex j a then 2 else 1) / 3 : ℝ) := by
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

/-- The explicit $Q_1$ parallelogram block in cyclic vertex order. Its entries are the area divided
by thirty-six times $4$ on the diagonal, $2$ across edges and $1$ across diagonals. -/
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
/-- For injective local node numbering, the diagonal of a scattered cell
matrix is the scatter of its local diagonal. -/
theorem diagonal_scatter [DecidableEq J] {ip : J → I} (hip : Function.Injective ip)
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
    {σ : Measure (FlowSpace n)} {E : Type*} [Finite E] {K : E → Type*}
    [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)]
    {free : Submodule ℝ (SobolevEuclidean n 1 2 Ω)}
    (M : PoissonElementPartition Ω σ E) (φ : Module.Basis I ℝ free)
    (ip : ∀ e, K e → I) (hip : ∀ e, Function.Injective (ip e))
    (hp : ∀ e i, i ∉ Set.range (ip e) →
      SobolevMultiIndex.fn (φ i : SobolevEuclidean n 1 2 Ω)
        =ᵐ[volume.restrict (M.cell e : Set (FlowSpace n))] 0)
    {c C : ℝ} (hM : ∀ e, MassDiagonalBounds c C (poissonElementMass M φ ip e)) :
    MassDiagonalBounds c C (poissonMassMatrix φ) := by
  let _ := Fintype.ofFinite E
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


section PlanarMassScaling

variable {E I : Type*} [Fintype E] [Fintype I] [DecidableEq I]
variable {K : E → Type*} [∀ e, Fintype (K e)]

/-- Number of cell slots carrying a given global node. For injective connectivity
this is the number of incident cells. Prescribed nodes may be omitted from the slots. -/
noncomputable def poissonNodeIncidence (ip : ∀ e, K e → I) (i : I) : ℝ :=
  ∑ e, ∑ j : K e, if ip e j = i then 1 else 0

private theorem sum_local_coefficient_sq (ip : ∀ e, K e → I) (x : I → ℝ) :
    (∑ e, (x ∘ ip e) ⬝ᵥ (x ∘ ip e)) = ∑ i, poissonNodeIncidence ip i * (x i * x i) := by
  classical
  simp only [poissonNodeIncidence, Finset.sum_mul, Finset.sum_comm (s := (Finset.univ : Finset I))
    (t := (Finset.univ : Finset E)) (f := fun i e => ∑ j : K e, (if ip e j = i then (1 : ℝ)
      else 0) * (x i * x i))]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [ite_mul]

private theorem mass_scaling_scatter (ip : ∀ e, K e → I)
    (M : ∀ e, Matrix (K e) (K e) ℝ) {l u N : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hN : ∀ i, 1 ≤ poissonNodeIncidence ip i ∧ poissonNodeIncidence ip i ≤ N)
    (hM : ∀ e (y : K e → ℝ), l * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M e *ᵥ y) ∧
      y ⬝ᵥ (M e *ᵥ y) ≤ u * (y ⬝ᵥ y)) (x : I → ℝ) :
    let Q := ∑ e, connectivity (ip e) * M e * (connectivity (ip e))ᵀ
    l * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) ∧ x ⬝ᵥ (Q *ᵥ x) ≤ (u * N) * (x ⬝ᵥ x) := by
  dsimp only
  simp only [Matrix.sum_mulVec, dotProduct_sum, scatter_mass_quadratic]
  have hcount₀ : (x ⬝ᵥ x) ≤ ∑ e, (x ∘ ip e) ⬝ᵥ (x ∘ ip e) := by
    rw [sum_local_coefficient_sq, dotProduct]
    exact Finset.sum_le_sum fun i _ => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hN i).1 (mul_self_nonneg (x i))
  have hcount₁ : (∑ e, (x ∘ ip e) ⬝ᵥ (x ∘ ip e)) ≤ N * (x ⬝ᵥ x) := by
    rw [sum_local_coefficient_sq, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hN i).2 (mul_self_nonneg (x i))
  refine ⟨(mul_le_mul_of_nonneg_left hcount₀ hl).trans ?_,
    le_trans ?_ (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcount₁ hu)⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => (hM e (x ∘ ip e)).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => (hM e (x ∘ ip e)).2

omit [Fintype I] in
/-- Every node in the image of the cell connectivity is counted at least once. -/
theorem one_le_poissonNodeIncidence (ip : ∀ e, K e → I) (i : I) (h : ∃ e j, ip e j = i) :
    1 ≤ poissonNodeIncidence ip i := by
  classical
  obtain ⟨e, j, hj⟩ := h
  unfold poissonNodeIncidence
  calc
    1 = (if ip e j = i then (1 : ℝ) else 0) := by simp [hj]
    _ ≤ ∑ k : K e, if ip e k = i then (1 : ℝ) else 0 :=
      Finset.single_le_sum (f := fun k : K e => if ip e k = i then (1 : ℝ) else 0)
        (fun k _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun t : E => ∑ k : K t, if ip t k = i then (1 : ℝ) else 0)
      (fun t _ => Finset.sum_nonneg fun k _ => by
      split_ifs <;> norm_num) (Finset.mem_univ e)

/-- The exact local bounds for the physical affine $P_1$ nodal Gram matrix. -/
theorem triangleP1Mass_scaling (A B C : FlowSpace 2)
    (h : LinearIndependent ℝ ![B - A, C - A]) (x : Fin 3 → ℝ) :
    (|(triangleJacobian A B C).det| / 24) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (triangleP1Mass A B C h *ᵥ x) ∧
    x ⬝ᵥ (triangleP1Mass A B C h *ᵥ x) ≤ (|(triangleJacobian A B C).det| / 6) * (x ⬝ᵥ x) := by
  have hd (i : Fin 3) : (triangleP1Mass A B C h).diag i = |(triangleJacobian A B C).det| / 12 := by
    simp [Matrix.diag, triangleP1Mass_apply]
    ring
  have hx : x ⬝ᵥ (diagonal (triangleP1Mass A B C h).diag *ᵥ x) =
      (|(triangleJacobian A B C).det| / 12) * (x ⬝ᵥ x) := by
    simp only [mulVec_diagonal, hd, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨hl, hu⟩ := triangleP1Mass_diagonalBounds A B C h x
  rw [hx] at hl hu
  constructor
  · convert hl using 1
    ring
  · convert hu using 1
    ring

end PlanarMassScaling

section TriangleMassScaling

open Approximation.SimplexLagrange EuclideanSpace MvPolynomial

variable {D : Opens (FlowSpace 2)} (T : Triangulation D)

private noncomputable abbrev p1MassNode := TriangleGlobalNode T (conformingTriangleP1 T).node

private noncomputable def massOnlyTrianglePartition : PoissonElementPartition D 0 T.elems :=
  PoissonElementPartition.ofTriangulation T (fun _ => ∅) (fun _ => Set.empty_subset _)
    (fun _ => MeasurableSet.empty) (by simp) (by simp [Pairwise, AEDisjoint])

private theorem triangleNodalBasis_fn (e : T.elems) (i : Fin 3) :
    SobolevMultiIndex.fn ((globalNodalBasis (conformingTriangleP1 T))
      (triangleGlobalNode T (conformingTriangleP1 T).node e i) : SobolevEuclidean 2 1 2 D)
      =ᵐ[volume.restrict (T.K e)]
      triangleMappedPolynomial (e.1 0) (e.1 1) (e.1 2) (T.li e) (bary i) := by
  refine ((T.fn_ae_eq_polySpaceRep 2
    (globalNodalBasis (conformingTriangleP1 T)
      (triangleGlobalNode T (conformingTriangleP1 T).node e i))).filter_mono
    (MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono (T.K_subset e) le_rfl))).trans ?_
  filter_upwards [ae_restrict_mem (T.Kopens e).isOpen.measurableSet] with x hx
  rw [globalNodalBasis_on_incident_cell (conformingTriangleP1 T) e i
    (T.K_subset_closedK e hx)]
  change baryCoord i ((T.linearPart e).symm (x - e.1 0)) =
    evalBasis (basisFun (Fin 2) ℝ).toBasis (bary i) ((T.linearPart e).symm (x - e.1 0))
  simp only [evalBasis_basisFun]
  fin_cases i
  · change _ = eval (fun j => ((T.linearPart e).symm (x - e.1 0)) j) (1 - ∑ j : Fin 2, X j)
    simp [baryCoord, Fin.sum_univ_two]
    ring
  · change _ = eval _ (X (0 : Fin 2))
    rw [eval_X]
    rfl
  · change _ = eval _ (X (1 : Fin 2))
    rw [eval_X]
    rfl

private theorem triangleP1Mass_cell (e : T.elems) :
    poissonElementMass (massOnlyTrianglePartition T) (globalNodalBasis (conformingTriangleP1 T))
      (triangleGlobalNode T (conformingTriangleP1 T).node) e =
    triangleP1Mass (e.1 0) (e.1 1) (e.1 2) (T.li e) := by
  ext i j
  rw [poissonElementMass_apply]
  apply integral_congr_ae
  exact (triangleNodalBasis_fn T e i).mul (triangleNodalBasis_fn T e j)

open scoped Classical in
/-- The conforming triangular $P_1$ mass matrix is the scatter sum of the actual
physical barycentric element Gram matrices. -/
theorem poissonP1Mass_assembly :
    poissonMassMatrix (globalNodalBasis (conformingTriangleP1 T)) =
      ∑ e : T.elems,
        connectivity (triangleGlobalNode T (conformingTriangleP1 T).node e) *
        triangleP1Mass (e.1 0) (e.1 1) (e.1 2) (T.li e) *
        (connectivity (triangleGlobalNode T (conformingTriangleP1 T).node e))ᵀ := by
  rw [assemblePoissonMassMatrix (massOnlyTrianglePartition T) _
    (triangleGlobalNode T (conformingTriangleP1 T).node)
    (triangleGlobalNode_injective (conformingTriangleP1 T))
    (fun e i hi => globalNodalBasis_ae_eq_zero_on_cell (conformingTriangleP1 T) i e hi)]
  simp_rw [triangleP1Mass_cell]

private theorem triangle_det_size_bounds (e : T.elems) {θ : ℝ} (hθ : 0 ≤ θ)
    (ha : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T e)) :
    Real.sin θ * (Metric.diam (T.K e)) ^ 2 / 2 ≤
      |(triangleJacobian (e.1 0) (e.1 1) (e.1 2)).det| ∧
    |(triangleJacobian (e.1 0) (e.1 1) (e.1 2)).det| ≤ (Metric.diam (T.K e)) ^ 2 := by
  let Δ := poissonTriangleSimplex T e
  have harea : |(triangleJacobian (e.1 0) (e.1 1) (e.1 2)).det| = 2 * poissonTriangleArea Δ :=
    triangleJacobian_area _ _ _ (T.li e)
  have hle := poissonTriangleMinAngle_le_pi_div_three Δ
  have hs : Real.sin θ ≤ Real.sin (poissonTriangleMinAngle Δ) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (hle.trans (by linarith [Real.pi_pos])) ha
  obtain ⟨hl, hu⟩ := proposition_1_14 Δ
  rw [poissonTriangleSize_eq_diam_K T e] at hl hu
  rw [harea]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (Metric.diam (T.K e)))]
  · nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le_one (poissonTriangleMinAngle Δ))
      (sq_nonneg (Metric.diam (T.K e)))]

open scoped Classical in
/-- Proposition 1.30 for a conforming planar $P_1$ triangulation. The common
angle floor and incidence cap can be held fixed over a mesh family. Here
`hmin` is any nonnegative lower bound on the cell diameters. -/
theorem proposition_1_30_p1 {θ hmin N : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) (hmin₀ : 0 ≤ hmin)
    (hsize : ∀ e : T.elems, hmin ≤ Metric.diam (T.K e))
    (hangle : ∀ e : T.elems, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T e))
    (hN : ∀ i : p1MassNode T,
      poissonNodeIncidence (triangleGlobalNode T (conformingTriangleP1 T).node) i ≤ N)
    (x : p1MassNode T → ℝ) :
    let Q := poissonMassMatrix (globalNodalBasis (conformingTriangleP1 T))
    (Real.sin θ / 48) * hmin ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) ∧
    x ⬝ᵥ (Q *ᵥ x) ≤ (N / 6) * T.meshSize ^ 2 * (x ⬝ᵥ x) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  let ip := triangleGlobalNode T (conformingTriangleP1 T).node
  have hN₀ (i : p1MassNode T) : 1 ≤ poissonNodeIncidence ip i := by
    obtain ⟨⟨e, j⟩, h⟩ := i.property
    exact one_le_poissonNodeIncidence ip i ⟨e, j, Subtype.ext h⟩
  dsimp only
  rw [poissonP1Mass_assembly]
  have hb := mass_scaling_scatter ip
    (fun e => triangleP1Mass (e.1 0) (e.1 1) (e.1 2) (T.li e))
    (l := (Real.sin θ / 48) * hmin ^ 2) (u := T.meshSize ^ 2 / 6)
    (by positivity) (by positivity) (fun i => ⟨hN₀ i, hN i⟩) ?_ x
  · dsimp [ip] at hb
    exact ⟨hb.1, hb.2.trans_eq (by ring)⟩
  · intro e y
    obtain ⟨hl, hu⟩ := triangle_det_size_bounds T e hθ.le (hangle e)
    obtain ⟨hyl, hyu⟩ := triangleP1Mass_scaling _ _ _ (T.li e) y
    have hy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
    refine ⟨(mul_le_mul_of_nonneg_right ?_ hy).trans hyl, hyu.trans
      (mul_le_mul_of_nonneg_right ?_ hy)⟩
    · nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin₀ (hsize e) 2) hs.le]
    · linarith [pow_le_pow_left₀ Metric.diam_nonneg (T.diam_le_meshSize e) 2]

end TriangleMassScaling

section RectangleMassScaling

open Approximation EuclideanSpace Set

local notation "Plane" => FlowSpace 2

/-- The reference cyclic $Q_1$ shape transported to the physical rectangle. -/
noncomputable def rectangleQ1Shape (R : PoissonRectangle) (i : Fin 4) (x : Plane) : ℝ :=
  quadrilateralShape i (fun k => R.linearPart.symm (x - R.center) k)

/-- The physical rectangular interpolant is the sum of the four nodal
values weighted by their cell shape functions. -/
theorem rectangle_interp_sum (R : PoissonRectangle) (u : Plane → ℝ) (x : Plane) :
    R.interpolate u x = ∑ j : Fin 4, rectangleQ1Shape R j x * u (R.vertex j) := by
  let e := Equiv.ofBijective quadrilateralVertexIndex (by decide)
  have hv (j : Fin 4) : R.vertex j =
      R.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex j)) + R.center :=
      rfl
  simpa only [PoissonRectangle.interpolate, PoissonRectangle.tensorInterpolate, Function.comp_apply,
    poissonReferenceTensor, Approximation.nodalInterp_apply, rectangleQ1Shape, quadrilateralShape,
    hv, PoissonRectangle.pullback, smul_eq_mul,
    Equiv.ofBijective_apply, e] using
    (e.sum_comp (fun i => TensorLagrange.shape q1Axis i
      (fun k => R.linearPart.symm (x - R.center) k) *
      u (R.linearPart (poissonReferenceTensorNode q1Axis i) + R.center))).symm

private theorem rectangle_vertex_injective (R : PoissonRectangle) :
    Function.Injective R.vertex := by
  intro i j h
  have hnode := R.linearPart.injective (add_right_cancel h)
  apply (show Function.Injective quadrilateralVertexIndex from by decide)
  funext k
  apply q1Axis_injective
  exact congrArg (fun x : Plane => x k) hnode

private theorem reference_open_mass_integral (i j : Fin 4) :
    (∫ x in (poissonReferenceSquare : Set Plane),
      quadrilateralShape i (fun k => x k) * quadrilateralShape j (fun k => x k)) =
      ∏ a : Fin 2,
      ((if quadrilateralVertexIndex i a = quadrilateralVertexIndex j a then 2 else 1) / 3 : ℝ) := by
  let o := Set.univ.pi (fun _ : Fin 2 => Ioo (-1 : ℝ) 1)
  have he : (poissonReferenceSquare : Set Plane) = WithLp.ofLp ⁻¹' o := by
    ext x
    change x ∈ (EuclideanSpace.rect (-1) 1 (-1) 1 : Set Plane) ↔ x.ofLp ∈ o
    simp only [o, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_two, Set.mem_Ioo,
      and_assoc]
    exact EuclideanSpace.mem_rect
  have hc : quadrilateralReferenceSquare = Set.univ.pi (fun _ : Fin 2 => Icc (-1 : ℝ) 1) := by
    ext x
    exact ⟨fun hx => Set.mem_pi.mpr fun a _ => hx a,
      fun hx a => Set.mem_pi.mp hx a (Set.mem_univ a)⟩
  rw [he]
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hi := (PiLp.volume_preserving_ofLp (Fin 2)).setIntegral_preimage_emb e.measurableEmbedding
    (fun x => quadrilateralShape i x * quadrilateralShape j x) o
  change (∫ x in WithLp.ofLp ⁻¹' o, _) = _
  rw [hi, setIntegral_congr_set (show o =ᵐ[volume] quadrilateralReferenceSquare from by
    rw [hc]
    exact Measure.pi_Ioo_ae_eq_pi_Icc), referenceQ1Mass_entry]

/-- The cell mass of an axis-aligned rectangle, in cyclic corner order. -/
noncomputable def rectangleQ1Mass (R : PoissonRectangle) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ∫ x in (R.cell : Set Plane), rectangleQ1Shape R i x * rectangleQ1Shape R j x

/-- The diagonal, side, and opposite-corner entries of the rectangular
mass matrix are respectively four, two, and one times the cell area divided by 36. -/
theorem rectangleQ1Mass_eq (R : PoissonRectangle) :
    rectangleQ1Mass R = (R.width * R.height / 36) •
      !![4, 2, 1, 2; 2, 4, 2, 1; 1, 2, 4, 2; 2, 1, 2, 4] := by
  have hx := R.width_pos
  have hy := R.height_pos
  have hder (x : Plane) (_ : x ∈ (poissonReferenceSquare : Set Plane)) :
      HasFDerivWithinAt (fun x => R.linearPart x + R.center) R.linearPart.toContinuousLinearMap
        (poissonReferenceSquare : Set Plane) x :=
    (R.linearPart.toContinuousLinearMap.hasFDerivAt.add_const R.center).hasFDerivWithinAt
  have hinj : Function.Injective (fun x => R.linearPart x + R.center) :=
    fun _ _ h => R.linearPart.injective (add_right_cancel h)
  ext i j
  change (∫ x in (R.cell : Set Plane), _) = _
  rw [← R.image_ref, integral_image_eq_integral_abs_det_fderiv_smul volume
    poissonReferenceSquare.isOpen.measurableSet hder hinj.injOn]
  have hdet : LinearMap.det (R.linearPart.toContinuousLinearMap : Plane →ₗ[ℝ] Plane) =
      R.width / 2 * (R.height / 2) := rectangle_linearPart_det R
  have hp : 0 < R.width / 2 * (R.height / 2) := by positivity
  simp only [hdet, abs_of_pos hp, smul_eq_mul,
    rectangleQ1Shape, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  rw [integral_const_mul, reference_open_mass_integral]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.prod_univ_two, quadrilateralVertexIndex] <;> ring

/-- The area-scaled lower and upper quadratic bounds of the rectangular
local mass block used in Problem 1.35. -/
theorem rectangleQ1Mass_scaling (R : PoissonRectangle) (x : Fin 4 → ℝ) :
    (R.width * R.height / 36) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (rectangleQ1Mass R *ᵥ x) ∧
    x ⬝ᵥ (rectangleQ1Mass R *ᵥ x) ≤ (R.width * R.height / 4) * (x ⬝ᵥ x) := by
  have hd : 0 ≤ R.width * R.height / 36 := by have := R.width_pos; have := R.height_pos; positivity
  rw [rectangleQ1Mass_eq, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hbase :
      x ⬝ᵥ x ≤ x ⬝ᵥ ((!![4, 2, 1, 2; 2, 4, 2, 1; 1, 2, 4, 2; 2, 1, 2, 4] :
        Matrix (Fin 4) (Fin 4) ℝ) *ᵥ x) ∧
      x ⬝ᵥ ((!![4, 2, 1, 2; 2, 4, 2, 1; 1, 2, 4, 2; 2, 1, 2, 4] :
        Matrix (Fin 4) (Fin 4) ℝ) *ᵥ x) ≤ 9 * (x ⬝ᵥ x) := by
    constructor <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four] <;>
      nlinarith [sq_nonneg (x 0 + x 1 + x 2 + x 3), sq_nonneg (x 0 - x 2),
        sq_nonneg (x 1 - x 3), sq_nonneg (x 0 - x 1 + x 2 - x 3)]
  refine ⟨mul_le_mul_of_nonneg_left hbase.1 hd, (mul_le_mul_of_nonneg_left hbase.2 hd).trans_eq ?_⟩
  ring

variable {D : Opens Plane} {E : Type*} [Fintype E] (M : PoissonRectangleQ1Mesh D E)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- The conforming rectangular $Q_1$ basis indexed by its common physical corners. -/
noncomputable def poissonQ1MassBasis : Module.Basis M.Vertex ℝ M.q1Space := by
  classical
  exact Module.Basis.ofEquivFun M.q1NodalInterpolation.symm

/-- The physical local-to-global vertex map for the rectangular mass matrix. -/
noncomputable def poissonQ1MassNode (e : E) (j : Fin 4) : M.Vertex :=
  ⟨(M.cells e).vertex j, ⟨(e, j), rfl⟩⟩

omit [Fintype E] in
private theorem rectangleMassNode_injective (e : E) : Function.Injective (poissonQ1MassNode M e) :=
  fun _ _ h => rectangle_vertex_injective _ (congrArg Subtype.val h)

private noncomputable def massOnlyRectanglePartition : PoissonElementPartition D 0 E where
  cell e := (M.cells e).cell
  cell_le := M.cell_le
  volume_cover := M.ae_union
  volume_disjoint := M.pairwise_disjoint.aedisjoint
  neumann := fun _ => ∅
  neumann_subset_frontier := fun _ => Set.empty_subset _
  neumann_measurable := fun _ => MeasurableSet.empty
  neumann_cover := by simp
  neumann_disjoint := by simp [Pairwise, AEDisjoint]

open scoped Classical in
/-- The restriction of the assembled nodal basis to a cell has the local
tensor shapes weighted by its nodal values at the four physical corners. -/
theorem poissonQ1NodalBasis_ae_eq_cell (e : E) (i : M.Vertex) :
    SobolevMultiIndex.fn (poissonQ1MassBasis M i : SobolevEuclidean 2 1 2 D)
      =ᵐ[volume.restrict ((M.cells e).cell : Set Plane)]
    fun x => ∑ j : Fin 4, rectangleQ1Shape (M.cells e) j x *
      (Pi.single i 1 : M.Vertex → ℝ) (poissonQ1MassNode M e j) := by
  rw [poissonQ1MassBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  obtain ⟨v, hv, hfn, hnodes⟩ := M.q1NodalInterpolation_hasRepresentative (Pi.single i 1)
  obtain ⟨u, hu⟩ := (M.q1NodalInterpolation (Pi.single i 1)).property
  change M.q1Interp u = (M.q1NodalInterpolation (Pi.single i 1)).val at hu
  have hrep : M.glued u =ᵐ[volume.restrict (D : Set Plane)] v :=
    (M.fn_q1Interp u).symm.trans (hu.symm ▸ hfn)
  have he := (M.continuousOn_glued u).eqOn_closure_of_ae_eq D.isOpen hv hrep
  have hn (j : Fin 4) : u ((M.cells e).vertex j) =
      (Pi.single i 1 : M.Vertex → ℝ) (poissonQ1MassNode M e j) := by
    have hx := closure_mono (M.cell_le e) ((M.cells e).vertex_mem_closure_cell j)
    exact (M.glued_vertex u e j).symm.trans ((he hx).trans (hnodes (poissonQ1MassNode M e j)))
  refine (hu ▸ M.fn_q1Interp_on_cell u e).trans ?_
  apply Filter.Eventually.of_forall
  intro x
  rw [rectangle_interp_sum]
  simp_rw [hn]

open scoped Classical in
private theorem rectangleNodalBasis_incident (e : E) (j : Fin 4) :
    SobolevMultiIndex.fn (poissonQ1MassBasis M (poissonQ1MassNode M e j) :
      SobolevEuclidean 2 1 2 D) =ᵐ[volume.restrict ((M.cells e).cell : Set Plane)]
    rectangleQ1Shape (M.cells e) j := by
  refine (poissonQ1NodalBasis_ae_eq_cell M e _).trans (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne (fun he => hk (rectangleMassNode_injective M e he))]
  · simp

open scoped Classical in
private theorem rectangleNodalBasis_omitted (e : E) (i : M.Vertex)
    (hi : i ∉ Set.range (poissonQ1MassNode M e)) :
    SobolevMultiIndex.fn (poissonQ1MassBasis M i : SobolevEuclidean 2 1 2 D)
      =ᵐ[volume.restrict ((M.cells e).cell : Set Plane)] 0 := by
  refine (poissonQ1NodalBasis_ae_eq_cell M e i).trans (Filter.Eventually.of_forall fun x => ?_)
  exact Finset.sum_eq_zero fun j _ => by
    simp [Pi.single_eq_of_ne (show poissonQ1MassNode M e j ≠ i from fun h => hi ⟨j, h⟩)]

open scoped Classical in
/-- The physical rectangular nodal Gram matrix is the scatter sum of cell masses. -/
theorem poissonQ1Mass_assembly :
    poissonMassMatrix (poissonQ1MassBasis M) =
      ∑ e, connectivity (poissonQ1MassNode M e) * rectangleQ1Mass (M.cells e) *
        (connectivity (poissonQ1MassNode M e))ᵀ := by
  rw [assemblePoissonMassMatrix (massOnlyRectanglePartition M) _ (poissonQ1MassNode M)
    (rectangleMassNode_injective M) (rectangleNodalBasis_omitted M)]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  congr 1
  ext i j
  rw [poissonElementMass_apply]
  apply integral_congr_ae
  exact (rectangleNodalBasis_incident M e i).mul (rectangleNodalBasis_incident M e j)

/-- The classical gradient Gram matrix of the physical rectangular $Q_1$
shape functions, in the four cyclic corner slots. -/
noncomputable def rectangleQ1Stiffness (R : PoissonRectangle) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ∫ x in (R.cell : Set Plane),
    ∑ a : Fin 2, fderiv ℝ (rectangleQ1Shape R j) x (EuclideanSpace.single a 1) *
      fderiv ℝ (rectangleQ1Shape R i) x (EuclideanSpace.single a 1)

private theorem rectangleQ1Shape_contDiff (R : PoissonRectangle) (j : Fin 4) :
    ContDiff ℝ 1 (rectangleQ1Shape R j) := by
  exact (referenceTensorShape_contDiff q1Axis (quadrilateralVertexIndex j) 1).comp
    (R.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))

open scoped Classical in
/-- For the actual conforming rectangular $Q_1$ nodal basis, the Dirichlet
Gram matrix is the scatter sum of the physical cell gradient Gram matrices. -/
theorem poissonQ1Stiffness_assembly :
    poissonStiffness (poissonQ1MassBasis M) =
      ∑ e, connectivity (poissonQ1MassNode M e) * rectangleQ1Stiffness (M.cells e) *
        (connectivity (poissonQ1MassNode M e))ᵀ := by
  let P := massOnlyRectanglePartition M
  let φ (i : M.Vertex) : SobolevEuclidean 2 1 2 D := poissonQ1MassBasis M i
  let tr : SobolevEuclidean 2 1 2 D →L[ℝ] Lp ℝ 2 (0 : Measure Plane) := 0
  have hsupport (e : E) (i : M.Vertex) (hi : i ∉ Set.range (poissonQ1MassNode M e)) :
      SobolevMultiIndex.fn (φ i) =ᵐ[volume.restrict (P.cell e : Set Plane)] 0 :=
    rectangleNodalBasis_omitted M e i hi
  have ha := (assemblePoissonGalerkin P φ (poissonQ1MassNode M)
    (rectangleMassNode_injective M) tr 0 0 hsupport (by
      intro e i hi
      simpa only [Measure.restrict_zero, tr, _root_.zero_apply] using
        (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (0 : Measure Plane))))).1
  change (Elliptic.dirichletForm D).gramMatrix φ = _
  rw [ha]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  congr 1
  ext i j
  change (∫ x in ((M.cells e).cell : Set Plane), ∑ a : Fin 2,
    SobolevMultiIndex.weakDeriv (φ (poissonQ1MassNode M e j)) (MultiIndexLE.single a) x *
      SobolevMultiIndex.weakDeriv (φ (poissonQ1MassNode M e i)) (MultiIndexLE.single a) x) = _
  have hder (k : Fin 4) (a : Fin 2) :
      (fun x => SobolevMultiIndex.weakDeriv (φ (poissonQ1MassNode M e k))
        (MultiIndexLE.single a) x) =ᵐ[volume.restrict ((M.cells e).cell : Set Plane)]
        fun x => fderiv ℝ (rectangleQ1Shape (M.cells e) k) x (EuclideanSpace.single a 1) := by
    let u := φ (poissonQ1MassNode M e k)
    have hf := (SobolevMultiIndex.fn_restrictL (M.cell_le e) u).trans
      (rectangleNodalBasis_incident M e k)
    exact (SobolevMultiIndex.weakDeriv_restrictL (M.cell_le e) u (MultiIndexLE.single a)).symm.trans
      (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn (M.cells e).cell
        (rectangleQ1Shape_contDiff (M.cells e) k).contDiffOn hf a)
  apply integral_congr_ae
  filter_upwards [ae_all_iff.2 (hder i), ae_all_iff.2 (hder j)] with x hi hj
  exact Finset.sum_congr rfl fun a _ => congrArg₂ (· * ·) (hj a) (hi a)

private theorem rectangle_area_size_bounds (R : PoissonRectangle) {β : ℝ} (hβ : 0 < β)
    (ha : R.aspect ≤ β) : R.size ^ 2 / β ≤ R.width * R.height ∧
      R.width * R.height ≤ R.size ^ 2 := by
  unfold PoissonRectangle.size
  have hw := R.width_pos
  have hh := R.height_pos
  rcases le_total R.height R.width with h | h
  · rw [max_eq_left h]
    refine ⟨(div_le_iff₀ hβ).mpr ?_, by nlinarith [mul_le_mul_of_nonneg_left h hw.le]⟩
    have h₀ := (div_le_iff₀ hh).mp ((le_max_left _ _).trans ha)
    nlinarith [mul_le_mul_of_nonneg_left h₀ hw.le]
  · rw [max_eq_right h]
    refine ⟨(div_le_iff₀ hβ).mpr ?_, by nlinarith [mul_le_mul_of_nonneg_right h hh.le]⟩
    have h₀ := (div_le_iff₀ hw).mp ((le_max_right _ _).trans ha)
    nlinarith [mul_le_mul_of_nonneg_left h₀ hh.le]

open scoped Classical in
/-- Proposition 1.30 for the conforming axis-aligned rectangular $Q_1$ basis.
The aspect and node incidence caps are uniform inputs over a family. -/
theorem proposition_1_30_q1 [Nonempty E] {β hmin N : ℝ} (hβ : 0 < β) (hmin₀ : 0 ≤ hmin)
    (hsize : ∀ e, hmin ≤ (M.cells e).size) (hshape : ∀ e, (M.cells e).aspect ≤ β)
    (hN : ∀ i, poissonNodeIncidence (poissonQ1MassNode M) i ≤ N) (x : M.Vertex → ℝ) :
    let Q := poissonMassMatrix (poissonQ1MassBasis M)
    (1 / (36 * β)) * hmin ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) ∧
    x ⬝ᵥ (Q *ᵥ x) ≤ (N / 4) * M.meshSize ^ 2 * (x ⬝ᵥ x) := by
  have hN₀ (i : M.Vertex) : 1 ≤ poissonNodeIncidence (poissonQ1MassNode M) i := by
    obtain ⟨⟨e, j⟩, h⟩ := i.property
    exact one_le_poissonNodeIncidence _ i ⟨e, j, Subtype.ext h⟩
  dsimp only
  rw [poissonQ1Mass_assembly]
  have hb := mass_scaling_scatter (poissonQ1MassNode M) (fun e => rectangleQ1Mass (M.cells e))
    (l := (1 / (36 * β)) * hmin ^ 2) (u := M.meshSize ^ 2 / 4)
    (by positivity) (by positivity) (fun i => ⟨hN₀ i, hN i⟩) ?_ x
  · exact ⟨hb.1, hb.2.trans_eq (by ring)⟩
  · intro e y
    obtain ⟨hl, hu⟩ := rectangle_area_size_bounds (M.cells e) hβ (hshape e)
    obtain ⟨hyl, hyu⟩ := rectangleQ1Mass_scaling (M.cells e) y
    have hy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
    refine ⟨(mul_le_mul_of_nonneg_right ?_ hy).trans hyl, hyu.trans
      (mul_le_mul_of_nonneg_right ?_ hy)⟩
    · have hm := div_le_div_of_nonneg_right (pow_le_pow_left₀ hmin₀ (hsize e) 2) hβ.le
      calc
        (1 / (36 * β)) * hmin ^ 2 = (hmin ^ 2 / β) / 36 := by ring
        _ ≤ _ := by linarith
    · have hs : 0 ≤ (M.cells e).size := (M.cells e).width_pos.le.trans (le_max_left _ _)
      linarith [pow_le_pow_left₀ hs (M.size_le_meshSize e) 2]

end RectangleMassScaling

section QuasiUniformPlanarMass

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

open scoped Classical in
/-- Equation (1.116) for a shape-regular quasi-uniform $P_1$ family.
The upper incidence cap is common to the family, and the lower incidence
bound follows from the definition of a global node. -/
theorem quasiUniformMassBounds_p1 {G : Type*} {D : Opens (FlowSpace 2)}
    (T : G → Triangulation D) (hshape : definition_1_15 T) (hquasi : definition_1_31 T)
    {N : ℝ} (hN₀ : 0 < N) (hN : ∀ g (i : p1MassNode (T g)),
      poissonNodeIncidence (triangleGlobalNode (T g) (conformingTriangleP1 (T g)).node) i ≤ N) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g (x : p1MassNode (T g) → ℝ),
      let Q := poissonMassMatrix (globalNodalBasis (conformingTriangleP1 (T g)))
      c * (T g).meshSize ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) ∧
      x ⬝ᵥ (Q *ᵥ x) ≤ C * (T g).meshSize ^ 2 * (x ⬝ᵥ x) := by
  obtain ⟨θ₀, hθ₀, ha⟩ := hshape
  obtain ⟨ρ, hρ, hsize⟩ := hquasi
  let θ := min θ₀ (Real.pi / 3)
  have hθ : 0 < θ := lt_min hθ₀ (by positivity)
  have hθ' : θ ≤ Real.pi / 3 := min_le_right _ _
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  refine ⟨Real.sin θ / 48 * ρ ^ 2, N / 6, by positivity, by positivity, ?_⟩
  intro g x
  have hb := proposition_1_30_p1 (T g) hθ hθ'
    (mul_nonneg hρ.le (T g).meshSize_nonneg)
    (hsize g) (fun e => (min_le_left θ₀ (Real.pi / 3)).trans (ha g e)) (hN g) x
  dsimp only at hb ⊢
  exact ⟨(by convert hb.1 using 1; ring), hb.2⟩

open scoped Classical in
/-- Equation (1.116) for a family of edge-to-edge rectangular $Q_1$ meshes.
The same positive fraction of the longest edge is a lower bound on each cell size. -/
theorem quasiUniformMassBounds_q1 {G : Type*} {D : Opens (FlowSpace 2)} {I : G → Type*}
    [∀ g, Fintype (I g)] [∀ g, Nonempty (I g)]
    (M : ∀ g, PoissonRectangleQ1Mesh D (I g))
    (hshape : definition_1_18 (fun g => (M g).cells)) {ρ N : ℝ} (hρ : 0 < ρ)
    (hsize : ∀ g e, ρ * (M g).meshSize ≤ ((M g).cells e).size)
    (hN₀ : 0 < N) (hN : ∀ g i, poissonNodeIncidence (poissonQ1MassNode (M g)) i ≤ N) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g (x : (M g).Vertex → ℝ),
      let Q := poissonMassMatrix (poissonQ1MassBasis (M g))
      c * (M g).meshSize ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) ∧
      x ⬝ᵥ (Q *ᵥ x) ≤ C * (M g).meshSize ^ 2 * (x ⬝ᵥ x) := by
  obtain ⟨β₀, hβ₀⟩ := hshape
  let β := max β₀ 1
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨1 / (36 * β) * ρ ^ 2, N / 4, by positivity, by positivity, ?_⟩
  intro g x
  have hmesh : 0 ≤ (M g).meshSize := by
    let e : I g := Classical.choice inferInstance
    exact ((M g).cells e).width_pos.le.trans
      ((le_max_left _ _).trans ((M g).size_le_meshSize e))
  have hb := proposition_1_30_q1 (M g) hβ (mul_nonneg hρ.le hmesh) (hsize g)
    (fun e => (hβ₀ g e).2.trans (le_max_left _ _)) (hN g) x
  dsimp only at hb ⊢
  exact ⟨(by convert hb.1 using 1; ring), hb.2⟩

/-- Prescribing a subset of the nodal values leaves the same bounds for the
principal block on the free nodes. Extend the free coefficients by zero. -/
theorem planarMassScaling_submatrix {I J : Type*} [Fintype I] [Fintype J]
    (Q : Matrix I I ℝ) (ip : J ↪ I) {l u : ℝ}
    (h : ∀ x : I → ℝ, l * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) ∧ x ⬝ᵥ (Q *ᵥ x) ≤ u * (x ⬝ᵥ x))
    (y : J → ℝ) :
    l * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Q.submatrix ip ip *ᵥ y) ∧
    y ⬝ᵥ (Q.submatrix ip ip *ᵥ y) ≤ u * (y ⬝ᵥ y) := by
  classical
  let P : Matrix I J ℝ := connectivity ip
  have hP (i : J) : P (ip i) = Pi.single i 1 := by
    funext j
    by_cases hij : j = i
    · subst j
      simp [P]
    · simp [P, ip.injective.eq_iff, Ne.symm hij]
  have hidentity : Pᵀ *ᵥ (P *ᵥ y) = y := by
    rw [show Pᵀ *ᵥ (P *ᵥ y) = (P *ᵥ y) ∘ ip from transpose_connectivity_mulVec ip _]
    funext i
    simp [Function.comp_apply, Matrix.mulVec, hP, dotProduct, Pi.single_apply, ite_mul]
  have hn : (P *ᵥ y) ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hidentity]
  have hQ : Q.submatrix ip ip = Pᵀ * Q * P := by
    ext i j
    simp [P, Matrix.mul_apply, Matrix.transpose_apply, ite_mul, mul_ite]
  have he : y ⬝ᵥ (Q.submatrix ip ip *ᵥ y) = (P *ᵥ y) ⬝ᵥ (Q *ᵥ (P *ᵥ y)) := by
    rw [hQ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
  rw [he, ← hn]
  exact h (P *ᵥ y)

end QuasiUniformPlanarMass


section PlanarVertexIncidence

open EuclideanSpace Set

local notation "Plane" => FlowSpace 2

private theorem poissonNodeIncidence_eq_card {E J I : Type*} [Fintype E] [Fintype J]
    [DecidableEq I] (ip : E → J → I) (v : I) :
    poissonNodeIncidence ip v =
      (Fintype.card {p : E × J // ip p.1 p.2 = v} : ℝ) := by
  classical
  unfold poissonNodeIncidence
  calc
    _ = ∑ p : E × J, (if ip p.1 p.2 = v then (1 : ℝ) else 0) :=
      (Fintype.sum_prod_type (fun p : E × J => if ip p.1 p.2 = v then (1 : ℝ) else 0)).symm
    _ = _ := by rw [Finset.sum_boole, Fintype.card_subtype]

private def q1CornerDirection (j : Fin 4) (a : Fin 2) : ℝ :=
  if quadrilateralVertexIndex j a = 0 then 1 else -1

private def rectangleSideLength (R : PoissonRectangle) (a : Fin 2) : ℝ :=
  ![R.width, R.height] a

private theorem rectangleSideLength_pos (R : PoissonRectangle) (a : Fin 2) :
    0 < rectangleSideLength R a := by
  fin_cases a
  · exact R.width_pos
  · exact R.height_pos

private theorem rectangle_corner_coordinate (R : PoissonRectangle) (j : Fin 4) (a : Fin 2) :
    R.vertex j a = R.center a - q1CornerDirection j a * (rectangleSideLength R a / 2) := by
  change (R.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex j)) +
    R.center) a = _
  rw [PiLp.add_apply, R.linearPart_apply]
  have hnode (a : Fin 2) :
      poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex j) a =
        -q1CornerDirection j a := by
    change q1Axis (quadrilateralVertexIndex j a) = _
    unfold q1CornerDirection
    generalize quadrilateralVertexIndex j a = i
    fin_cases i <;> norm_num [q1Axis]
  rw [hnode]
  have he (a : Fin 2) :
      (![R.width / 2, R.height / 2] : Fin 2 → ℝ) a = rectangleSideLength R a / 2 := by
    fin_cases a <;> rfl
  rw [he]
  ring

private theorem rectangle_step_inside (R : PoissonRectangle) (j : Fin 4) (t : Fin 2 → ℝ)
    (ht : ∀ a, 0 < t a ∧ t a < rectangleSideLength R a) {x : Plane}
    (hx : ∀ a, x a = R.vertex j a + q1CornerDirection j a * t a) :
    x ∈ (R.cell : Set Plane) := by
  have hcoord (a : Fin 2) : R.center a - rectangleSideLength R a / 2 < x a ∧
      x a < R.center a + rectangleSideLength R a / 2 := by
    rw [hx, rectangle_corner_coordinate]
    obtain ⟨hp, hu⟩ := ht a
    unfold q1CornerDirection
    split_ifs <;> constructor <;> linarith
  change x ∈ (EuclideanSpace.rect _ _ _ _ : Set Plane)
  rw [EuclideanSpace.mem_rect]
  exact ⟨(hcoord 0).1, (hcoord 0).2, (hcoord 1).1, (hcoord 1).2⟩

private theorem rectangle_same_corner_intersects {R S : PoissonRectangle} {j : Fin 4}
    (h : R.vertex j = S.vertex j) :
    ∃ x ∈ (R.cell : Set Plane), x ∈ (S.cell : Set Plane) := by
  let t (a : Fin 2) := min (rectangleSideLength R a) (rectangleSideLength S a) / 2
  have hpos (a : Fin 2) : 0 < t a := half_pos (lt_min (rectangleSideLength_pos R a)
    (rectangleSideLength_pos S a))
  let x : Plane := WithLp.toLp 2 (fun a => R.vertex j a + q1CornerDirection j a * t a)
  refine ⟨x, rectangle_step_inside R j t (fun a => ⟨hpos a, ?_⟩) (fun a => rfl),
    rectangle_step_inside S j t (fun a => ⟨hpos a, ?_⟩) (fun a => ?_)⟩
  · dsimp [t]
    linarith [min_le_left (rectangleSideLength R a) (rectangleSideLength S a),
      rectangleSideLength_pos R a]
  · dsimp [t]
    linarith [min_le_right (rectangleSideLength R a) (rectangleSideLength S a),
      rectangleSideLength_pos S a]
  · change R.vertex j a + _ = S.vertex j a + _
    rw [h]

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

open scoped Classical in
/-- A physical rectangular vertex is incident to at most four cells. Two
cells with the same local corner there would have overlapping interiors. -/
theorem poissonQ1NodeIncidence_le_four {D : Opens Plane} {E : Type*} [Fintype E]
    (M : PoissonRectangleQ1Mesh D E) (v : M.Vertex) :
    poissonNodeIncidence (poissonQ1MassNode M) v ≤ 4 := by
  rw [poissonNodeIncidence_eq_card]
  let G := {p : E × Fin 4 // poissonQ1MassNode M p.1 p.2 = v}
  let slot : G → Fin 4 := fun p => p.val.2
  have hinj : Function.Injective slot := by
    intro p q hslot
    have hcorner : p.val.2 = q.val.2 := hslot
    have hp := congrArg Subtype.val (p.property.trans q.property.symm)
    change (M.cells p.val.1).vertex p.val.2 = (M.cells q.val.1).vertex q.val.2 at hp
    rw [← hcorner] at hp
    have hcell : p.val.1 = q.val.1 := by
      by_contra hne
      obtain ⟨x, hx, hx'⟩ := rectangle_same_corner_intersects hp
      exact Set.disjoint_left.mp (M.pairwise_disjoint hne) hx hx'
    exact Subtype.ext (Prod.ext hcell hcorner)
  have hb := Fintype.card_le_of_injective slot hinj
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using (Nat.cast_le.mpr hb : (Fintype.card G : ℝ) ≤
    (Fintype.card (Fin 4) : ℝ))

open scoped Classical in
/-- Proposition 1.30 for the conforming rectangular $Q_1$ basis with its
incidence cap obtained from the rectangle partition. -/
theorem proposition_1_30_rectangular {D : Opens Plane} {E : Type*} [Fintype E] [Nonempty E]
    (M : PoissonRectangleQ1Mesh D E) {β hmin : ℝ} (hβ : 0 < β) (hmin₀ : 0 ≤ hmin)
    (hsize : ∀ e, hmin ≤ (M.cells e).size) (hshape : ∀ e, (M.cells e).aspect ≤ β)
    (x : M.Vertex → ℝ) :
    let Q := poissonMassMatrix (poissonQ1MassBasis M)
    (1 / (36 * β)) * hmin ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) ∧
    x ⬝ᵥ (Q *ᵥ x) ≤ M.meshSize ^ 2 * (x ⬝ᵥ x) := by
  simpa only [div_self (by norm_num : (4 : ℝ) ≠ 0), one_mul] using
    proposition_1_30_q1 M hβ hmin₀ hsize hshape (poissonQ1NodeIncidence_le_four M) x

open scoped Classical in
/-- Equation (1.116) on conforming quasi-uniform rectangular families. The
common upper constant is one, and cell incidence follows from the mesh. -/
theorem quasiUniformMassBounds_rectangular {G : Type*} {D : Opens Plane} {I : G → Type*}
    [∀ g, Fintype (I g)] [∀ g, Nonempty (I g)]
    (M : ∀ g, PoissonRectangleQ1Mesh D (I g))
    (hshape : definition_1_18 (fun g => (M g).cells)) {ρ : ℝ} (hρ : 0 < ρ)
    (hsize : ∀ g e, ρ * (M g).meshSize ≤ ((M g).cells e).size) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g (x : (M g).Vertex → ℝ),
      let Q := poissonMassMatrix (poissonQ1MassBasis (M g))
      c * (M g).meshSize ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) ∧
      x ⬝ᵥ (Q *ᵥ x) ≤ C * (M g).meshSize ^ 2 * (x ⬝ᵥ x) :=
  quasiUniformMassBounds_q1 M hshape hρ hsize (by norm_num : (0 : ℝ) < 4)
    (fun g => poissonQ1NodeIncidence_le_four (M g))

open scoped Pointwise ENNReal

private noncomputable def incidenceTriangleSize {D : Opens Plane} (T : Triangulation D)
    (e : T.elems) : ℝ :=
  poissonTriangleSize (poissonTriangleSimplex T e)

private theorem incidenceTriangleSize_pos {D : Opens Plane} (T : Triangulation D) (e : T.elems) :
    0 < incidenceTriangleSize T e := by
  let Δ := poissonTriangleSimplex T e
  have hd : 0 < dist (Δ.points 0) (Δ.points 1) :=
    dist_pos.mpr (Δ.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  exact hd.trans_le (Δ.dist_le_diam _ _)

private theorem triangle_shrink_at_vertex {D : Opens Plane} (T : Triangulation D) (e : T.elems)
    {v y : Plane} (hv : v ∈ T.closedK e) (hy : y ∈ T.K e)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) : v + s • (y - v) ∈ T.K e := by
  rcases lt_or_eq_of_le hs' with hs₁ | rfl
  · have hc : v ∈ closure (T.K e) := by rwa [T.closure_K]
    have hi : y ∈ interior (T.K e) := by rwa [(T.isOpen_K e).interior_eq]
    have he := (T.convex_K e).openSegment_closure_interior_subset_interior hc hi
    refine interior_subset (he ⟨1 - s, s, sub_pos.mpr hs₁, hs, by ring, ?_⟩)
    rw [sub_smul, one_smul, smul_sub]
    abel
  · simpa using hy

private noncomputable def incidenceNormalizedTriangle {D : Opens Plane} (T : Triangulation D)
    (e : T.elems) (v : Plane) : Set Plane :=
  (fun y => (incidenceTriangleSize T e)⁻¹ • (y - v)) '' T.K e

private theorem incidenceNormalizedTriangle_open {D : Opens Plane} (T : Triangulation D)
    (e : T.elems) (v : Plane) : IsOpen (incidenceNormalizedTriangle T e v) := by
  have hopen : IsOpenMap (fun y : Plane => (incidenceTriangleSize T e)⁻¹ • (y - v)) :=
    (isOpenMap_smul₀ (inv_ne_zero (incidenceTriangleSize_pos T e).ne')).comp
      (Homeomorph.subRight v).isOpenMap
  exact hopen _ (T.isOpen_K e)

private theorem incidenceNormalizedTriangle_subset_ball {D : Opens Plane} (T : Triangulation D)
    (e : T.elems) {v : Plane} (hv : v ∈ T.closedK e) :
    incidenceNormalizedTriangle T e v ⊆ Metric.closedBall (0 : Plane) 1 := by
  rintro _ ⟨y, hy, rfl⟩
  have hh := incidenceTriangleSize_pos T e
  have hd : dist y v ≤ incidenceTriangleSize T e := by
    have ha := Metric.dist_le_diam_of_mem (T.isCompact_closedK e).isBounded
      (T.K_subset_closedK e hy) hv
    rw [← T.closure_K, Metric.diam_closure, ← poissonTriangleSize_eq_diam_K T e] at ha
    exact ha
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hh.le), ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hh.le)).trans_eq (inv_mul_cancel₀ hh.ne')

private theorem openTriangle_measureReal_eq_area {D : Opens Plane} (T : Triangulation D)
    (e : T.elems) :
    volume.real (T.K e) = poissonTriangleArea (poissonTriangleSimplex T e) := by
  have hn : volume (frontier (T.K e)) = 0 := volume_frontier_openTriangle _ _ _
  rw [frontier, (T.isOpen_K e).interior_eq, T.closure_K] at hn
  change volume.real (T.K e) = volume.real (T.closedK e)
  exact measureReal_congr (ae_eq_set.2 ⟨by simp [sdiff_eq_empty.mpr (T.K_subset_closedK e)], hn⟩)

private theorem incidenceNormalizedTriangle_area {D : Opens Plane} (T : Triangulation D)
    (e : T.elems) (v : Plane) :
    volume.real (incidenceNormalizedTriangle T e v) =
      ((incidenceTriangleSize T e)⁻¹) ^ 2 * poissonTriangleArea (poissonTriangleSimplex T e) := by
  let h := incidenceTriangleSize T e
  have he : incidenceNormalizedTriangle T e v = h⁻¹ • ((fun y : Plane => y + -v) '' T.K e) := by
    change (fun y : Plane => h⁻¹ • (y - v)) '' T.K e =
      (fun z : Plane => h⁻¹ • z) '' ((fun y : Plane => y + -v) '' T.K e)
    rw [Set.image_image]
    simp only [sub_eq_add_neg]
  rw [he, measureReal_def, Measure.addHaar_smul, image_add_right, measure_preimage_add_right,
    finrank_euclideanSpace_fin, abs_of_nonneg (sq_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ← measureReal_def,
    openTriangle_measureReal_eq_area]

private theorem incidenceNormalizedTriangle_disjoint {D : Opens Plane} (T : Triangulation D)
    {e f : T.elems} (hne : e ≠ f) {v : Plane} (he : v ∈ T.closedK e) (hf : v ∈ T.closedK f) :
    Disjoint (incidenceNormalizedTriangle T e v) (incidenceNormalizedTriangle T f v) := by
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, hz⟩ ⟨y, hy, hz'⟩
  let a := incidenceTriangleSize T e
  let b := incidenceTriangleSize T f
  let r := min a b
  have ha : 0 < a := incidenceTriangleSize_pos T e
  have hb : 0 < b := incidenceTriangleSize_pos T f
  have hr : 0 < r := lt_min ha hb
  have hza : (r / a) • (x - v) = r • z := by
    rw [← hz, smul_smul, div_eq_mul_inv]
  have hzb : (r / b) • (y - v) = r • z := by
    rw [← hz', smul_smul, div_eq_mul_inv]
  have hxe := triangle_shrink_at_vertex T e he hx (div_pos hr ha)
    ((div_le_one ha).2 (min_le_left a b))
  have hyf := triangle_shrink_at_vertex T f hf hy (div_pos hr hb)
    ((div_le_one hb).2 (min_le_right a b))
  rw [hza] at hxe
  rw [hzb] at hyf
  exact Set.disjoint_left.mp (T.pairwise_disjoint_K hne) hxe hyf

open scoped Classical in
/-- A uniform lower angle bound gives a uniform vertex incidence cap. Normalize
the incident triangles to unit diameter about the common vertex. Their open
images are disjoint in the unit disk and each has area at least `sin θ / 4`. -/
theorem poissonP1NodeIncidence_le_of_minAngle {D : Opens Plane} (T : Triangulation D)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3)
    (hangle : ∀ e : T.elems, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T e))
    (v : p1MassNode T) :
    poissonNodeIncidence (triangleGlobalNode T (conformingTriangleP1 T).node) v ≤
      4 * Real.pi / Real.sin θ := by
  let ip := triangleGlobalNode T (conformingTriangleP1 T).node
  let G := {p : T.elems × Fin 3 // ip p.1 p.2 = v}
  let K (p : G) := incidenceNormalizedTriangle T p.val.1 v.val
  have hv (p : G) : v.val ∈ T.closedK p.val.1 := by
    have hn : trianglePhysicalNode T (conformingTriangleP1 T).node p.val.1 p.val.2 = v.val :=
      congrArg Subtype.val p.property
    rw [← hn]
    change T.linearPart p.val.1 (referenceTriangleVertex p.val.2) + p.val.1.val 0
      ∈ T.closedK p.val.1
    rw [T.affine_referenceTriangleVertex]
    exact T.vertex_mem_closedK _ _
  have hd : Pairwise (fun p q => Disjoint (K p) (K q)) := by
    intro p q hpq
    apply incidenceNormalizedTriangle_disjoint T _ (hv p) (hv q)
    intro h
    apply hpq
    have hi : ip p.val.1 p.val.2 = ip q.val.1 q.val.2 := p.property.trans q.property.symm
    rw [← h] at hi
    have hj := triangleGlobalNode_injective (conformingTriangleP1 T) p.val.1 hi
    exact Subtype.ext (Prod.ext h hj)
  have hs (p : G) : K p ⊆ Metric.closedBall (0 : Plane) 1 :=
    incidenceNormalizedTriangle_subset_ball T _ (hv p)
  have hmeas (p : G) : MeasurableSet (K p) :=
    (incidenceNormalizedTriangle_open T _ _).measurableSet
  have hball : volume (Metric.closedBall (0 : Plane) 1) ≠ ∞ := by
    simp
  have hfin (p : G) : volume (K p) ≠ ∞ :=
    ne_top_of_le_ne_top hball (measure_mono (hs p))
  have hsum : (∑ p, volume.real (K p)) ≤ Real.pi := by
    rw [← measureReal_iUnion_fintype hd hmeas hfin]
    calc
      _ ≤ volume.real (Metric.closedBall (0 : Plane) 1) :=
        measureReal_mono (iUnion_subset hs) hball
      _ = _ := by simp [measureReal_def, Real.pi_nonneg]
  have ha (p : G) : Real.sin θ / 4 ≤ volume.real (K p) := by
    let Δ := poissonTriangleSimplex T p.val.1
    let h := incidenceTriangleSize T p.val.1
    have hh : 0 < h := incidenceTriangleSize_pos T p.val.1
    have hn : Real.sin θ ≤ Real.sin (poissonTriangleMinAngle Δ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        ((poissonTriangleMinAngle_le_pi_div_three Δ).trans (by linarith [Real.pi_pos]))
        (hangle p.val.1)
    have ht : h ^ 2 * (Real.sin θ / 4) ≤ poissonTriangleArea Δ := by
      calc
        _ = h ^ 2 / 4 * Real.sin θ := by ring
        _ ≤ h ^ 2 / 4 * Real.sin (poissonTriangleMinAngle Δ) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
        _ ≤ _ := (proposition_1_14 Δ).1
    dsimp only [K]
    rw [incidenceNormalizedTriangle_area, inv_pow, ← div_eq_inv_mul]
    exact (le_div_iff₀ (sq_pos_of_pos hh)).2 (by simpa only [mul_comm] using ht)
  have hcount : (Fintype.card G : ℝ) * (Real.sin θ / 4) ≤ Real.pi := by
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun p _ => ha p)).trans hsum
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  rw [poissonNodeIncidence_eq_card]
  change (Fintype.card G : ℝ) ≤ _
  apply (le_div_iff₀ hsθ).2
  linarith

open scoped Classical in
/-- The triangular part of Proposition 1.30 for one conforming grid. A common
angle floor gives both constants, and `hmin` may be the least cell diameter. -/
theorem proposition_1_30_triangular {D : Opens Plane} (T : Triangulation D)
    {θ hmin : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) (hmin₀ : 0 ≤ hmin)
    (hsize : ∀ e : T.elems, hmin ≤ Metric.diam (T.K e))
    (hangle : ∀ e : T.elems, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T e))
    (x : p1MassNode T → ℝ) :
    let Q := poissonMassMatrix (globalNodalBasis (conformingTriangleP1 T))
    (Real.sin θ / 48) * hmin ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) ∧
    x ⬝ᵥ (Q *ᵥ x) ≤ (4 * Real.pi / Real.sin θ / 6) * T.meshSize ^ 2 * (x ⬝ᵥ x) :=
  proposition_1_30_p1 T hθ hθ' hmin₀ hsize hangle
    (poissonP1NodeIncidence_le_of_minAngle T hθ hθ' hangle) x

open scoped Classical in
/-- **Proposition 1.30** of [elman2014finite] for a shape-regular conforming
triangular family. The rectangular result is `proposition_1_30_rectangular`. -/
theorem proposition_1_30 {G : Type*} {D : Opens Plane} (T : G → Triangulation D)
    (hshape : definition_1_15 T) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (g : G) {hmin : ℝ},
      0 ≤ hmin → (∀ e : (T g).elems, hmin ≤ Metric.diam ((T g).K e)) →
      ∀ x : p1MassNode (T g) → ℝ,
      let Q := poissonMassMatrix (globalNodalBasis (conformingTriangleP1 (T g)))
      c * hmin ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) ∧
      x ⬝ᵥ (Q *ᵥ x) ≤ C * (T g).meshSize ^ 2 * (x ⬝ᵥ x) := by
  obtain ⟨θ₀, hθ₀, ha⟩ := hshape
  let θ := min θ₀ (Real.pi / 3)
  have hθ : 0 < θ := lt_min hθ₀ (by positivity)
  have hθ' : θ ≤ Real.pi / 3 := min_le_right _ _
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  refine ⟨Real.sin θ / 48, 4 * Real.pi / Real.sin θ / 6, by positivity, by positivity, ?_⟩
  intro g hmin hh hm x
  exact proposition_1_30_triangular (T g) hθ hθ' hh hm
    (fun e => (min_le_left _ _).trans (ha g e)) x

open scoped Classical in
/-- Equation (1.116) of [elman2014finite] for shape-regular quasi-uniform
triangular families. The angle condition supplies the common incidence cap. -/
theorem quasiUniformMassBounds {G : Type*} {D : Opens Plane} (T : G → Triangulation D)
    (hshape : definition_1_15 T) (hquasi : definition_1_31 T) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g (x : p1MassNode (T g) → ℝ),
      let Q := poissonMassMatrix (globalNodalBasis (conformingTriangleP1 (T g)))
      c * (T g).meshSize ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) ∧
      x ⬝ᵥ (Q *ᵥ x) ≤ C * (T g).meshSize ^ 2 * (x ⬝ᵥ x) := by
  obtain ⟨θ₀, hθ₀, ha⟩ := hshape
  let θ := min θ₀ (Real.pi / 3)
  have hθ : 0 < θ := lt_min hθ₀ (by positivity)
  have hθ' : θ ≤ Real.pi / 3 := min_le_right _ _
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hN : 0 < 4 * Real.pi / Real.sin θ := by positivity
  exact quasiUniformMassBounds_p1 T ⟨θ₀, hθ₀, ha⟩ hquasi hN
    (fun g => poissonP1NodeIncidence_le_of_minAngle (T g) hθ hθ'
      (fun e => (min_le_left _ _).trans (ha g e)))


end PlanarVertexIncidence

end ElmanSilvesterWathen.Chapter01
