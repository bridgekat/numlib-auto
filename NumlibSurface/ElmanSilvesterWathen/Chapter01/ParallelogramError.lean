/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.QuadrilateralNodalAssembly
import Numlib.NumericalAnalysis.FiniteElement.Conforming.AffineNodalHomogeneous

/-!
# Elman, Silvester and Wathen, Chapter 1: Q₁ energy error on parallelogram meshes

The reference Q₁ interpolation estimate transfers to a physical parallelogram by the affine Sobolev
chain rule. The determinant factors cancel, giving a constant times the forward chart norm squared
times the inverse chart norm. The homogeneous Dirichlet rate uses a uniform bound on the affine
chart condition number and the maximum physical edge length. This material accompanies Chapter 1 of
[elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace Filter Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

local notation "V" => FlowSpace 2

private theorem referenceSquare_eq_interior :
    (poissonReferenceSquare : Set V) = interior quadrilateralReferenceCell := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  have hs : quadrilateralReferenceSquare = univ.pi (fun _ : Fin 2 => Icc (-1 : ℝ) 1) := by
    ext x
    simp only [Set.mem_pi, mem_univ, true_implies]
    rfl
  change _ = interior (e ⁻¹' quadrilateralReferenceSquare)
  rw [← e.preimage_interior, hs, interior_pi_set (finite_univ : (univ : Set (Fin 2)).Finite)]
  ext x
  simp only [poissonReferenceSquare, mem_rect, mem_preimage, Set.mem_pi, mem_univ, true_implies,
    interior_Icc]
  constructor
  · intro h i
    fin_cases i
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.2.2.1, h.2.2.2⟩
  · intro h
    exact ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩

private theorem parallelogramJacobian_isUnit {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) : IsUnit (quadrilateralJacobian v 0)ᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero]
  exact quadrilateralJacobian_det_ne_zero_of_convex_vertices hv 0
    (fun _ => by norm_num)

/-- The linear part of the parallelogram chart from the reference square. -/
def parallelogramLinearPart {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) : V ≃L[ℝ] V :=
  Matrix.lpEquiv 2 (parallelogramJacobian_isUnit hv)

/-- For a parallelogram, the affine element map is its linear part plus the image of the
reference origin. -/
theorem parallelogramLinearPart_add_center {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (hp : v 0 + v 2 = v 1 + v 3) (x : V) :
    parallelogramLinearPart hv x + quadrilateralElementMap v 0 = quadrilateralElementMap v x := by
  rw [quadrilateralElementMap_of_parallelogram v hp x]
  rfl

/-- The affine chart sends the open reference square onto the open physical cell. -/
theorem parallelogram_image_referenceSquare {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (hp : v 0 + v 2 = v 1 + v 3) :
    (fun x => parallelogramLinearPart hv x + quadrilateralElementMap v 0) ''
      (poissonReferenceSquare : Set V) = (quadrilateralOpenCell v : Set V) := by
  let e := (parallelogramLinearPart hv).affineHomeomorph (quadrilateralElementMap v 0)
  change e '' (poissonReferenceSquare : Set V) = interior (quadrilateralCell v)
  rw [referenceSquare_eq_interior, e.image_interior]
  exact congrArg interior (Set.image_congr (fun x _ => parallelogramLinearPart_add_center hv hp x))

private theorem elementMap_referenceVertex (v : Fin 4 → V) (j : Fin 4) :
    quadrilateralElementMap v (quadrilateralReferenceVertex j) = v j := by
  have he : affineEdgePoint (quadrilateralReferenceVertex j)
      (quadrilateralReferenceVertex (j + 1)) (-1) = quadrilateralReferenceVertex j := by
    simp [affineEdgePoint]
  rw [← he, quadrilateralElementMap_affineEdgePoint]
  simp [affineEdgePoint]

/-- The columns of the affine chart derivative are half the incident edge vectors. -/
theorem parallelogramLinearPart_single {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (hp : v 0 + v 2 = v 1 + v 3) (i : Fin 2) :
    parallelogramLinearPart hv (EuclideanSpace.single i 1) =
      (1 / 2 : ℝ) • (v (![1, 3] i) - v 0) := by
  let r := quadrilateralReferenceVertex
  let L := parallelogramLinearPart hv
  have href : r (![1, 3] i) - r 0 = (2 : ℝ) • EuclideanSpace.single i 1 := by
    ext j
    fin_cases i <;> fin_cases j <;>
      norm_num [r, quadrilateralReferenceVertex, quadrilateralVertexIndex, q1Axis,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hd : (2 : ℝ) • L (EuclideanSpace.single i 1) = v (![1, 3] i) - v 0 := by
    rw [← map_smul, ← href, map_sub]
    have h₁ := parallelogramLinearPart_add_center hv hp (r (![1, 3] i))
    have h₀ := parallelogramLinearPart_add_center hv hp (r 0)
    rw [elementMap_referenceVertex] at h₁ h₀
    rw [← h₁, ← h₀, add_sub_add_right_eq_sub]
  rw [← hd, smul_smul]
  norm_num [L]

/-- The forward chart norm is bounded by the longer of the two edges at the first
vertex. Thus the mesh-wide forward bound can be taken to be the longest edge. -/
theorem parallelogramLinearPart_norm_le_max_edge {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (hp : v 0 + v 2 = v 1 + v 3) :
    ‖(parallelogramLinearPart hv : V →L[ℝ] V)‖ ≤ max ‖v 1 - v 0‖ ‖v 3 - v 0‖ := by
  let L : V →L[ℝ] V := parallelogramLinearPart hv
  let h := max ‖v 1 - v 0‖ ‖v 3 - v 0‖
  have hh : 0 ≤ h := (norm_nonneg _).trans (le_max_left _ _)
  apply L.opNorm_le_bound hh
  intro x
  let e (i : Fin 2) := EuclideanSpace.single i (1 : ℝ)
  have hs : x = x 0 • e 0 + x 1 • e 1 := by
    ext j
    fin_cases j <;> simp [e, PiLp.add_apply, PiLp.smul_apply]
  have h₀ : ‖L (e 0)‖ ≤ h / 2 := by
    change ‖parallelogramLinearPart hv (EuclideanSpace.single 0 1)‖ ≤ h / 2
    rw [parallelogramLinearPart_single hv hp, norm_smul]
    norm_num
    have he : ‖v 1 - v 0‖ ≤ h := le_max_left _ _
    linarith
  have h₁ : ‖L (e 1)‖ ≤ h / 2 := by
    change ‖parallelogramLinearPart hv (EuclideanSpace.single 1 1)‖ ≤ h / 2
    rw [parallelogramLinearPart_single hv hp, norm_smul]
    norm_num
    have he : ‖v 3 - v 0‖ ≤ h := le_max_right _ _
    linarith
  calc
    ‖L x‖ = ‖x 0 • L (e 0) + x 1 • L (e 1)‖ := by
      conv_lhs => rw [hs, map_add, map_smul, map_smul]
    _ ≤ ‖x 0‖ * ‖L (e 0)‖ + ‖x 1‖ * ‖L (e 1)‖ := by
      simpa only [norm_smul] using norm_add_le (x 0 • L (e 0)) (x 1 • L (e 1))
    _ ≤ ‖x‖ * (h / 2) + ‖x‖ * (h / 2) := by
      exact add_le_add
        (mul_le_mul (PiLp.norm_apply_le x 0) h₀ (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (PiLp.norm_apply_le x 1) h₁ (norm_nonneg _) (norm_nonneg _))
    _ = h * ‖x‖ := by ring

/-- Physical Q₁ interpolation at the four mapped vertices of a parallelogram. -/
def parallelogramQ1Interpolate {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v)
    (u : V → ℝ) : V → ℝ :=
  poissonReferenceTensor q1Axis (u ∘ quadrilateralElementMap v) ∘
    fun y => (parallelogramLinearPart hv).symm (y - quadrilateralElementMap v 0)

/-- Pulling the physical bilinear interpolant back by the parallelogram map gives the
reference-square bilinear interpolant of the pulled-back function. -/
theorem parallelogramQ1Interpolate_comp {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v)
    (hp : v 0 + v 2 = v 1 + v 3) (u : V → ℝ) :
    parallelogramQ1Interpolate hv u ∘ quadrilateralElementMap v =
      poissonReferenceTensor q1Axis (u ∘ quadrilateralElementMap v) := by
  funext x
  rw [Function.comp_apply, ← parallelogramLinearPart_add_center hv hp x]
  simp [parallelogramQ1Interpolate]

/-- The physical Q₁ interpolant takes the prescribed value at every vertex. -/
theorem parallelogramQ1Interpolate_apply_vertex {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (hp : v 0 + v 2 = v 1 + v 3)
    (u : V → ℝ) (j : Fin 4) :
    parallelogramQ1Interpolate hv u (v j) = u (v j) := by
  rw [← elementMap_referenceVertex v j]
  change (parallelogramQ1Interpolate hv u ∘ quadrilateralElementMap v)
    (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex j)) =
      (u ∘ quadrilateralElementMap v)
        (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex j))
  rw [parallelogramQ1Interpolate_comp hv hp]
  exact poissonReferenceTensor_apply_node q1Axis_injective _ _

private theorem referenceTensor_contDiff (u : V → ℝ) :
    ContDiff ℝ 1 (poissonReferenceTensor q1Axis u) := by
  unfold poissonReferenceTensor nodalInterp
  exact ContDiff.sum fun b _ => (referenceTensorShape_contDiff q1Axis b 1).smul contDiff_const

/-- The physical Q₁ interpolation estimate on a single parallelogram. The first-order
seminorm is the L² norm of the weak gradient. The constant is independent of the cell
and the function. -/
theorem poissonParallelogram_interpolation_gradient_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v),
      v 0 + v 2 = v 1 + v 3 → ∀ u : V → ℝ,
      MemSobolev u 2 2 (quadrilateralOpenCell v) volume →
      ContinuousOn u (closure (quadrilateralOpenCell v : Set V)) →
      sobolevSeminorm (u - parallelogramQ1Interpolate hv u) 1 2 (quadrilateralOpenCell v) volume ≤
        ENNReal.ofReal
          (C * (‖((parallelogramLinearPart hv).symm : V →L[ℝ] V)‖ *
            ‖(parallelogramLinearPart hv : V →L[ℝ] V)‖ ^ 2)) *
          sobolevSeminorm u 2 2 (quadrilateralOpenCell v) volume := by
  have haxis (i : Fin 2) : q1Axis i ∈ Icc (-1 : ℝ) 1 := by
    fin_cases i <;> norm_num [q1Axis]
  obtain ⟨C, hC, hreference⟩ :=
    referenceTensorInterpolation (k := 1) le_rfl q1Axis q1Axis_injective haxis
  refine ⟨C, hC, fun {v} hv hp u hu hc => ?_⟩
  let A := parallelogramLinearPart hv
  let c := quadrilateralElementMap v 0
  let F := quadrilateralElementMap v
  let K := quadrilateralOpenCell v
  let R := poissonReferenceSquare
  have hF : (fun x => A x + c) = F :=
    funext (parallelogramLinearPart_add_center hv hp)
  have hK : (fun x => A x + c) '' (R : Set V) = (K : Set V) :=
    parallelogram_image_referenceSquare hv hp
  have hR : affinePreimage A c (quadrilateralOpenCell v) = R :=
    affinePreimage_eq_of_image_eq A c hK
  have huR : MemSobolev (u ∘ F) 2 2 R volume := by
    have h := memSobolev_comp_affine A c hu
    change MemSobolev (u ∘ fun x => A x + c) 2 2 (affinePreimage A c K) volume at h
    rwa [hR, hF] at h
  have hcR : ContinuousOn (u ∘ F) (closure (R : Set V)) := by
    have h := hc.comp_affine_closure A c
    change ContinuousOn (u ∘ fun x => A x + c) (closure (affinePreimage A c K : Set V)) at h
    rwa [hR, hF] at h
  have hI : MemSobolev (parallelogramQ1Interpolate hv u) 1 2 K volume := by
    apply memSobolev_comp_affine_inv A c hK
    exact (referenceTensor_contDiff (u ∘ F)).memSobolev_of_isBounded
      (isCompact_quadrilateralReferenceCell.isBounded.subset (referenceSquare_eq_interior ▸
        interior_subset)) 2
  have he : (fun x => (u - parallelogramQ1Interpolate hv u) (A x + c)) =
      u ∘ F - poissonReferenceTensor q1Axis (u ∘ F) := by
    change (u - parallelogramQ1Interpolate hv u) ∘ (fun x => A x + c) = _
    rw [hF]
    exact congrArg (fun g => u ∘ F - g) (parallelogramQ1Interpolate_comp hv hp u)
  have hpush := sobolevSeminorm_le_comp_affine_of_image A c hK ((hu.mono_order (by decide)).sub hI)
  have hpull := sobolevSeminorm_comp_affine_le_of_image A c hK hu
  rw [he, pow_one] at hpush
  have hpull' : sobolevSeminorm (u ∘ F) 2 2 R volume ≤
      ENNReal.ofReal (‖(A : V →L[ℝ] V)‖ ^ 2 * |LinearMap.det (A : V →ₗ[ℝ] V)| ^ (-(1 / 2 : ℝ)))
        * sobolevSeminorm u 2 2 K volume := by
    rw [← hF]
    exact hpull
  let J : ℝ := |LinearMap.det (A : V →ₗ[ℝ] V)|
  have hcancel : J ^ (1 / 2 : ℝ) * J ^ (-(1 / 2 : ℝ)) = 1 :=
    abs_det_rpow_half_mul_rpow_neg_half A
  refine hpush.trans ((mul_le_mul' le_rfl (hreference (u ∘ F) huR hcR)).trans
    ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hpull')).trans (le_of_eq ?_)))
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  change ‖(A.symm : V →L[ℝ] V)‖ * J ^ (1 / 2 : ℝ) * C *
    (‖(A : V →L[ℝ] V)‖ ^ 2 * J ^ (-(1 / 2 : ℝ))) = _
  calc
    _ = (C * (‖(A.symm : V →L[ℝ] V)‖ * ‖(A : V →L[ℝ] V)‖ ^ 2)) *
      (J ^ (1 / 2 : ℝ) * J ^ (-(1 / 2 : ℝ))) := by ring
    _ = _ := by rw [hcancel, mul_one]

/-- The assembled mapped Q₁ interpolant restricts to the affine nodal interpolant on
each parallelogram. -/
theorem PoissonConvexQuadrilateralMesh.q1Interpolate_eqOn_parallelogram
    {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I)
    (i : I) (hp : M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3) (u : V → ℝ) :
    EqOn (M.q1Assembly.interpolate u) (parallelogramQ1Interpolate (M.strictConvex i) u)
      (quadrilateralCell (M.vertex i)) := by
  intro y hy
  let G := PoissonRectangleNodalGrid.evenlySpaced (k := 1) (by decide)
  have hG : G.axis = q1Axis := PoissonRectangleNodalGrid.evenlySpaced_one_axis
  have hlocal := M.referenceInterpolate_on_cell G
    (PoissonRectangleNodalGrid.evenlySpaced_axis_rev (by decide)) i u hy
  change M.q1Assembly.interpolate u y =
    M.referenceInterpolate G i u (quadrilateralReferenceCoords (M.strictConvex i) y) at hlocal
  obtain ⟨x, hx, rfl⟩ := hy
  rw [hlocal, quadrilateralReferenceCoords_leftInvOn (M.strictConvex i) hx]
  rw [show M.referenceInterpolate G i u =
    poissonReferenceTensor q1Axis (u ∘ quadrilateralElementMap (M.vertex i)) by
      unfold PoissonConvexQuadrilateralMesh.referenceInterpolate
      rw [hG]]
  exact (congrFun (parallelogramQ1Interpolate_comp (M.strictConvex i) hp u) x).symm

/-- The physical squared weak derivative seminorm is additive over a fitted finite partition. -/
theorem poissonPartitionDerivativeSq_eq_sum {Ω : Opens V} {I J : Type*}
    [Fintype I] [Finite J] (P : AffineCellPartition Ω I J) {m : ℕ} {v : V → ℝ}
    (hv : MemSobolev v m 2 Ω volume) :
    poissonTriangleDerivativeSq Ω m v = ∑ i, poissonTriangleDerivativeSq (P.cell i) m v := by
  have h := sobolevSeminorm_rpow_eq_sum (p := 2) ENNReal.ofNat_ne_top
    P.cell_le P.cell_disjoint P.iUnion_cell_ae_eq hv
  simp only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), ENNReal.rpow_natCast] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.pow_ne_top
    (hv.mono_set (P.cell_le i)).sobolevSeminorm_ne_top)] at he
  simpa only [poissonTriangleDerivativeSq, ENNReal.toReal_pow] using he

/-- A fitted mesh of parallelograms, with longest edge bounded by $h$ and with
affine chart condition numbers bounded by $β$. The two edge lengths at the first
vertex determine the longest edge of a parallelogram. -/
structure PoissonConvexQuadrilateralMesh.ParallelogramBounds
    {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I) (β h : ℝ) : Prop where
  parallelogram : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3
  beta_nonneg : 0 ≤ β
  h_nonneg : 0 ≤ h
  edge_le : ∀ i, max ‖M.vertex i 1 - M.vertex i 0‖ ‖M.vertex i 3 - M.vertex i 0‖ ≤ h
  condition_le : ∀ i, ‖((parallelogramLinearPart (M.strictConvex i)).symm : V →L[ℝ] V)‖ *
    ‖(parallelogramLinearPart (M.strictConvex i) : V →L[ℝ] V)‖ ≤ β

/-- The global interpolation error on a fitted parallelogram mesh. The constant
is independent of the mesh, the longest edge bound and the condition number bound. -/
theorem poissonParallelogramQ1Interpolation_gradNorm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonConvexQuadrilateralMesh Ω I)
      {β h : ℝ}, M.ParallelogramBounds β h →
      ∀ (u : SobolevEuclidean 2 2 2 Ω) (v : V → ℝ),
        fn u =ᵐ[volume.restrict (Ω : Set V)] v → ContinuousOn v (closure (Ω : Set V)) →
        ∀ (iv : SobolevEuclidean 2 1 2 Ω),
          fn iv =ᵐ[volume.restrict (Ω : Set V)] M.q1Assembly.interpolate v →
          gradNorm (poissonH2ToH1 u - iv) ≤ C * β * h * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨A, hA, hlocal⟩ := poissonParallelogram_interpolation_gradient_le
  obtain ⟨B, hB, hbook⟩ := poissonHessian_tensorSq_le
  refine ⟨A * Real.sqrt B, by positivity,
    fun {Ω I} _ M β h hM u v hv hcv iv hiv => ?_⟩
  have hβ := hM.beta_nonneg
  have hh := hM.h_nonneg
  let P := M.partition
  let e := poissonH2ToH1 u - iv
  have hu := (memSobolev_fn u).congr_ae hv
  have heu : fn (poissonH2ToH1 u) =ᵐ[volume.restrict (Ω : Set V)] v := hv
  have htotal : poissonTriangleDerivativeSq Ω 1 (fn e) ≤
      (A * β * h) ^ 2 * poissonTriangleDerivativeSq Ω 2 v := by
    rw [poissonPartitionDerivativeSq_eq_sum P (memSobolev_fn e),
      poissonPartitionDerivativeSq_eq_sum P hu,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    let T := parallelogramLinearPart (M.strictConvex i)
    have hlocal' := hlocal (M.strictConvex i) (hM.parallelogram i) v (hu.mono_set (M.cell_le i))
      (hcv.mono (closure_mono (M.cell_le i)))
    have hscale : ‖(T.symm : V →L[ℝ] V)‖ * ‖(T : V →L[ℝ] V)‖ ^ 2 ≤ β * h := by
      rw [pow_two, ← mul_assoc]
      have hsize : ‖(T : V →L[ℝ] V)‖ ≤ h :=
        (parallelogramLinearPart_norm_le_max_edge (M.strictConvex i) (hM.parallelogram i)).trans
          (hM.edge_le i)
      exact mul_le_mul (hM.condition_le i) hsize (norm_nonneg _) hβ
    have hloc := hlocal'.trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hscale hA)) le_rfl)
    have hfin := (hu.mono_set (M.cell_le i)).sobolevSeminorm_ne_top
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hloc
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    have hle : volume.restrict (P.cell i : Set V) ≤ volume.restrict (Ω : Set V) :=
      Measure.restrict_mono (P.cell_le i) le_rfl
    have hrepi : fn iv =ᵐ[volume.restrict (P.cell i : Set V)]
        parallelogramQ1Interpolate (M.strictConvex i) v := by
      refine (hiv.filter_mono (ae_mono hle)).trans ?_
      filter_upwards [ae_restrict_mem (P.cell i).isOpen.measurableSet] with x hx
      exact M.q1Interpolate_eqOn_parallelogram i (hM.parallelogram i) v (interior_subset hx)
    have hrepe := ((fn_sub (poissonH2ToH1 u) iv).filter_mono (ae_mono hle)).trans
      ((heu.filter_mono (ae_mono hle)).sub hrepi)
    rw [triangleDerivativeSq_ae_eq hrepe, poissonTriangleDerivativeSq, poissonTriangleDerivativeSq,
      ← mul_pow, show P.cell i = quadrilateralOpenCell (M.vertex i) from rfl]
    simpa only [mul_assoc] using pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
  rw [poissonTriangleDerivativeSq_one] at htotal
  have hH := hbook u
  rw [triangleDerivativeSq_ae_eq hv] at hH
  have hH₀ : 0 ≤ poissonHessianSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
  calc
    _ ≤ (A * β * h) ^ 2 * (B * poissonHessianSq u) :=
      htotal.trans (mul_le_mul_of_nonneg_left hH (sq_nonneg _))
    _ = _ := by
      have hcoeff : A * Real.sqrt B * β * h * Real.sqrt (poissonHessianSq u) =
          (A * β * h) * Real.sqrt B * Real.sqrt (poissonHessianSq u) := by ring
      simp only [hcoeff, mul_pow, Real.sq_sqrt hB, Real.sq_sqrt hH₀]
      ring

private theorem dirichletGalerkin_gradNorm_le {Ω : Opens V}
    {f : Lp ℝ 2 (volume.restrict (Ω : Set V))}
    {K : Submodule ℝ (SobolevEuclideanZero 2 1 2 Ω)}
    {u uh w : SobolevEuclideanZero 2 1 2 Ω}
    (hu : Elliptic.IsWeakSolution (Elliptic.dirichletForm Ω) (SobolevEuclideanZero 2 1 2 Ω) u f)
    (hh : IsGalerkinSolution
      ((Elliptic.dirichletForm Ω).restrict (SobolevEuclideanZero 2 1 2 Ω))
      ((Elliptic.load Ω f).comp (SobolevEuclideanZero 2 1 2 Ω).subtypeL) K uh)
    (hw : w ∈ K) :
    gradNorm (u.val - uh.val) ≤ gradNorm (u.val - w.val) := by
  have horth : Elliptic.dirichletForm Ω (u.val - uh.val) (uh.val - w.val) = 0 :=
    hh.apply_sub_eq_zero (ustar := u) (v := uh - w) (fun z => hu z z.property)
      (K.sub_mem hh.1 hw)
  have horth' : Elliptic.dirichletForm Ω (uh.val - w.val) (u.val - uh.val) = 0 := by
    rw [Elliptic.dirichletForm_isHermitian Ω (uh.val - w.val) (u.val - uh.val), horth, map_zero]
  have he : u.val - w.val = (u.val - uh.val) + (uh.val - w.val) := by abel
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (gradNorm_nonneg _)
  simp only [← Elliptic.dirichletForm_self_eq_gradNorm_sq]
  rw [he]
  simp only [map_add, add_apply, horth, horth', add_zero, zero_add]
  exact le_add_of_nonneg_right (Elliptic.dirichletForm_self_nonneg Ω _)

/-- **Remark 1.20** of [elman2014finite], parallelogram branch with homogeneous
Dirichlet data. The mesh bounds are a uniform bound on the condition number of the
affine chart and an upper bound on the longest physical edge. The exact H² solution is supplied
with a continuous representative on the closed domain that vanishes on its frontier.
The discrete space consists of the assembled Q₁ free nodal functions. -/
theorem remark_1_20_parallelogram :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonConvexQuadrilateralMesh Ω I)
      {β h : ℝ}, M.ParallelogramBounds β h →
      ∀ (u : SobolevEuclidean 2 2 2 Ω) (v : V → ℝ),
        fn u =ᵐ[volume.restrict (Ω : Set V)] v → ContinuousOn v (closure (Ω : Set V)) →
        EqOn v 0 (frontier (Ω : Set V)) →
        ∀ f : Lp ℝ 2 (volume.restrict (Ω : Set V)),
          Elliptic.IsWeakSolution (Elliptic.dirichletForm Ω) (SobolevEuclideanZero 2 1 2 Ω)
            (poissonH2ToH1 u) f →
          ∀ uh : SobolevEuclideanZero 2 1 2 Ω,
            IsGalerkinSolution
              ((Elliptic.dirichletForm Ω).restrict (SobolevEuclideanZero 2 1 2 Ω))
              ((Elliptic.load Ω f).comp (SobolevEuclideanZero 2 1 2 Ω).subtypeL)
              (M.q1Assembly.space (by decide)) uh →
            gradNorm (poissonH2ToH1 u - uh.val) ≤ C * β * h * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C, hC, hrate⟩ := poissonParallelogramQ1Interpolation_gradNorm_le
  refine ⟨C, hC, fun {Ω I} _ M _ _ hM u v hv hcv hv₀ f hu uh huh => ?_⟩
  obtain ⟨w, hwrep⟩ := M.q1Assembly.interpolate_exists_mem_space (by decide) v hv₀
  have h₀ : poissonH2ToH1 u ∈ SobolevEuclideanZero 2 1 2 Ω :=
    SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier
      ENNReal.ofNat_ne_top (poissonH2ToH1 u) hv hcv hv₀
  exact (dirichletGalerkin_gradNorm_le
    (u := ⟨poissonH2ToH1 u, h₀⟩) hu huh w.property).trans
    (hrate M hM u v hv hcv w.val.val hwrep)

/-- A trace family whose boundary measure has full support on the frontier supplies the
pointwise homogeneous nodal values of a continuous representative. -/
theorem poissonH1_eqOn_frontier_of_mem_zero {Ω : Opens V} {B : BoundaryData Ω}
    (tr : B.TraceFamily)
    (hσ : ∀ U : Set V, IsOpen U → (U ∩ frontier (Ω : Set V)).Nonempty → 0 < B.σ U)
    (u : SobolevEuclidean 2 1 2 Ω)
    (hu : u ∈ SobolevEuclideanZero 2 1 2 Ω) {v : V → ℝ}
    (hv : fn u =ᵐ[volume.restrict (Ω : Set V)] v)
    (hc : ContinuousOn v (closure (Ω : Set V))) :
    EqOn v 0 (frontier (Ω : Set V)) := by
  have ht := tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top u v hv hc
  rw [tr.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top hu] at ht
  have hz := ht.symm.trans (Lp.coeFn_zero ℝ 2 B.σ)
  apply B.eqOn_zero_frontier_of_forall_integral_mul_eq_zero hσ
    (hc.mono frontier_subset_closure)
  intro ψ _ _
  calc
    _ = ∫ x, (0 : ℝ) ∂B.σ := integral_congr_ae (hz.mono fun x hx => by simp [hx])
    _ = 0 := integral_zero _ _

/-- The homogeneous parallelogram rate for an H² weak solution on a Sobolev
extension domain with a trace family whose measure has full support on the frontier.
The continuous representative and its homogeneous nodal data follow from those
domain hypotheses. -/
theorem remark_1_20_parallelogram_of_trace {Ω : Opens V} {B : BoundaryData Ω}
    (tr : B.TraceFamily)
    (hσ : ∀ U : Set V, IsOpen U → (U ∩ frontier (Ω : Set V)).Nonempty → 0 < B.σ U)
    (hExt : IsSobolevExtensionDomainAll 2 Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type*} [Fintype I] (M : PoissonConvexQuadrilateralMesh Ω I)
      {β h : ℝ}, M.ParallelogramBounds β h →
      ∀ u : SobolevEuclidean 2 2 2 Ω, poissonH2ToH1 u ∈ SobolevEuclideanZero 2 1 2 Ω →
        ∀ f : Lp ℝ 2 (volume.restrict (Ω : Set V)),
          Elliptic.IsWeakSolution (Elliptic.dirichletForm Ω) (SobolevEuclideanZero 2 1 2 Ω)
            (poissonH2ToH1 u) f →
          ∀ uh : SobolevEuclideanZero 2 1 2 Ω,
            IsGalerkinSolution
              ((Elliptic.dirichletForm Ω).restrict (SobolevEuclideanZero 2 1 2 Ω))
              ((Elliptic.load Ω f).comp (SobolevEuclideanZero 2 1 2 Ω).subtypeL)
              (M.q1Assembly.space (by decide)) uh →
            gradNorm (poissonH2ToH1 u - uh.val) ≤ C * β * h * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C, hC, hrate⟩ := remark_1_20_parallelogram
  refine ⟨C, hC, fun {I} _ M _ _ hM u h₀ f hu uh huh => ?_⟩
  obtain ⟨v, hv, hc⟩ := exists_poissonH2_continuous_representative hExt M.partition.bounded u
  exact hrate M hM u v hv hc
    (poissonH1_eqOn_frontier_of_mem_zero tr hσ (poissonH2ToH1 u) h₀ hv hc) f hu uh huh

end

end ElmanSilvesterWathen.Chapter01
