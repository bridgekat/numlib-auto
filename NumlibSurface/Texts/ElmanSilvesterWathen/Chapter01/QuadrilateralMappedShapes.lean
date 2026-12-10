/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section04
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Numlib.Analysis.Sobolev.Density.Mollification
import Numlib.Analysis.Matrix.OperatorNorm
import Mathlib.Analysis.Normed.Module.Convex
import Numlib.Analysis.PDE.Elliptic.Dirichlet

/-!
# Elman, Silvester and Wathen, Chapter 1: Weak mapped shapes on bilinear quadrilaterals

For strictly convex cyclic vertices, the inverse coordinates on the closed physical cell admit a
smooth neighborhood extension. The mapped reference shapes then realize weak first derivatives on
the cell interior and satisfy the stiffness transformation in (1.50) of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation ContinuousLinearMap EuclideanSpace Filter Matrix MeasureTheory Metric Set
open MvPolynomial
open SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Gradient Topology

noncomputable section

local notation "V" => FlowSpace 2

private theorem quadrilateralElementMap_contDiff (v : Fin 4 → V) (n : ℕ∞ω) :
    ContDiff ℝ n (quadrilateralElementMap v) := by
  unfold quadrilateralElementMap quadrilateralMap
  apply ContDiff.sum
  intro i _
  have hφ : ContDiff ℝ n (fun x : V => quadrilateralShape i x.ofLp) := by
    simp only [quadrilateralShape, TensorLagrange.shape, Fin.prod_univ_two]
    exact ((Polynomial.contDiff_eval _ _).comp (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).contDiff).mul
      ((Polynomial.contDiff_eval _ _).comp (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).contDiff)
  exact hφ.smul (contDiff_const : ContDiff ℝ n (fun _ : V => v i))

/-- The determinant of the bilinear reference Jacobian is continuous. -/
theorem continuous_quadrilateralJacobian_det (v : Fin 4 → V) :
    Continuous (fun x : V => (quadrilateralJacobian v x).det) := by
  rw [funext (quadrilateralJacobian_det v)]
  fun_prop

private theorem quadrilateralElementMap_localInverse (v : Fin 4 → V) (x : V)
    {n : ℕ∞ω} (hn : n ≠ 0) (hdet : (quadrilateralJacobian v x).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph V V, (e : V → V) = quadrilateralElementMap v ∧
      x ∈ e.source ∧ ContDiffAt ℝ n e.symm (quadrilateralElementMap v x) := by
  let M := (quadrilateralJacobian v x)ᵀ
  have hunit : IsUnit M := by
    apply (Matrix.isUnit_iff_isUnit_det _).2
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  let L : V ≃L[ℝ] V := Matrix.lpEquiv 2 hunit
  have hL : L.toContinuousLinearMap = M.toEuclideanLin.toContinuousLinearMap := by
    ext z i
    simp [L, Matrix.toEuclideanLin_apply]
  have hd : HasFDerivAt (quadrilateralElementMap v) L.toContinuousLinearMap x :=
    hL.symm ▸ quadrilateralElementJacobian v x
  let hcd := (quadrilateralElementMap_contDiff v n).contDiffAt (x := x)
  let e := hcd.toOpenPartialHomeomorph (quadrilateralElementMap v) hd (hn)
  have he : (e : V → V) = quadrilateralElementMap v :=
    ContDiffAt.toOpenPartialHomeomorph_coe hcd hd hn
  have heSource : x ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source hcd hd hn
  exact ⟨e, he, heSource, hcd.to_localInverse hd hn⟩

/-- The inverse coordinate map of a strictly convex bilinear quadrilateral
agrees on the closed physical cell with a globally smooth extension of
any positive finite order. -/
theorem exists_contDiff_quadrilateralReferenceCoords_order {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (n : ℕ) (hn : n ≠ 0) :
    ∃ g : V → V, ContDiff ℝ n g ∧
      EqOn g (quadrilateralReferenceCoords hv) (quadrilateralCell v) := by
  let F := quadrilateralElementMap v
  let O := {x : V | (quadrilateralJacobian v x).det ≠ 0}
  have hO : IsOpen O := isClosed_singleton.isOpen_compl.preimage
    (continuous_quadrilateralJacobian_det v)
  have hCO : quadrilateralReferenceCell ⊆ O :=
    quadrilateralJacobian_det_ne_zero_of_convex_vertices hv
  obtain ⟨δ, hδ, hthick⟩ :=
    isCompact_quadrilateralReferenceCell.exists_thickening_subset_open hO hCO
  let U := thickening δ quadrilateralReferenceCell
  have hU : IsOpen U := isOpen_thickening
  have hCU : quadrilateralReferenceCell ⊆ U := self_subset_thickening hδ _
  have hJU (x : V) (hx : x ∈ U) : (quadrilateralJacobian v x).det ≠ 0 := hthick hx
  have hF := quadrilateralElementMap_contDiff v n
  have hInj : InjOn F U := quadrilateralElementMap_injOn_convex v
    (convex_quadrilateralReferenceCell.thickening δ) hJU
  let g := Function.invFunOn F U
  have hleft : LeftInvOn g F U := hInj.leftInvOn_invFunOn
  have hloc (x : V) (hx : x ∈ U) :
      ∃ W : Set V, IsOpen W ∧ F x ∈ W ∧ W ⊆ F '' U ∧ ContDiffAt ℝ n g (F x) := by
    obtain ⟨e, he, heSource, hginv⟩ :=
      quadrilateralElementMap_localInverse v x (by exact_mod_cast hn : (n : ℕ∞ω) ≠ 0) (hJU x hx)
    let W : Set V := e '' (e.source ∩ U)
    have hW : IsOpen W := e.isOpen_image_source_inter hU
    have hWx : F x ∈ W := ⟨x, ⟨heSource, hx⟩, congrFun he x⟩
    have hWSub : W ⊆ F '' U := by
      have he' : (e : V → V) = F := he
      rw [← he']
      exact image_mono inter_subset_right
    have hEq : e.symm =ᶠ[𝓝 (F x)] g := by
      filter_upwards [hW.mem_nhds hWx] with y hy
      obtain ⟨a, ha, rfl⟩ := hy
      rw [e.left_inv ha.1, congrFun he a, hleft ha.2]
    exact ⟨W, hW, hWx, hWSub, hginv.congr_of_eventuallyEq hEq.symm⟩
  have hIm : IsOpen (F '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨W, hW, hxW, hWsub, _⟩ := hloc x hx
    exact mem_of_superset (hW.mem_nhds hxW) hWsub
  have hCsub : quadrilateralCell v ⊆ F '' U := image_mono hCU
  have hcompact : IsCompact (quadrilateralCell v) :=
    isCompact_quadrilateralReferenceCell.image hF.continuous
  obtain ⟨χ, hχ, hχone, hχsupp, _⟩ := hcompact.exists_contDiff_eqOn_one hIm hCsub
  let G := fun x => χ x • g x
  refine ⟨G, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ F '' U
    · obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨_, _, _, _, hg⟩ := hloc x hx
      exact ((hχ.of_le (by simp)).contDiffAt).smul hg
    · have hs : y ∈ (tsupport χ)ᶜ := fun h => hy (hχsupp h)
      have ho : IsOpen (tsupport χ)ᶜ := isClosed_closure.isOpen_compl
      have hzero : (fun _ : V => (0 : V)) =ᶠ[𝓝 y] G := by
        filter_upwards [ho.mem_nhds hs] with z hz
        simp only [G, image_eq_zero_of_notMem_tsupport hz, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hzero.symm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    change χ (F x) • g (F x) = _
    have hχx : χ (F x) = 1 := hχone ⟨x, hx, rfl⟩
    rw [hχx, one_smul, hleft (hCU hx)]
    exact (quadrilateralReferenceCoords_leftInvOn hv hx).symm

/-- The inverse coordinates have an ambient C¹ representative on the closed cell. -/
theorem exists_contDiff_quadrilateralReferenceCoords {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) :
    ∃ g : V → V, ContDiff ℝ 1 g ∧
      EqOn g (quadrilateralReferenceCoords hv) (quadrilateralCell v) :=
  exists_contDiff_quadrilateralReferenceCoords_order hv 1 Nat.one_ne_zero

/-- The reference cell has nonempty interior. -/
theorem nonempty_interior_quadrilateralReferenceCell :
    (interior (quadrilateralReferenceCell : Set V)).Nonempty := by
  have hball : ball (0 : V) 1 ⊆ quadrilateralReferenceCell := by
    intro x hx i
    have hnorm : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
    have hco : |x i| < 1 := by
      have hi := (PiLp.norm_apply_le x i).trans_lt hnorm
      simpa only [Real.norm_eq_abs] using hi
    exact ⟨(abs_lt.mp hco).1.le, (abs_lt.mp hco).2.le⟩
  exact ⟨0, mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ zero_lt_one) hball)⟩

/-- Reference interior points map into the physical cell interior. -/
theorem quadrilateralElementMap_mem_interior {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) {x : V}
    (hx : x ∈ interior quadrilateralReferenceCell) :
    quadrilateralElementMap v x ∈ interior (quadrilateralCell v) := by
  obtain ⟨e, he, hes, _⟩ := quadrilateralElementMap_localInverse v x (n := 1) one_ne_zero
    (quadrilateralJacobian_det_ne_zero_of_convex_vertices hv x (interior_subset hx))
  let U := e '' (e.source ∩ interior quadrilateralReferenceCell)
  have ho : IsOpen U := e.isOpen_image_source_inter isOpen_interior
  have hm : quadrilateralElementMap v x ∈ U := ⟨x, ⟨hes, hx⟩, congrFun he x⟩
  have hU : U ⊆ quadrilateralCell v := by
    change (e : V → V) '' (e.source ∩ interior quadrilateralReferenceCell) ⊆
      quadrilateralElementMap v '' quadrilateralReferenceCell
    rw [he]
    exact image_mono (inter_subset_right.trans interior_subset)
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (ho.mem_nhds hm) hU)

/-- The interior of a strictly convex bilinear physical cell is nonempty. -/
theorem nonempty_interior_quadrilateralCell {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) : (interior (quadrilateralCell v)).Nonempty := by
  obtain ⟨x, hx⟩ := nonempty_interior_quadrilateralReferenceCell
  exact ⟨_, quadrilateralElementMap_mem_interior hv hx⟩

/-- The open cell on which the local weak basis functions are defined. -/
def quadrilateralOpenCell (v : Fin 4 → V) : Opens V :=
  ⟨interior (quadrilateralCell v), isOpen_interior⟩

/-- The closed physical cell is compact. -/
theorem compact_quadrilateralCell (v : Fin 4 → V) : IsCompact (quadrilateralCell v) :=
  isCompact_quadrilateralReferenceCell.image (quadrilateralElementMap_contDiff v 1).continuous

/-- The closure of the weak cell is the closed bilinear image. -/
theorem closure_quadrilateralOpenCell {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v) :
    closure (quadrilateralOpenCell v : Set V) = quadrilateralCell v := by
  have hc : Convex ℝ (quadrilateralCell v) := by
    rw [quadrilateralCell_eq_convexHull hv]
    exact convex_convexHull ℝ _
  have he := hc.closure_interior_eq_closure_of_nonempty_interior
    (nonempty_interior_quadrilateralCell hv)
  exact he.trans (compact_quadrilateralCell v).isClosed.closure_eq

private theorem volume_restrict_interior_convex {K : Set V} (hc : Convex ℝ K) :
    volume.restrict (interior K) = volume.restrict K := by
  have hnull := hc.addHaar_frontier (volume : Measure V)
  have hAE : ∀ᵐ x ∂(volume : Measure V), x ∉ frontier K := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnull
  apply Measure.restrict_congr_set
  filter_upwards [hAE] with x hx
  apply propext
  exact ⟨fun h => interior_subset h, fun h =>
    Classical.byContradiction fun hn => hx ⟨subset_closure h, hn⟩⟩

/-- Open and closed reference squares have the same restricted volume. -/
theorem volume_restrict_quadrilateralReferenceInterior :
    volume.restrict (interior quadrilateralReferenceCell) =
      volume.restrict quadrilateralReferenceCell :=
  volume_restrict_interior_convex convex_quadrilateralReferenceCell

/-- Open and closed physical quadrilaterals have the same restricted volume. -/
theorem volume_restrict_quadrilateralOpenCell {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) :
    volume.restrict (quadrilateralOpenCell v : Set V) = volume.restrict (quadrilateralCell v) := by
  apply volume_restrict_interior_convex
  rw [quadrilateralCell_eq_convexHull hv]
  exact convex_convexHull ℝ _

private theorem gradient_congr_quadrilateralReferenceCell {f g : V → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (he : EqOn f g quadrilateralReferenceCell) :
    EqOn (gradient f) (gradient g) quadrilateralReferenceCell := by
  have huniq := uniqueDiffOn_convex convex_quadrilateralReferenceCell
    nonempty_interior_quadrilateralReferenceCell
  intro x hx
  unfold gradient
  congr 1
  have h := ((hg x).hasFDerivAt.hasFDerivWithinAt).congr he (he hx)
  have hf' := ((hf x).hasFDerivAt.hasFDerivWithinAt (s := quadrilateralReferenceCell))
  exact (hf'.fderivWithin (huniq x hx)).symm.trans (h.fderivWithin (huniq x hx))

/-- A mapped polynomial has a globally C¹ representative agreeing on the physical
cell. The representative's gradient on the cell is the inverse-Jacobian transform
of the reference gradient. -/
theorem quadrilateralMappedPolynomial_exists_contDiff {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (p : MvPolynomial (Fin 2) ℝ) :
    ∃ u : V → ℝ, ContDiff ℝ 1 u ∧ EqOn u (quadrilateralMappedPolynomial hv p)
        (quadrilateralCell v) ∧
      ∀ x ∈ quadrilateralReferenceCell,
        gradient u (quadrilateralElementMap v x) =
          (quadrilateralJacobian v x)⁻¹.toEuclideanLin
            (gradient (evalBasis (basisFun (Fin 2) ℝ).toBasis p) x) := by
  obtain ⟨G, hG, he⟩ := exists_contDiff_quadrilateralReferenceCoords hv
  let φ := evalBasis (basisFun (Fin 2) ℝ).toBasis p
  let F := quadrilateralElementMap v
  have hφ : ContDiff ℝ 1 φ := (contDiff_evalBasis _ _).of_le (by simp)
  have hU : ContDiff ℝ 1 (φ ∘ G) := hφ.comp hG
  have hrep : EqOn (φ ∘ G) (quadrilateralMappedPolynomial hv p) (quadrilateralCell v) :=
    fun _ hx => congrArg φ (he hx)
  have hpull : EqOn ((φ ∘ G) ∘ F) φ quadrilateralReferenceCell := by
    intro x hx
    change φ (G (F x)) = φ x
    rw [he ⟨x, hx, rfl⟩, quadrilateralReferenceCoords_leftInvOn hv hx]
  have hg := gradient_congr_quadrilateralReferenceCell
    ((hU.differentiable one_ne_zero).comp ((quadrilateralElementMap_contDiff v 1).differentiable
      one_ne_zero)) (hφ.differentiable one_ne_zero) hpull
  refine ⟨φ ∘ G, hU, hrep, fun x hx => ?_⟩
  rw [quadrilateralElement_gradient_inverse v x
    (quadrilateralJacobian_det_ne_zero_of_convex_vertices hv x hx)
    (hU.differentiable one_ne_zero _), hg hx]

/-- The weak Dirichlet form of continuously differentiable representatives. -/
theorem poissonPlanarDirichletForm_eq_integral_gradient {D : Opens V}
    (u w : SobolevEuclidean 2 1 2 D) {g h : V → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hu : fn u =ᵐ[volume.restrict (D : Set V)] g)
    (hw : fn w =ᵐ[volume.restrict (D : Set V)] h) :
    Elliptic.dirichletForm D u w = ∫ x in (D : Set V), ⟪gradient g x, gradient h x⟫_ℝ := by
  have hg' := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn D hg.contDiffOn hu
  have hh' := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn D hh.contDiffOn hw
  rw [Elliptic.dirichletForm_apply]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.2 hg', ae_all_iff.2 hh'] with x hx hy
  rw [EuclideanSpace.real_inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx i, hy i, ← inner_gradient_left, ← inner_gradient_left,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp

/-- **Equation (1.50)** of [elman2014finite] for the actual weak mapped shape
functions, with arbitrary C¹ scalar reference shapes. This includes the Q₁ and
Q₂ Lagrange shapes. -/
theorem quadrilateralMappedShape_localStiffness {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) {φ ψ : V → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) :
    let D := quadrilateralOpenCell v
    let g := quadrilateralReferenceCoords hv
    ∃ u w : SobolevEuclidean 2 1 2 D,
      fn u =ᵐ[volume.restrict (D : Set V)] φ ∘ g ∧
      fn w =ᵐ[volume.restrict (D : Set V)] ψ ∘ g ∧
      Elliptic.dirichletForm D u w =
        ∫ x in quadrilateralReferenceCell, |(quadrilateralJacobian v x).det| *
          ⟪(quadrilateralJacobian v x)⁻¹.toEuclideanLin (gradient φ x),
            (quadrilateralJacobian v x)⁻¹.toEuclideanLin (gradient ψ x)⟫_ℝ := by
  intro D g
  obtain ⟨G, hG, he⟩ := exists_contDiff_quadrilateralReferenceCoords hv
  let U : V → ℝ := φ ∘ G
  let W : V → ℝ := ψ ∘ G
  have hU : ContDiff ℝ 1 U := hφ.comp hG
  have hW : ContDiff ℝ 1 W := hψ.comp hG
  have hb : Bornology.IsBounded (D : Set V) :=
    (compact_quadrilateralCell v).isBounded.subset interior_subset
  have hUm : MemSobolev U 1 2 D volume := hU.memSobolev_of_isBounded hb 2
  have hWm : MemSobolev W 1 2 D volume := hW.memSobolev_of_isBounded hb 2
  obtain ⟨u, hu⟩ := (hUm.memSobolevMultiIndex
    (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  obtain ⟨w, hw⟩ := (hWm.memSobolevMultiIndex
    (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  have hrep (f : V → ℝ) : f ∘ G =ᵐ[volume.restrict (D : Set V)] f ∘ g := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact congrArg f (he (interior_subset hx))
  refine ⟨u, w, hu.trans (hrep φ), hw.trans (hrep ψ), ?_⟩
  rw [poissonPlanarDirichletForm_eq_integral_gradient u w hU hW hu hw,
    volume_restrict_quadrilateralOpenCell hv,
    quadrilateralElement_stiffness v (quadrilateralMap_injOn_of_convex_vertices hv)
      (quadrilateralJacobian_det_ne_zero_of_convex_vertices hv)
      (hU.differentiable one_ne_zero) (hW.differentiable one_ne_zero)]
  let F := quadrilateralElementMap v
  have hφeq : EqOn (U ∘ F) φ quadrilateralReferenceCell := by
    intro x hx
    change φ (G (F x)) = φ x
    rw [he ⟨x, hx, rfl⟩, quadrilateralReferenceCoords_leftInvOn hv hx]
  have hψeq : EqOn (W ∘ F) ψ quadrilateralReferenceCell := by
    intro x hx
    change ψ (G (F x)) = ψ x
    rw [he ⟨x, hx, rfl⟩, quadrilateralReferenceCoords_leftInvOn hv hx]
  have hf := (quadrilateralElementMap_contDiff v 1).differentiable one_ne_zero
  have hφgrad := gradient_congr_quadrilateralReferenceCell ((hU.differentiable one_ne_zero).comp hf)
    (hφ.differentiable one_ne_zero) hφeq
  have hψgrad := gradient_congr_quadrilateralReferenceCell ((hW.differentiable one_ne_zero).comp hf)
    (hψ.differentiable one_ne_zero) hψeq
  apply setIntegral_congr_fun isCompact_quadrilateralReferenceCell.isClosed.measurableSet
  intro x hx
  simp only [hφgrad hx, hψgrad hx]

end
end ElmanSilvesterWathen.Chapter01
