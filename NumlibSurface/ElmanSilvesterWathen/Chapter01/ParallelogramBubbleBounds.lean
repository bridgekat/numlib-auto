/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ParallelogramShape
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBubbleVolumeNorm

/-!
# Physical bubble estimates on parallelograms

The reference tensor bubbles are composed with the inverse affine
element chart. Physical volume moments use the absolute determinant,
while the weak gradient bounds additionally use the inverse chart norm.
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" K "]" => SobolevEuclidean 2 1 2 K
local notation "μ[" K "]" => volume.restrict (K : Set V)
local notation "S" => poissonUnitReferenceRectangle

variable {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v)
local notation "K" => quadrilateralOpenCell v
local notation "A" => parallelogramLinearPart hv
local notation "c" => quadrilateralElementMap v 0
local notation "J" => |LinearMap.det (A : V →ₗ[ℝ] V)|

/-- The affine image of the center or midpoint tensor bubble on a
physical parallelogram. -/
def poissonParallelogramBubble (b : Option (Fin 4)) (x : V) : ℝ :=
  poissonRectangleBubble S b ((A).symm (x - c))

/-- Evaluation at the actual physical element map recovers the reference bubble. -/
theorem poissonParallelogramBubble_comp_chart (hp : v 0 + v 2 = v 1 + v 3)
    (b : Option (Fin 4)) (x : V) :
    poissonParallelogramBubble hv b (quadrilateralElementMap v x) =
      poissonRectangleBubble S b x := by
  rw [← parallelogramLinearPart_add_center hv hp]
  simp [poissonParallelogramBubble]

/-- The affine-mapped tensor bubble is smooth on the physical plane. -/
theorem poissonParallelogramBubble_contDiff (b : Option (Fin 4)) {m : ℕ∞ω} :
    ContDiff ℝ m (poissonParallelogramBubble hv b) :=
  (referenceTensorShape_contDiff q2Axis _ m).comp
    ((S).linearPart.symm.contDiff.comp (((A).symm.contDiff.comp
      (contDiff_id.sub contDiff_const)).sub contDiff_const))

private theorem bubble_exists (b : Option (Fin 4)) :
    ∃ w : H[K], fn w =ᵐ[μ[K]] poissonParallelogramBubble hv b := by
  have hb : Bornology.IsBounded (K : Set V) :=
    (compact_quadrilateralCell v).isBounded.subset interior_subset
  exact ((poissonParallelogramBubble_contDiff hv b (m := 1)).memSobolev_of_isBounded
    hb 2 |>.memSobolevMultiIndex
      (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex

/-- The affine-mapped tensor bubble as a weak Sobolev function on the
physical open parallelogram. -/
def poissonParallelogramBubbleH1 (b : Option (Fin 4)) : H[K] :=
  (bubble_exists hv b).choose

/-- The weak Sobolev generator is represented by the physical bubble polynomial. -/
theorem fn_poissonParallelogramBubbleH1 (b : Option (Fin 4)) :
    fn (poissonParallelogramBubbleH1 hv b) =ᵐ[μ[K]] poissonParallelogramBubble hv b :=
  (bubble_exists hv b).choose_spec

private theorem seminorm_toReal_eq_grad {D : Opens V} (u : H[D]) :
    (sobolevSeminorm (fn u) 1 2 D volume).toReal = gradNorm u :=
  (sq_eq_sq₀ ENNReal.toReal_nonneg (gradNorm_nonneg u)).mp (poissonTriangleDerivativeSq_one u)

/-- The physical weak gradient of a center or midpoint bubble is bounded
by its reference gradient times the inverse chart norm and the square
root of the volume Jacobian. -/
theorem poissonParallelogramBubble_gradNorm_le (hp : v 0 + v 2 = v 1 + v 3)
    (b : Option (Fin 4)) :
    gradNorm (poissonParallelogramBubbleH1 hv b) ≤
      (‖((A).symm : V →L[ℝ] V)‖ * Real.sqrt J) *
        gradNorm (poissonRectangleBubbleH1 S b) := by
  let u := poissonParallelogramBubbleH1 hv b
  let w := poissonRectangleBubbleH1 S b
  have hu := fn_poissonParallelogramBubbleH1 hv b
  have hw := fn_poissonRectangleBubbleH1 S b
  have hmem := (memSobolev_fn u).congr_ae hu
  have himage := parallelogram_image_referenceSquare hv hp
  rw [← poissonUnitReferenceRectangle_cell] at himage
  have h := sobolevSeminorm_le_comp_affine_of_image A c himage hmem
  have hcomp : (fun x => poissonParallelogramBubble hv b (A x + c)) =
      poissonRectangleBubble S b := by
    funext x
    simp [poissonParallelogramBubble]
  rw [hcomp, ← sobolevSeminorm_congr_ae (k := 1) hu,
    ← sobolevSeminorm_congr_ae (k := 1) hw, pow_one, ← Real.sqrt_eq_rpow] at h
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (memSobolev_fn w).sobolevSeminorm_ne_top) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    seminorm_toReal_eq_grad, seminorm_toReal_eq_grad] at hr

private theorem integral_comp_chart (hp : v 0 + v 2 = v 1 + v 3) (f : V → ℝ) :
    (∫ x in (K : Set V), f x) = J * ∫ y in ((S).cell : Set V), f (A y + c) := by
  have hder (x : V) (_ : x ∈ ((S).cell : Set V)) :
      HasFDerivWithinAt (fun y => A y + c) (A).toContinuousLinearMap
        ((S).cell : Set V) x :=
    ((A).toContinuousLinearMap.hasFDerivAt.add_const c).hasFDerivWithinAt
  have hinj : Function.Injective (fun y => A y + c) :=
    fun _ _ h => (A).injective (add_right_cancel h)
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (S).cell.isOpen.measurableSet hder hinj.injOn f
  rw [poissonUnitReferenceRectangle_cell, parallelogram_image_referenceSquare hv hp] at h
  rw [h, ← poissonUnitReferenceRectangle_cell, ← integral_const_mul]
  rfl

/-- The unweighted center and midpoint volume moments on a physical
parallelogram are $16J/9$ and $4J/9$, respectively. -/
theorem poissonParallelogramBubble_integral (hp : v 0 + v 2 = v 1 + v 3)
    (b : Option (Fin 4)) :
    (∫ x in (K : Set V), poissonParallelogramBubble hv b x) =
      (if b.isNone then 16 / 9 else 4 / 9) * J := by
  rw [integral_comp_chart hv hp]
  simp only [poissonParallelogramBubble, add_sub_cancel_right,
    ContinuousLinearEquiv.symm_apply_apply]
  rcases b with _ | b
  · rw [poissonRectangleBubble_center_integral]
    norm_num [poissonUnitReferenceRectangle]
    ring
  · rw [poissonRectangleEdgeBubble_integral]
    norm_num [poissonUnitReferenceRectangle]
    ring

/-- The Jacobian normalization of the physical volume is the reference
square area times the absolute chart determinant. -/
theorem poissonParallelogram_volume (hp : v 0 + v 2 = v 1 + v 3) :
    volume.real (K : Set V) = 4 * J := by
  have h := integral_comp_chart hv hp (fun _ => (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h, ← measureReal_restrict_apply_univ, poissonRectangle_measureReal_cell]
  change J * (2 * 2) = 4 * J
  ring

private theorem reference_linearPart :
    (S).linearPart = ContinuousLinearEquiv.refl ℝ V := by
  ext x j
  rw [PoissonRectangle.linearPart_apply]
  fin_cases j <;> simp [poissonUnitReferenceRectangle]

private theorem reference_vertex (j : Fin 4) :
    (S).vertex j = quadrilateralReferenceVertex j := by
  rw [PoissonRectangle.vertex, reference_linearPart]
  simp [poissonUnitReferenceRectangle, PoissonRectangle.refVertex, quadrilateralReferenceVertex]
  rfl

/-- The center bubble vanishes on every physical side. A midpoint
bubble has the quadratic midpoint trace on its side and vanishes on the
other three sides. Here the parameter runs from $-1$ to $1$ along the
cyclic side. -/
theorem poissonParallelogramBubble_on_side (hp : v 0 + v 2 = v 1 + v 3)
    (b : Option (Fin 4)) (a : Fin 4) (t : ℝ) :
    poissonParallelogramBubble hv b (affineEdgePoint (v a) (v (a + 1)) t) =
      if b = some a then 1 - t ^ 2 else 0 := by
  rw [← quadrilateralElementMap_affineEdgePoint, poissonParallelogramBubble_comp_chart hv hp,
    ← reference_vertex, ← reference_vertex]
  have h (a : Fin 4) :
      affineEdgePoint ((S).vertex a) ((S).vertex (a + 1)) t =
        AffineMap.lineMap ((S).vertex (PoissonRectangle.edgeStart a))
          ((S).vertex (PoissonRectangle.edgeEnd a))
          (if a = 0 ∨ a = 1 then (t + 1) / 2 else (1 - t) / 2) := by
    fin_cases a <;>
      norm_num [PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd, affineEdgePoint,
        AffineMap.lineMap_apply_module] <;> module
  rw [h, poissonRectangleBubble_on_side]
  by_cases hb : b = some a
  · subst b
    simp only [ite_true]
    split <;> ring
  · simp [hb]

/-- The physical center bubble vanishes on the full cell frontier. -/
theorem poissonParallelogramBubble_center_eq_zero_on_frontier
    (hp : v 0 + v 2 = v 1 + v 3) {x : V} (hx : x ∈ frontier (K : Set V)) :
    poissonParallelogramBubble hv none x = 0 := by
  have hx' := quadrilateralOpenCell_frontier_subset_edges hv hx
  obtain ⟨a, ha⟩ := mem_iUnion.mp hx'
  rw [← affineEdgePoint_image] at ha
  obtain ⟨t, _, rfl⟩ := ha
  simp [poissonParallelogramBubble_on_side hv hp]

/-- The longest physical side is at most twice the norm of the chart
linear part. -/
theorem parallelogram_max_edge_le_two_mul_norm (hp : v 0 + v 2 = v 1 + v 3) :
    max ‖v 1 - v 0‖ ‖v 3 - v 0‖ ≤ 2 * ‖(A : V →L[ℝ] V)‖ := by
  apply max_le
  · have h := (A : V →L[ℝ] V).le_opNorm (EuclideanSpace.single 0 (1 : ℝ))
    change ‖A (EuclideanSpace.single 0 (1 : ℝ))‖ ≤ _ at h
    rw [parallelogramLinearPart_single hv hp, norm_smul] at h
    norm_num at h
    linarith
  · have h := (A : V →L[ℝ] V).le_opNorm (EuclideanSpace.single 1 (1 : ℝ))
    change ‖A (EuclideanSpace.single 1 (1 : ℝ))‖ ≤ _ at h
    rw [parallelogramLinearPart_single hv hp, norm_smul] at h
    norm_num at h
    linarith

private theorem jacobian_pos : 0 < J :=
  abs_pos.mpr (LinearEquiv.isUnit_det' (A).toLinearEquiv).ne_zero

private theorem reference_gradNorm_le (b : Option (Fin 4)) :
    gradNorm (poissonRectangleBubbleH1 S b) ≤ 3 := by
  cases b with
  | none =>
    have h := poissonRectangleBubble_center_energy S (poissonRectangleBubbleH1 S none)
      (fn_poissonRectangleBubbleH1 S none)
    norm_num [poissonUnitReferenceRectangle] at h
    nlinarith only [h, gradNorm_nonneg (poissonRectangleBubbleH1 S none)]
  | some a =>
    have h := poissonRectangleEdgeBubble_gradNorm_le S a (poissonRectangleBubbleH1 S (some a))
      (fn_poissonRectangleBubbleH1 S (some a))
    have hS : (S).aspect = 1 := by norm_num [PoissonRectangle.aspect, poissonUnitReferenceRectangle]
    rw [hS, Real.sqrt_one, mul_one] at h
    exact h.trans (by norm_num)

private theorem volume_finite : IsFiniteMeasure μ[K] :=
  isFiniteMeasure_restrict.mpr
    ((compact_quadrilateralCell v).isBounded.subset interior_subset).measure_lt_top.ne

/-- The physical center-moment weighted constant on a parallelogram,
represented as an $L^2$ function on its open cell. -/
def poissonParallelogramCenterProjection (r : Lp ℝ 2 μ[K]) : Lp ℝ 2 μ[K] :=
  letI := volume_finite (v := v)
  Lp.const 2 μ[K] ((∫ x in (K : Set V), r x * poissonParallelogramBubble hv none x) /
    ∫ x in (K : Set V), poissonParallelogramBubble hv none x)

/-- A bound on the center-test moment controls the physical volume
residual in the longest-edge scaling, up to center-moment oscillation.
The coefficient is linear in the actual affine chart condition number. -/
theorem poissonParallelogram_centerResidual_le_of_moment_bound (hp : v 0 + v 2 = v 1 + v 3)
    (r : Lp ℝ 2 μ[K]) {E : ℝ} (hE : 0 ≤ E)
    (hrow : |∫ x in (K : Set V), r x * poissonParallelogramBubble hv none x| ≤
      E * gradNorm (poissonParallelogramBubbleH1 hv none)) :
    let h := max ‖v 1 - v 0‖ ‖v 3 - v 0‖
    h * ‖r‖ ≤ (27 / 4) * (‖((A).symm : V →L[ℝ] V)‖ * ‖(A : V →L[ℝ] V)‖) * E +
      h * ‖r - poissonParallelogramCenterProjection hv r‖ := by
  let h := max ‖v 1 - v 0‖ ‖v 3 - v 0‖
  let m := ∫ x in (K : Set V), r x * poissonParallelogramBubble hv none x
  let p := poissonParallelogramCenterProjection hv r
  let N := ‖((A).symm : V →L[ℝ] V)‖
  have hJ := jacobian_pos hv
  have hJs : 0 < Real.sqrt J := Real.sqrt_pos.mpr hJ
  have hh : 0 ≤ h := (norm_nonneg _).trans (le_max_left _ _)
  have harea := poissonParallelogram_volume hv hp
  have hgrad : gradNorm (poissonParallelogramBubbleH1 hv none) ≤ N * Real.sqrt J * 3 :=
    (poissonParallelogramBubble_gradNorm_le hv hp none).trans
      (mul_le_mul_of_nonneg_left (reference_gradNorm_le none) (by positivity))
  have hm : |m| ≤ (E * N * 3) * Real.sqrt J := by
    exact (hrow.trans (mul_le_mul_of_nonneg_left hgrad hE)).trans_eq (by ring)
  let : IsFiniteMeasure μ[K] := volume_finite
  have hproj : ‖p‖ = (9 / 8) * (|m| / Real.sqrt J) := by
    unfold p poissonParallelogramCenterProjection
    rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num), measureReal_restrict_apply_univ, harea,
      Real.norm_eq_abs, abs_div, poissonParallelogramBubble_integral hv hp none]
    norm_num only [ENNReal.toReal_ofNat]
    change |m| / |(16 / 9 : ℝ) * J| * (4 * J) ^ (1 / 2 : ℝ) = _
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt (4 : ℝ) = 2 by
        rw [← show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_sq (by norm_num)],
      abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 16 / 9) hJ)]
    have hs := Real.sq_sqrt hJ.le
    field_simp [hJ.ne', hJs.ne']
    linear_combination 16 * |m| * hs
  have hp' : ‖p‖ ≤ (9 / 8) * (E * N * 3) := by
    rw [hproj]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hJs).mpr hm) (by norm_num)
  have htri : ‖r‖ ≤ ‖p‖ + ‖r - p‖ := by
    simpa only [add_sub_cancel] using norm_add_le p (r - p)
  change h * ‖r‖ ≤ _ + h * ‖r - p‖
  calc
    _ ≤ h * ‖p‖ + h * ‖r - p‖ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left htri hh
    _ ≤ (2 * ‖(A : V →L[ℝ] V)‖) * ((9 / 8) * (E * N * 3)) + h * ‖r - p‖ :=
      add_le_add (mul_le_mul (parallelogram_max_edge_le_two_mul_norm hv hp) hp'
        (norm_nonneg _) (by positivity)) le_rfl
    _ = _ := by dsimp only [N]; ring

/-- Lower control on the physical gradient of a function whose pullback
has the given reference Sobolev representative. -/
theorem parallelogram_gradNorm_pullback_le (hp : v 0 + v 2 = v 1 + v 3)
    (u : H[K]) (w : H[(S).cell]) {f : V → ℝ}
    (hu : fn u =ᵐ[μ[K]] f)
    (hw : fn w =ᵐ[μ[(S).cell]] fun x => f (quadrilateralElementMap v x)) :
    gradNorm w ≤ (‖(A : V →L[ℝ] V)‖ * (Real.sqrt J)⁻¹) * gradNorm u := by
  have himage := parallelogram_image_referenceSquare hv hp
  rw [← poissonUnitReferenceRectangle_cell] at himage
  have h := sobolevSeminorm_comp_affine_le_of_image A c himage ((memSobolev_fn u).congr_ae hu)
  have hmap := funext (parallelogramLinearPart_add_center hv hp)
  change sobolevSeminorm (f ∘ fun x => A x + c) _ _ _ _ ≤ _ at h
  rw [hmap, ← sobolevSeminorm_congr_ae (k := 1) hu] at h
  change sobolevSeminorm (fun x => f (quadrilateralElementMap v x)) 1 2 (S).cell volume ≤ _ at h
  rw [← sobolevSeminorm_congr_ae (k := 1) hw, pow_one,
    Real.rpow_neg (jacobian_pos hv).le, ← Real.sqrt_eq_rpow] at h
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (memSobolev_fn u).sobolevSeminorm_ne_top) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    seminorm_toReal_eq_grad, seminorm_toReal_eq_grad] at hr

/-- The physical center mode has strictly positive gradient energy. -/
theorem poissonParallelogramBubble_center_gradNorm_pos (hp : v 0 + v 2 = v 1 + v 3) :
    0 < gradNorm (poissonParallelogramBubbleH1 hv none) := by
  let w := poissonRectangleBubbleH1 S none
  have h := parallelogram_gradNorm_pullback_le hv hp _ w
    (fn_poissonParallelogramBubbleH1 hv none) ((fn_poissonRectangleBubbleH1 S none).trans
      (EventuallyEq.of_eq (funext (poissonParallelogramBubble_comp_chart hv hp none)).symm))
  have href := poissonRectangleBubble_center_energy S w (fn_poissonRectangleBubbleH1 S none)
  norm_num [w, poissonUnitReferenceRectangle] at href
  by_contra! hn
  have hz := le_antisymm hn (gradNorm_nonneg _)
  rw [hz, mul_zero] at h
  have hw := le_antisymm h (gradNorm_nonneg w)
  change gradNorm w ^ 2 = 256 / 45 at href
  rw [hw] at href
  norm_num at href

/-- Midpoint bubbles on a fitted whole side agree in physical
coordinates for either ordering of the common endpoints. -/
theorem poissonParallelogramBubble_midpoint_agree_on_side (hp : v 0 + v 2 = v 1 + v 3)
    {w : Fin 4 → V} (hw : IsCyclicStrictConvexQuadrilateral w)
    (hq : w 0 + w 2 = w 1 + w 3) (a b : Fin 4)
    (he : (v a = w b ∧ v (a + 1) = w (b + 1)) ∨ (v a = w (b + 1) ∧ v (a + 1) = w b)) :
    EqOn (poissonParallelogramBubble hv (some a)) (poissonParallelogramBubble hw (some b))
      (segment ℝ (v a) (v (a + 1))) := by
  intro x hx
  rw [← affineEdgePoint_image] at hx
  obtain ⟨t, _, rfl⟩ := hx
  rw [poissonParallelogramBubble_on_side hv hp]
  simp only [ite_true]
  rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb, poissonParallelogramBubble_on_side hw hq]
    simp only [ite_true]
  · rw [ha, hb]
    have h : affineEdgePoint (w (b + 1)) (w b) t = affineEdgePoint (w b) (w (b + 1)) (-t) := by
      unfold affineEdgePoint
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
      module
    rw [h, poissonParallelogramBubble_on_side hw hq]
    simp only [ite_true, neg_sq]

/-- A mapped midpoint bubble measures the midpoint value of a
side-affine residual times two thirds of the physical side length. -/
theorem poissonParallelogramBubble_sideMoment_of_affine (hp : v 0 + v 2 = v 1 + v 3)
    (a : Fin 4) (g : V → ℝ) (α β : ℝ)
    (hcont : ContinuousOn g (segment ℝ (v a) (v (a + 1))))
    (hg : ∀ t : ℝ, g (affineEdgePoint (v a) (v (a + 1)) t) = α + β * t) :
    (∫ x, g x * poissonParallelogramBubble hv (some a) x
      ∂EuclideanSpace.edgeMeasure (v a) (v (a + 1))) =
      ‖v (a + 1) - v a‖ * ((2 / 3) * α) := by
  change (∫ x, (g * poissonParallelogramBubble hv (some a)) x
    ∂EuclideanSpace.edgeMeasure (v a) (v (a + 1))) = _
  rw [EuclideanSpace.integral_edgeMeasure
    (hcont.mul (poissonParallelogramBubble_contDiff hv (some a) (m := 0)).continuous.continuousOn)]
  have hline (t : ℝ) : AffineMap.lineMap (v a) (v (a + 1)) t =
      affineEdgePoint (v a) (v (a + 1)) (2 * t - 1) := by
    unfold affineEdgePoint
    congr 1
    ring
  simp only [Pi.mul_apply, hline, hg, poissonParallelogramBubble_on_side hv hp, ite_true]
  congr 1
  let F (t : ℝ) := (2 * α - 2 * β) * t ^ 2 + (-4 * α / 3 + 4 * β) * t ^ 3 - 2 * β * t ^ 4
  have hF (t : ℝ) : HasDerivAt F ((α + β * (2 * t - 1)) * (1 - (2 * t - 1) ^ 2)) t := by
    apply ((((hasDerivAt_pow 2 t).const_mul (2 * α - 2 * β)).add
      ((hasDerivAt_pow 3 t).const_mul (-4 * α / 3 + 4 * β))).sub
      ((hasDerivAt_pow 4 t).const_mul (2 * β))).congr_deriv
    push_cast
    ring
  have hcont' : Continuous (fun t : ℝ => (α + β * (2 * t - 1)) * (1 - (2 * t - 1) ^ 2)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hF t) (hcont'.intervalIntegrable _ _)]
  dsimp only [F]
  ring

/-- The physical volume norm of each center or midpoint generator is
at most the square root of the physical cell area. -/
theorem poissonParallelogramBubble_volumeNorm_le (hp : v 0 + v 2 = v 1 + v 3)
    (b : Option (Fin 4)) :
    ‖weakDeriv (poissonParallelogramBubbleH1 hv b) 0‖ ≤ 2 * Real.sqrt J := by
  let u := poissonParallelogramBubbleH1 hv b
  let : IsFiniteMeasure μ[K] := volume_finite
  let d := Lp.const 2 μ[K] (1 : ℝ)
  calc
    ‖weakDeriv u 0‖ ≤ ‖d‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [fn_poissonParallelogramBubbleH1 hv b,
        ae_restrict_mem (K).isOpen.measurableSet, Lp.coeFn_const 2 μ[K] (1 : ℝ)]
        with x hfun hx hd
      change |fn u x| ≤ |d x|
      change d x = (1 : ℝ) at hd
      rw [hfun, hd, abs_one]
      rw [← parallelogram_image_referenceSquare hv hp, ← poissonUnitReferenceRectangle_cell] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simpa [poissonParallelogramBubble] using poissonRectangleBubble_abs_le_one S b hy
    _ = _ := by
      unfold d
      rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num), measureReal_restrict_apply_univ,
        poissonParallelogram_volume hv hp, norm_one, one_mul]
      norm_num only [ENNReal.toReal_ofNat]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt (4 : ℝ) = 2 by
          rw [← show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- A bubble whose label does not select a side has zero moment against
every residual on the physical arclength of that side. -/
theorem poissonParallelogramBubble_sideMoment_eq_zero (hp : v 0 + v 2 = v 1 + v 3)
    (a : Fin 4) (b : Option (Fin 4)) (hb : b ≠ some a) (g : V → ℝ) :
    (∫ x, g x * poissonParallelogramBubble hv b x
      ∂EuclideanSpace.edgeMeasure (v a) (v (a + 1))) = 0 := by
  apply integral_eq_zero_of_ae
  refine (ae_mem_segment (v a) (v (a + 1))).mono fun x hx => ?_
  rw [← affineEdgePoint_image] at hx
  obtain ⟨t, _, rfl⟩ := hx
  dsimp only [Pi.zero_apply]
  rw [poissonParallelogramBubble_on_side hv hp, ite_eq_right hb, mul_zero]

/-- A center correction of one quarter removes the physical volume
mean of a midpoint bubble and preserves all its side traces. -/
theorem poissonParallelogramBubble_adjusted_integral_eq_zero
    (hp : v 0 + v 2 = v 1 + v 3) (a : Fin 4) :
    (∫ x in (K : Set V), poissonParallelogramBubble hv (some a) x -
      (1 / 4 : ℝ) * poissonParallelogramBubble hv none x) = 0 := by
  let : IsFiniteMeasure μ[K] := volume_finite
  have hi (b : Option (Fin 4)) : Integrable (poissonParallelogramBubble hv b) μ[K] :=
    (((memSobolev_fn (poissonParallelogramBubbleH1 hv b)).memLp).integrable
      (by norm_num)).congr (fn_poissonParallelogramBubbleH1 hv b)
  rw [integral_sub (hi (some a)) ((hi none).const_mul _), integral_const_mul,
    poissonParallelogramBubble_integral hv hp, poissonParallelogramBubble_integral hv hp]
  simp only [Option.isNone_some, Option.isNone_none, Bool.false_eq_true, ite_false, ite_true]
  ring

/-- The two area-normalized affine chart factors in the bubble estimates
are both bounded by a universal constant times the chart condition number. -/
theorem exists_parallelogram_normalized_chart_norms_le :
    ∃ C > 0, ∀ {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v),
      let L := parallelogramLinearPart hv
      let d := Real.sqrt |LinearMap.det (L : V →ₗ[ℝ] V)|
      let κ := ‖(L.symm : V →L[ℝ] V)‖ * ‖(L : V →L[ℝ] V)‖
      ‖(L : V →L[ℝ] V)‖ * d⁻¹ ≤ C * κ ∧ ‖(L.symm : V →L[ℝ] V)‖ * d ≤ C * κ ∧
        d ≤ C * ‖(L : V →L[ℝ] V)‖ := by
  obtain ⟨D, hD, hdet⟩ := ContinuousLinearMap.exists_abs_det_le_mul_norm_pow (E := V)
  have hs (L : V →L[ℝ] V) : Real.sqrt |L.det| ≤ Real.sqrt D * ‖L‖ := by
    have h := hdet L
    rw [finrank_euclideanSpace, Fintype.card_fin] at h
    simpa only [Real.sqrt_mul hD, Real.sqrt_sq (norm_nonneg L)] using Real.sqrt_le_sqrt h
  let C := Real.sqrt D + 1
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro v hv L d κ
  have hC : Real.sqrt D ≤ C := le_add_of_nonneg_right zero_le_one
  have h₁ : d ≤ C * ‖(L : V →L[ℝ] V)‖ :=
    (hs (L : V →L[ℝ] V)).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  have h₂ : d⁻¹ ≤ C * ‖(L.symm : V →L[ℝ] V)‖ := by
    have h := hs (L.symm : V →L[ℝ] V)
    change Real.sqrt |LinearMap.det (L.symm : V →ₗ[ℝ] V)| ≤ _ at h
    rw [ContinuousLinearEquiv.det_symm_eq_inv, abs_inv, Real.sqrt_inv] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  constructor
  · exact (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans_eq (by dsimp only [κ]; ring)
  · exact ⟨(mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans_eq (by dsimp only [κ]; ring), h₁⟩

/-- Uniform reference gradient bound for the affine-mapped generators. -/
theorem poissonParallelogramBubble_gradNorm_le_three (hp : v 0 + v 2 = v 1 + v 3)
    (b : Option (Fin 4)) :
    gradNorm (poissonParallelogramBubbleH1 hv b) ≤ 3 * (‖((A).symm : V →L[ℝ] V)‖ * Real.sqrt J) :=
  (poissonParallelogramBubble_gradNorm_le hv hp b).trans
    ((mul_le_mul_of_nonneg_left (reference_gradNorm_le b) (by positivity)).trans_eq (mul_comm _ _))

end

end ElmanSilvesterWathen.Chapter01
