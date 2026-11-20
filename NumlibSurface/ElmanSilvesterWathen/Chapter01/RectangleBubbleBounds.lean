/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularBubbleEstimator
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Rectangular bubble estimates for the Poisson residual

Affine integration gives the exact mass and gradient energy of the
center bubble. Testing the cell error equation with the bubble bounds
the projected constant residual. On a reference side the midpoint
weight controls the full norm of an affine edge residual.
-/

open Approximation EuclideanSpace MeasureTheory Set SobolevMultiIndex
open scoped InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => (SobolevEuclidean 2 1 2 T)

/-- Separable integrals on a physical rectangular cell factor into the two
reference-axis integrals times the affine Jacobian. -/
theorem poissonRectangle_integral_separable (T : PoissonRectangle) (f g : ℝ → ℝ) :
    (∫ x in (T.cell : Set V),
      f (T.linearPart.symm (x - T.center) 0) * g (T.linearPart.symm (x - T.center) 1)) =
      T.width * T.height / 4 * ((∫ t in Ioo (-1 : ℝ) 1, f t) * (∫ t in Ioo (-1 : ℝ) 1, g t)) := by
  have hder (x : V) (_ : x ∈ (poissonReferenceSquare : Set V)) :
      HasFDerivWithinAt (fun x => T.linearPart x + T.center) T.linearPart.toContinuousLinearMap
        (poissonReferenceSquare : Set V) x :=
    (T.linearPart.toContinuousLinearMap.hasFDerivAt.add_const T.center).hasFDerivWithinAt
  have hinj : Function.Injective (fun x => T.linearPart x + T.center) :=
    fun _ _ h => T.linearPart.injective (add_right_cancel h)
  have hJ : 0 < T.width / 2 * (T.height / 2) := by
    have := T.width_pos
    have := T.height_pos
    positivity
  rw [← T.image_ref, integral_image_eq_integral_abs_det_fderiv_smul volume
    poissonReferenceSquare.isOpen.measurableSet hder hinj.injOn]
  have hdet : LinearMap.det (T.linearPart.toContinuousLinearMap : V →ₗ[ℝ] V) =
      T.width / 2 * (T.height / 2) := rectangle_linearPart_det T
  simp only [hdet, abs_of_pos hJ, smul_eq_mul,
    add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  rw [integral_const_mul]
  have hJ' : T.width / 2 * (T.height / 2) = T.width * T.height / 4 := by ring
  rw [hJ']
  congr 1
  let o := Set.univ.pi (fun _ : Fin 2 => Ioo (-1 : ℝ) 1)
  have he : (poissonReferenceSquare : Set V) = WithLp.ofLp ⁻¹' o := by
    ext x
    change x ∈ (EuclideanSpace.rect (-1) 1 (-1) 1 : Set V) ↔ x.ofLp ∈ o
    simp only [o, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_two, Set.mem_Ioo, and_assoc]
    exact EuclideanSpace.mem_rect
  rw [he]
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).setIntegral_preimage_emb e.measurableEmbedding
    (fun y => f (y 0) * g (y 1)) o]
  change (∫ x, f (x 0) * g (x 1) ∂((Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)).restrict o)) = _
  dsimp only [o]
  rw [Measure.restrict_pi_pi]
  let k : Fin 2 → ℝ → ℝ := ![f, g]
  have hk (v : Fin 2 → ℝ) : (∏ i, k i (v i)) = f (v 0) * g (v 1) := by
    rw [Fin.prod_univ_two]
    rfl
  rw [show (fun v : Fin 2 → ℝ => f (v 0) * g (v 1)) =
    (fun v : Fin 2 → ℝ => ∏ i, k i (v i)) from funext fun v => (hk v).symm]
  rw [integral_fintype_prod_eq_prod k, Fin.prod_univ_two]
  rfl

private theorem reference_center_integral : (∫ x in Ioo (-1 : ℝ) 1, 1 - x ^ 2) = 4 / 3 := by
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hF (x : ℝ) : HasDerivAt (fun y : ℝ => y - y ^ 3 / 3) (1 - x ^ 2) x := by
    apply ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    ((by fun_prop : Continuous (fun x : ℝ => 1 - x ^ 2)).intervalIntegrable _ _)]
  norm_num

/-- The integral of the physical center bubble in (1.97) is four ninths
of the cell area. It detects a constant projected cell residual. -/
theorem poissonRectangleBubble_center_integral (T : PoissonRectangle) :
    (∫ x in (T.cell : Set V), poissonRectangleBubble T none x) =
      4 / 9 * (T.width * T.height) := by
  simp only [poissonRectangleBubble_center_apply]
  rw [poissonRectangle_integral_separable T (fun t => 1 - t ^ 2) (fun t => 1 - t ^ 2),
    reference_center_integral]
  ring

private theorem reference_center_square_integral :
    (∫ x in Ioo (-1 : ℝ) 1, (1 - x ^ 2) ^ 2) = 16 / 15 := by
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let F (x : ℝ) := x - 2 * x ^ 3 / 3 + x ^ 5 / 5
  have hF (x : ℝ) : HasDerivAt F ((1 - x ^ 2) ^ 2) x := by
    apply (((hasDerivAt_id x).sub (((hasDerivAt_pow 3 x).const_mul 2).div_const 3)).add
      ((hasDerivAt_pow 5 x).div_const 5)).congr_deriv
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    ((by fun_prop : Continuous (fun x : ℝ => (1 - x ^ 2) ^ 2)).intervalIntegrable _ _)]
  norm_num [F]

private theorem reference_square_integral : (∫ x in Ioo (-1 : ℝ) 1, x ^ 2) = 2 / 3 := by
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  norm_num

/-- The squared $L^2$ norm of the center bubble is $64/225$ times the cell
area, with both one-dimensional factors integrated on the reference cell. -/
theorem poissonRectangleBubble_center_square_integral (T : PoissonRectangle) :
    (∫ x in (T.cell : Set V), poissonRectangleBubble T none x ^ 2) =
      64 / 225 * (T.width * T.height) := by
  simp only [poissonRectangleBubble_center_apply, mul_pow]
  rw [poissonRectangle_integral_separable T (fun t => (1 - t ^ 2) ^ 2)
    (fun t => (1 - t ^ 2) ^ 2), reference_center_square_integral]
  ring

private theorem rectangle_inv_coordinate (T : PoissonRectangle) (i : Fin 2) (x : V) :
    T.linearPart.symm x i = x i / (![T.width / 2, T.height / 2] : Fin 2 → ℝ) i := by
  have hpos : 0 < (![T.width / 2, T.height / 2] : Fin 2 → ℝ) i := by
    have := T.width_pos
    have := T.height_pos
    fin_cases i <;> simp <;> positivity
  apply (eq_div_iff hpos.ne').mpr
  rw [mul_comm, ← PoissonRectangle.linearPart_apply, T.linearPart.apply_symm_apply]

/-- Partial derivatives of a separable rectangle shape use the inverses
of the two half-edge lengths. -/
theorem poissonRectangle_separable_partials (T : PoissonRectangle) (f g df dg : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (df t) t) (hg : ∀ t, HasDerivAt g (dg t) t) (x : V) :
    let F (z : V) := f (T.linearPart.symm (z - T.center) 0) *
      g (T.linearPart.symm (z - T.center) 1)
    let y := T.linearPart.symm (x - T.center)
    fderiv ℝ F x (EuclideanSpace.single 0 1) = (2 / T.width) * (df (y 0) * g (y 1)) ∧
    fderiv ℝ F x (EuclideanSpace.single 1 1) = (2 / T.height) * (f (y 0) * dg (y 1)) := by
  let c (i : Fin 2) := (EuclideanSpace.proj i : V →L[ℝ] ℝ).comp T.linearPart.symm.toContinuousLinearMap
  let a (z : V) (i : Fin 2) := c i (z - T.center)
  let F (z : V) := f (a z 0) * g (a z 1)
  have hc (i : Fin 2) : HasFDerivAt (fun z => a z i) (c i) x := by
    have he : (fun z => a z i) = fun z => c i z - c i T.center :=
      funext fun z => (c i).map_sub z T.center
    rw [he]
    exact (c i).hasFDerivAt.sub_const _
  have hleft := (hf (a x 0)).comp_hasFDerivAt x (hc 0)
  have hright := (hg (a x 1)).comp_hasFDerivAt x (hc 1)
  have hd : HasFDerivAt F
      (f (a x 0) • (dg (a x 1) • c 1) + g (a x 1) • (df (a x 0) • c 0)) x :=
    hleft.mul hright
  have happly (w : V) : fderiv ℝ F x w =
      f (a x 0) * (dg (a x 1) * T.linearPart.symm w 1) +
      g (a x 1) * (df (a x 0) * T.linearPart.symm w 0) := by
    rw [hd.fderiv]
    rfl
  change fderiv ℝ F x (EuclideanSpace.single 0 1) = (2 / T.width) * (df (a x 0) * g (a x 1)) ∧
    fderiv ℝ F x (EuclideanSpace.single 1 1) = (2 / T.height) * (f (a x 0) * dg (a x 1))
  constructor <;> rw [happly, rectangle_inv_coordinate T 0, rectangle_inv_coordinate T 1]
  · simp only [PiLp.single_eq_same, PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0),
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_div, mul_zero, zero_add]
    ring
  · simp only [PiLp.single_eq_same, PiLp.single_eq_of_ne 2 (by decide : (0 : Fin 2) ≠ 1),
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_div, mul_zero, add_zero]
    ring

/-- The weak gradient energy of a separable reference shape on a physical
rectangle is the sum of two products of axis integrals. -/
theorem poissonRectangle_separable_gradient_energy (T : PoissonRectangle) (f g df dg : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (df t) t) (hg : ∀ t, HasDerivAt g (dg t) t)
    (hfreg : ContDiff ℝ 1 f) (hgreg : ContDiff ℝ 1 g)
    (v : SobolevEuclidean 2 1 2 T.cell)
    (hv : fn v =ᵐ[volume.restrict (T.cell : Set V)] fun x =>
      f (T.linearPart.symm (x - T.center) 0) * g (T.linearPart.symm (x - T.center) 1)) :
    gradNorm v ^ 2 =
      (T.height / T.width) * ((∫ t in Ioo (-1 : ℝ) 1, df t ^ 2) *
        (∫ t in Ioo (-1 : ℝ) 1, g t ^ 2)) +
      (T.width / T.height) * ((∫ t in Ioo (-1 : ℝ) 1, f t ^ 2) *
        (∫ t in Ioo (-1 : ℝ) 1, dg t ^ 2)) := by
  let F (x : V) := f (T.linearPart.symm (x - T.center) 0) *
    g (T.linearPart.symm (x - T.center) 1)
  have hF : ContDiff ℝ 1 F := by
    unfold F
    fun_prop
  have hder (i : Fin 2) : ‖grad v i‖ ^ 2 =
      ∫ x in (T.cell : Set V), (fderiv ℝ F x (EuclideanSpace.single i 1)) ^ 2 := by
    let d := weakDeriv v (MultiIndexLE.single i)
    change ‖d‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [SobolevEuclidean.weakDeriv_single_ae_eq_fderiv v hF hv i] with x hx
    change d x = _ at hx
    rw [hx, pow_two]
  rw [gradNorm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  change ‖grad v 0‖ ^ 2 + ‖grad v 1‖ ^ 2 = _
  rw [hder 0, hder 1]
  have h₀ (x : V) := (poissonRectangle_separable_partials T f g df dg hf hg x).1
  have h₁ (x : V) := (poissonRectangle_separable_partials T f g df dg hf hg x).2
  simp only [F, h₀, h₁, mul_pow, integral_const_mul]
  rw [poissonRectangle_integral_separable T (fun t => df t ^ 2) (fun t => g t ^ 2),
    poissonRectangle_integral_separable T (fun t => f t ^ 2) (fun t => dg t ^ 2)]
  field_simp [T.width_pos.ne', T.height_pos.ne']
  ring

private theorem poissonRectangleBubble_center_partial (T : PoissonRectangle) (x : V) :
    let a := T.linearPart.symm (x - T.center)
    fderiv ℝ (poissonRectangleBubble T none) x (EuclideanSpace.single 0 1) =
        (-4 / T.width) * (a 0 * (1 - a 1 ^ 2)) ∧
      fderiv ℝ (poissonRectangleBubble T none) x (EuclideanSpace.single 1 1) =
        (-4 / T.height) * ((1 - a 0 ^ 2) * a 1) := by
  dsimp only
  have hd (t : ℝ) : HasDerivAt (fun s => 1 - s ^ 2) (-2 * t) t :=
    ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by norm_num)
  have hf : poissonRectangleBubble T none = fun y =>
      (1 - (T.linearPart.symm (y - T.center) 0) ^ 2) *
        (1 - (T.linearPart.symm (y - T.center) 1) ^ 2) :=
    funext (poissonRectangleBubble_center_apply T)
  rw [hf]
  obtain ⟨h₁, h₂⟩ := poissonRectangle_separable_partials T _ _ _ _ hd hd x
  constructor
  · rw [h₁]
    ring
  · rw [h₂]
    ring

/-- The integrals of the squared partial derivatives of the center bubble
have reciprocal aspect factors in the two physical directions. -/
theorem poissonRectangleBubble_center_derivative_integrals (T : PoissonRectangle) :
    (∫ x in (T.cell : Set V),
      (fderiv ℝ (poissonRectangleBubble T none) x (EuclideanSpace.single 0 1)) ^ 2) =
        (128 / 45) * (T.height / T.width) ∧
    (∫ x in (T.cell : Set V),
      (fderiv ℝ (poissonRectangleBubble T none) x (EuclideanSpace.single 1 1)) ^ 2) =
        (128 / 45) * (T.width / T.height) := by
  constructor
  · simp only [(poissonRectangleBubble_center_partial T _).1, mul_pow]
    rw [integral_const_mul,
      poissonRectangle_integral_separable T (fun t => t ^ 2) (fun t => (1 - t ^ 2) ^ 2),
      reference_square_integral, reference_center_square_integral]
    field_simp [T.width_pos.ne']
    ring
  · simp only [(poissonRectangleBubble_center_partial T _).2, mul_pow]
    rw [integral_const_mul,
      poissonRectangle_integral_separable T (fun t => (1 - t ^ 2) ^ 2) (fun t => t ^ 2),
      reference_square_integral, reference_center_square_integral]
    field_simp [T.height_pos.ne']
    ring

/-- Exact gradient energy of the center bubble on a physical rectangle.
The weak gradient agrees with the derivatives of the biquadratic
representative. -/
theorem poissonRectangleBubble_center_energy (T : PoissonRectangle)
    (u : SobolevEuclidean 2 1 2 T.cell)
    (hu : SobolevMultiIndex.fn u =ᵐ[volume.restrict (T.cell : Set V)] poissonRectangleBubble T none) :
    SobolevMultiIndex.gradNorm u ^ 2 =
      (128 / 45) * (T.height / T.width + T.width / T.height) := by
  have h₀ : ContDiff ℝ 1 (poissonRectangleBubble T none) := by
    have heq : poissonRectangleBubble T none = fun x =>
      (1 - (T.linearPart.symm (x - T.center) 0) ^ 2) *
        (1 - (T.linearPart.symm (x - T.center) 1) ^ 2) :=
      funext (poissonRectangleBubble_center_apply T)
    rw [heq]
    fun_prop
  have hder (i : Fin 2) :
      ‖SobolevMultiIndex.grad u i‖ ^ 2 =
        ∫ x in (T.cell : Set V),
          (fderiv ℝ (poissonRectangleBubble T none) x (EuclideanSpace.single i 1)) ^ 2 := by
    let d := SobolevMultiIndex.weakDeriv u (MultiIndexLE.single i)
    change ‖d‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [SobolevEuclidean.weakDeriv_single_ae_eq_fderiv u h₀ hu i] with x hx
    change d x = _ at hx
    rw [hx, pow_two]
  obtain ⟨h₁, h₂⟩ := poissonRectangleBubble_center_derivative_integrals T
  rw [SobolevMultiIndex.gradNorm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  change ‖SobolevMultiIndex.grad u 0‖ ^ 2 + ‖SobolevMultiIndex.grad u 1‖ ^ 2 = _
  rw [hder 0, hder 1, h₁, h₂, mul_add]

/-- The center-bubble energy is bounded by a uniform constant times the
aspect ratio. This is the geometry bound needed to test the projected
cell residual in Proposition 1.29 of [elman2014finite]. -/
theorem poissonRectangleBubble_center_energy_le_aspect (T : PoissonRectangle)
    (u : SobolevEuclidean 2 1 2 T.cell)
    (hu : SobolevMultiIndex.fn u =ᵐ[volume.restrict (T.cell : Set V)] poissonRectangleBubble T none) :
    SobolevMultiIndex.gradNorm u ^ 2 ≤ (256 / 45) * T.aspect := by
  rw [poissonRectangleBubble_center_energy T u hu]
  have hw : T.width / T.height ≤ T.aspect := le_max_left _ _
  have hh : T.height / T.width ≤ T.aspect := le_max_right _ _
  linarith only [hw, hh]

/-- The scaled constant residual is bounded by the cell coefficient multiplying
the center-bubble gradient norm in the tested error equation. -/
theorem poissonRectangle_center_residual_le_of_test_bound (T : PoissonRectangle)
    (v : H[T.cell]) (r η : ℝ)
    (hv : fn v =ᵐ[volume.restrict (T.cell : Set V)] poissonRectangleBubble T none)
    (hrow : |r * ∫ x in (T.cell : Set V), poissonRectangleBubble T none x| ≤ η * gradNorm v)
    (hη : 0 ≤ η) :
    T.size * Real.sqrt (T.width * T.height) * |r| ≤
      (9 / 4 * Real.sqrt (256 / 45)) * T.aspect * η := by
  let S := T.width * T.height
  have hS : 0 < S := mul_pos T.width_pos T.height_pos
  have hA : 0 ≤ T.aspect := zero_le_one.trans T.one_le_aspect
  have hsize : 0 ≤ T.size := T.width_pos.le.trans (le_max_left _ _)
  have hsize_sq : T.size ^ 2 = S * T.aspect := by
    unfold PoissonRectangle.size PoissonRectangle.aspect
    rcases le_total T.width T.height with hw | hh
    · have h₁ : T.width / T.height ≤ 1 := (div_le_one₀ T.height_pos).mpr hw
      have h₂ : 1 ≤ T.height / T.width := (one_le_div₀ T.width_pos).mpr hw
      rw [max_eq_right hw, max_eq_right (h₁.trans h₂)]
      field_simp [S, T.width_pos.ne']
      ring
    · have h₁ : T.height / T.width ≤ 1 := (div_le_one₀ T.width_pos).mpr hh
      have h₂ : 1 ≤ T.width / T.height := (one_le_div₀ T.height_pos).mpr hh
      rw [max_eq_left hh, max_eq_left (h₁.trans h₂)]
      field_simp [S, T.height_pos.ne']
      ring
  have hs : T.size = Real.sqrt S * Real.sqrt T.aspect := by
    simpa only [Real.sqrt_sq hsize, Real.sqrt_mul hS.le] using congrArg Real.sqrt hsize_sq
  rw [poissonRectangleBubble_center_integral, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 4 / 9 * (T.width * T.height))] at hrow
  have hvn : gradNorm v ≤ Real.sqrt (256 / 45) * Real.sqrt T.aspect := by
    have hsqrt := Real.sqrt_le_sqrt (poissonRectangleBubble_center_energy_le_aspect T v hv)
    rwa [Real.sqrt_sq (gradNorm_nonneg v),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 256 / 45)] at hsqrt
  calc
    _ = (9 / 4 * Real.sqrt T.aspect) * (|r| * (4 / 9 * S)) := by
      rw [hs]
      change Real.sqrt S * Real.sqrt T.aspect * Real.sqrt S * |r| = _
      have he : Real.sqrt S * Real.sqrt S = S := by rw [← pow_two, Real.sq_sqrt hS.le]
      linear_combination Real.sqrt T.aspect * |r| * he
    _ ≤ (9 / 4 * Real.sqrt T.aspect) * (η * gradNorm v) :=
      mul_le_mul_of_nonneg_left hrow (by positivity)
    _ ≤ (9 / 4 * Real.sqrt T.aspect) * (η * (Real.sqrt (256 / 45) * Real.sqrt T.aspect)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvn hη) (by positivity)
    _ = _ := by
      have he : Real.sqrt T.aspect * Real.sqrt T.aspect = T.aspect := by
        rw [← pow_two, Real.sq_sqrt hA]
      linear_combination 9 / 4 * Real.sqrt (256 / 45) * η * he

/-- If the weak error equation is tested with the center bubble, it bounds
the projected constant residual by the cell gradient error. The formula
uses the physical area and longest edge of the rectangle. -/
theorem poissonRectangle_center_residual_le (T : PoissonRectangle)
    (e v : SobolevEuclidean 2 1 2 T.cell) (r : ℝ)
    (hv : SobolevMultiIndex.fn v =ᵐ[volume.restrict (T.cell : Set V)] poissonRectangleBubble T none)
    (hrow : Elliptic.dirichletForm T.cell e v =
      r * ∫ x in (T.cell : Set V), poissonRectangleBubble T none x) :
    T.size * Real.sqrt (T.width * T.height) * |r| ≤
      (9 / 4 * Real.sqrt (256 / 45)) * T.aspect * SobolevMultiIndex.gradNorm e := by
  apply poissonRectangle_center_residual_le_of_test_bound T v r (gradNorm e) hv
  · rw [← hrow]
    exact Elliptic.abs_dirichletForm_le T.cell e v
  · exact gradNorm_nonneg e

/-- Integrate a continuous reference-axis function from its ordinary primitive. -/
theorem rectangleReferenceInterval_integral_eq_sub {F f : ℝ → ℝ}
    (hc : Continuous f) (hf : ∀ x, HasDerivAt F (f x) x) :
    (∫ t in Ioo (-1 : ℝ) 1, f t) = F 1 - F (-1) := by
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
    (hc.intervalIntegrable _ _)

/-- The squared norm of an affine side residual in the reference side coordinate. -/
theorem affineSideResidual_square_integral (a b : ℝ) :
    (∫ t in Ioo (-1 : ℝ) 1, (a + b * t) ^ 2) = 2 * a ^ 2 + (2 / 3) * b ^ 2 := by
  let F (x : ℝ) := a ^ 2 * x + a * b * x ^ 2 + b ^ 2 * x ^ 3 / 3
  have hF (x : ℝ) : HasDerivAt F ((a + b * x) ^ 2) x := by
    apply (((hasDerivAt_id x).const_mul (a ^ 2)).add
      ((hasDerivAt_pow 2 x).const_mul (a * b))).add
      (((hasDerivAt_pow 3 x).const_mul (b ^ 2)).div_const 3) |>.congr_deriv
    push_cast
    ring
  rw [rectangleReferenceInterval_integral_eq_sub (by fun_prop) hF]
  dsimp only [F]
  ring

/-- The same side residual paired against its midpoint-bubble lift. -/
theorem affineSideResidual_weighted_square_integral (a b : ℝ) :
    (∫ t in Ioo (-1 : ℝ) 1, (1 - t ^ 2) * (a + b * t) ^ 2) =
      (4 / 3) * a ^ 2 + (4 / 15) * b ^ 2 := by
  let F (x : ℝ) := a ^ 2 * (x - x ^ 3 / 3) +
    a * b * (x ^ 2 - x ^ 4 / 2) + b ^ 2 * (x ^ 3 / 3 - x ^ 5 / 5)
  have hF (x : ℝ) : HasDerivAt F ((1 - x ^ 2) * (a + b * x) ^ 2) x := by
    have h₀ := ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).const_mul (a ^ 2)
    have h₁ := ((hasDerivAt_pow 2 x).sub ((hasDerivAt_pow 4 x).div_const 2)).const_mul (a * b)
    have h₂ := (((hasDerivAt_pow 3 x).div_const 3).sub
      ((hasDerivAt_pow 5 x).div_const 5)).const_mul (b ^ 2)
    apply ((h₀.add h₁).add h₂).congr_deriv
    push_cast
    ring
  rw [rectangleReferenceInterval_integral_eq_sub (by fun_prop) hF]
  dsimp only [F]
  ring

/-- The edge midpoint bubble detects every affine side residual with the
sharp lower factor $2/5$ in the weighted test in (1.110). -/
theorem affineSideResidual_bubble_lower_bound (a b : ℝ) :
    (2 / 5) * (∫ t in Ioo (-1 : ℝ) 1, (a + b * t) ^ 2) ≤
      ∫ t in Ioo (-1 : ℝ) 1, (1 - t ^ 2) * (a + b * t) ^ 2 := by
  rw [affineSideResidual_square_integral, affineSideResidual_weighted_square_integral]
  nlinarith only [sq_nonneg a]

end
end ElmanSilvesterWathen.Chapter01
