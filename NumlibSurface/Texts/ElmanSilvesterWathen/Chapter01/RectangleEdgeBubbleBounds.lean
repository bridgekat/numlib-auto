/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleEdgeBubbleLift

/-!
# Elman, Silvester and Wathen, Chapter 1: Shape-scaled estimates for physical side bubbles

The tangential affine factor and the normal endpoint factor separate on each physical rectangle.
Their exact squared norms control the physical gradient in every side orientation. This material
accompanies Chapter 1 of [elman2014finite].
-/

open Approximation EuclideanSpace MeasureTheory Set SobolevMultiIndex

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2

/-- The coordinate along a physical axis-aligned side. -/
def poissonRectangleSideTangent : Fin 4 → Fin 2 := ![0, 1, 0, 1]

/-- The sign of the fixed reference coordinate on a physical side. -/
def poissonRectangleSideNormalSign : Fin 4 → ℝ := ![-1, 1, 1, -1]

/-- The midpoint side lift for an affine residual expressed in the
reference tangential coordinate. -/
def poissonRectangleReferenceAffineEdgeBubble (T : PoissonRectangle) (a : Fin 4)
    (r₀ r₁ : ℝ) (x : V) : ℝ :=
  (r₀ + r₁ * T.linearPart.symm (x - T.center) (poissonRectangleSideTangent a)) *
    poissonRectangleBubble T (some a) x

private theorem q2_lower_factor (t : ℝ) :
    (Lagrange.basis Finset.univ q2Axis 0).eval t = sideBubbleEndpointFactor (-1) t := by
  rw [Lagrange.basis, show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide]
  norm_num [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Lagrange.basisDivisor, q2Axis, sideBubbleEndpointFactor]
  ring

private theorem q2_upper_factor (t : ℝ) :
    (Lagrange.basis Finset.univ q2Axis 2).eval t = sideBubbleEndpointFactor 1 t := by
  rw [Lagrange.basis, show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide]
  norm_num [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    Lagrange.basisDivisor, q2Axis, sideBubbleEndpointFactor]
  ring

private theorem q2_center_factor (t : ℝ) :
    (Lagrange.basis Finset.univ q2Axis 1).eval t = 1 - t ^ 2 := by
  rw [Lagrange.basis, show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide]
  norm_num [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Lagrange.basisDivisor, q2Axis]
  ring

/-- The reference affine side lift has the midpoint factor tangentially
and the appropriate endpoint factor in the normal direction. -/
theorem poissonRectangleReferenceAffineEdgeBubble_factor (T : PoissonRectangle) (a : Fin 4)
    (r₀ r₁ : ℝ) (x : V) :
    let y := T.linearPart.symm (x - T.center)
    poissonRectangleReferenceAffineEdgeBubble T a r₀ r₁ x =
      if poissonRectangleSideTangent a = 0 then
        affineSideBubbleFactor r₀ r₁ (y 0) *
          sideBubbleEndpointFactor (poissonRectangleSideNormalSign a) (y 1)
      else
        sideBubbleEndpointFactor (poissonRectangleSideNormalSign a) (y 0) *
          affineSideBubbleFactor r₀ r₁ (y 1) := by
  fin_cases a <;> simp [poissonRectangleReferenceAffineEdgeBubble, poissonRectangleSideTangent,
    poissonRectangleSideNormalSign, poissonRectangleBubble, poissonBubbleTensorIndex,
    TensorLagrange.shape, Fin.prod_univ_two, affineSideBubbleFactor, q2_lower_factor,
    q2_upper_factor, q2_center_factor] <;> ring

private theorem affineEdgeAxis_products_le (r₀ r₁ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ((∫ t in Ioo (-1 : ℝ) 1, (r₁ - 2 * r₀ * t - 3 * r₁ * t ^ 2) ^ 2) *
      (∫ t in Ioo (-1 : ℝ) 1, sideBubbleEndpointFactor σ t ^ 2)) ≤
        (∫ t in Ioo (-1 : ℝ) 1, (r₀ + r₁ * t) ^ 2) ∧
    ((∫ t in Ioo (-1 : ℝ) 1, affineSideBubbleFactor r₀ r₁ t ^ 2) *
      (∫ t in Ioo (-1 : ℝ) 1, (t + σ / 2) ^ 2)) ≤
        (∫ t in Ioo (-1 : ℝ) 1, (r₀ + r₁ * t) ^ 2) := by
  obtain ⟨h₀, h₁⟩ := affineSideBubbleFactor_integrals r₀ r₁
  obtain ⟨h₂, h₃⟩ := sideBubbleEndpointFactor_integrals hσ
  rw [h₀, h₁, h₂, h₃, affineSideResidual_square_integral]
  constructor <;> nlinarith only [sq_nonneg r₀, sq_nonneg r₁]

/-- The gradient energy of a physical edge lift has an aspect-ratio bound
times the reference side norm squared. The result applies to all four
orientations of the side. -/
theorem poissonRectangleReferenceAffineEdgeBubble_gradient_le
    (T : PoissonRectangle) (a : Fin 4) (r₀ r₁ : ℝ)
    (v : SobolevEuclidean 2 1 2 T.cell)
    (hv : fn v =ᵐ[volume.restrict (T.cell : Set V)]
      poissonRectangleReferenceAffineEdgeBubble T a r₀ r₁) :
    gradNorm v ^ 2 ≤
      2 * T.aspect * (∫ t in Ioo (-1 : ℝ) 1, (r₀ + r₁ * t) ^ 2) := by
  let σ := poissonRectangleSideNormalSign a
  let f := affineSideBubbleFactor r₀ r₁
  let g := sideBubbleEndpointFactor σ
  let df (t : ℝ) := r₁ - 2 * r₀ * t - 3 * r₁ * t ^ 2
  let dg (t : ℝ) := t + σ / 2
  have hf (t : ℝ) : HasDerivAt f (df t) t := affineSideBubbleFactor_hasDerivAt r₀ r₁ t
  have hg (t : ℝ) : HasDerivAt g (dg t) t := sideBubbleEndpointFactor_hasDerivAt σ t
  have hfreg : ContDiff ℝ 1 f := by unfold f affineSideBubbleFactor; fun_prop
  have hgreg : ContDiff ℝ 1 g := by unfold g sideBubbleEndpointFactor; fun_prop
  have hσ : σ ^ 2 = 1 := by fin_cases a <;> norm_num [σ, poissonRectangleSideNormalSign]
  let J := ∫ t in Ioo (-1 : ℝ) 1, (r₀ + r₁ * t) ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hk, hl⟩ := affineEdgeAxis_products_le r₀ r₁ hσ
  have hwidth : T.width / T.height ≤ T.aspect := le_max_left _ _
  have hheight : T.height / T.width ≤ T.aspect := le_max_right _ _
  have hw : 0 ≤ T.width / T.height := div_nonneg T.width_pos.le T.height_pos.le
  have hh : 0 ≤ T.height / T.width := div_nonneg T.height_pos.le T.width_pos.le
  have hcoef : T.height / T.width * J + T.width / T.height * J ≤ 2 * T.aspect * J := by
    calc
      _ ≤ T.aspect * J + T.aspect * J := add_le_add
        (mul_le_mul_of_nonneg_right hheight hJ) (mul_le_mul_of_nonneg_right hwidth hJ)
      _ = _ := by ring
  by_cases ha : poissonRectangleSideTangent a = 0
  · have hrep : fn v =ᵐ[volume.restrict (T.cell : Set V)] fun x =>
        f (T.linearPart.symm (x - T.center) 0) * g (T.linearPart.symm (x - T.center) 1) :=
      hv.trans (Filter.Eventually.of_forall fun x => by
        simpa only [ite_eq_left ha]
          using poissonRectangleReferenceAffineEdgeBubble_factor T a r₀ r₁ x)
    rw [poissonRectangle_separable_gradient_energy T f g df dg hf hg hfreg hgreg v hrep]
    exact (add_le_add (mul_le_mul_of_nonneg_left hk hh)
      (mul_le_mul_of_nonneg_left hl hw)).trans hcoef
  · have hrep : fn v =ᵐ[volume.restrict (T.cell : Set V)] fun x =>
        g (T.linearPart.symm (x - T.center) 0) * f (T.linearPart.symm (x - T.center) 1) :=
      hv.trans (Filter.Eventually.of_forall fun x => by
        simpa only [ite_eq_right ha]
          using poissonRectangleReferenceAffineEdgeBubble_factor T a r₀ r₁ x)
    rw [poissonRectangle_separable_gradient_energy T g f dg df hg hf hgreg hfreg v hrep]
    have hk' : ((∫ t in Ioo (-1 : ℝ) 1, g t ^ 2) * (∫ t in Ioo (-1 : ℝ) 1, df t ^ 2)) ≤ J :=
      (mul_comm _ _).le.trans hk
    have hl' : ((∫ t in Ioo (-1 : ℝ) 1, dg t ^ 2) * (∫ t in Ioo (-1 : ℝ) 1, f t ^ 2)) ≤ J :=
      (mul_comm _ _).le.trans hl
    exact (add_le_add (mul_le_mul_of_nonneg_left hl' hh)
      (mul_le_mul_of_nonneg_left hk' hw)).trans hcoef

private theorem endpoint_factor_integral (σ : ℝ) :
    (∫ t in Ioo (-1 : ℝ) 1, sideBubbleEndpointFactor σ t) = 1 / 3 := by
  let F (t : ℝ) := t ^ 3 / 6 + σ * t ^ 2 / 4
  have hF (x : ℝ) : HasDerivAt F (sideBubbleEndpointFactor σ x) x := by
    apply (((hasDerivAt_pow 3 x).div_const 6).add
      (((hasDerivAt_pow 2 x).const_mul σ).div_const 4)).congr_deriv
    unfold sideBubbleEndpointFactor
    push_cast
    ring
  rw [rectangleReferenceInterval_integral_eq_sub (by unfold sideBubbleEndpointFactor; fun_prop) hF]
  dsimp only [F]
  ring

private theorem midpoint_factor_integral :
    (∫ t in Ioo (-1 : ℝ) 1, 1 - t ^ 2) = 4 / 3 := by
  simpa using affineSideResidual_weighted_square_integral 1 0

/-- A physical midpoint side bubble has volume integral one ninth of
the area. Its center-adjusted form therefore has zero mean. -/
theorem poissonRectangleEdgeBubble_integral (T : PoissonRectangle) (a : Fin 4) :
    (∫ x in (T.cell : Set V), poissonRectangleBubble T (some a) x) =
      (1 / 9) * (T.width * T.height) := by
  have h (x : V) : poissonRectangleReferenceAffineEdgeBubble T a 1 0 x =
      poissonRectangleBubble T (some a) x := by
    simp [poissonRectangleReferenceAffineEdgeBubble]
  by_cases ha : poissonRectangleSideTangent a = 0
  · have hF (x : V) : poissonRectangleBubble T (some a) x =
        (1 - (T.linearPart.symm (x - T.center) 0) ^ 2) *
          sideBubbleEndpointFactor (poissonRectangleSideNormalSign a)
            (T.linearPart.symm (x - T.center) 1) := by
      rw [← h x, poissonRectangleReferenceAffineEdgeBubble_factor T a 1 0 x]
      simp [ha, affineSideBubbleFactor]
    simp only [hF]
    rw [poissonRectangle_integral_separable T (fun t => 1 - t ^ 2)
      (sideBubbleEndpointFactor (poissonRectangleSideNormalSign a)),
      midpoint_factor_integral, endpoint_factor_integral]
    ring
  · have hF (x : V) : poissonRectangleBubble T (some a) x =
        sideBubbleEndpointFactor (poissonRectangleSideNormalSign a)
          (T.linearPart.symm (x - T.center) 0) *
          (1 - (T.linearPart.symm (x - T.center) 1) ^ 2) := by
      rw [← h x, poissonRectangleReferenceAffineEdgeBubble_factor T a 1 0 x]
      simp [ha, affineSideBubbleFactor]
    simp only [hF]
    rw [poissonRectangle_integral_separable T
      (sideBubbleEndpointFactor (poissonRectangleSideNormalSign a)) (fun t => 1 - t ^ 2),
      midpoint_factor_integral, endpoint_factor_integral]
    ring

/-- The unweighted side bubble has gradient norm at most twice the
square root of the aspect ratio. -/
theorem poissonRectangleEdgeBubble_gradNorm_le (T : PoissonRectangle) (a : Fin 4)
    (v : SobolevEuclidean 2 1 2 T.cell)
    (hv : fn v =ᵐ[volume.restrict (T.cell : Set V)] poissonRectangleBubble T (some a)) :
    gradNorm v ≤ 2 * Real.sqrt T.aspect := by
  have h := poissonRectangleReferenceAffineEdgeBubble_gradient_le T a 1 0 v
    (hv.trans (Filter.EventuallyEq.of_eq (funext fun x => by
      simp [poissonRectangleReferenceAffineEdgeBubble])))
  rw [affineSideResidual_square_integral] at h
  norm_num at h
  have ha : 0 ≤ T.aspect := zero_le_one.trans T.one_le_aspect
  have hb : gradNorm v ^ 2 ≤ 4 * T.aspect := by linarith only [h]
  have hs := Real.sqrt_le_sqrt hb
  rwa [Real.sqrt_sq (gradNorm_nonneg _), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt (4 : ℝ) = 2 by
      rw [← show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_sq (by norm_num)]] at hs

/-- Subtracting one quarter of the center bubble removes the volume mean
of a midpoint side lift and leaves an aspect-controlled gradient. -/
theorem poissonRectangle_meanZeroEdgeBubble (T : PoissonRectangle) (a : Fin 4)
    (v c : SobolevEuclidean 2 1 2 T.cell)
    (hv : fn v =ᵐ[volume.restrict (T.cell : Set V)] poissonRectangleBubble T (some a))
    (hc : fn c =ᵐ[volume.restrict (T.cell : Set V)] poissonRectangleBubble T none) :
    let b := v - (1 / 4 : ℝ) • c
    (∫ x in (T.cell : Set V), fn b x) = 0 ∧ gradNorm b ≤ 3 * Real.sqrt T.aspect := by
  dsimp only
  let μ := volume.restrict (T.cell : Set V)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne
  have hiv : Integrable (fn v) μ := ((memSobolev_fn v).memLp).integrable (by norm_num)
  have hic : Integrable (fn c) μ := ((memSobolev_fn c).memLp).integrable (by norm_num)
  have hAE : fn (v - (1 / 4 : ℝ) • c) =ᵐ[μ] fun x => fn v x - (1 / 4) * fn c x :=
    (fn_sub v ((1 / 4 : ℝ) • c)).trans
      (Filter.EventuallyEq.rfl.sub (fn_smul _ c))
  constructor
  · change (∫ x, fn (v - (1 / 4 : ℝ) • c) x ∂μ) = 0
    rw [integral_congr_ae hAE, integral_sub hiv (hic.const_mul _), integral_const_mul,
      integral_congr_ae hv, integral_congr_ae hc]
    change (∫ x in (T.cell : Set V), poissonRectangleBubble T (some a) x) -
      (1 / 4) * (∫ x in (T.cell : Set V), poissonRectangleBubble T none x) = 0
    rw [poissonRectangleEdgeBubble_integral, poissonRectangleBubble_center_integral]
    ring
  · have hg := poissonRectangleEdgeBubble_gradNorm_le T a v hv
    have hcsq := poissonRectangleBubble_center_energy_le_aspect T c hc
    have ha : 0 ≤ T.aspect := zero_le_one.trans T.one_le_aspect
    have hcsq' : gradNorm c ^ 2 ≤ 16 * T.aspect :=
      hcsq.trans (mul_le_mul_of_nonneg_right (by norm_num) ha)
    have hcg : gradNorm c ≤ 4 * Real.sqrt T.aspect := by
      have hs := Real.sqrt_le_sqrt hcsq'
      rwa [Real.sqrt_sq (gradNorm_nonneg _), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
        show Real.sqrt (16 : ℝ) = 4 by
      rw [← show (4 : ℝ) ^ 2 = 16 by norm_num, Real.sqrt_sq (by norm_num)]] at hs
    rw [sub_eq_add_neg, ← neg_smul]
    refine (gradNorm_add_le _ _).trans ?_
    rw [gradNorm_smul, abs_of_nonpos (by norm_num : -(1 / 4 : ℝ) ≤ 0), neg_neg]
    linarith only [hg, hcg]

/-- The physical parametrization of the two-dimensional reference square. -/
def poissonUnitReferenceRectangle : PoissonRectangle :=
  ⟨0, 2, 2, by norm_num, by norm_num⟩

/-- The open physical reference cell is the standard reference square. -/
@[simp]
theorem poissonUnitReferenceRectangle_cell :
    poissonUnitReferenceRectangle.cell = poissonReferenceSquare := by
  simp [poissonUnitReferenceRectangle, PoissonRectangle.cell, poissonReferenceSquare]

/-- At the reference square the five possible bubble nodal coefficients
are bounded by their gradient norm uniformly over subsets of sides. -/
theorem exists_poissonReferenceRectangleBubble_coordinates_le :
    ∃ C > 0, ∀ (A : Finset (Fin 4))
      (u : poissonRectangleBubbleSpace poissonUnitReferenceRectangle A),
      ‖(poissonRectangleBubbleCoordinates poissonUnitReferenceRectangle A).symm u‖ ≤
        C * gradNorm (u : SobolevEuclidean 2 1 2 poissonUnitReferenceRectangle.cell) := by
  classical
  let S := poissonUnitReferenceRectangle
  have hex (A : Finset (Fin 4)) :
      ∃ C > 0, ∀ (u : poissonRectangleBubbleSpace S A),
        ‖(poissonRectangleBubbleCoordinates S A).symm u‖ ≤
          C * gradNorm (u : SobolevEuclidean 2 1 2 S.cell) := by
    let K := (poissonRectangleBubbleCoordinates S A).symm.toLinearMap.toContinuousLinearMap
    obtain ⟨γ, hγ, h⟩ := poissonRectangleBubbleSpace_coercive S A
    let C := (‖K‖ + 1) / Real.sqrt γ
    have hsqrt : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
    refine ⟨C, by dsimp only [C]; positivity, fun u => ?_⟩
    let v : SobolevEuclidean 2 1 2 S.cell := u
    have hc : γ * ‖u‖ ^ 2 ≤ Elliptic.dirichletForm S.cell v v := h u
    rw [Elliptic.dirichletForm_self_eq_gradNorm_sq] at hc
    have hh := Real.sqrt_le_sqrt hc
    rw [Real.sqrt_mul hγ.le, Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (gradNorm_nonneg v)] at hh
    have hn : ‖u‖ ≤ gradNorm v / Real.sqrt γ := (le_div_iff₀' hsqrt).2 hh
    change ‖K u‖ ≤ C * gradNorm v
    calc
      _ ≤ ‖K‖ * ‖u‖ := K.le_opNorm u
      _ ≤ (‖K‖ + 1) * (gradNorm v / Real.sqrt γ) := by
        gcongr
        exact le_add_of_nonneg_right zero_le_one
      _ = _ := by dsimp only [C]; ring
  choose C hC hbound using hex
  let C₀ := ∑ A : Finset (Fin 4), C A
  have hle (A : Finset (Fin 4)) : C A ≤ C₀ :=
    Finset.single_le_sum (fun B _ => (hC B).le) (Finset.mem_univ A)
  refine ⟨C₀, (hC ∅).trans_le (hle ∅), fun A u => ?_⟩
  exact (hbound A u).trans (mul_le_mul_of_nonneg_right (hle A) (gradNorm_nonneg _))

private theorem poissonUnitReferenceRectangle_linearPart :
    poissonUnitReferenceRectangle.linearPart = ContinuousLinearEquiv.refl ℝ V := by
  ext x j
  rw [PoissonRectangle.linearPart_apply]
  fin_cases j <;> simp [poissonUnitReferenceRectangle]

private theorem poissonRectangleBubbleRep_pullback (T : PoissonRectangle) (A : Finset (Fin 4))
    (u : poissonRectangleBubbleSpace T A) :
    T.pullback (poissonRectangleBubbleRep T A u) =
      poissonRectangleBubbleRep poissonUnitReferenceRectangle A
        (poissonRectangleBubbleCoordinates poissonUnitReferenceRectangle A
          ((poissonRectangleBubbleCoordinates T A).symm u)) := by
  funext x
  simp only [PoissonRectangle.pullback, poissonRectangleBubbleRep, LinearEquiv.symm_apply_apply,
    poissonRectangleBubbleCombination, poissonRectangleBubble,
    add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply,
    poissonUnitReferenceRectangle_linearPart]
  have hz : poissonUnitReferenceRectangle.center = 0 := rfl
  simp only [hz, sub_zero, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply]

set_option maxHeartbeats 800000 in
-- The physical and reference Sobolev realizations elaborate through different cells.
/-- All local bubble coefficients are bounded by the physical gradient,
with growth at most the square root of the rectangle aspect ratio. -/
theorem exists_poissonRectangleBubble_coordinates_le :
    ∃ C > 0, ∀ (T : PoissonRectangle) (A : Finset (Fin 4)) (u : poissonRectangleBubbleSpace T A),
      ‖(poissonRectangleBubbleCoordinates T A).symm u‖ ≤ C * Real.sqrt T.aspect *
        gradNorm (u : SobolevEuclidean 2 1 2 T.cell) := by
  obtain ⟨C, hC, hRef⟩ := exists_poissonReferenceRectangleBubble_coordinates_le
  refine ⟨C, hC, fun T A u => ?_⟩
  let S := poissonUnitReferenceRectangle
  let c := (poissonRectangleBubbleCoordinates T A).symm u
  let v := poissonRectangleBubbleCoordinates S A c
  let p := poissonRectangleBubbleRep T A u
  let q := poissonRectangleBubbleRep S A v
  let w : SobolevEuclidean 2 1 2 S.cell := v
  have hp := fn_poissonRectangleBubbleRep T A u
  have hq : fn w =ᵐ[volume.restrict (S.cell : Set V)] q :=
    fn_poissonRectangleBubbleRep S A v
  have hm : MemSobolev p 1 2 T.cell volume := (memSobolev_fn _).congr_ae hp
  have hPull : T.pullback p = q := poissonRectangleBubbleRep_pullback T A u
  have hpsq : poissonTriangleDerivativeSq T.cell 1 p =
      gradNorm (u : SobolevEuclidean 2 1 2 T.cell) ^ 2 := by
    rw [← poissonTriangleDerivativeSq_one (u : SobolevEuclidean 2 1 2 T.cell)]
    unfold poissonTriangleDerivativeSq
    rw [sobolevSeminorm_congr_ae hp]
  have hqsq : poissonTriangleDerivativeSq poissonReferenceSquare 1 q =
      gradNorm w ^ 2 := by
    calc
      _ = poissonTriangleDerivativeSq S.cell 1 q :=
        congrArg (fun D =>
          poissonTriangleDerivativeSq D 1 q) poissonUnitReferenceRectangle_cell.symm
      _ = poissonTriangleDerivativeSq S.cell 1 (fn w) := by
        unfold poissonTriangleDerivativeSq
        rw [sobolevSeminorm_congr_ae hq]
      _ = _ := poissonTriangleDerivativeSq_one w
  have hgrad := poissonRectangle_pullback_gradientSq_le T hm
  rw [hPull, hpsq, hqsq] at hgrad
  have hAsp : 0 ≤ T.aspect := zero_le_one.trans T.one_le_aspect
  have hgrad' : gradNorm w ≤
      Real.sqrt T.aspect * gradNorm (u : SobolevEuclidean 2 1 2 T.cell) := by
    have h := Real.sqrt_le_sqrt hgrad
    exact (by simpa only [Real.sqrt_sq (gradNorm_nonneg _), Real.sqrt_mul hAsp] using h)
  have href : ‖(poissonRectangleBubbleCoordinates S A).symm v‖ ≤ C * gradNorm w := hRef A v
  change ‖c‖ ≤ C * Real.sqrt T.aspect * gradNorm (u : SobolevEuclidean 2 1 2 T.cell)
  have hcoef : (poissonRectangleBubbleCoordinates S A).symm v = c :=
    (poissonRectangleBubbleCoordinates S A).symm_apply_apply c
  rw [hcoef] at href
  rw [mul_assoc]
  exact href.trans (mul_le_mul_of_nonneg_left hgrad' hC.le)


/-- The constant-residual contribution is bounded by the area and the
largest center or side coefficient of the correction test polynomial. -/
theorem poissonRectangleBubbleRep_volume_bound (T : PoissonRectangle) (A : Finset (Fin 4))
    (v : poissonRectangleBubbleSpace T A) (r : ℝ) :
    |∫ x in (T.cell : Set V), r * poissonRectangleBubbleRep T A v x| ≤
      5 * (T.width * T.height) * |r| * ‖(poissonRectangleBubbleCoordinates T A).symm v‖ := by
  classical
  let μ := volume.restrict (T.cell : Set V)
  let J := Option ↥A
  let c : J → ℝ := (poissonRectangleBubbleCoordinates T A).symm v
  let ψ (j : J) := poissonRectangleBubble T (j.map Subtype.val)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne
  have hψ (j : J) : Integrable (ψ j) μ := by
    let u := poissonRectangleBubbleH1 T (j.map Subtype.val)
    exact (((memSobolev_fn u).memLp).integrable (by norm_num)).congr
      (fn_poissonRectangleBubbleH1 T (j.map Subtype.val))
  have hRep (x : V) : r * poissonRectangleBubbleRep T A v x = ∑ j : J, r * (c j * ψ j x) := by
    change r * (∑ j : J, c j * ψ j x) = _
    exact Finset.mul_sum _ _ _
  have hcard : Fintype.card J ≤ 5 := by
    have h := A.card_le_univ
    simpa [J, Fintype.card_option, Fintype.card_coe] using Nat.succ_le_succ h
  let area := T.width * T.height
  have harea : 0 ≤ area := mul_nonneg T.width_pos.le T.height_pos.le
  have hbound (j : J) : |∫ x, ψ j x ∂μ| ≤ area := by
    cases j with
    | none =>
      change |∫ x in (T.cell : Set V), poissonRectangleBubble T none x| ≤ area
      rw [poissonRectangleBubble_center_integral, abs_of_nonneg (mul_nonneg (by norm_num) harea)]
      exact mul_le_of_le_one_left harea (by norm_num)
    | some a =>
      change |∫ x in (T.cell : Set V), poissonRectangleBubble T (some a.val) x| ≤ area
      rw [poissonRectangleEdgeBubble_integral, abs_of_nonneg (mul_nonneg (by norm_num) harea)]
      exact mul_le_of_le_one_left harea (by norm_num)
  rw [show (fun x => r * poissonRectangleBubbleRep T A v x) = _ from funext hRep]
  rw [integral_finsetSum _ (fun j _ => ((hψ j).const_mul (c j)).const_mul r)]
  calc
    _ ≤ ∑ j : J, |∫ x, r * (c j * ψ j x) ∂μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : J, |r| * (‖c‖ * area) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [integral_const_mul, integral_const_mul, abs_mul, abs_mul]
      have hc : |c j| ≤ ‖c‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c j
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hc (hbound j) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    _ ≤ (5 : ℝ) * (|r| * (‖c‖ * area)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (mul_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) harea))
    _ = _ := by change _ = 5 * area * |r| * ‖c‖; ring

end
end ElmanSilvesterWathen.Chapter01
