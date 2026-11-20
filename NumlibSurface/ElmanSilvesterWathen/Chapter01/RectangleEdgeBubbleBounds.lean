/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleEdgeBubbleLift

/-!
# Shape-scaled estimates for physical side bubbles

The tangential affine factor and the normal endpoint factor separate
on each physical rectangle. Their exact squared norms control the
physical gradient in every side orientation.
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
        simpa only [ite_eq_left ha] using poissonRectangleReferenceAffineEdgeBubble_factor T a r₀ r₁ x)
    rw [poissonRectangle_separable_gradient_energy T f g df dg hf hg hfreg hgreg v hrep]
    exact (add_le_add (mul_le_mul_of_nonneg_left hk hh) (mul_le_mul_of_nonneg_left hl hw)).trans hcoef
  · have hrep : fn v =ᵐ[volume.restrict (T.cell : Set V)] fun x =>
        g (T.linearPart.symm (x - T.center) 0) * f (T.linearPart.symm (x - T.center) 1) :=
      hv.trans (Filter.Eventually.of_forall fun x => by
        simpa only [ite_eq_right ha] using poissonRectangleReferenceAffineEdgeBubble_factor T a r₀ r₁ x)
    rw [poissonRectangle_separable_gradient_energy T g f dg df hg hf hgreg hfreg v hrep]
    have hk' : ((∫ t in Ioo (-1 : ℝ) 1, g t ^ 2) * (∫ t in Ioo (-1 : ℝ) 1, df t ^ 2)) ≤ J :=
      (mul_comm _ _).le.trans hk
    have hl' : ((∫ t in Ioo (-1 : ℝ) 1, dg t ^ 2) * (∫ t in Ioo (-1 : ℝ) 1, f t ^ 2)) ≤ J :=
      (mul_comm _ _).le.trans hl
    exact (add_le_add (mul_le_mul_of_nonneg_left hl' hh) (mul_le_mul_of_nonneg_left hk' hw)).trans hcoef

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
    (Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne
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

end
end ElmanSilvesterWathen.Chapter01
