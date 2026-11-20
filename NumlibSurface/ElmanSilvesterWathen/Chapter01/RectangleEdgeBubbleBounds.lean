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

end
end ElmanSilvesterWathen.Chapter01
