/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleRecovery
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleResidualReliability

/-!
# Elman, Silvester and Wathen, Chapter 1: Oscillation of the physical rectangular side residual

The midpoint bubble determines a weighted constant on each side. The local correction controls this
constant, while the remaining arclength residual enters the estimate through its $L^2$ norm. This
material accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

private theorem poissonRectangle_side_chord_norm (T : PoissonRectangle) (a : Fin 4) :
    ‖T.vertex (PoissonRectangle.edgeEnd a) - T.vertex (PoissonRectangle.edgeStart a)‖ =
      poissonRectangleSideLength T a := by
  rw [poissonRectangle_side_chord_eq_tangent, norm_smul, EuclideanSpace.single, PiLp.norm_single,
    norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (poissonRectangleSideLength_pos T a)]

private theorem edgeMeasure_real_univ (P Q : V) :
    (edgeMeasure P Q).real univ = ‖Q - P‖ := by
  rw [measureReal_def, edgeMeasure_apply P Q MeasurableSet.univ]
  simp [Real.volume_Icc]

/-- A quadratic midpoint bubble has physical arclength integral two thirds of the side length. -/
theorem poissonRectangleSide_midpoint_integral (T : PoissonRectangle) (a : Fin 4) :
    (∫ x, poissonRectangleBubble T (some a) x ∂edgeMeasure
      (T.vertex (PoissonRectangle.edgeStart a)) (T.vertex (PoissonRectangle.edgeEnd a))) =
      (2 / 3) * poissonRectangleSideLength T a := by
  have hc : Continuous (poissonRectangleBubble T (some a)) :=
    ((referenceTensorShape_contDiff q2Axis (poissonBubbleTensorIndex (some a)) 1).comp
      (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))).continuous
  rw [integral_edgeMeasure hc.continuousOn, poissonRectangle_side_chord_norm]
  have heval (t : ℝ) := poissonRectangleBubble_on_side T (some a) a t
  simp only [ite_true] at heval
  simp_rw [heval]
  have he : ∫ t in (0 : ℝ)..1, 4 * t * (1 - t) = (2 / 3 : ℝ) := by
    let F (t : ℝ) := 2 * t ^ 2 - 4 / 3 * t ^ 3
    have hF (t : ℝ) : HasDerivAt F (4 * t * (1 - t)) t := by
      have h := (((hasDerivAt_id t).pow 2).const_mul 2).sub
        (((hasDerivAt_id t).pow 3).const_mul (4 / 3))
      convert h using 1
      · ext x
        simp [F]
      · simp
        ring
    have hcont : Continuous (fun t : ℝ => 4 * t * (1 - t)) := by fun_prop
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hF t) (hcont.intervalIntegrable 0 1)
    rw [ht]
    norm_num [F]
  rw [he]
  ring

section

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))

local notation "ΓD" => M.essentialSides D
local notation "ΓN" => frontier (Ω : Set V) \ ΓD
local notation "λ[" e "]" => poissonRectangleSideMeasure M e

/-- The constant determined by the side residual tested against its midpoint bubble. -/
def poissonRectangleEdgeResidualMidpointAverage
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) (uh : M.q1Space) (e : I × Fin 4) :
    ℝ :=
  3 / (2 * poissonRectangleSideLength (M.cells e.1) e.2) *
    poissonRectangleEdgeMoment M R D gN uh e

/-- The (L^2) side residual remaining after its midpoint-weighted constant is removed. -/
def poissonRectangleEdgeResidualOscillation
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) (uh : M.q1Space) (e : I × Fin 4) :
    ℝ :=
  letI : IsFiniteMeasure λ[e] := isFiniteMeasure_edgeMeasure
    ((M.cells e.1).vertex (PoissonRectangle.edgeStart e.2))
    ((M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2))
  ‖poissonRectangleEdgeResidualLp M R D gN uh e -
    Lp.const 2 λ[e] (poissonRectangleEdgeResidualMidpointAverage M R D gN uh e)‖

/-- A constant physical side residual has zero midpoint-weighted oscillation. -/
theorem poissonRectangleEdgeResidualOscillation_eq_zero_of_const
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) (uh : M.q1Space) (e : I × Fin 4)
    (c : ℝ) (hc : poissonRectangleEdgeResidual M R ΓD gN uh e =ᵐ[λ[e]] fun _ => c) :
    poissonRectangleEdgeResidualOscillation M R D gN uh e = 0 := by
  let ℓ := poissonRectangleSideLength (M.cells e.1) e.2
  have hℓ : 0 < ℓ := poissonRectangleSideLength_pos _ _
  have hm : poissonRectangleEdgeResidualMidpointAverage M R D gN uh e = c := by
    unfold poissonRectangleEdgeResidualMidpointAverage poissonRectangleEdgeMoment
    have hproducts : (fun x => poissonRectangleEdgeResidual M R ΓD gN uh e x *
        poissonRectangleBubble (M.cells e.1) (some e.2) x) =ᵐ[λ[e]]
        (fun x => c * poissonRectangleBubble (M.cells e.1) (some e.2) x) :=
      hc.mono (fun x hx => congrArg (· * poissonRectangleBubble (M.cells e.1) (some e.2) x) hx)
    rw [integral_congr_ae hproducts, integral_const_mul]
    rw [show (∫ x, poissonRectangleBubble (M.cells e.1) (some e.2) x ∂λ[e]) = (2 / 3) * ℓ from
      poissonRectangleSide_midpoint_integral (M.cells e.1) e.2]
    change 3 / (2 * ℓ) * (c * ((2 / 3) * ℓ)) = c
    field_simp [hℓ.ne']
  let : IsFiniteMeasure λ[e] := isFiniteMeasure_edgeMeasure
    ((M.cells e.1).vertex (PoissonRectangle.edgeStart e.2))
    ((M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2))
  unfold poissonRectangleEdgeResidualOscillation
  simp only [hm, norm_eq_zero, sub_eq_zero]
  apply Lp.ext
  exact (((poissonRectangleEdgeResidual_memLp M R D gN uh e).coeFn_toLp).trans hc).trans
    (Lp.coeFn_const _ _ _).symm

/-- **Equation (1.110)** of [elman2014finite] with the side oscillation.
The physical correction controls the weighted constant part, and a
constant side residual is covered without any additional term. -/
theorem poissonRectangleBubbleEstimator_controls_side_with_oscillation
    (f : Lp ℝ 2 (volume.restrict (Ω : Set V)))
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) (uh : M.q1Space) (i : I) (a : Fin 4)
    (ha : a ∈ poissonRectangleActiveBubbleSides D i) :
    Real.sqrt (poissonRectangleSideLength (M.cells i) a) *
      ‖poissonRectangleEdgeResidualLp M R D gN uh (i, a)‖ ≤
        (9 / 2) * Real.sqrt (M.cells i).aspect * poissonBubbleEstimator M D R f gN uh i +
          Real.sqrt (poissonRectangleSideLength (M.cells i) a) *
            poissonRectangleEdgeResidualOscillation M R D gN uh (i, a) := by
  let T := M.cells i
  let e : I × Fin 4 := (i, a)
  let P := T.vertex (PoissonRectangle.edgeStart a)
  let Q := T.vertex (PoissonRectangle.edgeEnd a)
  let : IsFiniteMeasure λ[e] := isFiniteMeasure_edgeMeasure P Q
  let ℓ := poissonRectangleSideLength T a
  let m := poissonRectangleEdgeResidualMidpointAverage M R D gN uh e
  let p := Lp.const 2 λ[e] m
  let r := poissonRectangleEdgeResidualLp M R D gN uh e
  let η := poissonBubbleEstimator M D R f gN uh i
  have hℓ : 0 < ℓ := poissonRectangleSideLength_pos T a
  have hμ : λ[e].real univ = ℓ :=
    (edgeMeasure_real_univ P Q).trans (poissonRectangle_side_chord_norm T a)
  have hp : ‖p‖ = |m| * Real.sqrt ℓ := by
    dsimp only [p]
    rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num), hμ, Real.norm_eq_abs]
    norm_num [Real.sqrt_eq_rpow]
  have hmoment := poissonRectangleBubbleEstimator_controls_edgeMoment M R D f gN uh i a ha
  have hproduct : ℓ * |m| = (3 / 2) * |poissonRectangleEdgeMoment M R D gN uh e| := by
    change ℓ * |3 / (2 * ℓ) * poissonRectangleEdgeMoment M R D gN uh e| = _
    rw [abs_mul, abs_of_pos (show 0 < 3 / (2 * ℓ) by positivity)]
    field_simp [hℓ.ne']
  have hweighted : (3 / 2) * |poissonRectangleEdgeMoment M R D gN uh e| ≤
      (9 / 2) * Real.sqrt T.aspect * η := by
    calc
      _ ≤ (3 / 2) * (3 * Real.sqrt T.aspect * η) :=
        mul_le_mul_of_nonneg_left hmoment (by norm_num)
      _ = _ := by ring
  change Real.sqrt ℓ * ‖r‖ ≤ 9 / 2 * Real.sqrt T.aspect * η + Real.sqrt ℓ * ‖r - p‖
  calc
    _ ≤ Real.sqrt ℓ * (‖r - p‖ + ‖p‖) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      simpa only [sub_add_cancel] using norm_add_le (r - p) p
    _ = Real.sqrt ℓ * ‖r - p‖ + ℓ * |m| := by
      rw [mul_add, hp, mul_left_comm, Real.mul_self_sqrt hℓ.le, mul_comm |m|]
    _ ≤ _ := by
      rw [hproduct, add_comm (Real.sqrt ℓ * ‖r - p‖)]
      exact add_le_add hweighted le_rfl

end
end
end ElmanSilvesterWathen.Chapter01
