/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleSideOscillation

/-! # Recovering a constant side residual from a physical midpoint moment -/

namespace ElmanSilvesterWathen.Chapter01

open EuclideanSpace MeasureTheory Set

noncomputable section

local notation "V" => FlowSpace 2

private abbrev rectangleEdgeArclength (T : PoissonRectangle) (a : Fin 4) : Measure V :=
  edgeMeasure (T.vertex (PoissonRectangle.edgeStart a)) (T.vertex (PoissonRectangle.edgeEnd a))

local notation "σ[" T "," a "]" => rectangleEdgeArclength T a

/-- The arclength pairing of a side residual with its quadratic midpoint test. -/
def rectangleMidpointResidualMoment (T : PoissonRectangle) (a : Fin 4)
    (s : Lp ℝ 2 σ[T,a]) : ℝ :=
  ∫ x, s x * poissonRectangleBubble T (some a) x ∂σ[T,a]

/-- The constant normalization of the side moment, in the physical arclength space. -/
def rectangleMidpointWeightedProjection (T : PoissonRectangle) (a : Fin 4)
    (s : Lp ℝ 2 σ[T,a]) : Lp ℝ 2 σ[T,a] :=
  letI := isFiniteMeasure_edgeMeasure (T.vertex (PoissonRectangle.edgeStart a))
    (T.vertex (PoissonRectangle.edgeEnd a))
  Lp.const 2 σ[T,a] (3 / (2 * poissonRectangleSideLength T a) *
    rectangleMidpointResidualMoment T a s)

private theorem rectangleMidpointMeasure_real_univ (T : PoissonRectangle) (a : Fin 4) :
    σ[T,a].real univ = poissonRectangleSideLength T a := by
  unfold rectangleEdgeArclength
  rw [measureReal_def, edgeMeasure_apply _ _ MeasurableSet.univ]
  simp only [preimage_univ, univ_inter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    mul_one, poissonRectangle_side_chord_eq_tangent, norm_smul,
    EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_pos (poissonRectangleSideLength_pos T a),
    ENNReal.toReal_ofReal (poissonRectangleSideLength_pos T a).le]

private theorem rectangleMidpointWeightedProjection_weighted_norm (T : PoissonRectangle)
    (a : Fin 4) (s : Lp ℝ 2 σ[T,a]) :
    Real.sqrt (poissonRectangleSideLength T a) * ‖rectangleMidpointWeightedProjection T a s‖ =
      (3 / 2) * |rectangleMidpointResidualMoment T a s| := by
  let : IsFiniteMeasure σ[T,a] := isFiniteMeasure_edgeMeasure
    (T.vertex (PoissonRectangle.edgeStart a)) (T.vertex (PoissonRectangle.edgeEnd a))
  let ℓ := poissonRectangleSideLength T a
  have hℓ : 0 < ℓ := poissonRectangleSideLength_pos T a
  let m := 3 / (2 * ℓ) * rectangleMidpointResidualMoment T a s
  have hp : ‖rectangleMidpointWeightedProjection T a s‖ = |m| * Real.sqrt ℓ := by
    unfold rectangleMidpointWeightedProjection
    rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num),
      rectangleMidpointMeasure_real_univ T a, Real.norm_eq_abs]
    norm_num [Real.sqrt_eq_rpow, m, ℓ]
  change Real.sqrt ℓ * ‖rectangleMidpointWeightedProjection T a s‖ = _
  rw [hp, mul_left_comm, ← sq, Real.sq_sqrt hℓ.le]
  dsimp only [m]
  rw [abs_mul, abs_of_pos (show 0 < 3 / (2 * ℓ) by positivity)]
  field_simp [hℓ.ne']

/-- A physical side residual is bounded by its weighted midpoint moment and
the difference from the corresponding constant residual. -/
theorem rectangle_sideResidual_le_of_midpoint_moment (T : PoissonRectangle) (a : Fin 4)
    (s : Lp ℝ 2 σ[T,a]) :
    Real.sqrt (poissonRectangleSideLength T a) * ‖s‖ ≤
      (3 / 2) * |rectangleMidpointResidualMoment T a s| +
        Real.sqrt (poissonRectangleSideLength T a) *
          ‖s - rectangleMidpointWeightedProjection T a s‖ := by
  let p := rectangleMidpointWeightedProjection T a s
  have h : ‖s‖ ≤ ‖p‖ + ‖s - p‖ := by
    simpa only [add_sub_cancel] using norm_add_le p (s - p)
  calc
    _ ≤ Real.sqrt (poissonRectangleSideLength T a) * (‖p‖ + ‖s - p‖) :=
      mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_add, rectangleMidpointWeightedProjection_weighted_norm]

end
end ElmanSilvesterWathen.Chapter01
