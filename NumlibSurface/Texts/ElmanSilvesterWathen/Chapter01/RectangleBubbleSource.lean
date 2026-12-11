/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleBubbleEfficiency
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.ResidualProjection

/-!
# Elman, Silvester and Wathen, Chapter 1: Dependence of the local correction on the volume source

The side terms cancel when the source changes at a fixed trial function. The mean projection and the
physical coefficient bounds control the remaining volume contribution to the difference of
corrections. This material accompanies Chapter 1 of [elman2014finite].
-/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => (SobolevEuclidean 2 1 2 T)
local notation "L²[" T "]" => (Lp ℝ 2 (volume.restrict (T : Set V)))

section SourcePerturbation

open Chapter06

variable {Ω : Opens V} {I : Type*} [Fintype I]

local notation "μ[" T "]" => volume.restrict (T : Set V)

private theorem poissonRectangle_mean_area_le (T : PoissonRectangle)
    (r : Lp ℝ 2 μ[T.cell]) :
    T.width * T.height * |elementResidualMean (T := T.cell) r| ≤ T.size * ‖r‖ := by
  let : IsFiniteMeasure μ[T.cell] := isFiniteMeasure_restrict.mpr
    (Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne
  let A := T.width * T.height
  let c := elementResidualMean (T := T.cell) r
  have hA : 0 ≤ A := mul_nonneg T.width_pos.le T.height_pos.le
  have h := elementResidualMeanProjection_norm_le (T := T.cell) r
  change ‖Lp.const 2 μ[T.cell] c‖ ≤ ‖r‖ at h
  rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num),
    poissonRectangle_measureReal_cell, Real.norm_eq_abs] at h
  norm_num at h
  rw [← Real.sqrt_eq_rpow] at h
  change A * |c| ≤ T.size * ‖r‖
  calc
    _ = (Real.sqrt A * Real.sqrt A) * |c| := by rw [Real.mul_self_sqrt hA]
    _ = Real.sqrt A * (|c| * Real.sqrt A) := by ring
    _ ≤ T.size * ‖r‖ := mul_le_mul (poissonRectangle_sqrt_area_le_size T) h
      (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (T.width_pos.le.trans (le_max_left _ _))

omit [Fintype I] in
private theorem poissonRectangleBubbleLoad_sub_source (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4)) (f g : L²[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict
      (frontier (Ω : Set V) \ M.essentialSides D))) (uh : M.q1Space) (i : I)
    (v : poissonRectangleBubbleSpace (M.cells i) (poissonRectangleActiveBubbleSides D i)) :
    poissonRectangleBubbleLoad M D R f gN uh i v -
      poissonRectangleBubbleLoad M D R g gN uh i v =
      ∫ x in ((M.cells i).cell : Set V), poissonRectangleResidualMean M (f - g) i *
        poissonRectangleBubbleRep (M.cells i) (poissonRectangleActiveBubbleSides D i) v x := by
  let T := M.cells i
  let μ := μ[T.cell]
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne
  let P := elementResidualMeanL (T := T.cell)
  let S : L²[Ω] →L[ℝ] L²[T.cell] := Lp.monoMeasureL
    (Measure.restrict_mono (M.cell_le i) le_rfl)
  have hm : poissonRectangleResidualMean M f i - poissonRectangleResidualMean M g i =
      poissonRectangleResidualMean M (f - g) i := by
    change P (S f) - P (S g) = P (S (f - g))
    rw [map_sub, map_sub]
  rw [poissonRectangleBubbleLoad_apply, poissonRectangleBubbleLoad_apply]
  rw [sub_sub_sub_cancel_right]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, ← sub_mul, hm]

set_option maxHeartbeats 800000 in
-- Two dependent physical correction spaces coincide for the two sources.
/-- Changing the volume data changes the local estimator by at most the
cell diameter times the $L^2$ norm of the local source difference. -/
theorem exists_poissonBubbleEstimator_source_lipschitz :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
      (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4)) (f g : L²[Ω])
      (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict
        (frontier (Ω : Set V) \ M.essentialSides D))) (uh : M.q1Space) (i : I),
      |poissonBubbleEstimator M D R f gN uh i - poissonBubbleEstimator M D R g gN uh i| ≤
        C * Real.sqrt (M.cells i).aspect * (M.cells i).size *
          ‖poissonRectangleCellResidual M (f - g) i‖ := by
  obtain ⟨C, hC, hc⟩ := exists_poissonRectangleBubble_coordinates_le
  refine ⟨5 * C, by positivity, ?_⟩
  intro Ω I _ M R D f g gN uh i
  let T := M.cells i
  let A := poissonRectangleActiveBubbleSides D i
  let U := poissonRectangleBubbleCorrection M D R f gN uh i
  let W := poissonRectangleBubbleCorrection M D R g gN uh i
  let v := U - W
  let z : H[T.cell] := v
  let r := poissonRectangleCellResidual M (f - g) i
  let m := poissonRectangleResidualMean M (f - g) i
  have hshape := poissonRectangleBubbleRep_volume_bound T A v m
  have hcoef := hc T A v
  have hmean : T.width * T.height * |m| ≤ T.size * ‖r‖ :=
    poissonRectangle_mean_area_le T r
  have he : gradNorm z ^ 2 =
      ∫ x in (T.cell : Set V), m * poissonRectangleBubbleRep T A v x := by
    rw [← Elliptic.dirichletForm_self_eq_gradNorm_sq]
    change Elliptic.dirichletForm T.cell ((U : H[T.cell]) - W) z = _
    rw [map_sub, sub_apply]
    have hup := (existsUnique_poissonRectangleBubbleCorrection M R D f uh i gN).exists.choose_spec v
    have hwp := (existsUnique_poissonRectangleBubbleCorrection M R D g uh i gN).exists.choose_spec v
    change Elliptic.dirichletForm T.cell (U : H[T.cell]) z = _ at hup
    change Elliptic.dirichletForm T.cell (W : H[T.cell]) z = _ at hwp
    rw [hup, hwp]
    exact poissonRectangleBubbleLoad_sub_source M R D f g gN uh i v
  let bound := 5 * C * Real.sqrt T.aspect * T.size * ‖r‖
  have hs : 0 ≤ T.size := T.width_pos.le.trans (le_max_left _ _)
  have hb : 0 ≤ bound := by dsimp only [bound]; positivity
  have hg : gradNorm z ≤ bound := by
    by_cases hn : gradNorm z = 0
    · rw [hn]
      exact hb
    have hp : 0 < gradNorm z := lt_of_le_of_ne (gradNorm_nonneg _) (fun h => hn h.symm)
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      gradNorm z * gradNorm z = |∫ x in (T.cell : Set V),
        m * poissonRectangleBubbleRep T A v x| := by
        rw [← he, abs_of_nonneg (sq_nonneg _), pow_two]
      _ ≤ 5 * (T.width * T.height * |m|) * ‖(poissonRectangleBubbleCoordinates T A).symm v‖ := by
        simpa only [mul_assoc] using hshape
      _ ≤ 5 * (T.size * ‖r‖) * (C * Real.sqrt T.aspect * gradNorm z) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hmean (by norm_num)) hcoef (norm_nonneg _)
          (by positivity)
      _ = _ := by dsimp only [bound]; ring
  change |gradNorm (U : H[T.cell]) - gradNorm (W : H[T.cell])| ≤ bound
  have hz : grad z = grad (U : H[T.cell]) - grad (W : H[T.cell]) := by
    ext1 j
    exact (weakDerivL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 T.cell volume
      (MultiIndexLE.single j)).map_sub (U : H[T.cell]) (W : H[T.cell])
  exact (abs_norm_sub_norm_le (grad (U : H[T.cell])) (grad (W : H[T.cell]))).trans
    (by rwa [← hz])

end SourcePerturbation

end
end ElmanSilvesterWathen.Chapter01
