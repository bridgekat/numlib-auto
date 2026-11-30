/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleEdgeResidual

/-!
# Elman, Silvester and Wathen, Chapter 1: Residual moments recovered by the rectangular bubble correction

The center test gives (1.109). Subtracting a multiple of the center test from a midpoint side test
isolates its weighted arclength moment in (1.110). This moment measures one scalar per side. This
material accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)

/-- The coordinate unit vector represents the corresponding center or side bubble. -/
theorem poissonRectangleBubbleRep_of_single (T : PoissonRectangle)
    (A : Finset (Fin 4)) (a : Option ↥A) :
    poissonRectangleBubbleRep T A ((poissonRectangleBubbleCoordinates T A) (Pi.single a 1)) =
      poissonRectangleBubble T (a.map Subtype.val) := by
  classical
  funext x
  unfold poissonRectangleBubbleRep
  rw [LinearEquiv.symm_apply_apply]
  unfold poissonRectangleBubbleCombination
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, one_mul]
    rfl
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))

local notation "ΓN" => frontier (Ω : Set V) \ M.essentialSides D

/-- A bubble whose index differs from the side midpoint has zero moment on that side. -/
theorem poissonRectangleBubble_sideMoment_eq_zero (T : PoissonRectangle)
    (r : V → ℝ) (a : Option (Fin 4)) (b : Fin 4) (h : a ≠ some b) :
    (∫ x, r x * poissonRectangleBubble T a x ∂edgeMeasure
      (T.vertex (PoissonRectangle.edgeStart b)) (T.vertex (PoissonRectangle.edgeEnd b))) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_mem_segment (T.vertex (PoissonRectangle.edgeStart b))
    (T.vertex (PoissonRectangle.edgeEnd b))] with x hx
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨s, _, rfl⟩ := hx
  rw [poissonRectangleBubble_on_side, ite_eq_right h, mul_zero]
  rfl

/-- **Equation (1.109)** of [elman2014finite]. The center test in the
physical correction equation recovers the scaled projected volume residual. -/
theorem poissonRectangleBubbleEstimator_controls_volume
    (f : Lp ℝ 2 μ[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (i : I) :
    (M.cells i).size * Real.sqrt ((M.cells i).width * (M.cells i).height) *
        |poissonRectangleResidualMean M f i| ≤
      (9 / 4 * Real.sqrt (256 / 45)) * (M.cells i).aspect *
        poissonBubbleEstimator M D R f gN uh i := by
  classical
  let T := M.cells i
  let A := poissonRectangleActiveBubbleSides D i
  let v := (poissonRectangleBubbleCoordinates T A) (Pi.single none 1)
  have hrep : poissonRectangleBubbleRep T A v = poissonRectangleBubble T none :=
    poissonRectangleBubbleRep_of_single T A none
  have hv := (fn_poissonRectangleBubbleRep T A v).trans (Filter.EventuallyEq.of_eq hrep)
  change _ ≤ _ * _ * gradNorm (poissonRectangleBubbleCorrection M D R f gN uh i : H[T.cell])
  apply poissonRectangle_center_residual_le T _ (v : H[T.cell]) _ hv
  have h := poissonRectangleBubbleCorrection_spec M R D f uh i gN v
  change _ = (∫ x, poissonRectangleResidualMean M f i * poissonRectangleBubbleRep T A v x
    ∂μ[T.cell]) - _ at h
  rw [hrep, integral_const_mul] at h
  have hs (a : Fin 4) :
      (∫ x, poissonRectangleEdgeResidual M R (M.essentialSides D) gN uh (i, a) x *
        poissonRectangleBubble T none x ∂poissonRectangleSideMeasure M (i, a)) = 0 := by
    exact poissonRectangleBubble_sideMoment_eq_zero T _ none a (by simp)
  exact h.trans (by simp only [hs, Finset.sum_const_zero, sub_zero])

/-- The local midpoint correction controls the weighted residual moment on
each active side. The test has that side's midpoint trace and zero cell mean. -/
theorem poissonRectangleBubbleEstimator_controls_edgeMoment [Fintype I]
    (f : Lp ℝ 2 μ[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (i : I) (a : Fin 4) (ha : a ∈ poissonRectangleActiveBubbleSides D i) :
    |poissonRectangleEdgeMoment M R D gN uh (i, a)| ≤
      3 * Real.sqrt (M.cells i).aspect * poissonBubbleEstimator M D R f gN uh i := by
  classical
  let T := M.cells i
  let A := poissonRectangleActiveBubbleSides D i
  let Q := poissonRectangleBubbleSpace T A
  let v : Q := (poissonRectangleBubbleCoordinates T A) (Pi.single (some ⟨a, ha⟩) 1)
  let c : Q := (poissonRectangleBubbleCoordinates T A) (Pi.single none 1)
  let e : Q := poissonRectangleBubbleCorrection M D R f gN uh i
  let R₀ := poissonRectangleResidualMean M f i
  let B := Elliptic.dirichletForm T.cell
  have hv : poissonRectangleBubbleRep T A v = poissonRectangleBubble T (some a) :=
    poissonRectangleBubbleRep_of_single T A (some ⟨a, ha⟩)
  have hc : poissonRectangleBubbleRep T A c = poissonRectangleBubble T none :=
    poissonRectangleBubbleRep_of_single T A none
  have htest := poissonRectangle_meanZeroEdgeBubble T a (v : H[T.cell]) (c : H[T.cell])
    ((fn_poissonRectangleBubbleRep T A v).trans (Filter.EventuallyEq.of_eq hv))
    ((fn_poissonRectangleBubbleRep T A c).trans (Filter.EventuallyEq.of_eq hc))
  have hv_row := poissonRectangleBubbleCorrection_spec M R D f uh i gN v
  have hc_row := poissonRectangleBubbleCorrection_spec M R D f uh i gN c
  change B (e : H[T.cell]) (v : H[T.cell]) =
    (∫ x, R₀ * poissonRectangleBubbleRep T A v x ∂μ[T.cell]) - _ at hv_row
  change B (e : H[T.cell]) (c : H[T.cell]) =
    (∫ x, R₀ * poissonRectangleBubbleRep T A c x ∂μ[T.cell]) - _ at hc_row
  rw [hv, integral_const_mul, poissonRectangleEdgeBubble_integral] at hv_row
  rw [hc, integral_const_mul, poissonRectangleBubble_center_integral] at hc_row
  have hrow (b : Fin 4) (j : Option (Fin 4)) (hj : j ≠ some b) :
      (∫ x, poissonRectangleEdgeResidual M R (M.essentialSides D) gN uh (i, b) x *
        poissonRectangleBubble T j x ∂poissonRectangleSideMeasure M (i, b)) = 0 :=
    poissonRectangleBubble_sideMoment_eq_zero T _ j b hj
  rw [Finset.sum_eq_single a] at hv_row
  · have hcenter (b : Fin 4) := hrow b none (by simp)
    simp only [hcenter, Finset.sum_const_zero, sub_zero] at hc_row
    have hrecovery : B (e : H[T.cell]) ((v : H[T.cell]) - (1 / 4 : ℝ) • (c : H[T.cell])) =
        -poissonRectangleEdgeMoment M R D gN uh (i, a) := by
      rw [map_sub, map_smul, hv_row, hc_row, poissonRectangleEdgeMoment, smul_eq_mul]
      ring
    rw [← abs_neg (poissonRectangleEdgeMoment M R D gN uh (i, a)), ← hrecovery]
    refine (Elliptic.abs_dirichletForm_le T.cell _ _).trans ?_
    rw [mul_comm (3 * Real.sqrt T.aspect)]
    exact mul_le_mul_of_nonneg_left htest.2 (gradNorm_nonneg _)
  · intro b _ hb
    exact hrow _ _ (fun heq => hb (Option.some.inj heq).symm)
  · simp

end
end ElmanSilvesterWathen.Chapter01
