/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleSideTraceBounds
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesRectanglePoissonRecovery

/-! # Solved rectangular Stokes bubble corrections with full momentum loads -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))
  (r : ∀ i, StokesPressure (M.cells i).cell)
  (s : ∀ e, Lp ℝ 2 (poissonRectangleSideMeasure M e))

local notation "T[" i "]" => M.cells i
local notation "λ[" e "]" => poissonRectangleSideMeasure M e
local notation "A[" i "]" => poissonRectangleActiveBubbleSides D i
local notation "Q[" i "]" => poissonRectangleBubbleSpace T[i] A[i]

private def momentumLoad (i : I) : H[T[i].cell] →L[ℝ] ℝ :=
  Elliptic.load T[i].cell (r i) -
    ∑ a : Fin 4, (innerSL ℝ (s (i, a))).comp (poissonRectangleCellSideTraceL M R (i, a))

private theorem existsUnique_momentumCorrection (i : I) :
    ∃! z : Q[i], ∀ v : Q[i],
      Elliptic.dirichletForm T[i].cell (z : H[T[i].cell]) (v : H[T[i].cell]) =
        momentumLoad M R r s i v :=
  let ⟨_c, hc, hform⟩ := poissonRectangleBubbleSpace_coercive T[i] A[i]
  ((Elliptic.dirichletForm T[i].cell).restrict Q[i]).laxMilgram
    ((momentumLoad M R r s i).comp Q[i].subtypeL) hc hform

/-- The unique local correction on the actual center and active side bubbles.
The volume load is paired in full with the physical cell tests. -/
def stokesRectangleMomentumCorrection (i : I) : Q[i] :=
  (existsUnique_momentumCorrection M R D r s i).exists.choose

/-- The physical weak equation for the solved rectangular correction. -/
theorem stokesRectangleMomentumCorrection_spec (i : I) (v : Q[i]) :
    Elliptic.dirichletForm T[i].cell
      (stokesRectangleMomentumCorrection M R D r s i : H[T[i].cell]) (v : H[T[i].cell]) =
      Elliptic.load T[i].cell (r i) v -
        ∑ a : Fin 4, ⟪s (i, a), poissonRectangleCellSideTraceL M R (i, a) v⟫_ℝ := by
  simpa only [stokesRectangleMomentumCorrection, momentumLoad, sub_apply, sum_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    using (existsUnique_momentumCorrection M R D r s i).exists.choose_spec v

private def bubble (i : I) (a : Option ↥A[i]) : Q[i] := by
  classical
  exact poissonRectangleBubbleCoordinates T[i] A[i] (Pi.single a 1)

private theorem bubble_fn (i : I) (a : Option ↥A[i]) :
    fn (bubble M D i a : H[T[i].cell]) =ᵐ[μ[T[i].cell]]
      poissonRectangleBubble T[i] (a.map Subtype.val) := by
  classical
  exact (fn_poissonRectangleBubbleRep T[i] A[i] _).trans
    (Filter.EventuallyEq.of_eq (poissonRectangleBubbleRep_of_single T[i] A[i] a))

private theorem bubble_trace (i : I) (a : Option ↥A[i]) (b : Fin 4) :
    (poissonRectangleCellSideTraceL M R (i, b) (bubble M D i a) : V → ℝ) =ᵐ[λ[(i, b)]]
      poissonRectangleBubble T[i] (a.map Subtype.val) := by
  apply poissonRectangleCellSideTraceL_ae_eq_of_representative M R
  · exact ((referenceTensorShape_contDiff q2Axis _ 1).comp
      (T[i].linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))).continuous
  · exact bubble_fn M D i a

private theorem bubble_stress (i : I) (a : Option ↥A[i]) :
    (∑ b : Fin 4, ⟪s (i, b), poissonRectangleCellSideTraceL M R (i, b)
      (bubble M D i a)⟫_ℝ) =
      a.elim 0 (fun b => rectangleMidpointResidualMoment T[i] b (s (i, b))) := by
  classical
  have hm (b : Fin 4) :
      ⟪s (i, b), poissonRectangleCellSideTraceL M R (i, b) (bubble M D i a)⟫_ℝ =
      ∫ x, s (i, b) x * poissonRectangleBubble T[i] (a.map Subtype.val) x ∂λ[(i, b)] := by
    rw [L2.inner_eq_integral_mul]
    exact integral_congr_ae ((Filter.EventuallyEq.rfl).mul (bubble_trace M R D i a b))
  simp only [hm]
  cases a with
  | none =>
      exact Finset.sum_eq_zero fun b _ =>
        poissonRectangleBubble_sideMoment_eq_zero T[i] (s (i, b)) none b (by simp)
  | some a =>
      rw [Finset.sum_eq_single a.val]
      · rfl
      · intro b _ h
        exact poissonRectangleBubble_sideMoment_eq_zero T[i] (s (i, b)) (some a.val) b
          (fun hb => h (Option.some.inj hb).symm)
      · simp

/-- Testing with the center bubble bounds the full volume residual up to
its center-moment oscillation. -/
theorem stokesRectangleMomentumCorrection_controls_volume (i : I) :
    T[i].size * ‖r i‖ ≤ (9 / 4 * Real.sqrt (256 / 45)) * T[i].aspect *
      gradNorm (stokesRectangleMomentumCorrection M R D r s i : H[T[i].cell]) +
      T[i].size * ‖r i - rectangleCenterWeightedProjection T[i] (r i)‖ := by
  let c := bubble M D i none
  have hc := bubble_fn M D i none
  have h := stokesRectangleMomentumCorrection_spec M R D r s i c
  rw [show c = bubble M D i none from rfl, bubble_stress M R D s, Option.elim, sub_zero,
    Elliptic.load_apply] at h
  rw [← one_mul (gradNorm _)]
  exact rectangle_volumeResidual_le_of_center_test T[i] (r i) _ c zero_le_one hc
    ((one_mul _).trans (h.trans (integral_congr_ae (Filter.EventuallyEq.rfl.mul hc))))

private theorem oscillation_test {T : PoissonRectangle} (f : StokesPressure T.cell)
    (v : H[T.cell]) (hv : (∫ x in (T.cell : Set V), fn v x) = 0) :
    |Elliptic.load T.cell f v| ≤
      ‖f - rectangleCenterWeightedProjection T f‖ * ‖weakDeriv v 0‖ := by
  let p := rectangleCenterWeightedProjection T f
  have hp : ⟪p, weakDeriv v 0⟫_ℝ = 0 := by
    rw [L2.inner_eq_integral_mul]
    calc
      _ = ∫ x in (T.cell : Set V), rectangleCenterWeightedMean T f * fn v x :=
        integral_congr_ae ((rectangleCenterWeightedProjection_ae_eq T f).mul
          Filter.EventuallyEq.rfl)
      _ = 0 := by rw [integral_const_mul, hv, mul_zero]
  have h : Elliptic.load T.cell f v = ⟪f - p, weakDeriv v 0⟫_ℝ := by
    rw [inner_sub_left, hp, sub_zero, Elliptic.load_apply_inner]
  rw [h]
  exact abs_real_inner_le_norm _ _

set_option maxHeartbeats 2400000 in
-- The volume and side moments use different restricted measures.
/-- Subtracting one quarter of the center bubble from the side test
removes the constant part of the volume load from the midpoint row. -/
theorem stokesRectangleMomentumCorrection_controls_midpoint {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ (T : PoissonRectangle) (v : H[T.cell]),
      (∫ x in (T.cell : Set V), fn v x) = 0 →
        ‖weakDeriv v 0‖ ≤ C * T.size * gradNorm v)
    (i : I) (a : Fin 4) (ha : a ∈ A[i]) :
    |rectangleMidpointResidualMoment T[i] a (s (i, a))| ≤
      3 * Real.sqrt T[i].aspect *
        (gradNorm (stokesRectangleMomentumCorrection M R D r s i : H[T[i].cell]) +
          C * (T[i].size * ‖r i - rectangleCenterWeightedProjection T[i] (r i)‖)) := by
  let z : H[T[i].cell] := stokesRectangleMomentumCorrection M R D r s i
  let c := bubble M D i none
  let e := bubble M D i (some ⟨a, ha⟩)
  let v : H[T[i].cell] := (e : H[T[i].cell]) - (1 / 4 : ℝ) • (c : H[T[i].cell])
  have hc := stokesRectangleMomentumCorrection_spec M R D r s i c
  have he := stokesRectangleMomentumCorrection_spec M R D r s i e
  change Elliptic.dirichletForm T[i].cell z (c : H[T[i].cell]) = _ at hc
  change Elliptic.dirichletForm T[i].cell z (e : H[T[i].cell]) = _ at he
  rw [show c = bubble M D i none from rfl, bubble_stress M R D s, Option.elim, sub_zero] at hc
  rw [show e = bubble M D i (some ⟨a, ha⟩) from rfl, bubble_stress M R D s, Option.elim] at he
  have hrow : rectangleMidpointResidualMoment T[i] a (s (i, a)) =
      Elliptic.load T[i].cell (r i) v - Elliptic.dirichletForm T[i].cell z v := by
    simp only [v, map_sub, map_smul, smul_eq_mul]
    linarith only [hc, he]
  obtain ⟨hmean, hgrad⟩ := poissonRectangle_meanZeroEdgeBubble T[i] a
    (e : H[T[i].cell]) (c : H[T[i].cell]) (bubble_fn M D i _) (bubble_fn M D i _)
  let o := T[i].size * ‖r i - rectangleCenterWeightedProjection T[i] (r i)‖
  have hV : |Elliptic.load T[i].cell (r i) v| ≤ C * o * gradNorm v := by
    apply (oscillation_test (r i) v hmean).trans
    calc
      _ ≤ ‖r i - rectangleCenterWeightedProjection T[i] (r i)‖ * (C * T[i].size * gradNorm v) :=
        mul_le_mul_of_nonneg_left (hP _ _ hmean) (norm_nonneg _)
      _ = _ := by dsimp only [o]; ring
  have ho : 0 ≤ o := mul_nonneg (T[i].width_pos.le.trans (le_max_left _ _)) (norm_nonneg _)
  rw [hrow]
  calc
    _ ≤ C * o * gradNorm v + gradNorm z * gradNorm v :=
      (abs_sub _ _).trans (add_le_add hV (Elliptic.abs_dirichletForm_le _ _ _))
    _ = gradNorm v * (gradNorm z + C * o) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hgrad (add_nonneg (gradNorm_nonneg _) (mul_nonneg hC ho))

end

end ElmanSilvesterWathen.Chapter03
