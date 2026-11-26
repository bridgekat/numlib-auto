/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBubbleRecovery
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBubbleEfficiency
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleSideMomentProjection
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesRectanglePoissonCorrection

/-! # Volume and side moment recovery for rectangular Navier–Stokes corrections -/

namespace ElmanSilvesterWathen.Chapter08

section VolumeRecovery

open Chapter01 Chapter03 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "μ[" T "]" => volume.restrict (T : Set V)
local notation "L²[" T "]" => Lp ℝ 2 μ[T]

/-- The projection onto constant residuals obtained by matching the center bubble moment. -/
def rectangleCenterWeightedMean (T : PoissonRectangle) (r : L²[T.cell]) : ℝ :=
  (∫ x in (T.cell : Set V), r x * poissonRectangleBubble T none x) /
    (∫ x in (T.cell : Set V), poissonRectangleBubble T none x)

private theorem rectangleCell_finite (T : PoissonRectangle) : IsFiniteMeasure μ[T.cell] :=
  isFiniteMeasure_restrict.mpr (Metric.isBounded_closedBall.subset
    (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne

/-- The constant obtained from the center moment, represented in the physical cell space. -/
def rectangleCenterWeightedProjection (T : PoissonRectangle) (r : L²[T.cell]) : L²[T.cell] :=
  letI := rectangleCell_finite T
  Lp.const 2 μ[T.cell] (rectangleCenterWeightedMean T r)

/-- The center-moment projection is almost everywhere its constant value. -/
theorem rectangleCenterWeightedProjection_ae_eq (T : PoissonRectangle) (r : L²[T.cell]) :
    (rectangleCenterWeightedProjection T r : V → ℝ) =ᵐ[μ[T.cell]]
      fun _ => rectangleCenterWeightedMean T r := by
  let : IsFiniteMeasure μ[T.cell] := rectangleCell_finite T
  exact Lp.coeFn_const _ _ _

private theorem rectangleCenterWeightedProjection_norm (T : PoissonRectangle) (r : L²[T.cell]) :
    ‖rectangleCenterWeightedProjection T r‖ =
      Real.sqrt (T.width * T.height) * |rectangleCenterWeightedMean T r| := by
  let : IsFiniteMeasure μ[T.cell] := rectangleCell_finite T
  unfold rectangleCenterWeightedProjection
  rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num), poissonRectangle_measureReal_cell,
    Real.norm_eq_abs, mul_comm]
  norm_num [Real.sqrt_eq_rpow]

private theorem rectangleCenterWeightedMean_mul (T : PoissonRectangle) (r : L²[T.cell]) :
    rectangleCenterWeightedMean T r * (∫ x in (T.cell : Set V), poissonRectangleBubble T none x) =
      ∫ x in (T.cell : Set V), r x * poissonRectangleBubble T none x := by
  unfold rectangleCenterWeightedMean
  apply div_mul_cancel₀
  rw [poissonRectangleBubble_center_integral]
  exact (mul_pos (by norm_num) (mul_pos T.width_pos T.height_pos)).ne'

/-- A bound on the actual center-bubble moment controls the full volume
residual up to its center-moment oscillation. -/
theorem rectangle_volumeResidual_le_of_centerMoment_bound (T : PoissonRectangle)
    (r : L²[T.cell]) (c : H[1,T.cell]) {E : ℝ} (hE : 0 ≤ E)
    (hc : fn c =ᵐ[μ[T.cell]] poissonRectangleBubble T none)
    (hrow : |∫ x in (T.cell : Set V), r x * poissonRectangleBubble T none x| ≤ E * gradNorm c) :
    T.size * ‖r‖ ≤ (9 / 4 * Real.sqrt (256 / 45)) * T.aspect * E +
      T.size * ‖r - rectangleCenterWeightedProjection T r‖ := by
  let m := rectangleCenterWeightedMean T r
  let p := rectangleCenterWeightedProjection T r
  have hs : 0 ≤ T.size := T.width_pos.le.trans (le_max_left _ _)
  have hbound := poissonRectangle_center_residual_le_of_test_bound T c m E hc (by
    simpa only [m, rectangleCenterWeightedMean_mul] using hrow) hE
  have htri : ‖r‖ ≤ ‖p‖ + ‖r - p‖ := by
    simpa only [add_sub_cancel] using norm_add_le p (r - p)
  calc
    _ ≤ T.size * (‖p‖ + ‖r - p‖) := mul_le_mul_of_nonneg_left htri hs
    _ = T.size * Real.sqrt (T.width * T.height) * |m| + T.size * ‖r - p‖ := by
      rw [mul_add, rectangleCenterWeightedProjection_norm, mul_assoc]
    _ ≤ _ := add_le_add hbound le_rfl

/-- The tested local equation bounds the true volume residual with its
center-moment oscillation. -/
theorem rectangle_volumeResidual_le_of_center_test (T : PoissonRectangle) (r : L²[T.cell])
    (e c : H[1,T.cell]) {ν : ℝ} (hν : 0 ≤ ν)
    (hc : fn c =ᵐ[μ[T.cell]] poissonRectangleBubble T none)
    (hrow : ν * Elliptic.dirichletForm T.cell e c =
      ∫ x in (T.cell : Set V), r x * poissonRectangleBubble T none x) :
    T.size * ‖r‖ ≤ (9 / 4 * Real.sqrt (256 / 45)) * T.aspect * (ν * gradNorm e) +
      T.size * ‖r - rectangleCenterWeightedProjection T r‖ := by
  apply rectangle_volumeResidual_le_of_centerMoment_bound T r c
    (mul_nonneg hν (gradNorm_nonneg e)) hc
  rw [← hrow, abs_mul, abs_of_nonneg hν, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Elliptic.abs_dirichletForm_le T.cell e c) hν

variable {D : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh D I)
  (R : PoissonRectangleSideRefinement M) (B : Finset (I × Fin 4))

local notation "C°[" i "]" => PoissonRectangle.cell (M.cells i)
local notation "ΓN" => frontier (D : Set V) \ M.essentialSides B

/-- The chosen local Poisson correction controls its actual momentum volume
residual up to the physical center-moment oscillation. -/
theorem navierStokesRectangle_volumeResidual_le_correction {ν : ℝ} (hν : 0 < ν)
    (f : Fin 2 → L²[D])
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]]) (i : I) (j : Fin 2) :
    let T := M.cells i
    let ri := (navierStokesRectangleCellResiduals M ν f w r i).1 j
    let e := (navierStokesRectangleLocalPoissonCorrection M R B hν f gN w r i j : H[1,T.cell])
    T.size * ‖ri‖ ≤ (9 / 4 * Real.sqrt (256 / 45)) * T.aspect * (ν * gradNorm e) +
      T.size * ‖ri - rectangleCenterWeightedProjection T ri‖ := by
  classical
  intro T ri e
  let A := poissonRectangleActiveBubbleSides B i
  let c := (poissonRectangleBubbleCoordinates T A) (Pi.single none 1)
  have hrep : poissonRectangleBubbleRep T A c = poissonRectangleBubble T none :=
    poissonRectangleBubbleRep_of_single T A none
  have hc := (fn_poissonRectangleBubbleRep T A c).trans (Filter.EventuallyEq.of_eq hrep)
  apply rectangle_volumeResidual_le_of_center_test T ri e (c : H[1,T.cell]) hν.le hc
  have h := navierStokesRectangleLocalPoissonCorrection_spec M R B hν f gN w r i j c
  rw [navierStokesRectangleLocalPoissonLoad_apply M R B ν f gN w r i j c, hrep] at h
  have hs (a : Fin 4) :
      (∫ x, navierStokesRectangleSideResidual M R ν (M.measurableSet_essentialSides B)
        gN w r j (i, a) x * poissonRectangleBubble T none x
        ∂poissonRectangleSideMeasure M (i, a)) = 0 :=
    poissonRectangleBubble_sideMoment_eq_zero T _ none a (by simp)
  simpa only [hs, Finset.sum_const_zero, sub_zero] using h

end
end VolumeRecovery

section SideRecovery

open Chapter01 Chapter03 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," Ω "]" => SobolevEuclidean 2 k 2 Ω
local notation "μ[" T "]" => volume.restrict (T : Set V)
local notation "L²[" T "]" => Lp ℝ 2 μ[T]

set_option synthInstance.maxHeartbeats 120000 in
-- The coefficients use the dependent basis index of the selected bubble space.
private theorem localBubbleRep_sub_smul (T : PoissonRectangle) (A : Finset (Fin 4))
    (v c : poissonRectangleBubbleSpace T A) (a : ℝ) (x : V) :
    poissonRectangleBubbleRep T A (v - a • c) x =
      poissonRectangleBubbleRep T A v x - a * poissonRectangleBubbleRep T A c x := by
  simp only [poissonRectangleBubbleRep, map_sub, map_smul, poissonRectangleBubbleCombination,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, Finset.mul_sum]

private theorem rectangleVolume_test_bound_of_mean_zero
    (T : PoissonRectangle) (r : L²[T.cell]) (b : H[1,T.cell])
    (hb : (∫ x in (T.cell : Set V), fn b x) = 0) :
    |∫ x in (T.cell : Set V), r x * fn b x| ≤
      ‖r - rectangleCenterWeightedProjection T r‖ * ‖weakDeriv b 0‖ := by
  let j := weakDeriv b 0
  let c := rectangleCenterWeightedProjection T r
  have hc' : (c : V → ℝ) =ᵐ[μ[T.cell]] fun _ => rectangleCenterWeightedMean T r :=
    rectangleCenterWeightedProjection_ae_eq T r
  have hc : ⟪c, j⟫_ℝ = 0 := by
    rw [L2.inner_eq_integral_mul]
    calc
      _ = ∫ x in (T.cell : Set V), rectangleCenterWeightedMean T r * fn b x :=
        integral_congr_ae (hc'.mono fun x hx => congrArg (· * fn b x) hx)
      _ = 0 := by rw [integral_const_mul, hb, mul_zero]
  have he : (∫ x in (T.cell : Set V), r x * fn b x) = ⟪r - c, j⟫_ℝ := by
    rw [inner_sub_left, hc, sub_zero]
    exact (L2.inner_eq_integral_mul _ _).symm
  rw [he]
  exact abs_real_inner_le_norm _ _

variable {D : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh D I)
  (R : PoissonRectangleSideRefinement M) (B : Finset (I × Fin 4))

local notation "C°[" i "]" => PoissonRectangle.cell (M.cells i)
local notation "ΓN" => frontier (D : Set V) \ M.essentialSides B

set_option maxHeartbeats 4000000 in
-- The fitted rectangle and the local correction have dependent measure and velocity types.
/-- Testing with a midpoint bubble minus one quarter of the center bubble
recovers the side moment. The volume defect enters only through the
center-moment oscillation, because the test has zero volume mean. -/
theorem navierStokesRectangle_sideMoment_le_correction
    {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ (T : PoissonRectangle) (v : H[1,T.cell]),
      (∫ x in (T.cell : Set V), fn v x) = 0 →
        ‖weakDeriv v 0‖ ≤ C * T.size * gradNorm v)
    {ν : ℝ} (hν : 0 < ν) (f : Fin 2 → L²[D])
    (gN : StokesBoundaryValues (M.triangulation.boundaryMeasure.restrict ΓN))
    (w : ∀ i, Fin 2 → H[2,C°[i]]) (r : ∀ i, H[1,C°[i]]) (i : I) (j : Fin 2)
    (a : Fin 4) (ha : a ∈ poissonRectangleActiveBubbleSides B i) :
    let T := M.cells i
    let ri := (navierStokesRectangleCellResiduals M ν f w r i).1 j
    let s := navierStokesRectangleSideResidual M R ν (M.measurableSet_essentialSides B)
      gN w r j (i, a)
    let e := (navierStokesRectangleLocalPoissonCorrection M R B hν f gN w r i j : H[1,T.cell])
    |rectangleMidpointResidualMoment T a s| ≤
      3 * Real.sqrt T.aspect *
        (ν * gradNorm e + C * T.size * ‖ri - rectangleCenterWeightedProjection T ri‖) := by
  classical
  intro T ri s e
  let A := poissonRectangleActiveBubbleSides B i
  let Q := poissonRectangleBubbleSpace T A
  let v : Q := (poissonRectangleBubbleCoordinates T A) (Pi.single (some ⟨a, ha⟩) 1)
  let c : Q := (poissonRectangleBubbleCoordinates T A) (Pi.single none 1)
  let z : Q := v - (1 / 4 : ℝ) • c
  let b : H[1,T.cell] := z
  have hrepV : poissonRectangleBubbleRep T A v = poissonRectangleBubble T (some a) :=
    poissonRectangleBubbleRep_of_single T A (some ⟨a, ha⟩)
  have hrepC : poissonRectangleBubbleRep T A c = poissonRectangleBubble T none :=
    poissonRectangleBubbleRep_of_single T A none
  have hrep (x : V) : poissonRectangleBubbleRep T A z x =
      poissonRectangleBubble T (some a) x - (1 / 4 : ℝ) * poissonRectangleBubble T none x := by
    rw [show z = v - (1 / 4 : ℝ) • c from rfl, localBubbleRep_sub_smul, hrepV, hrepC]
  have hz := poissonRectangle_meanZeroEdgeBubble T a (v : H[1,T.cell]) (c : H[1,T.cell])
    ((fn_poissonRectangleBubbleRep T A v).trans (Filter.EventuallyEq.of_eq hrepV))
    ((fn_poissonRectangleBubbleRep T A c).trans (Filter.EventuallyEq.of_eq hrepC))
  have hmean : (∫ x in (T.cell : Set V), fn b x) = 0 := hz.1
  have hgrad : gradNorm b ≤ 3 * Real.sqrt T.aspect := hz.2
  let S (k : Fin 4) := navierStokesRectangleSideResidual M R ν
    (M.measurableSet_essentialSides B) gN w r j (i, k)
  let E (k : Fin 4) :=
    ∫ x, S k x * poissonRectangleBubbleRep T A z x ∂poissonRectangleSideMeasure M (i, k)
  have hside (k : Fin 4) : E k = if k = a then rectangleMidpointResidualMoment T a s else 0 := by
    by_cases hk : k = a
    · subst k
      rw [ite_eq_left rfl]
      apply integral_congr_ae
      filter_upwards [ae_mem_segment (T.vertex (PoissonRectangle.edgeStart a))
        (T.vertex (PoissonRectangle.edgeEnd a))] with x hx
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨t, _, rfl⟩ := hx
      change s _ * poissonRectangleBubbleRep T A z _ = s _ * poissonRectangleBubble T (some a) _
      rw [hrep, poissonRectangleBubble_on_side T none a t]
      simp
    · rw [ite_eq_right hk]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_mem_segment (T.vertex (PoissonRectangle.edgeStart k))
        (T.vertex (PoissonRectangle.edgeEnd k))] with x hx
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨t, _, rfl⟩ := hx
      change S k _ * poissonRectangleBubbleRep T A z _ = 0
      rw [hrep, poissonRectangleBubble_on_side T none k t,
        poissonRectangleBubble_on_side T (some a) k t]
      simp [Ne.symm hk]
  have hE : (∑ k, E k) = rectangleMidpointResidualMoment T a s := by
    simp only [hside, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h := navierStokesRectangleLocalPoissonCorrection_spec M R B hν f gN w r i j z
  rw [navierStokesRectangleLocalPoissonLoad_apply M R B ν f gN w r i j z] at h
  change ν * Elliptic.dirichletForm T.cell e b =
    (∫ x in (T.cell : Set V), ri x * poissonRectangleBubbleRep T A z x) - (∑ k, E k) at h
  rw [hE, ← integral_congr_ae
    ((fn_poissonRectangleBubbleRep T A z).mono (fun x hx => congrArg (ri x * ·) hx))] at h
  have hv := rectangleVolume_test_bound_of_mean_zero T ri b hmean
  have hV : |∫ x in (T.cell : Set V), ri x * fn b x| ≤
      C * T.size * ‖ri - rectangleCenterWeightedProjection T ri‖ * gradNorm b := by
    refine hv.trans ?_
    calc
      _ ≤ ‖ri - rectangleCenterWeightedProjection T ri‖ * (C * T.size * gradNorm b) :=
        mul_le_mul_of_nonneg_left (hP T b hmean) (norm_nonneg _)
      _ = _ := by ring
  have hd : |ν * Elliptic.dirichletForm T.cell e b| ≤ ν * gradNorm e * gradNorm b := by
    rw [abs_mul, abs_of_pos hν, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Elliptic.abs_dirichletForm_le T.cell e b) hν.le
  have heq : rectangleMidpointResidualMoment T a s =
      (∫ x in (T.cell : Set V), ri x * fn b x) - ν * Elliptic.dirichletForm T.cell e b := by
    linarith only [h]
  rw [heq]
  apply (abs_sub _ _).trans
  calc
    _ ≤ C * T.size * ‖ri - rectangleCenterWeightedProjection T ri‖ * gradNorm b +
        ν * gradNorm e * gradNorm b := add_le_add hV hd
    _ = (ν * gradNorm e + C * T.size * ‖ri - rectangleCenterWeightedProjection T ri‖) *
        gradNorm b := by ring
    _ ≤ (ν * gradNorm e + C * T.size * ‖ri - rectangleCenterWeightedProjection T ri‖) *
        (3 * Real.sqrt T.aspect) := by
      apply mul_le_mul_of_nonneg_left hgrad
      have hs : 0 ≤ T.size := T.width_pos.le.trans (le_max_left _ _)
      have hg := gradNorm_nonneg e
      positivity
    _ = _ := mul_comm _ _

end
end SideRecovery

end ElmanSilvesterWathen.Chapter08
