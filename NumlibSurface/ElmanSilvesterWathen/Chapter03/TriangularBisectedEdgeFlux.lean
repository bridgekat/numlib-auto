/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.FiniteElement.Interpolation.BoundaryInterpolation
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularCellFlux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Elman, Silvester and Wathen, Chapter 3: Physical flux on a bisected triangular edge

A fine continuous affine interpolant integrates to the composite trapezoid rule on the two halves of
a coarse edge. The coarse continuous quadratic interpolant integrates to Simpson's rule on the same
physical segment. This material accompanies Chapter 3 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open intervalIntegral

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V}

/-- The two ordered half-edges of a segment occur as sides of the fine mesh. -/
structure StokesTriangleBisectedSide (F : Triangulation D) (A B : V) where
  left : F.elems
  right : F.elems
  leftStart : Fin 3
  leftEnd : Fin 3
  rightStart : Fin 3
  rightEnd : Fin 3
  left_start_eq : left.val leftStart = A
  left_end_eq : left.val leftEnd = midpoint ℝ A B
  right_start_eq : right.val rightStart = midpoint ℝ A B
  right_end_eq : right.val rightEnd = B

namespace StokesTriangleBisectedSide

variable {F : Triangulation D} {A B : V}

private theorem segment_subset_closure (e : StokesTriangleBisectedSide F A B) :
    segment ℝ A B ⊆ closure (D : Set V) := by
  intro x hx
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  by_cases h : t ≤ 1 / 2
  · apply F.segment_subset_closure e.left e.leftStart e.leftEnd
    rw [e.left_start_eq, e.left_end_eq, segment_eq_image_lineMap]
    refine ⟨2 * t, ⟨by linarith only [ht.1], by linarith only [h]⟩, ?_⟩
    simp only [lineMap_eq, midpoint_eq_smul_add, invOf_eq_inv]
    module
  · apply F.segment_subset_closure e.right e.rightStart e.rightEnd
    rw [e.right_start_eq, e.right_end_eq, segment_eq_image_lineMap]
    refine ⟨2 * t - 1, ⟨by linarith only [le_of_not_ge h], by linarith only [ht.2]⟩, ?_⟩
    simp only [lineMap_eq, midpoint_eq_smul_add, invOf_eq_inv]
    module

private theorem integral_affine (a b s t : ℝ) :
    (∫ r in s..t, a + b * r) = (t - s) * a + b * ((t ^ 2 - s ^ 2) / 2) := by
  have hi : IntervalIntegrable (fun r : ℝ => b * r) volume s t :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]

/-- The physical arclength integral of a conforming fine linear interpolant
on a bisected edge uses the two end values and twice the midpoint value. -/
theorem integral_linear (e : StokesTriangleBisectedSide F A B) (g : V → ℝ) :
    (∫ x, F.globalInterp referenceTriangleVertex baryCoord g x ∂edgeMeasure A B) =
      ‖B - A‖ * ((g A + 2 * g (midpoint ℝ A B) + g B) / 4) := by
  let f := F.globalInterp referenceTriangleVertex baryCoord g
  let h : ℝ → ℝ := fun t => f (AffineMap.lineMap A B t)
  let M := midpoint ℝ A B
  have hf : ContinuousOn f (segment ℝ A B) :=
    (F.continuousOn_globalInterp _ _ F.isConformingElement_linear
      (fun j => (contDiff_baryCoord j).continuous) g).mono e.segment_subset_closure
  have hh : ContinuousOn h (Icc (0 : ℝ) 1) :=
    hf.comp (continuous_lineMap A B).continuousOn (by
      intro t ht
      rw [segment_eq_image_lineMap]
      exact ⟨t, ht, rfl⟩)
  have hl : IntervalIntegrable h volume 0 (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact hh.mono (Icc_subset_Icc le_rfl (by norm_num))
  have hr : IntervalIntegrable h volume (1 / 2) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact hh.mono (Icc_subset_Icc (by norm_num) le_rfl)
  have hm : M = AffineMap.lineMap A B (1 / 2 : ℝ) := by simp [M, midpoint, one_div]
  have hlineL : ∀ t ∈ Icc (0 : ℝ) (1 / 2), h t = g A + (2 * (g M - g A)) * t := by
    intro t ht
    change F.globalInterp referenceTriangleVertex baryCoord g (AffineMap.lineMap A B t) = _
    rw [F.globalInterp_linear_lineMap (by norm_num : (0 : ℝ) < 1 / 2) e.left
      e.leftStart e.leftEnd (by rw [e.left_start_eq, AffineMap.lineMap_apply_zero])
      (e.left_end_eq.trans hm) g ht, e.left_start_eq, e.left_end_eq]
    dsimp only [M]
    ring
  have hlineR : ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      h t = (2 * g M - g B) + (2 * (g B - g M)) * t := by
    intro t ht
    change F.globalInterp referenceTriangleVertex baryCoord g (AffineMap.lineMap A B t) = _
    rw [F.globalInterp_linear_lineMap (by norm_num : (1 / 2 : ℝ) < 1) e.right
      e.rightStart e.rightEnd (e.right_start_eq.trans hm)
      (by rw [e.right_end_eq, AffineMap.lineMap_apply_one]) g ht,
      e.right_start_eq, e.right_end_eq]
    dsimp only [M]
    ring
  change (∫ x, f x ∂edgeMeasure A B) = _
  rw [integral_edgeMeasure hf]
  change ‖B - A‖ * (∫ t in (0 : ℝ)..1, h t) = _
  rw [← integral_add_adjacent_intervals hl hr]
  congr 1
  rw [integral_congr (fun t ht => hlineL t (by simpa using ht)),
    integral_congr (fun t ht => hlineR t (by
      rwa [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht)),
    integral_affine, integral_affine]
  dsimp only [M]
  ring

end StokesTriangleBisectedSide

private theorem integral_quadratic_unit (a b c : ℝ) :
    (∫ r in (0 : ℝ)..1, a + b * r + c * r ^ 2) = a + b / 2 + c / 3 := by
  have ha : IntervalIntegrable (fun r : ℝ => a + b * r) volume 0 1 :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun r : ℝ => c * r ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ha hb, StokesTriangleBisectedSide.integral_affine,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

private theorem continuousOn_quadratic_interp (C : Triangulation D) (g : V → ℝ) :
    ContinuousOn (C.globalInterp (conformingTriangleP2 C).node (conformingTriangleP2 C).shape g)
      (closure (D : Set V)) := by
  let E := conformingTriangleP2 C
  apply C.continuousOn_globalInterp _ _ E.conforming _ g
  intro j
  obtain ⟨q, _, hq⟩ := E.polynomial j
  have he : E.shape j = fun x => MvPolynomial.eval (fun l => x l) q := funext hq
  rw [he]
  exact (MvPolynomial.continuous_eval q).comp (PiLp.continuous_ofLp 2 _)

/-- The physical arclength integral of a conforming quadratic interpolant
on a whole triangle side is the Simpson combination of its three nodes. -/
theorem stokesTriangleSide_integral_quadratic (C : Triangulation D)
    (K : C.elems) {a b : Fin 3} (hab : a ≠ b) (g : V → ℝ) :
    let A := K.val a
    let B := K.val b
    (∫ x, C.globalInterp (conformingTriangleP2 C).node (conformingTriangleP2 C).shape g x
      ∂edgeMeasure A B) =
      ‖B - A‖ * ((g A + 4 * g (midpoint ℝ A B) + g B) / 6) := by
  let A := K.val a
  let B := K.val b
  let M := midpoint ℝ A B
  let E := conformingTriangleP2 C
  let f := C.globalInterp E.node E.shape g
  have hf : ContinuousOn f (segment ℝ A B) :=
    (continuousOn_quadratic_interp C g).mono (C.segment_subset_closure K a b)
  change (∫ x, f x ∂edgeMeasure A B) = _
  rw [integral_edgeMeasure hf]
  congr 1
  have he (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      f (AffineMap.lineMap A B t) = g A + (-3 * g A - g B + 4 * g M) * t +
        (2 * g A + 2 * g B - 4 * g M) * t ^ 2 := by
    have hmem : AffineMap.lineMap A B t ∈ C.closedK K := by
      apply C.segment_subset_closedK K a b
      rw [segment_eq_image_lineMap]
      exact ⟨t, by simpa using ht, rfl⟩
    rw [show f (AffineMap.lineMap A B t) =
      C.localInterp E.node E.shape K g (AffineMap.lineMap A B t) from
        C.globalInterp_eq_of_mem_closedK _ _ E.conforming K g hmem]
    rw [lineMap_eq, triangleP2LocalInterp_on_edge C K g a b hab t]
    change (1 - t) * (2 * (1 - t) - 1) * g A + t * (2 * t - 1) * g B +
      4 * ((1 - t) * t) * g M = _
    ring
  rw [integral_congr he, integral_quadratic_unit]
  dsimp only [M]
  ring

/-- On a bisected side, keeping the endpoint data and replacing the midpoint
datum by $4/3$ of its old value minus one sixth of the sum of the endpoint
values preserves the physical quadratic side integral. -/
theorem StokesTriangleBisectedSide.integral_linear_eq_coarse_quadratic
    {F C : Triangulation D} (K : C.elems) {a b : Fin 3} (hab : a ≠ b)
    (e : StokesTriangleBisectedSide F (K.val a) (K.val b)) (d g : V → ℝ)
    (hA : d (K.val a) = g (K.val a)) (hB : d (K.val b) = g (K.val b))
    (hM : d (midpoint ℝ (K.val a) (K.val b)) =
      (4 / 3) * g (midpoint ℝ (K.val a) (K.val b)) - (g (K.val a) + g (K.val b)) / 6) :
    (∫ x, F.globalInterp referenceTriangleVertex baryCoord d x
      ∂edgeMeasure (K.val a) (K.val b)) =
      ∫ x, C.globalInterp (conformingTriangleP2 C).node (conformingTriangleP2 C).shape g x
        ∂edgeMeasure (K.val a) (K.val b) := by
  rw [e.integral_linear, stokesTriangleSide_integral_quadratic C K hab g, hA, hB, hM]
  ring

/-- The conforming vector piecewise affine velocity with zero exterior trace. -/
def stokesTriangleP1Velocity (F : Triangulation D) : Submodule ℝ (StokesVelocity D) :=
  (Submodule.pi univ fun _ : Fin 2 =>
    (F.polySpaceZero 2 1).map (SobolevEuclideanZero 2 1 2 D).subtype).comap
      (WithLp.linearEquiv 2 ℝ (Fin 2 → SobolevEuclidean 2 1 2 D)).toLinearMap

/-- Vanishing exterior nodal data give a homogeneous conforming affine
velocity whose physical representative is the global interpolant. -/
theorem exists_stokesTriangleP1Velocity_of_data (F : Triangulation D)
    (hfront : F.FrontierSubsetEdges) (d : Fin 2 → V → ℝ)
    (hd : ∀ i, EqOn (d i) 0 (frontier (D : Set V))) :
    ∃ w : stokesTriangleP1Velocity F, ∀ i,
      fn (w.val i) =ᵐ[volume.restrict (D : Set V)]
        F.globalInterp referenceTriangleVertex baryCoord (d i) := by
  let E := conformingTriangleP1 F
  have h (i : Fin 2) : ∃ v ∈ F.polySpaceZero 2 1,
      fn (v : SobolevEuclidean 2 1 2 D) =ᵐ[volume.restrict (D : Set V)]
        F.globalInterp referenceTriangleVertex baryCoord (d i) :=
    F.exists_mem_polySpaceZero_globalInterp 2 ENNReal.ofNat_ne_top E.conforming
      (fun j => (contDiff_baryCoord j).continuous) poissonP1_isEdgeUnisolvent E.polynomial
      hfront (hd i)
  choose v hv hrep using h
  let w : StokesVelocity D := WithLp.toLp 2 fun i => (v i).val
  have hw : w ∈ stokesTriangleP1Velocity F := by
    change (fun i => (v i).val) ∈ Submodule.pi univ _
    exact Submodule.mem_pi.mpr (fun i _ => ⟨v i, hv i, rfl⟩)
  exact ⟨⟨w, hw⟩, hrep⟩

private theorem incidenceMean_eq_edgeIntegral (C : Triangulation D) (K : C.elems)
    (a : Fin 3) (u : SobolevEuclidean 2 1 2 D) {f : V → ℝ}
    (h : fn u =ᵐ[volume.restrict (D : Set V)] f) (hf : ContinuousOn f (closure (D : Set V))) :
    poissonTriangleIncidenceMean C K a u =
      (∫ x, f x ∂poissonTriangleIncidenceMeasure C K a) /
        poissonTriangleIncidenceLength C K a := by
  rw [poissonTriangleIncidenceMean]
  congr 1
  apply MeasureTheory.integral_congr_ae
  exact (poissonTriangleIncidenceTraceL_ae_eq C K a u).trans
    ((C.elemTraceL_ae_eq_of_continuousOn ENNReal.ofNat_ne_top K u h hf).filter_mono
      (ae_mono (edgeMeasure_le_triangleBoundaryMeasure K.val a)))

/-- The corrected nodal data match the actual weak normal flux of a
quadratic velocity on the bisected coarse side. -/
theorem StokesTriangleBisectedSide.incidenceFlux_eq
    {F C : Triangulation D} (K : C.elems) (a : Fin 3)
    (e : StokesTriangleBisectedSide F (K.val a) (K.val (a + 1)))
    (u w : StokesVelocity D) (d g : Fin 2 → V → ℝ)
    (hu : ∀ i, fn (u i) =ᵐ[volume.restrict (D : Set V)]
      C.globalInterp (conformingTriangleP2 C).node (conformingTriangleP2 C).shape (g i))
    (hw : ∀ i, fn (w i) =ᵐ[volume.restrict (D : Set V)]
      F.globalInterp referenceTriangleVertex baryCoord (d i))
    (hA : ∀ i, d i (K.val a) = g i (K.val a))
    (hB : ∀ i, d i (K.val (a + 1)) = g i (K.val (a + 1)))
    (hM : ∀ i, d i (midpoint ℝ (K.val a) (K.val (a + 1))) =
      (4 / 3) * g i (midpoint ℝ (K.val a) (K.val (a + 1))) -
        (g i (K.val a) + g i (K.val (a + 1))) / 6) :
    stokesTriangleIncidenceFlux C K a w = stokesTriangleIncidenceFlux C K a u := by
  unfold stokesTriangleIncidenceFlux
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [incidenceMean_eq_edgeIntegral C K a (w i) (hw i)
    (F.continuousOn_globalInterp _ _ F.isConformingElement_linear
      (fun j => (contDiff_baryCoord j).continuous) (d i)),
    incidenceMean_eq_edgeIntegral C K a (u i) (hu i) (continuousOn_quadratic_interp C (g i))]
  rw [e.integral_linear_eq_coarse_quadratic K (fin3_ne_add_one a) (d i) (g i)
    (hA i) (hB i) (hM i)]

end
end ElmanSilvesterWathen.Chapter03
