/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedStokesEstimator
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleEdgeBubbleBounds

/-! # Midpoint stress moments of the local Stokes corrections -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)

/-- The physical midpoint or center polynomial is continuous on the closed cell. -/
theorem continuous_stokesEstimatorBubble (T : PoissonRectangle) (a : Option (Fin 4)) :
    Continuous (poissonRectangleBubble T a) :=
  ((referenceTensorShape_contDiff q2Axis _ 1).comp
    (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))).continuous

section Cell

variable (T : PoissonRectangle) {B : BoundaryData T.cell}

local notation "λ[" a "]" => B.σ.restrict (T.edge a)
private abbrev CellStressData (B : BoundaryData T.cell) :=
  ∀ a : Fin 4, Fin 2 → Lp ℝ 2 (B.σ.restrict (T.edge a))

/-- A local stress moment is the edge datum integrated against its midpoint shape. -/
def stokesCellStressMoment (j : CellStressData T B) (a : Fin 4) (k : Fin 2) : ℝ :=
  ∫ x, j a k x * poissonRectangleBubble T (some a) x ∂λ[a]

private theorem ae_mem_cell_edge (a : Fin 4) : ∀ᵐ x ∂λ[a], x ∈ T.edge a := by
  apply ae_restrict_mem
  exact (isCompact_segment _ _).isClosed.measurableSet

private theorem bubbleRep_continuous (A : Finset (Fin 4)) (z : poissonRectangleBubbleSpace T A) :
    Continuous (poissonRectangleBubbleRep T A z) := by
  let c := (poissonRectangleBubbleCoordinates T A).symm z
  change Continuous (fun x => ∑ a : Option ↥A,
    c a * poissonRectangleBubble T (Option.map Subtype.val a) x)
  exact continuous_finsetSum _ fun a _ => continuous_const.mul
    (continuous_stokesEstimatorBubble T (Option.map Subtype.val a))

set_option maxHeartbeats 2500000 in
-- The finite-dimensional correction uses physical Sobolev traces.
/-- The energy of the solved local correction is controlled by the sum
of the absolute weighted moments on its active sides. -/
theorem stokesLocalVelocityCorrection_gradNorm_le_moments
    (A : Finset (Fin 4)) (tr : B.TraceFamily) (j : CellStressData T B)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z : poissonRectangleBubbleSpace T A,
      ‖(poissonRectangleBubbleCoordinates T A).symm z‖ ≤ C * gradNorm (z : H[T.cell]))
    (k : Fin 2) :
    gradNorm (stokesLocalVelocityCorrection T A tr j k : H[T.cell]) ≤
      C * ∑ a ∈ A, |stokesCellStressMoment T j a k| := by
  classical
  let z := stokesLocalVelocityCorrection T A tr j k
  let F := poissonRectangleBubbleRep T A z
  let c := (poissonRectangleBubbleCoordinates T A).symm z
  let m (a : Fin 4) := stokesCellStressMoment T j a k
  let E (a : Fin 4) := ∫ x, j a k x * F x ∂λ[a]
  have hrow := stokesLocalVelocityCorrection_apply T A tr j k z
  change Elliptic.dirichletForm T.cell (z : H[T.cell]) z = _ at hrow
  rw [Elliptic.dirichletForm_self_eq_gradNorm_sq] at hrow
  have htrace (a : Fin 4) :
      poissonBoundaryTrace tr (T.edge a) (z : H[T.cell]) =ᵐ[λ[a]] F :=
    (poissonBoundaryTrace_ae_eq tr (T.edge a) z).trans
      ((tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top z F (fn_poissonRectangleBubbleRep T A z)
        (bubbleRep_continuous T A z).continuousOn).filter_mono (ae_mono Measure.restrict_le_self))
  have henergy : gradNorm (z : H[T.cell]) ^ 2 = -(∑ a, E a) := by
    rw [hrow]
    congr 1
    exact Finset.sum_congr rfl fun a _ => integral_congr_ae (Filter.EventuallyEq.rfl.mul (htrace a))
  have hmoment (a : Fin 4) (ha : a ∈ A) : |E a| ≤ ‖c‖ * |m a| := by
    let i : Option ↥A := some ⟨a, ha⟩
    have hrep : F =ᵐ[λ[a]] fun x => c i * poissonRectangleBubble T (some a) x :=
      (ae_mem_cell_edge T (B := B) a).mono (fun _ hx =>
        poissonRectangleBubbleRep_on_active_side T A z ha hx)
    have h : E a = c i * m a := by
      change E a = c i * ∫ x, j a k x * poissonRectangleBubble T (some a) x ∂λ[a]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hrep] with x hx
      rw [hx]
      ring
    rw [h, abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c i)
      (abs_nonneg _)
  have hzero (a : Fin 4) (ha : a ∉ A) : E a = 0 := by
    apply integral_eq_zero_of_ae
    exact (ae_mem_cell_edge T (B := B) a).mono fun x hx => by
      change j a k x * poissonRectangleBubbleRep T A z x = 0
      rw [poissonRectangleBubbleRep_zero_on_excluded_side T A z ha hx]
      exact mul_zero _
  let g := gradNorm (z : H[T.cell])
  let S := ∑ a ∈ A, |m a|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSq : g ^ 2 ≤ g * (C * S) := calc
    _ = -(∑ a, E a) := henergy
    _ ≤ |∑ a, E a| := neg_le_abs _
    _ ≤ ∑ a, |E a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a ∈ A, |E a| := (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
      rw [hzero a ha, abs_zero]).symm
    _ ≤ ∑ a ∈ A, ‖c‖ * |m a| := Finset.sum_le_sum fun a ha => hmoment a ha
    _ = ‖c‖ * S := (Finset.mul_sum _ _ _).symm
    _ ≤ (C * g) * S := mul_le_mul_of_nonneg_right (hbound z) hS
    _ = _ := by ring
  change g ≤ C * S
  have hg : 0 ≤ g := gradNorm_nonneg _
  rcases hg.eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg hC hS
  · exact le_of_mul_le_mul_left (by simpa only [pow_two] using hSq) hpos

end Cell

variable {Ω : Opens V} {I : Type*} {M : PoissonRectangleQ1Mesh Ω I}
  (R : PoissonRectangleSideRefinement M)
  (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
  (w : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (p : ∀ i, H[(M.cells i).cell])
  (D : Finset (I × Fin 4)) (s : (I × Fin 4) → Fin 2 → V → ℝ)

local notation "λ[" e "]" => poissonRectangleSideMeasure M e

/-- The signed physical stress residual paired with the midpoint bubble in
the arclength measure of a whole side. -/
def stokesRectangleStressMoment (e : I × Fin 4) (k : Fin 2) : ℝ :=
  ∫ x, stokesRectangleSubtractedStressResidual R B tr w p D s e k x *
    poissonRectangleBubble (M.cells e.1) (some e.2) x ∂λ[e]

end

end ElmanSilvesterWathen.Chapter03
