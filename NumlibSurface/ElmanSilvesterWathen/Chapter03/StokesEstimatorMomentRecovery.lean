/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorResidualDual
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBubbleRecovery

/-! # Recovery of Stokes stress moments by the solved bubble correction -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T

variable {Ω : Opens V} {I : Type*} [Fintype I] {M : PoissonRectangleQ1Mesh Ω I}
  (R : PoissonRectangleSideRefinement M)
  (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
  (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell])
  (hσs : ∀ e : I × Fin 4,
    (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)

local notation "S" => poissonRectangleDirichletSides M R
local notation "λ[" e "]" => poissonRectangleSideMeasure M e

/-- The fitted local correction in (3.144), written with the full
exterior Dirichlet selection and zero natural load. -/
def stokesRectangleEnclosedCorrection (i : I) (k : Fin 2) :
    poissonRectangleBubbleSpace (M.cells i) (poissonRectangleActiveBubbleSides S i) :=
  stokesLocalVelocityCorrection (M.cells i) (poissonRectangleActiveBubbleSides S i) (B := B i)
    (tr i) (stokesRectangleLocalStressJump R B tr wT pT S 0 hσs (fun _ _ => MemLp.zero) i) k

set_option maxHeartbeats 4500000 in
-- The local correction and physical side datum use distinct arclength presentations.
/-- A physical midpoint stress moment is bounded by the gradient of the
actual solved local velocity correction. No volume term enters (3.144). -/
theorem stokesRectangleEnclosedCorrection_controls_midpoint (i : I) (a : Fin 4)
    (ha : a ∈ poissonRectangleActiveBubbleSides S i) (k : Fin 2) :
    |∫ x, stokesRectanglePhysicalStress R B tr wT pT hσs (i, a) k x *
      poissonRectangleBubble (M.cells i) (some a) x ∂λ[(i, a)]| ≤
      2 * Real.sqrt (M.cells i).aspect *
        gradNorm
          (stokesRectangleEnclosedCorrection R B tr wT pT hσs i k : H[(M.cells i).cell]) := by
  classical
  let T := M.cells i
  let A := poissonRectangleActiveBubbleSides S i
  let q := poissonRectangleBubbleCoordinates T A (Pi.single (some ⟨a, ha⟩) 1)
  let z := stokesRectangleEnclosedCorrection R B tr wT pT hσs i k
  let φ := poissonRectangleBubble T (some a)
  let J := stokesRectangleLocalStressJump R B tr wT pT S 0 hσs (fun _ _ => MemLp.zero) i
  let s (b : Fin 4) := stokesRectanglePhysicalStress R B tr wT pT hσs (i, b) k
  have hrep : fn (q : H[T.cell]) =ᵐ[volume.restrict (T.cell : Set V)] φ :=
    (fn_poissonRectangleBubbleRep T A q).trans
      (Filter.EventuallyEq.of_eq (poissonRectangleBubbleRep_of_single T A (some ⟨a, ha⟩)))
  have hφ : Continuous φ :=
    ((referenceTensorShape_contDiff q2Axis _ 1).comp
      (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))).continuous
  have hT (b : Fin 4) :
      poissonBoundaryTrace (tr i) (T.edge b) (q : H[T.cell]) =ᵐ[(B i).σ.restrict (T.edge b)] φ :=
    (poissonBoundaryTrace_ae_eq (tr i) (T.edge b) _).trans
      (((tr i).traceL_ae_eq 2 ENNReal.ofNat_ne_top q φ hrep hφ.continuousOn).filter_mono
        (ae_mono Measure.restrict_le_self))
  have hside (b : Fin 4) :
      (∫ x, J b k x * poissonBoundaryTrace (tr i) (T.edge b) (q : H[T.cell]) x
        ∂(B i).σ.restrict (T.edge b)) = ∫ x, s b x * φ x ∂λ[(i, b)] := by
    let F := stokesRectangleSubtractedStressResidual R B tr wT pT S 0 (i, b) k
    have hJ : (J b k : V → ℝ) =ᵐ[(B i).σ.restrict (T.edge b)] F :=
      (stokesRectangleSubtractedStressResidual_memLp R B tr wT pT S 0 hσs
        (fun _ _ => MemLp.zero) (i, b) k).coeFn_toLp
    calc
      _ = ∫ x, F x * φ x ∂(B i).σ.restrict (T.edge b) :=
        integral_congr_ae (hJ.mul (hT b))
      _ = ∫ x, F x * φ x ∂λ[(i, b)] := by rw [hσs (i, b)]
      _ = _ := integral_congr_ae
        ((stokesRectanglePhysicalStress_ae R B tr wT pT hσs (i, b) k).symm.mul
          Filter.EventuallyEq.rfl)
  have hrow := stokesLocalVelocityCorrection_apply T A (tr i) J k q
  change Elliptic.dirichletForm T.cell (z : H[T.cell]) (q : H[T.cell]) = _ at hrow
  simp only [hside] at hrow
  rw [Finset.sum_eq_single a] at hrow
  · change |∫ x, s a x * φ x ∂λ[(i, a)]| ≤ _
    rw [← abs_neg, ← hrow]
    exact (Elliptic.abs_dirichletForm_le T.cell _ _).trans
      ((mul_le_mul_of_nonneg_left (poissonRectangleEdgeBubble_gradNorm_le T a q hrep)
        (gradNorm_nonneg _)).trans_eq (by ring))
  · intro b _ hb
    exact poissonRectangleBubble_sideMoment_eq_zero T (s b) (some a) b
      (fun h => hb (Option.some.inj h).symm)
  · simp

end

end ElmanSilvesterWathen.Chapter03
