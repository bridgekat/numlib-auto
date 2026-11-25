/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorMomentsCore

/-! # Physical arclength moments of the fitted Stokes corrections -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T

variable {Ω : Opens V} {I : Type*} {M : PoissonRectangleQ1Mesh Ω I}
  (R : PoissonRectangleSideRefinement M)
  (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
  (w : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (p : ∀ i, H[(M.cells i).cell])
  (D : Finset (I × Fin 4)) (s : (I × Fin 4) → Fin 2 → V → ℝ)

variable (hσ : ∀ e : I × Fin 4,
    (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
  (hs : ∀ e k, MemLp (s e k) 2 (poissonRectangleSideMeasure M e))

/-- Fitting the cell trace to physical arclength identifies its local
weighted stress moment with the mesh side moment. -/
theorem stokesCellStressMoment_eq_fitted (i : I) (a : Fin 4) (k : Fin 2) :
    stokesCellStressMoment (M.cells i) (B := B i)
      (stokesRectangleLocalStressJump R B tr w p D s hσ hs i) a k =
      stokesRectangleStressMoment R B tr w p D s (i, a) k := by
  have h := (stokesRectangleSubtractedStressResidual_memLp R B tr w p D s hσ hs (i, a) k).coeFn_toLp
  unfold stokesCellStressMoment stokesRectangleStressMoment
  refine (integral_congr_ae (h.mul Filter.EventuallyEq.rfl)).trans ?_
  rw [hσ (i, a)]
  rfl

set_option maxHeartbeats 1200000 in
-- The side load has the dependent arclength space of its physical cell.
/-- The actual fitted correction is driven by the midpoint stress
moments on its active sides. -/
theorem stokesRectangleVelocityCorrection_gradNorm_le_moments
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (T : PoissonRectangle) (A : Finset (Fin 4)) (u : poissonRectangleBubbleSpace T A),
      ‖(poissonRectangleBubbleCoordinates T A).symm u‖ ≤ C * Real.sqrt T.aspect *
        gradNorm (u : H[T.cell]))
    (i : I) (k : Fin 2) :
    let j := stokesRectangleLocalStressJump R B tr w p D s hσ hs i
    gradNorm (stokesLocalVelocityCorrection (M.cells i) (poissonRectangleActiveBubbleSides D i)
      (B := B i) (tr i) j k : H[(M.cells i).cell]) ≤
    C * Real.sqrt (M.cells i).aspect *
      ∑ a ∈ poissonRectangleActiveBubbleSides D i,
        |stokesRectangleStressMoment R B tr w p D s (i, a) k| := by
  let T := M.cells i
  let A := poissonRectangleActiveBubbleSides D i
  let j := stokesRectangleLocalStressJump R B tr w p D s hσ hs i
  have h := stokesLocalVelocityCorrection_gradNorm_le_moments T A (B := B i) (tr i) j
    (mul_nonneg hC (Real.sqrt_nonneg T.aspect)) (hbound T A) k
  have hM (a : Fin 4) : stokesCellStressMoment T j a k =
      stokesRectangleStressMoment R B tr w p D s (i, a) k :=
    stokesCellStressMoment_eq_fitted R B tr w p D s hσ hs i a k
  simpa only [hM] using h

end

end ElmanSilvesterWathen.Chapter03
