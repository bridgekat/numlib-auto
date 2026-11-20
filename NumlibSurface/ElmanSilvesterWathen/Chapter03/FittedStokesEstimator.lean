/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLocalEstimator
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleEdgeResidual

/-! # Stokes residual estimator with fitted stress data -/

open EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₁[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T

variable {Ω : Opens V} {I : Type*} {M : PoissonRectangleQ1Mesh Ω I}
  (R : PoissonRectangleSideRefinement M)
  (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
  (w : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (p : ∀ i, H₁[(M.cells i).cell])
  (D : Finset (I × Fin 4)) (s : (I × Fin 4) → Fin 2 → V → ℝ)

/-- The stress residual paired with a minus sign in the localized
row. On natural exterior sides this is computed minus prescribed stress. -/
def stokesRectangleSubtractedStressResidual (e : I × Fin 4) (k : Fin 2) : V → ℝ := by
  classical
  exact if poissonRectangleIsBoundarySide M R e then
    -stokesRectangleStressResidual R B tr w p D s e k
  else stokesRectangleStressResidual R B tr w p D s e k

variable (hσ : ∀ e : I × Fin 4,
    (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
  (hs : ∀ e k, MemLp (s e k) 2 (poissonRectangleSideMeasure M e))

include hσ hs in
/-- The localized stress made with the physical side arclength is square
integrable for square-integrable natural data. -/
theorem stokesRectangleSubtractedStressResidual_memLp (e : I × Fin 4) (k : Fin 2) :
    MemLp (stokesRectangleSubtractedStressResidual R B tr w p D s e k) 2
      ((B e.1).σ.restrict ((M.cells e.1).edge e.2)) := by
  classical
  let t (i : I) := stokesOutwardTraction (tr i) 1 (w i) (p i) k
  have ht (e' : I × Fin 4) : MemLp (t e'.1 : V → ℝ) 2 (poissonRectangleSideMeasure M e') := by
    rw [← hσ]
    exact (Lp.memLp (t e'.1)).mono_measure Measure.restrict_le_self
  rw [hσ]
  by_cases he : poissonRectangleIsBoundarySide M R e
  · by_cases hd : e ∈ D
    · simp [stokesRectangleSubtractedStressResidual, stokesRectangleStressResidual, he, hd]
    · simp only [stokesRectangleSubtractedStressResidual, ite_eq_left he,
        neg_stokesRectangleStressResidual_natural R B tr w p D s e he hd]
      exact (ht e).sub (hs e k)
  · let e' := poissonRectanglePartner M R e he
    have hm : poissonRectangleSideMeasure M e' = poissonRectangleSideMeasure M e := by
      have hh := (poissonRectanglePartner_endpoints M R e he).1
      change poissonRectangleSideEndpoints M e' = poissonRectangleSideEndpoints M e at hh
      change edgeMeasure (poissonRectangleSideEndpoints M e').1 (poissonRectangleSideEndpoints M e').2 =
        edgeMeasure (poissonRectangleSideEndpoints M e).1 (poissonRectangleSideEndpoints M e).2
      rw [hh]
    have ht' : MemLp (t e'.1 : V → ℝ) 2 (poissonRectangleSideMeasure M e) := hm ▸ ht e'
    simp only [stokesRectangleSubtractedStressResidual, ite_eq_right he, stokesRectangleStressResidual,
      dite_eq_right he]
    change MemLp (fun x => (t e.1 x + t e'.1 x) / 2) 2 (poissonRectangleSideMeasure M e)
    convert ((ht e).add ht').const_mul ((2 : ℝ)⁻¹) using 1
    funext x
    exact div_eq_inv_mul _ _

/-- The square-integrable signed stress residual on a physical side. -/
def stokesRectangleLocalStressJump (i : I) (a : Fin 4) (k : Fin 2) :
    Lp ℝ 2 ((B i).σ.restrict ((M.cells i).edge a)) :=
  (stokesRectangleSubtractedStressResidual_memLp R B tr w p D s hσ hs (i, a) k).toLp
    (stokesRectangleSubtractedStressResidual R B tr w p D s (i, a) k)

/-- The fitted rectangular estimator is the square-sum of the local
bubble and divergence indicators in (3.146). -/
def stokesRectangleEstimator [Fintype I] : ℝ :=
  Real.sqrt (∑ i, stokesLocalEstimator (M.cells i) (poissonRectangleActiveBubbleSides D i)
    (tr i) (stokesRectangleLocalStressJump R B tr w p D s hσ hs i) (w i) ^ 2)

/-- Its square sums the two local gradient correction energies and
the physical divergence energy on each fitted rectangle. -/
theorem stokesRectangleEstimator_sq [Fintype I] :
    stokesRectangleEstimator R B tr w p D s hσ hs ^ 2 =
      ∑ i, ((∑ k, gradNorm (stokesLocalVelocityCorrection (M.cells i)
        (poissonRectangleActiveBubbleSides D i) (tr i)
        (stokesRectangleLocalStressJump R B tr w p D s hσ hs i) k : H₁[(M.cells i).cell]) ^ 2) +
        ‖stokesDivergence (M.cells i).cell (stokesVelocityOfH2 (M.cells i).cell (w i))‖ ^ 2) := by
  rw [stokesRectangleEstimator, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => stokesLocalEstimator_sq _ _ _ _ _

end
end ElmanSilvesterWathen.Chapter03
