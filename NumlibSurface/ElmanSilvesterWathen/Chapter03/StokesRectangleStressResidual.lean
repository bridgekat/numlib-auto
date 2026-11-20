/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleEdgeResidual
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCellResiduals

/-! # Stress residuals on fitted rectangular sides -/

open TopologicalSpace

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

/-- The equidistributed stress residual in (3.142) of [elman2014finite]
on a fitted rectangle. Interior incidences share the half jump. Essential
sides have zero contribution and natural sides use prescribed minus
computed traction. -/
def stokesRectangleStressResidual (e : I × Fin 4) (k : Fin 2) : V → ℝ := by
  classical
  let t (i : I) : V → ℝ := stokesOutwardTraction (tr i) 1 (w i) (p i) k
  exact if hb : poissonRectangleIsBoundarySide M R e then
    if e ∈ D then 0 else stokesNaturalStressResidual (s e k) (t e.1)
  else
    stokesInteriorStressResidual (t e.1) (t (poissonRectanglePartner M R e hb).1)

/-- Both cells on a shared interior side carry the same half jump. -/
theorem stokesRectangleStressResidual_partner (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e) (k : Fin 2) :
    stokesRectangleStressResidual R B tr w p D s (poissonRectanglePartner M R e he) k =
      stokesRectangleStressResidual R B tr w p D s e k := by
  have hq := poissonRectanglePartner_not_boundary M R e he
  have hpp : poissonRectanglePartner M R (poissonRectanglePartner M R e he) hq = e :=
    poissonRectanglePartner_partner M R e he
  simp only [stokesRectangleStressResidual, dite_eq_right hq, dite_eq_right he]
  rw [hpp]
  funext x
  unfold stokesInteriorStressResidual
  rw [add_comm]

/-- The contribution subtracted in the localized equation on a natural
side is computed minus prescribed outward stress. -/
theorem neg_stokesRectangleStressResidual_natural (e : I × Fin 4)
    (hb : poissonRectangleIsBoundarySide M R e) (hs : e ∉ D) (k : Fin 2) :
    -(stokesRectangleStressResidual R B tr w p D s e k) =
      (stokesOutwardTraction (tr e.1) 1 (w e.1) (p e.1) k : V → ℝ) - s e k := by
  simp only [stokesRectangleStressResidual, dite_eq_left hb, ite_eq_right hs,
    stokesNaturalStressResidual, neg_sub]

end
end ElmanSilvesterWathen.Chapter03
