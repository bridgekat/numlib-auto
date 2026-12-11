/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineVertexDegree
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section05.RangeDomain

/-!
# The degree criterion for equality of affine VI range and domain

Theorem 2.5.20 of [facchinei2003finite] obtains a nonzero natural-map degree
from a copositive displacement cone at an extreme point. Under recession-cone
copositivity plus, degree invariance then gives equality of the range and domain.
The vector $d$ in the proof belongs to the interior of the dual of the tangent
cone, as specified when the proof chooses $d$.
-/

open Set ConvexAnalysis
open scoped Pointwise

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- Theorem 2.5.20 of [facchinei2003finite]. For a polyhedral set with recession-cone
copositivity plus, (a) copositivity on the displacement cone at an extreme point gives
(b) a solid kernel dual and a bounded solution fiber with nonzero natural-map degree.
Condition (b) gives (c) equality throughout (2.5.12). -/
theorem theorem_2_5_20 (degree : BrouwerDegree E) (K : Set E) (hK : Polyhedral K) (M : Mat)
    (hM : definition_2_5_1_c (recessionCone K) M) :
    let a := ∃ c ∈ K.extremePoints ℝ,
      definition_2_5_1_a (PointedCone.hull ℝ ((fun y => y - c) '' K) : Set E) M
    let b := (interior (PointedCone.dual (innerₗ E) (viKernel K M) : Set E)).Nonempty ∧
      AffineVI.HasNonzeroNaturalDegree degree K M.toEuclideanLin
    let c := viRange K M = convexHull ℝ (viRange K M) ∧
      convexHull ℝ (viRange K M) = viDomain K M ∧
      viDomain K M = (PointedCone.dual (innerₗ E) (viKernel K M) : Set E) - M.toEuclideanLin '' K
    (a → b) ∧ (b → c) := by
  dsimp only
  constructor
  · rintro ⟨c, hc, hCop⟩
    exact AffineVI.exists_nonzero_natural_degree_of_extremePoint degree hK hc hCop
  · rintro ⟨hDual, hDegree⟩
    have he : viRange K M = viDomain K M :=
      AffineVI.range_eq_domain_of_nonzero_natural_degree degree hK hM hDual hDegree
    have hconv : Convex ℝ (viRange K M) := by
      rw [he]
      exact AffineVI.convex_domain hK.convex
    exact ⟨hconv.convexHull_eq.symm, hconv.convexHull_eq.trans he, lemma_2_5_19 K hK M hM⟩

end FacchineiPang.Chapter02
