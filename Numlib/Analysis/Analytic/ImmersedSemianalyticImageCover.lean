/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.IsLocalHomeomorph
import Numlib.Analysis.Analytic.EmbeddedAnalyticDimension
import Numlib.Analysis.Analytic.SemianalyticClosure

/-!
# Finite immersed covers of semianalytic images
-/

open Bornology Set Topology

namespace RealAnalyticGeometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A semianalytic piece with fixed chart dimension, a lower-dimensional
boundary cover, and common coordinates for its immersed linear image. -/
structure IsImmersedSemianalyticImagePiece (L : E →L[ℝ] H) (U : Set E) (k : ℕ) : Prop where
  isSemianalytic : IsSemianalytic U
  isLocallyClosed : IsLocallyClosed U
  chartDimension : ∀ x ∈ U, HasEmbeddedAnalyticChartAtWithDimension U x k
  frontierCover : ∃ D : Finset (Set E), closure U \ U ⊆ ⋃ V ∈ D, V ∧
    ∀ V ∈ D, ∃ d < k, ∀ x ∈ V, HasEmbeddedAnalyticChartAtWithDimension V x d
  projection : ∃ P : H →L[ℝ] EuclideanSpace ℝ (Fin k), Function.Surjective P ∧
    IsLocalHomeomorph (U.domRestrict (P.comp L))
  fullDimension : k = Module.finrank ℝ H → IsLocalHomeomorph (U.domRestrict L)

/-- The image is covered by finitely many immersed images of semianalytic
pieces of the original source. -/
def HasFiniteImmersedSemianalyticImageCover (L : E →L[ℝ] H) (B : Set E) : Prop :=
  ∃ C : Finset (Set E),
    (∀ U ∈ C, U ⊆ B ∧ ∃ k, IsImmersedSemianalyticImagePiece L U k) ∧
    L '' B = ⋃ U ∈ C, L '' U

/-- The finite immersed image cover is available for every bounded
semianalytic source and continuous linear map between finite-dimensional spaces. -/
def HasFiniteImmersedSemianalyticImageCovers.{u} : Prop :=
  ∀ (E H : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (L : E →L[ℝ] H) (B : Set E), IsBounded B → IsSemianalytic B →
      HasFiniteImmersedSemianalyticImageCover L B

end RealAnalyticGeometry
