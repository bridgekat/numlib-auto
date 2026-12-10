/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SemialgebraicProjection
import Numlib.Analysis.Analytic.SubanalyticGraphOperations
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.Subanalytic

/-!
# Subanalyticity of Euclidean projectors onto semialgebraic sets
-/

open RealAnalyticGeometry Set SignType

namespace FacchineiPang.Chapter06

/-- **Lemma 6.6.2** of [facchinei2003finite] for a nonempty closed convex
set given by finitely many polynomial sign conditions. -/
theorem lemma_6_6_2_of_polynomial_signs {n : ℕ} {ι : Type*} [Finite ι]
    {S : Set (EuclideanSpace ℝ (Fin n))} (hne : S.Nonempty) (hcl : IsClosed S)
    (hcv : Convex ℝ S) (q : ι → MvPolynomial (Fin n) ℝ) (P : (ι → SignType) → Prop)
    (hS : ∀ w : EuclideanSpace ℝ (Fin n), w ∈ S ↔ P (fun i => sign ((q i).eval w))) :
    definition_6_6_1_function univ (bestApprox S) := by
  have h := (isSemianalytic_graph_bestApprox_of_polynomial_signs hne hcl hcv q P hS).isSubanalytic
  simpa only [definition_6_6_1_function, image_univ] using
    fun z (_ : z ∈ range (fun x ↦ (x, bestApprox S x))) ↦ h z

end FacchineiPang.Chapter06
