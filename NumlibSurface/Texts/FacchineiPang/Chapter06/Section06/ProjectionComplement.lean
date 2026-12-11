/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticProjection
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.Subanalytic

/-!
# Projector graphs from bounded subanalytic complementation
-/

open Bornology Metric RealAnalyticGeometry Set

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Lemma 6.6.2** of [facchinei2003finite] follows from closure under
complements of bounded subanalytic sets. At each candidate pair one
only needs a bounded set of possible closer feasible points. -/
theorem lemma_6_6_2_of_bounded_subanalytic_complement {S : Set E} (hne : S.Nonempty)
    (hcl : IsClosed S) (hcv : Convex ℝ S) (hS : definition_6_6_1_set S)
    (hcomp : ∀ Q : Set (E × E), IsBounded Q → IsSubanalytic Q → IsSubanalytic Qᶜ) :
    definition_6_6_1_function univ (bestApprox S) := by
  have hs := (definition_6_6_1_set_iff_isSubanalytic_of_isClosed hcl).mp hS
  have hG := isSubanalytic_graph_bestApprox_of_bounded_complement hne hcl hcv hs hcomp
  simpa only [definition_6_6_1_function, image_univ] using
    fun z (_ : z ∈ range (fun x ↦ (x, bestApprox S x))) ↦ hG z

end FacchineiPang.Chapter06
