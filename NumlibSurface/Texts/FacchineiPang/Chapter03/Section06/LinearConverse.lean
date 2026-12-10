/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Connectedness
import Numlib.Analysis.Variational.Inequality.Complementarity.PZeroMatrix
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section06.LinearExamples

/-!
# Connectedness characterizes P₀ matrices among R₀ matrices
-/

open Complementarity Set

namespace FacchineiPang.Chapter03

/-- **Proposition 3.6.9** of [facchinei2003finite]. An R₀ matrix is P₀ exactly
when the solution set of every LCP with that matrix is connected.
The book's clopen characterization is expressed by `IsPreconnected`.
The forward implication also gives a solution for every shift. The reverse
implication uses the determinant sign formula for the supplied Brouwer degree. -/
theorem proposition_3_6_9 {n : ℕ} (degree : BrouwerDegree (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hR : AffineVI.IsRZero (nonnegOrthant (Fin n)) M.toEuclideanLin) :
    M.HasNonnegPrincipalMinors ↔
      ∀ q : EuclideanSpace ℝ (Fin n),
        IsPreconnected {x | IsNonlinearSolution (fun y => q + M.toEuclideanLin y) x} := by
  refine ⟨fun hP q => (proposition_3_6_9_a_to_b M hR
    ((Matrix.hasNonnegPrincipalMinors_iff_isPZeroOn M).mp hP) q).2, fun hconn => ?_⟩
  exact hasNonnegPrincipalMinors_of_connected_lcp_solutions degree M hR hconn

end FacchineiPang.Chapter03
