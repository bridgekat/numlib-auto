/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Numlib.Topology.Degree.JacobianConservation
import Numlib.Topology.Degree.RealInjective

/-!
# Brouwer degree on finite-dimensional real normed spaces
-/

namespace BrouwerDegree

/-- Transport the concrete Euclidean degree to a finite-dimensional real normed space. -/
noncomputable def finiteDimensional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : BrouwerDegree E :=
  (euclidean (Fin (Module.finrank ℝ E))).conjContinuousLinearEquiv toEuclidean

end BrouwerDegree
