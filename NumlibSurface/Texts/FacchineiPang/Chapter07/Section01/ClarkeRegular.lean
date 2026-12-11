/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Optimality.ClarkeRegular

/-!
# Section 7.1. Clarke regularity
-/

namespace FacchineiPang.Chapter07

/-- **Definition 7.1.7** of [facchinei2003finite]. For a locally Lipschitz scalar function,
Clarke regularity is the agreement of the ordinary right directional derivatives with the
Clarke directional derivative. The same predicate applies at points of an open domain
since all limits in the definition are local. -/
abbrev definition_7_1_7 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Optimization.IsClarkeRegularAt (E := E)

end FacchineiPang.Chapter07
