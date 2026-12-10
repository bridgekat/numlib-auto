/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.Real
import Numlib.Topology.Degree.RealInjective
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section01.Degree

/-!
# The one-dimensional degree
-/

namespace FacchineiPang.Chapter02

/-- An explicit degree satisfying **Definition 2.1.1** of
[facchinei2003finite] in dimension one. The sole coordinate identifies
the ambient function space with the real line. -/
noncomputable def definition_2_1_1_real : definition_2_1_1 1 :=
  BrouwerDegree.real.conjContinuousLinearEquiv
    (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 ↦ ℝ))

end FacchineiPang.Chapter02
