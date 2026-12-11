/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.JacobianConservation
import Numlib.Topology.Degree.RealInjective
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section01.Degree

/-!
# A degree assignment in every finite dimension
-/

namespace FacchineiPang.Chapter02

/-- An explicit degree satisfying **Definition 2.1.1** of
[facchinei2003finite] on the book's max-norm coordinate space. -/
noncomputable def definition_2_1_1_concrete (n : ℕ) : definition_2_1_1 n :=
  (BrouwerDegree.euclidean (Fin n)).conjContinuousLinearEquiv
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm

end FacchineiPang.Chapter02
