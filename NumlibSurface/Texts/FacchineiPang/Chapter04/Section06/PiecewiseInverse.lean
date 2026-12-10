/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.PiecewiseInverse
import Numlib.Topology.Degree.LocalHomeomorphism

/-!
# Local piecewise smooth inverse in Theorem 4.6.5
-/

open Set
open scoped NNReal

namespace FacchineiPang.Chapter04

variable {n k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The local inverse conclusion of **Theorem 4.6.5** of [facchinei2003finite].
A local bi-Lipschitz restriction of a piecewise `C¹` map has a piecewise `C¹`
inverse between open neighborhoods. Brouwer degree supplies local openness. -/
theorem theorem_4_6_5_piecewiseC1_inverse (d : BrouwerDegree E)
    {f : E → E} {P : Fin k → E → E} {U : Set E} {a : E}
    (hf : IsPiecewiseC1WithOn f P U) (hU : IsOpen U) (ha : a ∈ U)
    (hInv : IsLocallyLipschitzHomeomorphAtOn U f a) :
    ∃ W ⊆ U, IsOpen W ∧ a ∈ W ∧ ∃ V, IsOpen V ∧ f a ∈ V ∧
      ∃ (g : E → E) (Q : locallyEffectivePieces f P U a → E → E) (L : ℝ≥0),
        MapsTo f W V ∧ MapsTo g V W ∧ InvOn g f W V ∧ LipschitzOnWith L g V ∧
        IsPiecewiseC1WithOn g Q V :=
  hf.exists_piecewiseC1_local_inverse hU ha hInv
    (fun hW hLip hAnti => d.isOpen_image_of_bilipschitz hW hLip hAnti)

end FacchineiPang.Chapter04
