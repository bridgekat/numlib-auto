/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Traffic.Existence

/-!
# Facchinei and Pang, Section 2.2.1: Traffic equilibrium existence

The path complementarity model of [facchinei2003finite] has a solution when path costs
are nonnegative and demands are bounded above on the nonnegative orthants.

## Main results

* Proposition 2.2.14, `FacchineiPang.Chapter02.proposition_2_2_14` gives existence of a
  path complementarity solution.

## Deviations from the source

* **Proposition 2.2.14** (correction). Each modeled origin–destination pair has a path,
  as used in the proof. A pair without a path and with positive constant demand makes its
  slack negative at every profile.
-/

open Complementarity Set

namespace FacchineiPang.Chapter02

variable {p w : ℕ}

local notation "Vec" => EuclideanSpace ℝ

/-- **Proposition 2.2.14** of [facchinei2003finite]. Suppose every origin–destination pair has
a path, path costs are continuous and nonnegative on the nonnegative flow orthant, and
every demand component is continuous and bounded above on the nonnegative cost orthant.
Then the path complementarity problem has a solution.

**Correction.** Reachability is used in the source proof when it selects a path for each pair.
For an unreachable pair with strictly positive constant demand, the aggregate flow is always
zero and its demand slack is always negative. -/
theorem proposition_2_2_14 {od : Fin p → Fin w}
    {C : Vec (Fin p) → Vec (Fin p)} {d : Vec (Fin w) → Vec (Fin w)}
    (hreach : Function.Surjective od)
    (hC : ContinuousOn C (nonnegOrthant (Fin p)))
    (hC₀ : MapsTo C (nonnegOrthant (Fin p)) (nonnegOrthant (Fin p)))
    (hd : ContinuousOn d (nonnegOrthant (Fin w)))
    (hdb : ∀ i, ∃ b : ℝ, ∀ u ∈ nonnegOrthant (Fin w), d u i ≤ b) :
    ∃ x, IsNonlinearSolution (Traffic.residual od C d) x :=
  Traffic.exists_isNonlinearSolution hreach hC hC₀ hd hdb

end FacchineiPang.Chapter02
