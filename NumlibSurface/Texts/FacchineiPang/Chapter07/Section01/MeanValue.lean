/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Optimality.ClarkeMeanValue
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section01.DirectionalSupport

/-!
# Section 7.1. The Clarke scalar mean-value formula
-/

open Set
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter07

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 7.1.13** of [facchinei2003finite]. The increment of a
locally Lipschitz scalar function equals a Clarke subgradient pairing
at some point in the open segment. -/
theorem proposition_7_1_13 {U : Set E} {f : E → ℝ} {x y : E}
    (hU : IsOpen U) (hseg : segment ℝ x y ⊆ U) (hL : LocallyLipschitzOn U f) :
    ∃ z ∈ openSegment ℝ x y, ∃ ξ ∈ clarkeGeneralizedGradient f z, f y = f x + ⟪ξ, y - x⟫ :=
  Optimization.exists_clarkeSubgradient_meanValue hU hseg hL

end FacchineiPang.Chapter07
