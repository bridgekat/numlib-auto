/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.Coercivity
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section02.Regularized

/-!
# Coercivity of the regularized merit function
-/

open Bornology Filter Set
open scoped Topology

namespace FacchineiPang.Chapter10

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- **Proposition 10.2.9** of [facchinei2003finite]. When the field growth liminf
exceeds half the metric weight, the gap diverges along unbounded feasible points. -/
theorem proposition_10_2_9 {K Ω : Set E} {F : E → E} {x₀ : E} {c : ℝ} {G : Mat}
    (hcl : IsClosed K) (hcv : Convex ℝ K) (_hΩ : IsOpen Ω) (_hKΩ : K ⊆ Ω)
    (_hF : ContinuousOn F Ω) (hx₀ : x₀ ∈ K) (hc : 0 < c) (hG : G.PosDef)
    (hη : (((c / 2) * ‖G.toEuclideanLin.toContinuousLinearMap‖ : ℝ) : EReal) <
      liminf (fun x => ((inner ℝ (F x - F x₀) (x - x₀) / ‖x - x₀‖ ^ 2 : ℝ) : EReal))
        (cobounded E ⊓ 𝓟 K)) :
    Tendsto (definition_10_2_2 K F c G) (cobounded E ⊓ 𝓟 K) atTop :=
  RegularizedGap.tendsto_value_atTop_of_growth_liminf hcl hcv hx₀
    hG.isSymmetricCoercive_toEuclideanLin hc hη

end FacchineiPang.Chapter10
