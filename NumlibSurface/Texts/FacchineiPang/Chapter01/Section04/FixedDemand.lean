/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Traffic.FixedDemand
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section04.Traffic

/-!
# Facchinei and Pang, Section 1.4.5: Fixed-demand traffic equilibrium

The fixed-demand arc-flow formulation of [facchinei2003finite] characterizes Wardrop
equilibria by an arc variational inequality without explicit path-flow variables.

## Main definitions

* `FacchineiPang.Chapter01.fixedDemandFeasibleArcFlows` is the feasible arc-flow set.

## Main results

* Proposition 1.4.8, `FacchineiPang.Chapter01.proposition_1_4_8` characterizes arc flows inducing
  traffic user equilibrium.
-/

open Complementarity Set

namespace FacchineiPang.Chapter01

variable {p w a : ℕ}

local notation "Vec" => EuclideanSpace ℝ

/-- **Section 1.4.5** of [facchinei2003finite]. A feasible arc flow for fixed demand $b$ is
a vector $\Delta h$ for some path flow $h\ge 0$ with $\Omega h=b$. Here $\Delta$ is the
arc-path incidence matrix and $\Omega$ is the origin–destination by path incidence matrix. -/
noncomputable abbrev fixedDemandFeasibleArcFlows (od : Fin p → Fin w)
    (uses : Fin a → Fin p → Prop) (b : Vec (Fin w)) : Set (Vec (Fin a)) :=
  Traffic.fixedArcFeasibleSet od (Traffic.arcPathIncidence uses) b

/-- **Proposition 1.4.8** of [facchinei2003finite]. Suppose path costs are additive, arc costs
are nonnegative, and the fixed demands are strictly positive. A feasible arc flow induces
a traffic user equilibrium if and only if it solves the variational inequality for the
arc costs over the fixed-demand feasible arc-flow set. -/
theorem proposition_1_4_8 {od : Fin p → Fin w} {uses : Fin a → Fin p → Prop}
    {c : Vec (Fin a) → Vec (Fin a)} {C : Vec (Fin p) → Vec (Fin p)}
    {b : Vec (Fin w)} {f : Vec (Fin a)}
    (hadd : C = equation_1_4_19 (Traffic.arcPathIncidence uses) c)
    (hc : MapsTo c (nonnegOrthant (Fin a)) (nonnegOrthant (Fin a)))
    (hb : ∀ w, 0 < b w) (_hf : f ∈ fixedDemandFeasibleArcFlows od uses b) :
    Traffic.InducesFixedDemandEquilibrium od (Traffic.arcPathIncidence uses) C b f ↔
      IsVariationalInequalitySolution c 0 0 (fixedDemandFeasibleArcFlows od uses b) f := by
  subst C
  exact Traffic.inducesFixedDemandEquilibrium_iff_isVariationalInequalitySolution
    (Traffic.arcPathIncidence_nonneg uses) hc hb

end FacchineiPang.Chapter01
