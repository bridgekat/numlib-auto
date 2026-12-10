/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Traffic.ArcFlow

/-!
# Facchinei and Pang, Section 1.4.5: Traffic equilibrium models

The path and arc formulations in [facchinei2003finite] express Wardrop traffic equilibrium
as nonlinear complementarity and as a variational inequality.

## Main definitions

* Equation (1.4.19), `FacchineiPang.Chapter01.equation_1_4_19` defines additive path cost.
* Equations (1.4.20)–(1.4.22), `FacchineiPang.Chapter01.isTrafficUserEquilibrium` define a traffic
  user equilibrium.
* Equation (1.4.23), `FacchineiPang.Chapter01.equation_1_4_23` gives the path complementarity field.
* Equation (1.4.24), `FacchineiPang.Chapter01.equation_1_4_24` gives the system-cost condition.
* Equation (1.4.26), `FacchineiPang.Chapter01.equation_1_4_26` gives the arc-flow feasible set.

## Main results

* Proposition 1.4.6, `FacchineiPang.Chapter01.proposition_1_4_6` identifies user equilibria with
  solutions of the path complementarity problem.
* Proposition 1.4.7, `FacchineiPang.Chapter01.proposition_1_4_7_forward` and
  `FacchineiPang.Chapter01.proposition_1_4_7_reverse` relate user equilibria to the arc-flow VI.
-/

open Complementarity Set

namespace FacchineiPang.Chapter01

variable {p w a : ℕ}

local notation "Vec" => EuclideanSpace ℝ

/-- **Equation (1.4.19)** of [facchinei2003finite]. For arc-path incidence $\Delta$ and arc
costs $c(f)$, the additive path costs are $C(h)=\Delta^\mathsf{T}c(\Delta h)$. -/
noncomputable abbrev equation_1_4_19 (Δ : Matrix (Fin a) (Fin p) ℝ)
    (c : Vec (Fin a) → Vec (Fin a)) : Vec (Fin p) → Vec (Fin p) :=
  Traffic.additivePathCost Δ c

/-- **Equations (1.4.20)–(1.4.22)** of [facchinei2003finite]. A pair of path flows $h$ and
origin–destination costs $u$ is a user equilibrium if $h\ge 0$ is complementary to the
nonnegative path cost slack $C(h)-\Omega^\mathsf{T}u$, demand balance $\Omega h=d(u)$ holds,
and $u\ge 0$. -/
noncomputable abbrev isTrafficUserEquilibrium (od : Fin p → Fin w)
    (C : Vec (Fin p) → Vec (Fin p)) (d : Vec (Fin w) → Vec (Fin w))
    (h : Vec (Fin p)) (u : Vec (Fin w)) : Prop :=
  Traffic.IsUserEquilibrium od C d h u

/-- **Equation (1.4.23)** of [facchinei2003finite]. The path complementarity field is
$(h,u)\mapsto(C(h)-\Omega^\mathsf{T}u,\Omega h-d(u))$. -/
noncomputable abbrev equation_1_4_23 (od : Fin p → Fin w)
    (C : Vec (Fin p) → Vec (Fin p)) (d : Vec (Fin w) → Vec (Fin w)) :
    Vec (Fin p ⊕ Fin w) → Vec (Fin p ⊕ Fin w) :=
  Traffic.residual od C d

/-- **Equation (1.4.24)** of [facchinei2003finite]. For a nonnegative path flow $h$, if the
system cost $\sum_{p\in\mathcal P_w}h_p C_p(h)$ is zero, then all flows in the path class
$\mathcal P_w$ vanish. -/
abbrev equation_1_4_24 (od : Fin p → Fin w) (C : Vec (Fin p) → Vec (Fin p)) : Prop :=
  Traffic.PositiveSystemCost od C

/-- **Proposition 1.4.6** of [facchinei2003finite]. Suppose path costs and demand are nonnegative
on the corresponding orthants and the system-cost condition of Equation (1.4.24) holds.
A path-flow and pair-cost profile is a user equilibrium exactly when it solves the nonlinear
complementarity problem with field (1.4.23). -/
theorem proposition_1_4_6 {od : Fin p → Fin w} {C : Vec (Fin p) → Vec (Fin p)}
    {d : Vec (Fin w) → Vec (Fin w)} {h : Vec (Fin p)} {u : Vec (Fin w)}
    (_hC : MapsTo C (nonnegOrthant (Fin p)) (nonnegOrthant (Fin p)))
    (hd : MapsTo d (nonnegOrthant (Fin w)) (nonnegOrthant (Fin w)))
    (hpos : equation_1_4_24 od C) :
    isTrafficUserEquilibrium od C d h u ↔
      IsNonlinearSolution (equation_1_4_23 od C d) (Traffic.pack h u) :=
  Traffic.isUserEquilibrium_iff_isNonlinearSolution hd hpos

/-- **Equation (1.4.26)** of [facchinei2003finite]. An arc profile $(f,b)$ is feasible if
$f=\Delta h$ and $b=\Omega h$ for some nonnegative path flow $h$. -/
noncomputable abbrev equation_1_4_26 (od : Fin p → Fin w) (Δ : Matrix (Fin a) (Fin p) ℝ) :
    Set (WithLp 2 (Vec (Fin a) × Vec (Fin w))) :=
  Traffic.arcFeasibleSet od Δ

/-- **Proposition 1.4.7** of [facchinei2003finite], forward direction. Suppose $C$ is the
additive path cost for $\Delta$ and $c$, and $\Phi$ is the inverse of demand $d$. If $(h,u)$
is a traffic user equilibrium, the profile $(\Delta h,d(u))$ solves the arc-flow VI with
field $(f,b)\mapsto(c(f),-\Phi(b))$ on the feasible set of Equation (1.4.26). -/
theorem proposition_1_4_7_forward {od : Fin p → Fin w} {Δ : Matrix (Fin a) (Fin p) ℝ}
    {c : Vec (Fin a) → Vec (Fin a)} {C : Vec (Fin p) → Vec (Fin p)}
    {d Φ : Vec (Fin w) → Vec (Fin w)} {h : Vec (Fin p)} {u : Vec (Fin w)}
    (hadd : C = equation_1_4_19 Δ c) (hleft : Function.LeftInverse Φ d)
    (_hright : Function.RightInverse Φ d) (hEq : isTrafficUserEquilibrium od C d h u) :
    IsVariationalInequalitySolution (Traffic.arcField c Φ) 0 0 (equation_1_4_26 od Δ)
      (WithLp.toLp 2 (Δ.toEuclideanLin h, d u)) := by
  subst C
  exact hEq.isVariationalInequalitySolution_arc hleft

/-- **Proposition 1.4.7** of [facchinei2003finite], converse. Suppose $C$ is the additive
path cost for $\Delta$ and $c$, and $\Phi$ is a nonnegative inverse of demand $d$. If
$(\Delta h,\Omega h)$ solves the arc-flow VI for a nonnegative $h$, then
$(h,\Phi(\Omega h))$ is a traffic user equilibrium. -/
theorem proposition_1_4_7_reverse {od : Fin p → Fin w} {Δ : Matrix (Fin a) (Fin p) ℝ}
    {c : Vec (Fin a) → Vec (Fin a)} {C : Vec (Fin p) → Vec (Fin p)}
    {d Φ : Vec (Fin w) → Vec (Fin w)} {h : Vec (Fin p)}
    (hadd : C = equation_1_4_19 Δ c) (_hleft : Function.LeftInverse Φ d)
    (hright : Function.RightInverse Φ d) (hΦ : ∀ b, Φ b ∈ nonnegOrthant (Fin w))
    (hh : h ∈ nonnegOrthant (Fin p))
    (hVI : IsVariationalInequalitySolution (Traffic.arcField c Φ) 0 0
      (equation_1_4_26 od Δ) (Traffic.arcProfile od Δ h)) :
    isTrafficUserEquilibrium od C d h (Φ (Traffic.aggregateFlow od h)) := by
  subst C
  exact Traffic.isUserEquilibrium_of_isVariationalInequalitySolution_arc hh hright (hΦ _) hVI

end FacchineiPang.Chapter01
