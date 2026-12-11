/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Optimality.Dini
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section05.Merit

/-!
# Dini stationarity

The necessary direction of Proposition 8.2.1 requires ambient local
Lipschitz continuity at the minimizer. The closed convex parabola epigraph
in `Optimization.not_isDiniStationary_parabola_counterexample` shows
failure for an arbitrary continuous objective.
-/

open Filter Set Topology Optimization

namespace FacchineiPang.Chapter08

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The constrained minimization problem **(8.2.1)** of [facchinei2003finite].
Its solutions are the feasible global minimizers of the objective. -/
def equation_8_2_1 (X : Set E) (θ : E → ℝ) (x : E) : Prop :=
  x ∈ X ∧ IsMinOn θ X x

/-- The directional stationarity condition **(8.2.2)** of [facchinei2003finite],
for a directionally differentiable objective at the feasible point. -/
abbrev equation_8_2_2 (X : Set E) (θ : E → ℝ) (x : E) : Prop :=
  FacchineiPang.Chapter01.IsDirectionallyStationary θ X x

/-- The upper Dini derivative inequality **(8.2.3)** of [facchinei2003finite]
for converging directions at a point of local Lipschitz continuity. -/
theorem equation_8_2_3 {θ : E → ℝ} {x d : E} {dseq : ℕ → E} {U : Set E} {L : NNReal}
    (hU : U ∈ 𝓝 x) (hL : LipschitzOnWith L θ U) (hd : Tendsto dseq atTop (𝓝 d)) :
    limsup (fun k => upperDiniDerivative θ x (dseq k)) atTop ≤ upperDiniDerivative θ x d :=
  (((continuous_upperDiniDerivative hU hL).continuousAt.tendsto.comp hd).limsup_eq).le

/-- The Dini stationarity condition **(8.2.4)** of [facchinei2003finite]. -/
abbrev equation_8_2_4 (X : Set E) (θ : E → ℝ) (x : E) : Prop :=
  IsDiniStationary θ X x

/-- For convex feasible sets, **Equation (8.2.5)** of [facchinei2003finite]
is equivalent to testing the Dini derivative on the whole tangent cone. -/
theorem equation_8_2_5 {X : Set E} {θ : E → ℝ} {x : E} {U : Set E} {L : NNReal}
    (hX : Convex ℝ X) (hx : x ∈ X) (hU : U ∈ 𝓝 x) (hL : LipschitzOnWith L θ U) :
    equation_8_2_4 X θ x ↔ ∀ d : E, x + d ∈ X → 0 ≤ upperDiniDerivative θ x d :=
  isDiniStationary_iff_nonneg_feasibleDisplacement hX hx hU hL

/-- **Proposition 8.2.1** of [facchinei2003finite]. Local optimality
implies Dini stationarity under ambient local Lipschitz continuity, and a
strictly positive Bouligand derivative in every nonzero tangent direction
implies strict local optimality. -/
theorem proposition_8_2_1 {X : Set E} {θ : E → ℝ} {x : E} (_hX : IsClosed X) (hx : x ∈ X) :
    ((∃ L : NNReal, ∃ U ∈ 𝓝 x, LipschitzOnWith L θ U) →
      IsLocalMinOn θ X x → equation_8_2_4 X θ x) ∧
    (∀ D : E → ℝ, HasBouligandDerivativeAt θ D x →
      (∀ d ∈ posTangentConeAt X x, d ≠ 0 → 0 < D d) → IsStrictLocalMinOn θ X x) := by
  refine ⟨?_, fun _ => isStrictLocalMinOn_of_bouligandDerivative_pos⟩
  rintro ⟨L, U, hU, hL⟩ hmin
  exact isDiniStationary_of_isLocalMinOn hx hmin hU hL

end FacchineiPang.Chapter08
