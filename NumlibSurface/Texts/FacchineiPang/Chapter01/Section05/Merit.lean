/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.TangentCone.Real
import Numlib.Analysis.Variational.Inequality.Merit
import Numlib.Analysis.Variational.Inequality.Projection
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Merit functions and stationarity

Section 1.5.3 of [facchinei2003finite] uses nonnegative objectives whose zeros encode solutions.
Stationarity is expressed using right directional derivatives on the positive tangent cone.
-/

namespace FacchineiPang.Chapter01

open Set

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Definition 1.5.12** of [facchinei2003finite]. A merit function on a closed domain containing
$K$ is nonnegative and has zeros precisely at the solutions of $\mathrm{VI}(K,F)$. -/
abbrev definition_1_5_12 (K : Set E) (F : E → E) (X : Set E) (θ : E → ℝ) : Prop :=
  IsClosed X ∧ IsVariationalInequalityMeritFunction K F X (fun x => (θ x : EReal))

/-- The right directional derivative of $\theta$ at $x$ along $d$ is the right derivative
of $t \mapsto \theta(x+td)$ at zero. -/
noncomputable def rightDirectionalDerivative (θ : E → ℝ) (x d : E) : ℝ :=
  derivWithin (fun t : ℝ => θ (x + t • d)) (Ici 0) 0

/-- Directional stationarity on a feasible set requires every tangent direction to have
nonnegative right directional derivative. It is used with right directional differentiability
of the objective. -/
def IsDirectionallyStationary (θ : E → ℝ) (X : Set E) (x : E) : Prop :=
  x ∈ X ∧ ∀ d ∈ posTangentConeAt X x, 0 ≤ rightDirectionalDerivative θ x d

/-- **Proposition 1.5.13** of [facchinei2003finite]. At a directionally stationary point, a
nonnegative objective has value zero exactly when some tangent direction has derivative at
most the negative objective value. -/
theorem proposition_1_5_13 {X : Set E} (hX : IsClosed X) {θ : E → ℝ}
    (hθ : ∀ x ∈ X, 0 ≤ θ x)
    (_hDiff : ∀ x ∈ X, ∀ d : E, DifferentiableWithinAt ℝ
      (fun t : ℝ => θ (x + t • d)) (Ici 0) 0)
    {x : E} (hx : IsDirectionallyStationary θ X x) :
    θ x = 0 ↔ ∃ d ∈ posTangentConeAt X x, θ x + rightDirectionalDerivative θ x d ≤ 0 := by
  constructor
  · intro h
    refine ⟨0, zero_mem_tangentConeAt (hX.closure_eq.symm ▸ hx.1), ?_⟩
    simp [rightDirectionalDerivative, h]
  · rintro ⟨d, hd, hle⟩
    exact le_antisymm (le_trans (le_add_of_nonneg_right (hx.2 d hd)) hle) (hθ x hx.1)

/-- **Proposition 1.5.14** of [facchinei2003finite]. The natural residual norm is bounded by the
distance from $-F(x)$ to the normal cone. This distance is the infimum of normal residual norms
over the vectors projecting to $x$. -/
theorem proposition_1_5_14 {K : Set E} (hcl : IsClosed K) (hK : Convex ℝ K)
    (F : E → E) {x : E} (hx : x ∈ K) :
    ‖variationalInequalityNaturalMap K F x‖ ≤
        Metric.infDist (-F x) (ConvexAnalysis.normalCone (innerₗ E) K x) ∧
      Metric.infDist (-F x) (ConvexAnalysis.normalCone (innerₗ E) K x) =
        ⨅ z : {z // bestApprox K z = x}, ‖variationalInequalityNormalMap K F z‖ :=
  variationalInequalityNaturalMap_norm_le_infDist ⟨x, hx⟩ hcl hK hx

end FacchineiPang.Chapter01
