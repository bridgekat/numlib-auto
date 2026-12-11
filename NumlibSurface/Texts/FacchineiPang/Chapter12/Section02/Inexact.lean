/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.TikhonovAlgorithm
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.Trajectory

/-!
# Inexact Tikhonov regularization

The algorithm evaluates its natural residual at ambient trial points.
Theorem 12.2.10 assumes ambient continuity and the ambient P₀ property
for the boundedness conclusion.
-/

open Bornology Filter Set Topology

namespace FacchineiPang.Chapter12

variable {N : ℕ} {d : Fin N → ℕ}

local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- The infinite-run relation for the inexact Tikhonov
**Algorithm 12.2.9** of [facchinei2003finite]. -/
abbrev algorithm_12_2_9 (K : ∀ i, Set (Blocks i)) (F : Profile → Profile)
    (ε ρ : ℕ → ℝ) (u : ℕ → Profile) : Prop :=
  ProductVI.IsInexactTikhonovRun (equation_12_2_1 K) F ε ρ u

/-- Step 2 of **Algorithm 12.2.9** of [facchinei2003finite] has a
feasible witness at each positive regularization parameter. -/
theorem algorithm_12_2_9_step {K : ∀ i, Set (Blocks i)} {F : Profile → Profile} {ε ρ : ℝ}
    (hP : ProductVI.IsPZeroOn F (equation_12_2_1 K)) (hne : (equation_12_2_1 K).Nonempty)
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (equation_12_2_1 K)) (hε : 0 < ε) (hρ : 0 ≤ ρ) :
    ∃ x ∈ equation_12_2_1 K,
      ‖variationalInequalityNaturalMap (equation_12_2_1 K) (fun y => F y + ε • y) x‖ ≤ ρ :=
  ProductVI.exists_inexactTikhonovStep hP hne hcl hc hF hε hρ

/-- **Theorem 12.2.10** of [facchinei2003finite] with ambient continuity
and P₀. The inexact iterates are bounded, and every cluster point is a
solution of the original VI. -/
theorem theorem_12_2_10 {K : ∀ i, Set (Blocks i)} {F : Profile → Profile}
    {ε ρ : ℕ → ℝ} {u : ℕ → Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : Continuous F) (hP : ProductVI.IsPZeroOn F univ)
    (hne : {a | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) a}.Nonempty)
    (hb : IsBounded {a | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) a})
    (hu : algorithm_12_2_9 K F ε ρ u) :
    IsBounded (range u) ∧
      ∀ z, MapClusterPt z atTop u → IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) z :=
  hu.isBounded_and_solution_clusters hP hF hcl hc hne hb

end FacchineiPang.Chapter12
