/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.AffineStability

/-!
# Stability of affine product VI solution sets
-/

open Bornology Metric ProductVI Set

namespace FacchineiPang.Chapter05

variable {N : ℕ} {n : Fin N → ℕ}

local notation "Blocks" => (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (n i)))
local notation "V" => PiLp 2 Blocks

/-- **Proposition 5.5.17** of [facchinei2003finite]. An affine P₀ VI on a
polyhedral product is stable exactly when its solution set is nonempty and
bounded. The linear operator represents the matrix in the product coordinates. -/
theorem proposition_5_5_17 {K : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    (hK : ∀ i, ConvexAnalysis.Polyhedral (K i)) (q : V) (M : V →ₗ[ℝ] V)
    (hM : IsPZeroOn M univ) :
    let F := fun x ↦ q + M x
    IsVariationalInequalityStable (feasible K) F ↔
      {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}.Nonempty ∧
        IsBounded {x | IsVariationalInequalitySolution F 0 0 (feasible K) x} :=
  affine_stable_iff_nonempty_isBounded_solutions hK q M hM

end FacchineiPang.Chapter05
