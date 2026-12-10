/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.Regularization
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.PFunctions

/-!
# Regularized partitioned variational inequalities

Section 3.5.2 of [facchinei2003finite] uses positive identity regularization
to obtain a uniquely solvable variational inequality from a P₀ field.
-/

open Set

namespace FacchineiPang.Chapter03

variable {N : ℕ} {d : Fin N → ℕ}

local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- **Theorem 3.5.15** of [facchinei2003finite]. A positive identity regularization
of a continuous P₀ field on a nonempty closed convex product has a unique VI solution.
The source proof uses nonempty feasibility when choosing its feasible reference point. -/
theorem theorem_3_5_15 {K : ∀ i, Set (Blocks i)} {F : Profile → Profile}
    (h : definition_3_5_8_a K F) (hne : (equation_3_5_1 K).Nonempty)
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (equation_3_5_1 K)) (ε : ℝ) (hε : 0 < ε) :
    ∃! x, IsVariationalInequalitySolution (fun y => F y + ε • y) 0 0 (equation_3_5_1 K) x :=
  h.existsUnique_solution_regularization hε hne hcl hc hF

end FacchineiPang.Chapter03
