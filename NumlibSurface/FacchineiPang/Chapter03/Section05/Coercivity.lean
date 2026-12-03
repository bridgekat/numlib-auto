/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.Coercivity
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Variational inequalities on Cartesian products

Section 3.5 of [facchinei2003finite] uses the product structure to weaken the
radial boundary sign condition. A nonnegative pairing in any changed block
suffices for the existence proof.
-/

open Set

namespace FacchineiPang.Chapter03

variable {N : ℕ} {d : Fin N → ℕ}

local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- Equation (3.5.1) of [facchinei2003finite], using the Euclidean Hilbert product
to represent the concatenation of the blocks. -/
abbrev equation_3_5_1 (K : ∀ i, Set (Blocks i)) : Set Profile :=
  ProductVI.feasible K

/-- **Proposition 3.5.1** of [facchinei2003finite]. A bounded strict blockwise
radial sublevel gives the blockwise boundary sign condition, which gives existence. -/
theorem proposition_3_5_1 {K : ∀ i, Set (Blocks i)} {F : Profile → Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (equation_3_5_1 K)) :
    let a := ∃ u ∈ equation_3_5_1 K, Bornology.IsBounded (ProductVI.strictRadialSublevel K F u)
    let b := ∃ Ω : Set Profile, IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      ∃ u ∈ equation_3_5_1 K ∩ Ω, ∀ x ∈ equation_3_5_1 K, x ∈ frontier Ω →
        ∃ i, x i ≠ u i ∧ 0 ≤ inner ℝ (F x i) (x i - u i)
    let c := ∃ x, IsVariationalInequalitySolution F 0 0 (equation_3_5_1 K) x
    (a → b) ∧ (b → c) := by
  dsimp only
  constructor
  · rintro ⟨u, hu, hb⟩
    obtain ⟨Ω, hΩ, hΩb, huΩ, hrad⟩ := ProductVI.exists_open_of_isBounded_strictRadialSublevel hu hb
    exact ⟨Ω, hΩ, hΩb, u, ⟨hu, huΩ⟩, hrad⟩
  · rintro ⟨Ω, hΩ, hΩb, u, huΩ, hrad⟩
    obtain ⟨x, _, hx⟩ := ProductVI.exists_solution_of_block_frontier hcl hc hF
      hΩ hΩb huΩ.1 huΩ.2 hrad
    exact ⟨x, hx⟩

/-- The final assertion of **Proposition 3.5.1** of [facchinei2003finite].
A bounded weak radial sublevel gives a nonempty compact solution set. -/
theorem proposition_3_5_1_compact {K : ∀ i, Set (Blocks i)} {F : Profile → Profile} {u : Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (equation_3_5_1 K)) (hu : u ∈ equation_3_5_1 K)
    (hb : Bornology.IsBounded (ProductVI.weakRadialSublevel K F u)) :
    {x | IsVariationalInequalitySolution F 0 0 (equation_3_5_1 K) x}.Nonempty ∧
      IsCompact {x | IsVariationalInequalitySolution F 0 0 (equation_3_5_1 K) x} :=
  ProductVI.compact_nonempty_solutions_of_isBounded_weakRadialSublevel hcl hc hF hu hb

end FacchineiPang.Chapter03
