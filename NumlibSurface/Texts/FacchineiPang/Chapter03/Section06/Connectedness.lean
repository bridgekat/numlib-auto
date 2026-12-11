/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.Connectedness
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section06.NaturalMap

/-!
# Connectedness and stability of partitioned VI solutions
-/

open Bornology Set

namespace FacchineiPang.Chapter03

variable {N : ℕ} {d : Fin N → ℕ}

local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- **Theorem 3.6.6** of [facchinei2003finite]. A compact solution set is
connected, an isolated solution is unique, and compact solvability gives
both a bounded residual sublevel and stability under small constant shifts. -/
theorem theorem_3_6_6 {K : ∀ i, Set (Blocks i)} {F : Profile → Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : Continuous F) (hP : ProductVI.IsPZeroOn F univ)
    (hne : {x | IsVariationalInequalitySolution F 0 0 (equation_3_5_1 K) x}.Nonempty) :
    let S := {x | IsVariationalInequalitySolution F 0 0 (equation_3_5_1 K) x}
    (IsCompact S → IsConnected S) ∧
      (∀ a ∈ S, IsOpen ((Subtype.val : S → Profile) ⁻¹' {a}) → S = {a}) ∧
      (IsCompact S → ∃ η > (0 : ℝ),
        IsBounded {x | ‖variationalInequalityNaturalMap (equation_3_5_1 K) F x‖ ≤ η}) ∧
      (IsCompact S → ∃ ε > (0 : ℝ), ∀ q : Profile, ‖q‖ < ε →
        let Sq := {x | IsVariationalInequalitySolution (fun y => q + F y)
          0 0 (equation_3_5_1 K) x}
        Sq.Nonempty ∧ IsCompact Sq) := by
  exact ⟨hP.isConnected_solutions_of_isCompact hF hcl hc hne,
    fun _ ha hiso => hP.solutions_eq_singleton_of_isolated_solution hF hcl hc ha hiso,
    hP.exists_pos_isBounded_naturalMap_sublevel hF hcl hc hne,
    hP.exists_compact_nonempty_solutions_add_const hF hcl hc hne⟩

end FacchineiPang.Chapter03
