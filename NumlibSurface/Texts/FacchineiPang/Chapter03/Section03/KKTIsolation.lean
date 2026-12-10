/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.KKTIsolation
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section03

/-!
# Isolation of KKT triples in finitely represented variational inequalities
-/

open Constrained Filter Set
open scoped Topology

namespace FacchineiPang.Chapter03

open FacchineiPang.Chapter01

variable {n p m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => ((Fin p → ℝ) × (Fin m → ℝ))

/-- The necessity direction of **Theorem 3.3.12(b)** of [facchinei2003finite].
Isolation of the triple forces its base multiplier fiber to be a singleton. -/
theorem theorem_3_3_12_b_multiplier_unique {F : E → E} {h : Fin p → E → ℝ}
    {g : Fin m → E → ℝ} {x : E} {a : M} (ha : IsIsolatedVIKKTPoint F h g x a) :
    viKKTMultiplierSet h g F x = {a} := by
  ext b
  exact ⟨fun hb => mem_singleton_iff.mpr (ha.multiplier_eq hb),
    fun hb => (mem_singleton_iff.mp hb).symm ▸ ha.1⟩

/-- **Proposition 3.3.14** of [facchinei2003finite]. If a KKT triple at a
variational inequality solution is locally unique, its primal solution is isolated. -/
theorem proposition_3_3_14 {F : E → E} {h : Fin p → E → ℝ} {g : Fin m → E → ℝ}
    {x : E} {a : M} (hx : definition_1_1_1 (equation_1_3_4 h g) F x)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) x) (hg : ∀ i, ContDiffAt ℝ 1 (g i) x)
    (hF : ContinuousWithinAt F (equation_1_3_4 h g) x)
    (ha : IsIsolatedVIKKTPoint F h g x a) :
    definition_3_3_1 (equation_1_3_4 h g) F x := by
  have hn := ha.eventually_eq_of_isVariationalInequalitySolution hh hg hF
  refine ⟨_, hn, ?_⟩
  ext y
  constructor
  · rintro ⟨hs, hy⟩
    exact mem_singleton_iff.mpr (hy hs)
  · intro hy
    obtain rfl := mem_singleton_iff.mp hy
    exact ⟨hx, mem_of_mem_nhds hn⟩

end FacchineiPang.Chapter03
