/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.DirectionalKKT

/-!
# Uniqueness of the linearized KKT pair
-/

open Constrained
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

/-- The unique directional KKT pair in **Theorem 5.4.15(b)** of
[facchinei2003finite], given the uniqueness of the directional AVI.
The index types carry the positive and weakly active base constraints,
respectively. -/
theorem theorem_5_4_15_unique_directional_KKT_of_unique_avi
    {n : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : α → EuclideanSpace ℝ (Fin n)) (b : β → EuclideanSpace ℝ (Fin n))
    (r : α → ℝ) (s : β → ℝ) (hLICQ : LinearIndependent ℝ (Sum.elim a b))
    (hVI : ∃! v, IsVariationalInequalitySolution F 0 0
      {z | (∀ i, ⟪z, a i⟫ + r i = 0) ∧ ∀ j, ⟪z, b j⟫ + s j ≤ 0} v) :
    ∃! z : EuclideanSpace ℝ (Fin n) × (α → ℝ) × (β → ℝ),
      IsDirectionalVIKKTPoint F a b r s z.1 z.2.1 z.2.2 :=
  existsUnique_directionalKKT_of_existsUnique_vi F a b r s hLICQ hVI

end FacchineiPang.Chapter05
