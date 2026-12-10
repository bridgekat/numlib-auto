/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Existence
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Existence for monotone affine complementarity

Theorem 2.4.7 of [facchinei2003finite] gives existence on polyhedral cones.
-/

open ConvexAnalysis FacchineiPang.Chapter01 Set

namespace FacchineiPang.Chapter02

/-- **Theorem 2.4.7** of [facchinei2003finite]. A monotone affine complementarity problem on a
polyhedral cone has a solution if and only if its feasible set is nonempty. The condition that
$z^\mathsf{T} M z \ge 0$ for all $z$ is monotonicity of the affine map on the whole space. -/
theorem theorem_2_4_7 {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : PolyhedralCone K) (q : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ z, 0 ≤ inner ℝ (M.toEuclideanLin z) z) :
    (∃ x, definition_1_1_2 K (equation_1_1_6 q M) x) ↔
      (equation_1_1_4 K (equation_1_1_6 q M)).Nonempty :=
  Complementarity.exists_isSolution_add_linearMap_iff hK q M.toEuclideanLin hM

end FacchineiPang.Chapter02
