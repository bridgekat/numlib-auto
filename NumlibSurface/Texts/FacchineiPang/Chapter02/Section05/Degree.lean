/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineDegree
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section05

/-!
# Natural and normal indices of affine complementarity
-/

open Bornology Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 2.5.9** of [facchinei2003finite]. A conic $R_0$ pair with nonzero
natural or normal index has a nonempty bounded solution set for every constant shift. -/
theorem proposition_2_5_9 (d : BrouwerDegree E) (K : PointedCone ℝ E)
    (hcl : IsClosed (K : Set E)) (M : Matrix (Fin n) (Fin n) ℝ)
    (hR : isRZeroPair (K : Set E) M)
    (hi : d.index (variationalInequalityNaturalMap (K : Set E) M.toEuclideanLin) 0 ≠ 0 ∨
      d.index (variationalInequalityNormalMap (K : Set E) M.toEuclideanLin) 0 ≠ 0) (q : E) :
    {x | definition_1_1_2 (K : Set E) (equation_1_1_6 q M) x}.Nonempty ∧
      IsBounded {x | definition_1_1_2 (K : Set E) (equation_1_1_6 q M) x} :=
  AffineVI.exists_bounded_cp_solutions_of_index_ne_zero d K hcl hR hi q

/-- **Theorem 2.5.10** of [facchinei2003finite]. Under either of the stated
conditions on a conic $R_0$ pair, all shifts are solvable with bounded solution
sets, the natural degree is one on every enclosing bounded open domain, and
both homogeneous indices are one. -/
theorem theorem_2_5_10 (d : BrouwerDegree E) (K : PointedCone ℝ E)
    (hcl : IsClosed (K : Set E)) (M : Matrix (Fin n) (Fin n) ℝ)
    (hR : isRZeroPair (K : Set E) M)
    (h : M.toEuclideanLin.IsCopositiveOn (K : Set E) ∨
      ∃ q ∈ interior (PointedCone.dual (innerₗ E) (K : Set E) : Set E),
        {x | definition_1_1_2 (K : Set E) (equation_1_1_6 q M) x} = {0}) :
    let S (q : E) := {x | definition_1_1_2 (K : Set E) (equation_1_1_6 q M) x}
    let N (q : E) := variationalInequalityNaturalMap (K : Set E) (equation_1_1_6 q M)
    (∀ q, (S q).Nonempty ∧ IsBounded (S q)) ∧
      (∀ q U, IsOpen U → IsBounded U → S q ⊆ U →
        BrouwerDegree.Admissible (N q) U 0 ∧ d.value (N q) U 0 = 1) ∧
      d.index (variationalInequalityNaturalMap (K : Set E) M.toEuclideanLin) 0 = 1 ∧
        d.index (variationalInequalityNormalMap (K : Set E) M.toEuclideanLin) 0 = 1 :=
  AffineVI.cp_solutions_and_degree_of_isCopositiveOn_or_strict_shift d K hcl hR h

end FacchineiPang.Chapter02
