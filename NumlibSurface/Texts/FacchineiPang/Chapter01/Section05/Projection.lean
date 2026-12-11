/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Distance
import Numlib.Analysis.Variational.Inequality.Projection
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Euclidean projection and equation reformulations

Section 1.5.2 of [facchinei2003finite] gives the principal properties of the Euclidean projector
and uses it to formulate the variational inequality as either a natural-map or a normal-map
equation.
-/

namespace FacchineiPang.Chapter01

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

variable {K : Set (EuclideanSpace ℝ (Fin n))}
  (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
include hne hcl hK

/-- **Theorem 1.5.5(a)** of [facchinei2003finite]. A nonempty closed convex set has a unique
closest point to every given point. -/
theorem theorem_1_5_5_a (x : E) : ∃! y, IsBestApprox K x y :=
  existsUnique_isBestApprox hne hcl hK x

/-- **Theorem 1.5.5(b)** of [facchinei2003finite]. The projector is characterized by the
variational inequality with coefficient $y-x$ at a candidate projection $y$. -/
theorem theorem_1_5_5_b (x y : E) :
    bestApprox K x = y ↔ y ∈ K ∧ ∀ z ∈ K, 0 ≤ inner ℝ (z - y) (y - x) := by
  rw [bestApprox_eq_iff hne hcl hK]
  refine and_congr_right fun _ => forall₂_congr fun z _ => ?_
  rw [show y - x = -(x - y) by simp only [neg_sub], inner_neg_right,
    real_inner_comm (x - y) (z - y), neg_nonneg]

/-- **Theorem 1.5.5(c)** of [facchinei2003finite]. The projector is firmly nonexpansive. -/
theorem theorem_1_5_5_c (u v : E) :
    ‖bestApprox K u - bestApprox K v‖ ^ 2 ≤
      inner ℝ (bestApprox K u - bestApprox K v) (u - v) :=
  norm_bestApprox_sub_sq_le_inner_sub hne hcl hK u v

/-- **Theorem 1.5.5(d)** of [facchinei2003finite]. The projector is nonexpansive. -/
theorem theorem_1_5_5_d (u v : E) :
    ‖bestApprox K u - bestApprox K v‖ ≤ ‖u - v‖ :=
  norm_bestApprox_sub_bestApprox_le hne hcl hK u v

/-- **Theorem 1.5.5(e)** of [facchinei2003finite]. Half the squared distance to the set is
continuously differentiable, with gradient $x-P_K(x)$. -/
theorem theorem_1_5_5_e :
    ContDiff ℝ 1 (fun x => ‖x - bestApprox K x‖ ^ 2 / 2) ∧
      ∀ x : E, HasGradientAt (fun y => ‖y - bestApprox K y‖ ^ 2 / 2) (x - bestApprox K x) x :=
  ⟨contDiff_one_half_sq_norm_sub_bestApprox hne hcl hK, hasGradientAt_half_sq_norm_sub_bestApprox
    hne hcl hK⟩

/-- **Proposition 1.5.8** of [facchinei2003finite]. A point solves the variational inequality iff
its natural map residual is zero. The nonempty hypothesis ensures that the projector exists. -/
theorem proposition_1_5_8 (F : E → E) (x : E) :
    definition_1_1_1 K F x ↔ variationalInequalityNaturalMap K F x = 0 :=
  isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK

/-- **Proposition 1.5.9** of [facchinei2003finite]. The solutions are the projections of the
zeros of the normal map. The nonempty hypothesis ensures that the projector exists. -/
theorem proposition_1_5_9 (F : E → E) (x : E) :
    definition_1_1_1 K F x ↔
      ∃ z, x = bestApprox K z ∧ variationalInequalityNormalMap K F z = 0 :=
  isVariationalInequalitySolution_iff_exists_normalMap_eq_zero hne hcl hK

omit hne hcl hK in
/-- **Example 1.5.10** of [facchinei2003finite]. Projection onto a nonempty box is the
coordinatewise mid function, including infinite bounds. -/
theorem example_1_5_10 {a b : Fin n → EReal} (hbox : (equation_1_1_7 a b).Nonempty)
    (x : E) (i : Fin n) :
    bestApprox (equation_1_1_7 a b) x i = clipCoordinate (a i) (b i) (x i) :=
  bestApprox_euclideanBox_apply hbox x i

/-- The bijectivity equivalence underlying Proposition 1.5.11 of [facchinei2003finite]. -/
theorem normalMap_bijective_iff_existsUnique (F : E → E) :
    Function.Bijective (variationalInequalityNormalMap K F) ↔
      ∀ q : E, ∃! x, definition_1_1_1 K (fun y => q + F y) x :=
  variationalInequalityNormalMap_bijective_iff hne hcl hK

end FacchineiPang.Chapter01
