/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Generalized
import Numlib.Analysis.Variational.Inequality.Generalized

/-!
# Generalized variational inequality and complementarity problems

Section 1.6 of [facchinei2003finite] defines hemivariational inequalities, generalized
quasi-variational inequalities, and implicit and multi-vertical complementarity.
-/

namespace FacchineiPang.Chapter01

variable {n m l r : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The hemivariational inequality of §1.6 of [facchinei2003finite]. -/
abbrev IsHemivariationalSolution (K : Set E) (a : E → E → ℝ) (φ : E → ℝ) (x : E) : Prop :=
  IsHemivariationalInequalitySolution K a φ x

/-- The quasi-variational inequality with a set-valued field of §1.6 of [facchinei2003finite]. -/
abbrev IsGeneralizedQuasiVariationalSolution (K F : E → Set E) (x v : E) : Prop :=
  IsGeneralizedQVISolution K F x v

/-- The implicit conic complementarity problem of §1.6 of [facchinei2003finite]. The additional
variables are unconstrained. -/
abbrev IsImplicitComplementaritySolution (K : Set E)
    (F : E × E × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l)) (x y : E)
    (z : EuclideanSpace ℝ (Fin m)) : Prop :=
  Complementarity.IsImplicitSolution K F x y z

/-- The multi-vertical complementarity problem of §1.6 of [facchinei2003finite]. -/
abbrev IsMultiVerticalComplementaritySolution (D : Set E)
    (F : Fin r → E → EuclideanSpace ℝ (Fin m)) (x : E) : Prop :=
  Complementarity.IsMultiVerticalSolution D (fun i u j => F i u j) x

/-- In the multi-vertical problem of §1.6, the coordinatewise minima vanish precisely at
the feasible solutions. -/
theorem multiVertical_iff_min_eq_zero (D : Set E) (hr : 0 < r)
    (F : Fin r → E → EuclideanSpace ℝ (Fin m)) (x : E) :
    letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    IsMultiVerticalComplementaritySolution D F x ↔
      x ∈ D ∧ ∀ j : Fin m, Finset.univ.inf' Finset.univ_nonempty (fun i => F i x j) = 0 := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact Complementarity.isMultiVerticalSolution_iff_inf'_eq_zero

end FacchineiPang.Chapter01
