/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.FrictionalContact.LoadBound
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section07

/-!
# The contact force condition for arbitrary friction

The weaker rank condition in §2.7 of [facchinei2003finite] concerns only
force pairs with nonnegative normal force.
-/

open FrictionalContact

namespace FacchineiPang.Chapter02

variable {n m : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "Contact" => Matrix (Fin m) (Fin n) ℝ

/-- Equation (2.7.6) of [facchinei2003finite]. With nonnegative normal force,
the only contact force pair with zero combined load is zero. -/
def equation_2_7_6 (Cn Ct : Contact) : Prop :=
  ∀ pt pn : X, (∀ i, 0 ≤ pn i) →
    Ct.transpose.toEuclideanLin pt + Cn.transpose.toEuclideanLin pn = 0 →
      (pt, pn) = 0

/-- Equation (2.7.7) of [facchinei2003finite]. The restricted kernel condition
is equivalent to a bound on the Euclidean norm of the contact force pair by
the norm of the combined load. -/
theorem equation_2_7_7 (Cn Ct : Contact) :
    equation_2_7_6 Cn Ct ↔
      ∃ δ > (0 : ℝ), ∀ pt pn : X, (∀ i, 0 ≤ pn i) →
        ‖(WithLp.toLp 2 (pt, pn) : WithLp 2 (X × X))‖ ≤
          δ * ‖Ct.transpose.toEuclideanLin pt + Cn.transpose.toEuclideanLin pn‖ := by
  simp only [equation_2_7_6, Ct.toEuclideanLin_transpose_eq_adjoint,
    Cn.toEuclideanLin_transpose_eq_adjoint]
  exact hasTrivialNonnegativeForceKernel_iff_norm_bound _ _

end FacchineiPang.Chapter02
