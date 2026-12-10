/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.DirectionalCriticalSet

/-!
# Directional critical sets of a parametric variational inequality
-/

open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

/-- **Proposition 5.4.7** of [facchinei2003finite]. The constraints are indexed
by the base active set, so absent multipliers are understood to be zero.
The parameter direction has the dimension of the parameter space. -/
theorem proposition_5_4_7 {n p : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → EuclideanSpace ℝ (Fin n)) (g : ι → EuclideanSpace ℝ (Fin p))
    (dp : EuclideanSpace ℝ (Fin p)) (f : EuclideanSpace ℝ (Fin n))
    (ell : EuclideanSpace ℝ ι) (hEll : (∀ i, 0 ≤ ell i) ∧ ∑ i, ell i • a i = -f) :
    let b := WithLp.toLp 2 (fun i => ⟪dp, g i⟫)
    (Constrained.directionalCriticalSet a b ell).Nonempty ↔
      IsMaxOn (fun l : EuclideanSpace ℝ ι => ⟪b, l⟫)
        {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i • a i = -f} ell :=
  Constrained.nonempty_directionalCriticalSet_iff_isMaxOn a _ f ell hEll

end FacchineiPang.Chapter05
