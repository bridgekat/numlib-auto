/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Projection
import Numlib.Analysis.Variational.Inequality.Quasi

/-!
# The natural residual of a quasi-variational inequality
-/

variable {V : Type*} [NormedAddCommGroup V]

/-- The natural map $x \mapsto x - P_{K(x)}(x - F(x))$ for the QVI $(K,F)$. -/
noncomputable def quasiVariationalInequalityNaturalMap (K : V → Set V) (F : V → V) (x : V) : V :=
  variationalInequalityNaturalMap (K x) F x

/-- The natural map vanishes exactly at solutions wherever the feasible value is
nonempty, closed, and convex. -/
theorem isQuasiVariationalInequalitySolution_iff_naturalMap_eq_zero
    [InnerProductSpace ℝ V] [CompleteSpace V] {K : V → Set V} {F : V → V} {x : V}
    (hne : (K x).Nonempty) (hcl : IsClosed (K x)) (hconv : Convex ℝ (K x)) :
    IsQuasiVariationalInequalitySolution K F x ↔ quasiVariationalInequalityNaturalMap K F x = 0 :=
  isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hconv
