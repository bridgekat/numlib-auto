/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Quasi

/-!
# Hemivariational and generalized quasi-variational inequalities

The hemivariational inequality allows a scalar function of the point and displacement
and a potential. The generalized quasi-variational inequality allows both its feasible
set and its field value to depend set-valuedly on the candidate.
-/

open Set

/-- The hemivariational inequality for a potential $\varphi$ and displacement term $a$
requires feasibility and $a(x,y-x)+\varphi(y)-\varphi(x)\ge0$ for all feasible $y$. -/
def IsHemivariationalInequalitySolution {V : Type*} [Sub V] (K : Set V)
    (a : V → V → ℝ) (φ : V → ℝ) (x : V) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, 0 ≤ a x (y - x) + φ y - φ x

/-- The hemivariational inequality with no displacement term is minimization of the
potential over the feasible set. -/
theorem isHemivariationalInequalitySolution_zero_iff_isMinOn {V : Type*} [Sub V]
    {K : Set V} {φ : V → ℝ} {x : V} :
    IsHemivariationalInequalitySolution K 0 φ x ↔ x ∈ K ∧ IsMinOn φ K x := by
  simp only [IsHemivariationalInequalitySolution, isMinOn_iff, Pi.zero_apply, zero_add, sub_nonneg]

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The hemivariational inequality includes the usual variational inequality when its
displacement term is a pairing and its potential is zero. -/
theorem isHemivariationalInequalitySolution_inner_zero_iff {K : Set V} {F : V → V} {x : V} :
    IsHemivariationalInequalitySolution K (fun u d => inner ℝ (F u) d) 0 x ↔
      IsVariationalInequalitySolution F 0 0 K x := by
  simp only [IsHemivariationalInequalitySolution, Pi.zero_apply, add_zero, sub_zero,
    isVariationalInequalitySolution_zero_zero_iff]

/-- The generalized quasi-variational inequality has a candidate $x$ and a field witness $v$.
It requires $x\in K(x)$, $v\in F(x)$ and nonnegative pairings with the feasible displacements. -/
def IsGeneralizedQVISolution (K F : V → Set V) (x v : V) : Prop :=
  v ∈ F x ∧ IsQuasiVariationalInequalitySolution K (fun _ => v) x

/-- The generalized quasi-variational inequality reduces to the ordinary one for singleton
field values. -/
theorem isGeneralizedQVISolution_singleton_iff {K : V → Set V} {F : V → V} {x : V} :
    (∃ v, IsGeneralizedQVISolution K (fun y => {F y}) x v) ↔
      IsQuasiVariationalInequalitySolution K F x := by
  simp only [IsGeneralizedQVISolution, isQuasiVariationalInequalitySolution_iff, mem_singleton_iff,
    exists_eq_left]

end InnerProduct
