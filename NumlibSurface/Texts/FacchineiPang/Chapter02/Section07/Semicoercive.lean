/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.FrictionalContact.Semicoercive
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section07.Existence

/-!
# Semicoercive planar contact

Section 2.7 of [facchinei2003finite] introduces the displayed field
$F_\varepsilon$ by adding $\varepsilon u$ to equilibrium. The preceding
printed cross-reference to (2.7.8)–(2.7.10) is corrected to (2.7.1)–(2.7.4)
with stiffness $M + \varepsilon I$, as specified by the displayed field.
-/

open FrictionalContact

namespace FacchineiPang.Chapter02

variable {n m : ℕ}
local notation "U" => EuclideanSpace ℝ (Fin n)
local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "Stiffness" => Matrix (Fin n) (Fin n) ℝ
local notation "Contact" => Matrix (Fin m) (Fin n) ℝ

/-- Proposition 2.7.4 of [facchinei2003finite]. Under positive semidefinite
stiffness and the restricted force-kernel condition, bounded work on the
triples satisfying normal contact and the signed tangential law gives a
solution of the frictional contact problem. -/
theorem proposition_2_7_4 (M : Stiffness) (Cn Ct : Contact) (f : U) (g : X) (uRef : U) (μ : ℝ)
    (hM : M.PosSemidef) (hRank : equation_2_7_6 Cn Ct) (hμ : 0 < μ)
    (hWork : BddAbove
      (loadWork f g (Ct.toEuclideanLin uRef) ''
        feasibleTriples Cn.toEuclideanLin Ct.toEuclideanLin g uRef μ)) :
    ∃ (u : U) (pn pt lPlus lMinus : X),
      isFrictionalContactSolution M Cn Ct f g uRef μ u pn pt lPlus lMinus := by
  have hKernel : hasTrivialNonnegativeForceKernel Cn.toEuclideanLin Ct.toEuclideanLin := by
    simpa only [equation_2_7_6, hasTrivialNonnegativeForceKernel,
      Cn.toEuclideanLin_transpose_eq_adjoint, Ct.toEuclideanLin_transpose_eq_adjoint] using hRank
  exact exists_isSolution_of_nonneg_stiffness M.toEuclideanLin Cn.toEuclideanLin Ct.toEuclideanLin
    f g uRef μ hμ.le (Matrix.isPositive_toEuclideanLin_iff.mpr hM).inner_nonneg_left hKernel hWork

end FacchineiPang.Chapter02
