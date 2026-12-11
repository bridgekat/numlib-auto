/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.FrictionalContact.Existence
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section07.LoadBound

/-!
# Coercive planar contact with arbitrary positive friction

Section 2.7 of [facchinei2003finite] uses the restricted force-kernel condition
(2.7.6). Uniform bounds for the identity regularizations of the mixed contact
problem give existence through Theorem 2.6.1.
-/

open FrictionalContact

namespace FacchineiPang.Chapter02

variable {n m : ℕ}
local notation "U" => EuclideanSpace ℝ (Fin n)
local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "Stiffness" => Matrix (Fin n) (Fin n) ℝ
local notation "Contact" => Matrix (Fin m) (Fin n) ℝ

/-- Equations (2.7.8)–(2.7.10) of [facchinei2003finite]. A common parameter
regularizes equilibrium, tangential balance, and the three contact slacks. -/
abbrev equations_2_7_8_to_2_7_10 (M : Stiffness) (Cn Ct : Contact) (f : U)
    (g : X) (uRef : U) (μ τ : ℝ) (u : U) (pt pn lPlus lMinus : X) : Prop :=
  IsRegularizedSolution M.toEuclideanLin Cn.toEuclideanLin Ct.toEuclideanLin
    f g uRef μ τ u pt pn lPlus lMinus

private theorem restricted_force_kernel {Cn Ct : Contact} (h : equation_2_7_6 Cn Ct) :
    hasTrivialNonnegativeForceKernel Cn.toEuclideanLin Ct.toEuclideanLin := by
  simpa only [equation_2_7_6, hasTrivialNonnegativeForceKernel,
    Cn.toEuclideanLin_transpose_eq_adjoint, Ct.toEuclideanLin_transpose_eq_adjoint] using h

/-- Lemma 2.7.2 of [facchinei2003finite]. Under positive definite stiffness and
the restricted force-kernel condition, the Euclidean norms of the solutions of
(2.7.8)–(2.7.10) are bounded uniformly over every positive parameter. -/
theorem lemma_2_7_2 (M : Stiffness) (Cn Ct : Contact) (f : U) (g : X) (uRef : U) (μ : ℝ)
    (hM : M.PosDef) (hRank : equation_2_7_6 Cn Ct) (hμ : 0 < μ) :
    ∃ η > (0 : ℝ), ∀ τ > (0 : ℝ), ∀ (u : U) (pt pn lPlus lMinus : X),
      equations_2_7_8_to_2_7_10 M Cn Ct f g uRef μ τ u pt pn lPlus lMinus →
        ‖contactState u pt pn lPlus lMinus‖ ≤ η :=
  exists_uniform_bound_regularizedSolution
    hM.isSymmetricCoercive_toEuclideanLin.2 (restricted_force_kernel hRank) hμ.le

/-- Proposition 2.7.3 of [facchinei2003finite]. Under positive definite stiffness
and the restricted force-kernel condition, the model has a solution for every
positive friction coefficient. -/
theorem proposition_2_7_3 (M : Stiffness) (Cn Ct : Contact)
    (f : U) (g : X) (uRef : U) (μ : ℝ)
    (hM : M.PosDef) (hRank : equation_2_7_6 Cn Ct) (hμ : 0 < μ) :
    ∃ (u : U) (pn pt lPlus lMinus : X),
      isFrictionalContactSolution M Cn Ct f g uRef μ u pn pt lPlus lMinus :=
  exists_isSolution_of_coercive M.toEuclideanLin Cn.toEuclideanLin Ct.toEuclideanLin
    f g uRef μ hM.isSymmetricCoercive_toEuclideanLin.2 (restricted_force_kernel hRank) hμ.le

end FacchineiPang.Chapter02
