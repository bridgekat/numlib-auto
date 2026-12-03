/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Complementarity.FrictionalContact.Basic

/-!
# A discrete planar frictional contact problem

Section 2.7 of [facchinei2003finite] uses a displacement vector with one component
per displacement degree of freedom and force and slack vectors indexed by contact.
The displacement is in $\mathbb R^N$, as required by the stiffness matrix in (2.7.1).
The printed description gives $\mathbb R^{n_c}$, the contact-vector dimension.
-/

namespace FacchineiPang.Chapter02

variable {n m : ℕ}
local notation "U" => EuclideanSpace ℝ (Fin n)
local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "Stiffness" => Matrix (Fin n) (Fin n) ℝ
local notation "Contact" => Matrix (Fin m) (Fin n) ℝ

/-- Equation (2.7.1) of [facchinei2003finite]. Stiffness and contact forces balance
the external load. -/
def equation_2_7_1 (M : Stiffness) (Cn Ct : Contact) (f u : U) (pn pt : X) : Prop :=
  M.toEuclideanLin u + Cn.transpose.toEuclideanLin pn + Ct.transpose.toEuclideanLin pt = f

/-- Equation (2.7.2) of [facchinei2003finite]. The normal force and the remaining gap
are nonnegative and complementary. -/
abbrev equation_2_7_2 (Cn : Contact) (g : X) (u : U) (pn : X) : Prop :=
  FrictionalContact.normalContact pn (g - Cn.toEuclideanLin u)

/-- Equation (2.7.3) of [facchinei2003finite]. Tangential slip is the difference
of the positive and negative slip variables. -/
def equation_2_7_3 (Ct : Contact) (u uRef : U) (lPlus lMinus : X) : Prop :=
  Ct.toEuclideanLin (u - uRef) = lPlus - lMinus

/-- Equation (2.7.4) of [facchinei2003finite]. The two tangential slip variables
are complementary to the two Coulomb force slacks. -/
abbrev equation_2_7_4 (μ : ℝ) (pn pt lPlus lMinus : X) : Prop :=
  FrictionalContact.coulombContact μ pn pt lPlus lMinus

/-- Equation (2.7.5) of [facchinei2003finite]. Eliminating the two slip variables
gives the Coulomb interval at zero slip and the appropriate force endpoint
at nonzero slip. Normal contact and nonnegative friction give the bound sign. -/
theorem equation_2_7_5 (Ct : Contact) (u uRef : U) (μ : ℝ) (pn pt : X)
    (hμp : ∀ i, 0 ≤ μ * pn i) :
    (∃ lPlus lMinus : X, equation_2_7_3 Ct u uRef lPlus lMinus ∧
      equation_2_7_4 μ pn pt lPlus lMinus) ↔
      FrictionalContact.tangentialLaw μ pn pt (Ct.toEuclideanLin (u - uRef)) :=
  FrictionalContact.exists_coulombContact_iff_tangentialLaw hμp

/-- A solution of the discrete frictional contact system (2.7.1)–(2.7.4). -/
abbrev isFrictionalContactSolution (M : Stiffness) (Cn Ct : Contact) (f : U)
    (g : X) (uRef : U) (μ : ℝ) (u : U) (pn pt lPlus lMinus : X) : Prop :=
  FrictionalContact.IsSolution M.toEuclideanLin Cn.toEuclideanLin Ct.toEuclideanLin
    f g uRef μ u pn pt lPlus lMinus

/-- The four numbered contact conditions form the discrete frictional contact system. -/
theorem isFrictionalContactSolution_iff (M : Stiffness) (Cn Ct : Contact) (f : U)
    (g : X) (uRef : U) (μ : ℝ) (u : U) (pn pt lPlus lMinus : X) :
    isFrictionalContactSolution M Cn Ct f g uRef μ u pn pt lPlus lMinus ↔
      equation_2_7_1 M Cn Ct f u pn pt ∧ equation_2_7_2 Cn g u pn ∧
        equation_2_7_3 Ct u uRef lPlus lMinus ∧ equation_2_7_4 μ pn pt lPlus lMinus := by
  simp only [FrictionalContact.IsSolution, equation_2_7_1, equation_2_7_3,
    Cn.toEuclideanLin_transpose_eq_adjoint, Ct.toEuclideanLin_transpose_eq_adjoint]

end FacchineiPang.Chapter02
