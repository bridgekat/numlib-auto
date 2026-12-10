/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.FrictionalContact.SmallFriction
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section07

/-!
# The reduced LCP and small-friction solvability

The reduced system in §2.7 of [facchinei2003finite] follows by substituting
$p_t=\mu p_n-v^+$ into (2.7.1) and then into the normal gap and positive-slip slack.
In the printed reduction the coefficient $C_n-\mu C_t$ in equilibrium has a
sign error. The coefficient of $p_n$ is $C_n+\mu C_t$. Correspondingly, the
normal/$v^+$ block is $-C_nM^{-1}C_t^\mathsf T$ and the positive-slip/$p_n$
block is $-C_tM^{-1}(C_n+\mu C_t)^\mathsf T$. The formal reduction uses
these signs so that its solution set agrees with the contact equations.
-/

open FrictionalContact Set

namespace FacchineiPang.Chapter02

variable {n m : ℕ}
local notation "U" => EuclideanSpace ℝ (Fin n)
local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "J" => Fin m ⊕ (Fin m ⊕ Fin m)
local notation "Z" => FrictionalContact.ReducedState (Fin m)
local notation "Stiffness" => Matrix (Fin n) (Fin n) ℝ
local notation "Contact" => Matrix (Fin m) (Fin n) ℝ

/-- Assumption (B) of §2.7. The columns of $[C_n^\mathsf T\ C_t^\mathsf T]$
are linearly independent, expressed as injectivity of the contact force map. -/
def assumption_2_7_B (Cn Ct : Contact) : Prop :=
  Function.Injective fun p : X × X => Cn.transpose.toEuclideanLin p.1 +
    Ct.transpose.toEuclideanLin p.2

/-- The matrix of the reduced contact map in the three coordinate blocks
$(p_n,v^+,\lambda_t^-)$. -/
noncomputable def reducedFrictionalContactMatrix (M : Stiffness) (Cn Ct : Contact) (μ : ℝ) :
    Matrix J J ℝ :=
  let b := (EuclideanSpace.basisFun J ℝ).toBasis
  (reducedLinearMap Cn.toEuclideanLin Ct.toEuclideanLin M⁻¹.toEuclideanLin μ).toMatrix b b

/-- The Euclidean operator of the reduced matrix implements the three block formulas. -/
theorem reducedFrictionalContactMatrix_toEuclideanLin (M : Stiffness) (Cn Ct : Contact) (μ : ℝ) :
    (reducedFrictionalContactMatrix M Cn Ct μ).toEuclideanLin =
      reducedLinearMap Cn.toEuclideanLin Ct.toEuclideanLin M⁻¹.toEuclideanLin μ := by
  rw [reducedFrictionalContactMatrix, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_toMatrix]

/-- The constant term of the reduced LCP in §2.7. -/
noncomputable def reducedFrictionalContactOffset (M : Stiffness) (Cn Ct : Contact)
    (f : U) (g : X) (uRef : U) : Z :=
  reducedOffset Cn.toEuclideanLin Ct.toEuclideanLin M⁻¹.toEuclideanLin f g uRef

/-- The contact system is solvable exactly when its reduced LCP is solvable,
provided that the stiffness is invertible. -/
theorem exists_frictionalContactSolution_iff_exists_reduced (M : Stiffness) (hM : IsUnit M)
    (Cn Ct : Contact) (f : U) (g : X) (uRef : U) (μ : ℝ) :
    (∃ u : U, ∃ pn pt lPlus lMinus : X,
      isFrictionalContactSolution M Cn Ct f g uRef μ u pn pt lPlus lMinus) ↔
    ∃ x : Z, Complementarity.IsNonlinearSolution
      (fun y => reducedFrictionalContactOffset M Cn Ct f g uRef +
        (reducedFrictionalContactMatrix M Cn Ct μ).toEuclideanLin y) x := by
  rw [reducedFrictionalContactMatrix_toEuclideanLin]
  exact exists_solution_iff_exists_reduced M.toEuclideanLin M⁻¹.toEuclideanLin
    Cn.toEuclideanLin Ct.toEuclideanLin (Matrix.toEuclideanLin_mul_nonsing_inv_apply hM)
    (Matrix.toEuclideanLin_nonsing_inv_mul_apply hM) f g uRef μ

/-- **Proposition 2.7.1** of [facchinei2003finite]. Under positive definite stiffness
and independent contact columns, sufficiently small nonnegative friction gives
a copositive reduced LCP whose homogeneous solutions pair nonnegatively with the
constant term. The reduced LCP and the contact system both have solutions. -/
theorem proposition_2_7_1 (M : Stiffness) (Cn Ct : Contact) (f : U) (g : X) (uRef : U)
    (hM : M.PosDef) (hB : assumption_2_7_B Cn Ct) :
    ∃ μMax > (0 : ℝ), ∀ μ ∈ Icc (0 : ℝ) μMax,
      let A := (reducedFrictionalContactMatrix M Cn Ct μ).toEuclideanLin
      let q := reducedFrictionalContactOffset M Cn Ct f g uRef
      A.IsCopositiveOn (Complementarity.nonnegOrthant J) ∧
        (∀ x : Z, Complementarity.IsNonlinearSolution A x → 0 ≤ inner ℝ q x) ∧
        (∃ x : Z, Complementarity.IsNonlinearSolution (fun y => q + A y) x) ∧
        ∃ u : U, ∃ pn pt lPlus lMinus : X,
          isFrictionalContactSolution M Cn Ct f g uRef μ u pn pt lPlus lMinus := by
  let N := Cn.toEuclideanLin
  let T := Ct.toEuclideanLin
  let R := M⁻¹.toEuclideanLin
  have hRank : fullRowRank N T := by
    simp only [fullRowRank, N, T, ← Cn.toEuclideanLin_transpose_eq_adjoint,
      ← Ct.toEuclideanLin_transpose_eq_adjoint]
    exact hB
  have hR : R.IsCoercive := hM.inv.isSymmetricCoercive_toEuclideanLin.2
  obtain ⟨μMax, hμMax, hsmall⟩ := exists_small_friction N T R hR hRank
  refine ⟨μMax, hμMax, fun μ hμ => ?_⟩
  dsimp only
  rw [reducedFrictionalContactMatrix_toEuclideanLin]
  obtain ⟨hcop, hzero⟩ := hsmall μ hμ
  have hLcp := exists_reduced_solution_of_kernel_zero_blocks N T R μ hcop hzero f g uRef
  refine ⟨hcop, ?_, hLcp, (exists_frictionalContactSolution_iff_exists_reduced
    M hM.isUnit Cn Ct f g uRef μ).mpr ?_⟩
  · intro x hx
    obtain ⟨hp, hv⟩ := hzero x hx
    rw [real_inner_comm x, reducedFrictionalContactOffset, reducedOffset,
      inner_pack, hp, hv]
    simp only [inner_zero_left, inner_zero_right, add_zero, le_refl]
  · simpa only [reducedFrictionalContactMatrix_toEuclideanLin,
      reducedFrictionalContactOffset, N, T, R] using hLcp

end FacchineiPang.Chapter02
