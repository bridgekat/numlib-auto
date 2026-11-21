/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import NumlibSurface.ElmanSilvesterWathen.Chapter07.Section03

/-! # Matrix-dependent semicoarsening for grid-aligned convection -/

open Matrix
open scoped Kronecker

namespace ElmanSilvesterWathen.Chapter07

noncomputable section

/-- The grid-aligned normalized convection–diffusion stencil in Reusken,
Numerische Mathematik 91 (2002), equation (2.1). -/
def reuskenTridiagonal (γ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 1
    else if i.val + 1 = j.val then -γ
    else if j.val + 1 = i.val then -(1 - γ) else 0

/-- The coarse interior nodes are the even fine nodes in one-based
grid indexing. The spacings change only along the horizontal axis. -/
def semicoarseningHorizontalInjection (n : ℕ) : Matrix (Fin n) (Fin (2 * n + 1)) ℝ :=
  fun i j => if j.val = 2 * i.val + 1 then 1 else 0

/-- **Section 7.3.4** of [elman2014finite]. Reusken's transfer is the
identity along the transverse axis and uses the tridiagonal matrix
on the coarsened axis, as in (2.8) and (2.10) of his analysis. -/
def semicoarseningConvectionDiffusion {y : Type*} [DecidableEq y] (n : ℕ) (γ : ℝ) :
    Matrix (y × Fin n) (y × Fin (2 * n + 1)) ℝ ×
    Matrix (y × Fin (2 * n + 1)) (y × Fin n) ℝ :=
  let J := semicoarseningHorizontalInjection n
  let H := 2 • (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) -
    reuskenTridiagonal γ (2 * n + 1)
  ((1 : Matrix y y ℝ) ⊗ₖ ((1 / 2 : ℝ) • (J * H)), (1 : Matrix y y ℝ) ⊗ₖ (H * Jᵀ))

/-- The coarse operator transfers the horizontal stencil and retains the
transverse difference matrix at its original resolution. This is (2.11)
of Reusken's analysis. -/
def semicoarseningCoarseOperator {y : Type*} [Fintype y] [DecidableEq y] (n : ℕ) (γ α β : ℝ)
    (Ay : Matrix y y ℝ) : Matrix (y × Fin n) (y × Fin n) ℝ :=
  let T := reuskenTridiagonal γ (2 * n + 1)
  let R := (semicoarseningConvectionDiffusion (y := y) n γ).1
  let P := (semicoarseningConvectionDiffusion (y := y) n γ).2
  α • (R * ((1 : Matrix y y ℝ) ⊗ₖ T) * P) + β • (Ay ⊗ₖ 1)

variable {y : Type*} [Fintype y] [DecidableEq y]

/-- The coarse-grid matrix has the same tensor decomposition as the fine
matrix. Only the horizontal factor is projected by the two transfers. -/
theorem semicoarseningCoarseOperator_kronecker (n : ℕ) (γ α β : ℝ) (Ay : Matrix y y ℝ) :
    let J := semicoarseningHorizontalInjection n
    let T := reuskenTridiagonal γ (2 * n + 1)
    let H := 2 • (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) - T
    let rx := (1 / 2 : ℝ) • (J * H)
    let px := H * Jᵀ
    semicoarseningCoarseOperator n γ α β Ay =
      α • ((1 : Matrix y y ℝ) ⊗ₖ (rx * T * px)) + β • (Ay ⊗ₖ 1) := by
  simp only [semicoarseningCoarseOperator, semicoarseningConvectionDiffusion,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem tensorGrid_conj {x : Type*} [Fintype x] [DecidableEq x]
    (X : Matrix x x ℝ) (A Q : Matrix y y ℝ) (μ : y → ℝ) (α β : ℝ)
    (hQ : Qᵀ * Q = 1) (hA : Qᵀ * A * Q = Matrix.diagonal μ) :
    (Qᵀ ⊗ₖ (1 : Matrix x x ℝ)) *
      (α • ((1 : Matrix y y ℝ) ⊗ₖ X) + β • (A ⊗ₖ (1 : Matrix x x ℝ))) *
      (Q ⊗ₖ (1 : Matrix x x ℝ)) =
        α • ((1 : Matrix y y ℝ) ⊗ₖ X) + β • (Matrix.diagonal μ ⊗ₖ 1) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hQ, hA]

/-- An orthogonal transverse eigenbasis reduces the fine and coarse
operators to independent one-dimensional convection–diffusion–reaction
blocks. For the Dirichlet constant-coefficient transverse stencil one can
take the discrete sine eigenvectors. -/
theorem semicoarseningConvectionDiffusion_modes (n : ℕ) (γ α β : ℝ)
    (Ay Q : Matrix y y ℝ) (μ : y → ℝ)
    (hQ : Qᵀ * Q = 1) (hA : Qᵀ * Ay * Q = Matrix.diagonal μ) :
    let J := semicoarseningHorizontalInjection n
    let T := reuskenTridiagonal γ (2 * n + 1)
    let H := 2 • (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) - T
    let Tc := ((1 / 2 : ℝ) • (J * H)) * T * (H * Jᵀ)
    let If := (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    let Ic := (1 : Matrix (Fin n) (Fin n) ℝ)
    let Id := (1 : Matrix y y ℝ)
    (Qᵀ ⊗ₖ If) * (α • (Id ⊗ₖ T) + β • (Ay ⊗ₖ If)) * (Q ⊗ₖ If) =
      Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)
        (Matrix.blockDiagonal (fun j => α • T + (β * μ j) • If)) ∧
    (Qᵀ ⊗ₖ Ic) * semicoarseningCoarseOperator n γ α β Ay * (Q ⊗ₖ Ic) =
      Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)
        (Matrix.blockDiagonal (fun j => α • Tc + (β * μ j) • Ic)) := by
  dsimp only
  rw [semicoarseningCoarseOperator_kronecker, tensorGrid_conj _ _ _ _ _ _ hQ hA,
    tensorGrid_conj _ _ _ _ _ _ hQ hA]
  constructor <;> ext ⟨j, i⟩ ⟨k, l⟩
  all_goals
    by_cases h : j = k
    · subst k
      simp [Matrix.reindex_apply, Matrix.blockDiagonal, Matrix.one_apply]
    · simp [Matrix.reindex_apply, Matrix.blockDiagonal, Matrix.one_apply, h]


/-- The transfer operators commute with the transverse change of basis.
Each horizontal mode uses the same one-dimensional restriction and
prolongation. -/
theorem semicoarseningConvectionDiffusion_transfer_modes (n : ℕ) (γ : ℝ)
    (Q : Matrix y y ℝ) (hQ : Qᵀ * Q = 1) :
    let R := (semicoarseningConvectionDiffusion (y := y) n γ).1
    let P := (semicoarseningConvectionDiffusion (y := y) n γ).2
    let If := (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    let Ic := (1 : Matrix (Fin n) (Fin n) ℝ)
    (Qᵀ ⊗ₖ Ic) * R * (Q ⊗ₖ If) = R ∧
      (Qᵀ ⊗ₖ If) * P * (Q ⊗ₖ Ic) = P := by
  simp only [semicoarseningConvectionDiffusion, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, hQ, and_self]

end
end ElmanSilvesterWathen.Chapter07
