/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.ParametricMultiplierStability
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Strong coherent orientation of inequality KKT matrices
-/

open Set
open scoped Matrix

namespace Constrained

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "E" => EuclideanSpace ℝ κ
local notation "M" => EuclideanSpace ℝ ι

/-- The signed bordered matrix of a primal Jacobian and a block of active
constraint gradients. The orientation uses the negative constraint Jacobian
in the lower block row. -/
def signedKKTMatrix {J : Finset ι} (B : Matrix κ κ ℝ) (a : ι → E) :
    Matrix (κ ⊕ J) (κ ⊕ J) ℝ :=
  let G : Matrix J κ ℝ := fun j k => a j k
  Matrix.fromBlocks B Gᵀ (-G) 0

/-- A SCOC block consists of independent active constraints and supports a
stationary nonnegative multiplier. -/
def isSCOCBlock (I : Set ι) (a : ι → E) (f : E) (J : Finset ι) (ell : M) : Prop :=
  (J : Set ι) ⊆ I ∧ LinearIndependent ℝ (fun i : J => a i) ∧
    ell ∈ inequalityMultiplierSet I a f ∧ ∀ i ∉ J, ell i = 0

variable [DecidableEq κ] [DecidableEq ι]

/-- All signed KKT matrices of independent multiplier-supporting active
blocks have one common nonzero determinant sign. -/
def HasStrongCoherentOrientation (I : Set ι) (a : ι → E) (f : E)
    (B : M → Matrix κ κ ℝ) : Prop :=
  ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ J ell, isSCOCBlock I a f J ell →
    0 < σ * (signedKKTMatrix (J := J) (B ell) a).det

end Constrained
