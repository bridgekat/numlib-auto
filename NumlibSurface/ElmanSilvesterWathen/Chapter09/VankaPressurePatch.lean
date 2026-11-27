/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section04
import NumlibSurface.ElmanSilvesterWathen.Chapter04.Section02

/-! # Single-pressure Vanka patches for the unstabilized Stokes system -/

namespace ElmanSilvesterWathen.Chapter09

open Matrix
open scoped Matrix

noncomputable section

variable {v p : Type*} [Fintype v] [DecidableEq v] [Fintype p] [DecidableEq p]

/-- The velocity coordinates coupled to a specified pressure test. -/
abbrev stokesVankaRowVelocity (B : Matrix p v ℝ) (q : p) := {i : v // B q i ≠ 0}

noncomputable instance stokesVankaRowVelocityFintype (B : Matrix p v ℝ) (q : p) :
    Fintype (stokesVankaRowVelocity B q) := by
  classical
  unfold stokesVankaRowVelocity
  infer_instance

instance stokesVankaRowVelocityDecidableEq (B : Matrix p v ℝ) (q : p) :
    DecidableEq (stokesVankaRowVelocity B q) := by
  unfold stokesVankaRowVelocity
  infer_instance

/-- Select a pressure coordinate and all velocity coordinates in its divergence row. -/
def stokesVankaRowPatch (B : Matrix p v ℝ) (q : p) : stokesVankaRowVelocity B q ⊕ Unit ↪ v ⊕ p where
  toFun := Sum.map Subtype.val (fun _ => q)
  inj' := Sum.map_injective.mpr
    ⟨Subtype.val_injective, fun a b _ => Subsingleton.elim a b⟩

omit [Fintype p] [DecidableEq p] in
/-- A one-pressure patch consisting of that row's coupled velocities is solvable
whenever the velocity stiffness is positive definite and the row is nonzero. -/
theorem stokesVankaRowPatch_isUnit {A : Matrix v v ℝ} (B : Matrix p v ℝ) (q : p)
    (hA : A.PosDef) (hrow : ∃ i, B q i ≠ 0) :
    IsUnit ((fromBlocks A Bᵀ B 0).submatrix (stokesVankaRowPatch B q)
      (stokesVankaRowPatch B q)) := by
  let a : stokesVankaRowVelocity B q ↪ v := ⟨Subtype.val, Subtype.val_injective⟩
  let b : Matrix (stokesVankaRowVelocity B q) Unit ℝ := fun i _ => B q i.val
  have hb : Function.Injective b.mulVec := by
    obtain ⟨i, hi⟩ := hrow
    intro x y h
    have he := congrFun h (⟨i, hi⟩ : stokesVankaRowVelocity B q)
    change (∑ j : Unit, b ⟨i, hi⟩ j * x j) = ∑ j : Unit, b ⟨i, hi⟩ j * y j at he
    have hxy : B q i * x () = B q i * y () := by simpa [b] using he
    funext j
    cases j
    exact mul_left_cancel₀ hi hxy
  have hsub : (fromBlocks A Bᵀ B 0).submatrix (stokesVankaRowPatch B q)
      (stokesVankaRowPatch B q) = saddleMatrix (A.submatrix a a) b 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  rw [hsub]
  exact isUnit_saddleMatrix_zero (hA.submatrix a.injective) hb

omit [DecidableEq p] in
/-- Full rank of the transposed divergence gives a genuine coupled velocity
for every pressure coordinate. The pressure basis may already be gauged. -/
theorem stokesVankaRowPatch_isUnit_of_injective {A : Matrix v v ℝ} (B : Matrix p v ℝ)
    (hA : A.PosDef) (hB : Function.Injective Bᵀ.mulVec) (q : p) :
    IsUnit ((fromBlocks A Bᵀ B 0).submatrix (stokesVankaRowPatch B q)
      (stokesVankaRowPatch B q)) := by
  classical
  refine stokesVankaRowPatch_isUnit B q hA ?_
  by_contra! hrow
  have hz : Bᵀ *ᵥ Pi.single q 1 = Bᵀ *ᵥ 0 := by
    ext i
    simp [hrow i]
  have he : (Pi.single q (1 : ℝ) : p → ℝ) = 0 := hB hz
  have hc := congrFun he q
  simp at hc

/-- In a nonsingular one-pressure Vanka patch, the unit-damped update
annihilates the residual on the pressure row and each coupled velocity. -/
theorem stokesVankaRowPatch_residual_zero {A : Matrix v v ℝ} (B : Matrix p v ℝ)
    (hA : A.PosDef) (hB : Function.Injective Bᵀ.mulVec) (q : p) (f x : v ⊕ p → ℝ) :
    let K := fromBlocks A Bᵀ B 0
    (f - K *ᵥ stokesVankaStep K (stokesVankaRowPatch B q) 1 f x) ∘
      stokesVankaRowPatch B q = 0 := by
  intro K
  simpa only [sub_self, zero_smul] using
    stokesVankaStep_localResidual K (stokesVankaRowPatch B q)
      (stokesVankaRowPatch_isUnit_of_injective B hA hB q) 1 f x

end

end ElmanSilvesterWathen.Chapter09
