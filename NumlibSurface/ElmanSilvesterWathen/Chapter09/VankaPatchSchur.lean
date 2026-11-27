/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.VankaPressurePatch

/-! # Variational estimates for a one-pressure Vanka Schur pivot -/

namespace ElmanSilvesterWathen.Chapter09

open Matrix Chapter03
open scoped Matrix

noncomputable section

variable {v p : Type*} [Fintype v] [DecidableEq v] [Fintype p] [DecidableEq p]
variable (A : Matrix v v ℝ) (B : Matrix p v ℝ) (q : p)

local notation "J" => stokesVankaRowVelocity B q
local notation "e" => (Subtype.val : J → v)
local notation "A₀" => A.submatrix e e
local notation "B₀" => ((fun (_ : Unit) (i : J) => B q (Subtype.val i)) : Matrix Unit J ℝ)
local notation "E" => (connectivity e : Matrix v J ℝ)

/-- Positive Schur pivot of the single pressure coordinate in the local Stokes solve. -/
def stokesVankaRowSchur : ℝ := stokesPressureSchur A₀ B₀ () ()

set_option maxHeartbeats 1800000 in
-- The local velocity Rayleigh quotient uses the exact scattered energy.
omit [Fintype p] [DecidableEq p] in
/-- The local Schur pivot is bounded above by the same diagonal of the
full pressure Schur matrix. The proof extends any local velocity by zero. -/
theorem stokesVankaRowSchur_le [Finite p] (hA : A.PosDef) :
    stokesVankaRowSchur A B q ≤ stokesPressureSchur A B q q := by
  classical
  let _ : Fintype p := Fintype.ofFinite p
  let t : Unit → ℝ := 1
  let q₀ : p → ℝ := Pi.single q 1
  have hA₀ : (A₀).PosDef := hA.submatrix Subtype.val_injective
  have hmatrix : Eᵀ * A * E = A₀ := by
    ext i j
    simp [Matrix.mul_apply, Matrix.connectivity, Matrix.submatrix, Matrix.of_apply,
      mul_ite, ite_mul]
  have hrow : B * E = B.submatrix id e := by
    ext i j
    simp [Matrix.mul_apply, Matrix.connectivity, Matrix.submatrix, Matrix.of_apply, mul_ite]
  have hnum (u : J → ℝ) : q₀ ⬝ᵥ (B *ᵥ (E *ᵥ u)) = t ⬝ᵥ (B₀ *ᵥ u) := by
    dsimp only [q₀]
    rw [mulVec_mulVec, hrow, single_dotProduct, one_mul]
    simp [t, Matrix.mulVec, Matrix.submatrix, Matrix.of_apply, dotProduct]
  have hden (u : J → ℝ) : (E *ᵥ u) ⬝ᵥ (A *ᵥ (E *ᵥ u)) = u ⬝ᵥ (A₀ *ᵥ u) := by
    rw [dotProduct_comm (E *ᵥ u), dotProduct_mulVec, ← mulVec_transpose,
      mulVec_mulVec, mulVec_mulVec, hmatrix, dotProduct_comm]
  obtain ⟨u, hu⟩ := (stokesPressureSchur_isGreatest hA₀ B₀ t).1
  have hfull := (stokesPressureSchur_isGreatest hA B q₀).2
    (show _ ∈ Set.range _ from ⟨E *ᵥ u, rfl⟩)
  change |q₀ ⬝ᵥ (B *ᵥ (E *ᵥ u))| /
      Real.sqrt ((E *ᵥ u) ⬝ᵥ (A *ᵥ (E *ᵥ u))) ≤ _ at hfull
  rw [hnum u, hden u] at hfull
  change |t ⬝ᵥ (B₀ *ᵥ u)| / Real.sqrt (u ⬝ᵥ (A₀ *ᵥ u)) = _ at hu
  rw [hu] at hfull
  have hfull_nonneg : 0 ≤ stokesPressureSchur A B q q :=
    (stokesPressureSchur_posSemidef hA B).diag_nonneg
  have htdiag : t ⬝ᵥ (stokesPressureSchur A₀ B₀ *ᵥ t) = stokesVankaRowSchur A B q := by
    simp [t, Matrix.mulVec, dotProduct, stokesVankaRowSchur]
  have hqdiag : q₀ ⬝ᵥ (stokesPressureSchur A B *ᵥ q₀) = stokesPressureSchur A B q q := by
    dsimp only [q₀]
    rw [single_dotProduct, one_mul, mulVec_single_one]
    rfl
  rw [htdiag, hqdiag] at hfull
  exact (Real.sqrt_le_sqrt_iff hfull_nonneg).mp hfull

set_option maxHeartbeats 1100000 in
-- Evaluate the local variational maximum at a velocity coordinate vector.
omit [Fintype p] [DecidableEq p] in
/-- Any single coupled velocity coordinate supplies an explicit lower bound
for the pressure pivot, using that coordinate's original stiffness diagonal. -/
theorem stokesVankaRowSchur_ge_entry (hA : A.PosDef) (i : J) :
    (B q i.val) ^ 2 / A i.val i.val ≤ stokesVankaRowSchur A B q := by
  classical
  let t : Unit → ℝ := 1
  let u : J → ℝ := Pi.single i 1
  have hA₀ : (A₀).PosDef := hA.submatrix Subtype.val_injective
  have hlocal := (stokesPressureSchur_isGreatest hA₀ B₀ t).2
    (show _ ∈ Set.range _ from ⟨u, rfl⟩)
  have h : |B q i.val| / Real.sqrt (A i.val i.val) ≤ Real.sqrt (stokesVankaRowSchur A B q) := by
    change |t ⬝ᵥ (B₀ *ᵥ u)| / Real.sqrt (u ⬝ᵥ (A₀ *ᵥ u)) ≤ _ at hlocal
    have hnum : t ⬝ᵥ (B₀ *ᵥ u) = B q i.val := by
      simp [t, u, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
    have hden : u ⬝ᵥ (A₀ *ᵥ u) = A i.val i.val := by
      dsimp only [u]
      rw [Matrix.mulVec_single_one, single_dotProduct, one_mul]
      rfl
    rw [hnum, hden] at hlocal
    simpa [t, Matrix.mulVec, dotProduct, stokesVankaRowSchur] using hlocal
  have hd : 0 < A i.val i.val := hA.diag_pos
  have hs : 0 ≤ stokesVankaRowSchur A B q :=
    (stokesPressureSchur_posSemidef hA₀ B₀).diag_nonneg
  have hsq := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) h 2
  rwa [div_pow, sq_abs, Real.sq_sqrt hd.le, Real.sq_sqrt hs] at hsq

end

end ElmanSilvesterWathen.Chapter09
