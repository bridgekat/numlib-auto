/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Numlib.Analysis.Convex.Set.RelativeInterior

/-!
# Relative interior of the positive semidefinite cone

Positive definite matrices are relative interior points of the semidefinite
cone in the ambient space of all real matrices.
-/

open Unitary
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise

namespace Matrix

/-- A positive definite matrix remains positive definite after a sufficiently
small step in any Hermitian direction. -/
theorem PosDef.exists_pos_smul_add_posDef {n : Type*} [Finite n]
    {X D : Matrix n n ℝ} (hX : X.PosDef) (hD : D.IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ (X + t • D).PosDef := by
  classical
  let _ := Fintype.ofFinite n
  let R := CFC.sqrt X
  have hR : R.IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hR₂ : R * R = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hRu : IsUnit R := isUnit_mul_self_iff.mp (hR₂.symm ▸ hX.isUnit)
  have hRi : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hRu
  have hRₗ : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hRi
  have hRᵣ : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hRi
  let Z := R⁻¹ * D * R⁻¹
  have hZ : Z.IsHermitian := by
    change (R⁻¹ * D * R⁻¹)ᴴ = R⁻¹ * D * R⁻¹
    rw [conjTranspose_mul, conjTranspose_mul, hD.eq, hR.inv.eq, Matrix.mul_assoc]
  let t := (‖hZ.eigenvalues‖ + 1)⁻¹
  have hden : 0 < ‖hZ.eigenvalues‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have ht : 0 < t := inv_pos.mpr hden
  have hscale : t * ‖hZ.eigenvalues‖ + t = 1 := by
    calc
      _ = t * (‖hZ.eigenvalues‖ + 1) := by rw [mul_add, mul_one]
      _ = 1 := inv_mul_cancel₀ hden.ne'
  have hdiagPos (i : n) : 0 < 1 + t * hZ.eigenvalues i := by
    have hi := norm_le_pi_norm hZ.eigenvalues i
    rw [Real.norm_eq_abs] at hi
    have hlow := mul_le_mul_of_nonneg_left (abs_le.mp hi).1 ht.le
    rw [mul_neg] at hlow
    linarith only [hlow, hscale, ht]
  let e := conjStarAlgAut ℝ _ hZ.eigenvectorUnitary
  have hspec : Z = e (diagonal hZ.eigenvalues) := by
    simpa only [e, RCLike.ofReal_real_eq_id, Function.id_comp] using hZ.spectral_theorem
  have hdiag : diagonal (fun i ↦ 1 + t * hZ.eigenvalues i) = 1 + t • diagonal hZ.eigenvalues := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.add_apply, hij]
  have hpos : (1 + t • Z).PosDef := by
    have he : 1 + t • Z = e (diagonal (fun i ↦ 1 + t * hZ.eigenvalues i)) := by
      rw [hdiag, map_add, map_smul, map_one, ← hspec]
    rw [he, conjStarAlgAut_apply, Matrix.IsUnit.posDef_star_right_conjugate_iff isUnit_coe]
    exact posDef_diagonal_iff.mpr hdiagPos
  have hcorner : R * Z * R = D := by
    dsimp only [Z]
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R R⁻¹, hRₗ, Matrix.one_mul,
      Matrix.mul_assoc, hRᵣ, Matrix.mul_one]
  have hcong : R * (1 + t • Z) * R = X + t • D := by
    rw [Matrix.mul_add, Matrix.add_mul, mul_one, hR₂, Matrix.mul_smul, Matrix.smul_mul, hcorner]
  refine ⟨t, ht, ?_⟩
  rw [← hcong]
  have h := (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := 1 + t • Z) hRu).mpr hpos
  rwa [star_eq_conjTranspose, hR.eq] at h

/-- A positive definite matrix is a relative interior point of the positive
semidefinite cone, viewed as a set of all real matrices. -/
theorem PosDef.mem_intrinsicInterior_posSemidef {n : Type*} [Fintype n]
    {X : Matrix n n ℝ} (hX : X.PosDef) :
    X ∈ intrinsicInterior ℝ {Y : Matrix n n ℝ | Y.PosSemidef} := by
  have hconv : Convex ℝ {Y : Matrix n n ℝ | Y.PosSemidef} := by
    intro A hA B hB a b ha hb _
    exact (show A.PosSemidef from hA).smul ha |>.add ((show B.PosSemidef from hB).smul hb)
  apply (Convex.mem_relint_iff_prolong hconv ⟨X, hX.posSemidef⟩).mpr
  intro Y hY
  have hY' : Y.PosSemidef := hY
  obtain ⟨t, ht, hp⟩ := hX.exists_pos_smul_add_posDef (hX.isHermitian.sub hY'.isHermitian)
  refine ⟨1 + t, by linarith, ?_⟩
  have he : (1 - (1 + t)) • Y + (1 + t) • X = X + t • (X - Y) := by module
  change ((1 - (1 + t)) • Y + (1 + t) • X).PosSemidef
  rw [he]
  exact hp.posSemidef

end Matrix
