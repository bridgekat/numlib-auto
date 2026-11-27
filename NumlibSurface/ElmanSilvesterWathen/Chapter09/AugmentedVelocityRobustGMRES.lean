/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.NonsingularInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter09.AugmentedVelocityGMRES

/-! # An augmentation-robust auxiliary velocity metric -/

namespace ElmanSilvesterWathen.Chapter09

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

set_option maxHeartbeats 3300000 in
-- The original and auxiliary symmetric parts use the same grad–div matrix.
/-- Retaining the physical grad–div term in the auxiliary velocity
metric gives a right-GMRES factor independent of the augmentation
parameter. The convection constant is relative to the viscosity. -/
theorem augmentedVelocity_gmres_augmentedMetric {A P G N : Matrix n n ℝ}
    (hA : A.PosDef) (hP : P.PosDef) (hG : G.PosSemidef) (hN : Nᵀ = -N)
    {a b k ν γ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 ≤ k)
    (hν : 0 < ν) (hγ : 0 ≤ γ)
    (hAP : ∀ x : n → ℝ, a * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x) ≤ b * (x ⬝ᵥ (P *ᵥ x)))
    (hNA : ∀ x y : n → ℝ, |y ⬝ᵥ (N *ᵥ x)| ≤
      k * √(x ⬝ᵥ (A *ᵥ x)) * √(y ⬝ᵥ (A *ᵥ y))) :
    let K := ν • A + N + γ • G
    let Pγ := ν • P + γ • G
    PCDInexactOuterGMRESBound K (CFC.sqrt Pγ)⁻¹ Pγ⁻¹
      (√(1 - (min a 1 / ((1 + k / ν) * max b 1)) ^ 2)) := by
  let S := ν • A + γ • G
  let Pγ := ν • P + γ • G
  have hS : S.PosDef := (hA.smul hν).add_posSemidef (hG.smul hγ)
  have hPγ : Pγ.PosDef := (hP.smul hν).add_posSemidef (hG.smul hγ)
  have hlo : 0 < min a 1 := lt_min ha zero_lt_one
  have hlohi : min a 1 ≤ max b 1 := (min_le_left _ _).trans (hab.trans (le_max_left _ _))
  have hq (X : Matrix n n ℝ) (x : n → ℝ) :
      x ⬝ᵥ ((ν • X + γ • G) *ᵥ x) =
        ν * (x ⬝ᵥ (X *ᵥ x)) + γ * (x ⬝ᵥ (G *ᵥ x)) := by
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hGq (x : n → ℝ) : 0 ≤ γ * (x ⬝ᵥ (G *ᵥ x)) :=
    mul_nonneg hγ (by simpa using hG.dotProduct_mulVec_nonneg x)
  have hbounds (x : n → ℝ) : min a 1 * (x ⬝ᵥ (Pγ *ᵥ x)) ≤ x ⬝ᵥ (S *ᵥ x) ∧
      x ⬝ᵥ (S *ᵥ x) ≤ max b 1 * (x ⬝ᵥ (Pγ *ᵥ x)) := by
    have hp : 0 ≤ ν * (x ⬝ᵥ (P *ᵥ x)) :=
      mul_nonneg hν.le (by simpa using hP.posSemidef.dotProduct_mulVec_nonneg x)
    change min a 1 * (x ⬝ᵥ ((ν • P + γ • G) *ᵥ x)) ≤
        x ⬝ᵥ ((ν • A + γ • G) *ᵥ x) ∧
      x ⬝ᵥ ((ν • A + γ • G) *ᵥ x) ≤ max b 1 * (x ⬝ᵥ ((ν • P + γ • G) *ᵥ x))
    simp only [hq, mul_add]
    constructor
    · have h₁ := (mul_le_mul_of_nonneg_right (min_le_left a 1) hp).trans
        (by simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hAP x).1 hν.le)
      have h₂ := mul_le_mul_of_nonneg_right (min_le_right a 1) (hGq x)
      exact add_le_add h₁ (by simpa only [one_mul] using h₂)
    · have h₁ := (show ν * (x ⬝ᵥ (A *ᵥ x)) ≤ b * (ν * (x ⬝ᵥ (P *ᵥ x))) by
        simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hAP x).2 hν.le).trans
          (mul_le_mul_of_nonneg_right (le_max_left b 1) hp)
      have h₂ := mul_le_mul_of_nonneg_right (le_max_right b 1) (hGq x)
      exact add_le_add h₁ (by simpa only [one_mul] using h₂)
  have hs (x : n → ℝ) : √(x ⬝ᵥ (A *ᵥ x)) ≤ (√ν)⁻¹ * √(x ⬝ᵥ (S *ᵥ x)) := by
    rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hν), mul_comm, ← Real.sqrt_mul hν.le]
    apply Real.sqrt_le_sqrt
    change ν * (x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ ((ν • A + γ • G) *ᵥ x)
    rw [hq]
    exact le_add_of_nonneg_right (hGq x)
  have hN' (x y : n → ℝ) : |y ⬝ᵥ (N *ᵥ x)| ≤
      k / ν * √(x ⬝ᵥ (S *ᵥ x)) * √(y ⬝ᵥ (S *ᵥ y)) := by
    have he : (√ν)⁻¹ * (√ν)⁻¹ = ν⁻¹ := by
      rw [← mul_inv, ← pow_two, Real.sq_sqrt hν.le]
    refine (hNA x y).trans ?_
    calc
      _ ≤ k * ((√ν)⁻¹ * √(x ⬝ᵥ (S *ᵥ x))) * ((√ν)⁻¹ * √(y ⬝ᵥ (S *ᵥ y))) := by
        gcongr <;> apply hs
      _ = _ := by
        rw [show k * ((√ν)⁻¹ * √(x ⬝ᵥ (S *ᵥ x))) * ((√ν)⁻¹ * √(y ⬝ᵥ (S *ᵥ y))) =
          k * ((√ν)⁻¹ * (√ν)⁻¹) * √(x ⬝ᵥ (S *ᵥ x)) * √(y ⬝ᵥ (S *ᵥ y)) by ring, he]
        rfl
  have hr := augmentedVelocity_gmres_of_spectralEquivalence hS hPγ
    (G := (0 : Matrix n n ℝ)) PosSemidef.zero hN hlo hlohi
    (c := 0) (ν := 1) (γ := 0) le_rfl (div_nonneg hk hν.le)
    zero_lt_one le_rfl hbounds (fun x => by simp) hN'
  have hK : S + N = ν • A + N + γ • G := by dsimp only [S]; abel
  simpa only [one_smul, zero_smul, add_zero, zero_mul, one_mul, hK] using hr

variable {m : Type*} [Fintype m] [DecidableEq m]

set_option maxHeartbeats 2300000 in
-- Factor the pressure part before applying the low-rank inverse identity.
/-- Applying the corrected auxiliary velocity inverse uses the unaugmented
response and the SPD pressure system $T+γ B P^{-1} B^T$. -/
theorem augmentedVelocity_metricInverse {P : Matrix n n ℝ} {T : Matrix m m ℝ}
    (hP : P.PosDef) (hT : T.PosDef) (B : Matrix m n ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    let S := T + γ • (B * P⁻¹ * Bᵀ)
    S.PosDef ∧ (P + γ • (Bᵀ * T⁻¹ * B))⁻¹ =
      P⁻¹ - γ • (P⁻¹ * Bᵀ * S⁻¹ * B * P⁻¹) := by
  let S := T + γ • (B * P⁻¹ * Bᵀ)
  let W := (1 : Matrix m m ℝ) + (γ • T⁻¹) * B * P⁻¹ * Bᵀ
  let H := B * P⁻¹ * Bᵀ
  have hH : H.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hP.inv.posSemidef.mul_mul_conjTranspose_same B
  have hS : S.PosDef := hT.add_posSemidef (hH.smul hγ)
  have hW : W = T⁻¹ * S := by
    dsimp only [W, S]
    rw [Matrix.mul_add, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hT.isUnit)]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hWu : IsUnit W := hW.symm ▸ (hT.inv.isUnit.mul hS.isUnit)
  have hInv : W⁻¹ = S⁻¹ * T := by
    apply inv_eq_left_inv
    rw [hW, Matrix.mul_assoc, ← Matrix.mul_assoc T,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hT.isUnit), Matrix.one_mul,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS.isUnit)]
  have h := add_mul_mul_mul_inv_eq_sub_of_isUnit_one_add hP.isUnit Bᵀ (γ • T⁻¹) B hWu
  change (P + Bᵀ * (γ • T⁻¹) * B)⁻¹ =
    P⁻¹ - P⁻¹ * Bᵀ * W⁻¹ * (γ • T⁻¹) * B * P⁻¹ at h
  rw [hInv] at h
  have hTunit := (isUnit_iff_isUnit_det _).mp hT.isUnit
  refine ⟨hS, ?_⟩
  simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left T _ hTunit, S] using h

end

end ElmanSilvesterWathen.Chapter09
