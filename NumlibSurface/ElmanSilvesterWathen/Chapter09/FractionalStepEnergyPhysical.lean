/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FractionalStepEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section03

/-! # Physical first-order velocity error for the fractional step -/

namespace ElmanSilvesterWathen.Chapter09

open Chapter03 Chapter10 Matrix Module TopologicalSpace

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)}
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
variable {X : Submodule ℝ (StokesVelocity Ω)} {P : Submodule ℝ (StokesPressure Ω)}
variable (φ : Basis n ℝ X) (ψ : Basis m ℝ P)

local notation "Q" => unsteadyVelocityMass Ω φ
local notation "S" => stokesMatrixForms Ω φ ψ 0
local notation "A" => StokesMatrixForms.velocity S
local notation "B" => StokesMatrixForms.divergence S
local notation "vel[" x "]" => (φ.equivFun.symm x : StokesVelocity Ω)
local notation "M[" x "]" => ‖velocityToL2 Ω vel[x]‖
local notation "G[" x "]" => √(stokesVelocityForm Ω vel[x] vel[x])

omit [DecidableEq n] in
/-- The exact coefficient mass energy is the squared physical $L^2$ norm. -/
theorem fractionalStepVelocityMass_eq (x : n → ℝ) : x ⬝ᵥ (Q *ᵥ x) = M[x] ^ 2 := by
  rw [unsteadyVelocityMass_quadratic, PiLp.norm_sq_eq_of_L2]
  rfl

omit [Fintype n] [Fintype m] [DecidableEq n] in
private theorem physicalVelocityStiffness_posSemidef [Finite n] [Finite m] :
    Matrix.PosSemidef A := by
  let _ := Fintype.ofFinite n
  let _ := Fintype.ofFinite m
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    exact stokesVelocityForm_symmetric Ω (φ i) (φ j)
  · intro x
    rw [star_trivial, (stokesMatrixForms_quadratic Ω φ ψ 0 x 0).1]
    exact stokesVelocityForm_self_nonneg Ω _

set_option maxHeartbeats 3300000 in
-- Use the physical mass and stiffness forms in both dual estimates.
/-- For compatible divergence and identical initial data, the physical
Galerkin fractional-step velocity is first-order accurate in $L^2$ on a
fixed time horizon. The constant depends only on the viscosity, time
horizon, and the two physical dual estimates. -/
theorem fractionalStepEnergy_physical_firstOrder
    {k ν L D T : ℝ} (hk : 0 < k) (hν : 0 < ν) (N : ℕ)
    (u v s g c cRef e : ℕ → n → ℝ) (p pRef : ℕ → m → ℝ)
    (hv : ∀ j < N, navierStokesImplicitDiffusionBlock Q A ν k *ᵥ v j =
      k⁻¹ • (Q *ᵥ u j) + g j - c j)
    (hu : ∀ j < N, u (j + 1) = v j - (k • Q⁻¹) *ᵥ (Bᵀ *ᵥ p j))
    (hdiv : ∀ j < N, B *ᵥ u (j + 1) = B *ᵥ s (j + 1))
    (href : ∀ j < N, navierStokesImplicitDiffusionBlock Q A ν k *ᵥ s (j + 1)
      + Bᵀ *ᵥ pRef j = k⁻¹ • (Q *ᵥ s j) + g j - cRef j - e j)
    (hc : ∀ j < N, ∀ y, |y ⬝ᵥ (c j - cRef j)| ≤ L * M[u j - s j] * G[y])
    (hd : ∀ j < N, ∀ y, |y ⬝ᵥ ((k * ν) • (A *ᵥ (Q⁻¹ *ᵥ (Bᵀ *ᵥ pRef j))) - e j)| ≤
      k * D * G[y])
    (h0 : u 0 = s 0) {j : ℕ} (hj : j ≤ N) (hT : (j : ℝ) * k ≤ T) :
    M[u j - s j] ≤ k * √(T * (2 * D ^ 2 / ν) * Real.exp (T * (2 * L ^ 2 / ν))) := by
  have hm (x : n → ℝ) : √(x ⬝ᵥ (Q *ᵥ x)) = M[x] := by
    rw [fractionalStepVelocityMass_eq φ, Real.sqrt_sq (norm_nonneg _)]
  have ha (x : n → ℝ) : √(x ⬝ᵥ (A *ᵥ x)) = G[x] := by
    rw [(stokesMatrixForms_quadratic Ω φ ψ 0 x 0).1]
  have H := fractionalStepEnergy_global Q A B (unsteadyVelocityMass_posDef Ω φ)
    (physicalVelocityStiffness_posSemidef φ ψ) hk hν N u v s g c cRef e p pRef hv hu hdiv href
    (by simpa only [hm, ha] using hc) (by simpa only [ha] using hd) hj
  rw [fractionalStepVelocityMass_eq φ, h0, sub_self, mulVec_zero, dotProduct_zero, zero_add] at H
  let C := 2 * L ^ 2 / ν
  let R := 2 * D ^ 2 / ν
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hT' : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg j) hk.le).trans hT
  have ht : (j * k) * R * Real.exp (j * k * C) ≤ T * R * Real.exp (T * C) := by
    gcongr
  have hb : M[u j - s j] ^ 2 ≤ k ^ 2 * (T * R * Real.exp (T * C)) := by
    calc
      _ ≤ k ^ 2 * ((j * k) * R * Real.exp (j * k * C)) := H.trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (sq_nonneg k)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk.le (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hb

end

end ElmanSilvesterWathen.Chapter09
